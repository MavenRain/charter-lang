/* The authenticated transport of the S8b MPC protocol (U1). See
 * front/mpctrans.h. */
#include <string.h>

#include "front/mpctrans.h"
#include "front/sha512.h"

static const uint8_t mpc_domain[MPC_DOMAIN_BYTES] = {'C', 'M', 'P', '1'};

static void put_le(uint8_t *out, uint64_t v, unsigned n) {
  unsigned i;
  for (i = 0; i < n; i++)
    out[i] = (uint8_t)(v >> (8 * i));
}

void mpctrans_header_bytes(uint8_t out[MPC_HEADER_BYTES], const MpcMsgHeader *h) {
  memcpy(out, h->domain, MPC_DOMAIN_BYTES);
  memcpy(out + 4, h->session_id, MPC_SESSION_BYTES);
  put_le(out + 36, h->epoch, 8);
  put_le(out + 44, h->round, 4);
  put_le(out + 48, h->kind, 2);
  out[50] = h->sender;
  out[51] = h->receiver;
  put_le(out + 52, h->seq, 4);
  put_le(out + 56, h->body_len, 4);
  memcpy(out + 60, h->body_sha512, 64);
}

MpcErr mpctrans_roster_check(const MpcRoster *r) {
  unsigned i, j;
  if (r->n != TSHARE_PARTIES || r->t != TSHARE_THRESHOLD)
    return MPC_ERR_BAD_PARTY;
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (!ed25519_key_ok(r->pk[i]))
      return MPC_ERR_NO_KEY;
    for (j = 0; j < i; j++)
      if (memcmp(r->pk[i], r->pk[j], ED25519_KEY_BYTES) == 0)
        return MPC_ERR_NO_KEY;
  }
  return MPC_OK;
}

MpcErr mpctrans_party_init(MpcPartyNet *p, const MpcRoster *r, unsigned id, const uint8_t seed[ED25519_KEY_BYTES]) {
  MpcErr e = mpctrans_roster_check(r);
  memset(p, 0, sizeof *p);
  if (e != MPC_OK)
    return e;
  if (id < 1 || id > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  ed25519_keypair(p->pk, seed);
  if (memcmp(p->pk, r->pk[id - 1], ED25519_KEY_BYTES) != 0) {
    memset(p, 0, sizeof *p);
    return MPC_ERR_NO_KEY;
  }
  p->id = id;
  memcpy(p->seed, seed, ED25519_KEY_BYTES);
  p->roster = *r;
  return MPC_OK;
}

MpcErr mpctrans_send(MpcPartyNet *p, MpcMsg *out, uint32_t round, uint16_t kind, unsigned receiver,
                     const uint8_t *body, uint32_t len) {
  uint8_t bytes[MPC_HEADER_BYTES];
  MpcMsgHeader *h = &out->hdr;
  if (p->id == 0)
    return MPC_ERR_NO_KEY;
  if (receiver > TSHARE_PARTIES || receiver == p->id)
    return MPC_ERR_BAD_PARTY;
  if (len > MPC_BODY_MAX || (body == NULL && len != 0))
    return MPC_ERR_SIZE;
  if (round < p->round)
    return MPC_ERR_ORDER;
  if (p->send_seq == UINT32_MAX)
    return MPC_ERR_FULL;
  memset(out, 0, sizeof *out);
  memcpy(h->domain, mpc_domain, MPC_DOMAIN_BYTES);
  memcpy(h->session_id, p->roster.session_id, MPC_SESSION_BYTES);
  h->epoch = p->roster.epoch;
  h->round = round;
  h->kind = kind;
  h->sender = (uint8_t)p->id;
  h->receiver = (uint8_t)receiver;
  h->seq = ++p->send_seq;
  h->body_len = len;
  sha512(body, len, h->body_sha512);
  out->body = body;
  mpctrans_header_bytes(bytes, h);
  ed25519_sign(out->sig, p->seed, p->pk, bytes, sizeof bytes);
  return MPC_OK;
}

/* Party ids, size, domain, session and epoch: no signature work. */
static MpcErr header_check(const MpcRoster *r, const MpcMsg *m) {
  const MpcMsgHeader *h = &m->hdr;
  if (h->sender < 1 || h->sender > TSHARE_PARTIES || h->receiver > TSHARE_PARTIES || h->receiver == h->sender)
    return MPC_ERR_BAD_PARTY;
  if (h->body_len > MPC_BODY_MAX || (m->body == NULL && h->body_len != 0))
    return MPC_ERR_SIZE;
  if (memcmp(h->domain, mpc_domain, MPC_DOMAIN_BYTES) != 0 ||
      memcmp(h->session_id, r->session_id, MPC_SESSION_BYTES) != 0)
    return MPC_ERR_SESSION;
  if (h->epoch != r->epoch)
    return MPC_ERR_EPOCH;
  return MPC_OK;
}

/* The header signature under the roster key of the sender, then the body
 * hash. */
static MpcErr sig_body_check(const MpcRoster *r, const MpcMsg *m) {
  uint8_t bytes[MPC_HEADER_BYTES], digest[SHA512_BYTES];
  mpctrans_header_bytes(bytes, &m->hdr);
  if (!ed25519_verify(r->pk[m->hdr.sender - 1], bytes, sizeof bytes, m->sig))
    return MPC_ERR_BAD_SIG;
  sha512(m->body, m->hdr.body_len, digest);
  if (memcmp(digest, m->hdr.body_sha512, SHA512_BYTES) != 0)
    return MPC_ERR_BAD_BODY_HASH;
  return MPC_OK;
}

MpcErr mpctrans_verify(const MpcRoster *r, const MpcMsg *m) {
  MpcErr e = header_check(r, m);
  return e != MPC_OK ? e : sig_body_check(r, m);
}

MpcErr mpctrans_verify_header(const MpcRoster *r, const MpcMsgHeader *h, const uint8_t sig[ED25519_SIG_BYTES]) {
  uint8_t bytes[MPC_HEADER_BYTES];
  if (h->sender < 1 || h->sender > TSHARE_PARTIES || h->receiver > TSHARE_PARTIES || h->receiver == h->sender)
    return MPC_ERR_BAD_PARTY;
  if (h->body_len > MPC_BODY_MAX)
    return MPC_ERR_SIZE;
  if (memcmp(h->domain, mpc_domain, MPC_DOMAIN_BYTES) != 0 ||
      memcmp(h->session_id, r->session_id, MPC_SESSION_BYTES) != 0)
    return MPC_ERR_SESSION;
  if (h->epoch != r->epoch)
    return MPC_ERR_EPOCH;
  mpctrans_header_bytes(bytes, h);
  if (!ed25519_verify(r->pk[h->sender - 1], bytes, sizeof bytes, sig))
    return MPC_ERR_BAD_SIG;
  return MPC_OK;
}

static int slot_same(const MpcSlot *s, const MpcMsgHeader *h) {
  return s->round == h->round && s->seq == h->seq && s->kind == h->kind && s->sender == h->sender &&
         s->receiver == h->receiver;
}

/* The replay and order checks; on MPC_OK the slot is recorded. */
static MpcErr order_check(MpcPartyNet *p, const MpcMsgHeader *h) {
  MpcSlot *s;
  unsigned i;
  for (i = 0; i < p->seen_count; i++)
    if (slot_same(&p->seen[i], h))
      return MPC_ERR_REPLAY;
  if (h->round < p->round || h->seq <= p->last_seq[h->sender - 1])
    return MPC_ERR_ORDER;
  if (p->seen_count == MPC_SEEN_MAX || p->inbox_count == MPC_INBOX_MAX)
    return MPC_ERR_FULL;
  s = &p->seen[p->seen_count++];
  s->round = h->round;
  s->seq = h->seq;
  s->kind = h->kind;
  s->sender = h->sender;
  s->receiver = h->receiver;
  p->last_seq[h->sender - 1] = h->seq;
  return MPC_OK;
}

MpcErr mpctrans_recv(MpcPartyNet *p, const MpcMsg *m) {
  MpcErr e;
  if (p->id == 0)
    return MPC_ERR_NO_KEY;
  e = header_check(&p->roster, m);
  if (e != MPC_OK)
    return e;
  if (m->hdr.receiver != 0 && m->hdr.receiver != p->id)
    return MPC_ERR_RECEIVER;
  e = sig_body_check(&p->roster, m);
  if (e != MPC_OK)
    return e;
  e = order_check(p, &m->hdr);
  if (e != MPC_OK)
    return e;
  p->inbox[p->inbox_count++] = *m;
  return MPC_OK;
}

void mpctrans_advance(MpcPartyNet *p, uint32_t round) {
  unsigned i, kept = 0;
  if (round <= p->round)
    return;
  p->round = round;
  for (i = 0; i < p->seen_count; i++)
    if (p->seen[i].round >= round)
      p->seen[kept++] = p->seen[i];
  p->seen_count = kept;
}

void mpcbus_init(MpcBus *b, MpcPartyNet *const party[TSHARE_PARTIES]) {
  unsigned i;
  memset(b, 0, sizeof *b);
  for (i = 0; i < TSHARE_PARTIES; i++)
    b->party[i] = party[i];
}

MpcErr mpcbus_post(MpcBus *b, const MpcMsg *m) {
  if (b->count == MPC_QUEUE_MAX)
    return MPC_ERR_FULL;
  b->queue[b->count++] = *m;
  return MPC_OK;
}

MpcErr mpcbus_deliver(MpcBus *b, const MpcMsg *m, unsigned to, MpcAttack attack) {
  MpcMsg c = *m;
  MpcPartyNet *p;
  if (to < 1 || to > TSHARE_PARTIES || b->party[to - 1] == NULL)
    return MPC_ERR_BAD_PARTY;
  p = b->party[to - 1];
  switch (attack) {
  case MPC_ATTACK_NONE:
    break;
  case MPC_ATTACK_HEADER:
    c.hdr.kind ^= 1u;
    break;
  case MPC_ATTACK_BODY:
    if (c.hdr.body_len == 0 || c.hdr.body_len > MPC_SCRATCH_BYTES || c.body == NULL)
      return MPC_ERR_SIZE;
    memcpy(b->scratch, c.body, c.hdr.body_len);
    b->scratch[0] ^= 1u;
    c.body = b->scratch;
    break;
  case MPC_ATTACK_SIG:
    c.sig[32] ^= 1u;
    break;
  case MPC_ATTACK_FORGE_SENDER:
    c.hdr.sender = (uint8_t)((c.hdr.sender + TSHARE_PARTIES - 2) % TSHARE_PARTIES + 1);
    break;
  case MPC_ATTACK_SESSION:
    memcpy(c.hdr.session_id, p->roster.session_id, MPC_SESSION_BYTES);
    break;
  case MPC_ATTACK_EPOCH:
    c.hdr.epoch = p->roster.epoch;
    break;
  case MPC_ATTACK_DROP:
    return MPC_OK;
  }
  return mpctrans_recv(p, &c);
}

unsigned mpcbus_flush(MpcBus *b) {
  unsigned i, to, refused = 0;
  for (i = 0; i < b->count; i++)
    for (to = 1; to <= TSHARE_PARTIES; to++)
      if ((b->queue[i].hdr.receiver == 0 && to != b->queue[i].hdr.sender) || b->queue[i].hdr.receiver == to)
        refused += mpcbus_deliver(b, &b->queue[i], to, MPC_ATTACK_NONE) != MPC_OK;
  b->count = 0;
  return refused;
}
