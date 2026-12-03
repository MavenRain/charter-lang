/* Signed echo / bounded Dolev-Strong (t + 1 = 3)-round broadcast, digest
 * chain (D_r, H_r), equivocation evidence, and commit-agree-reveal coin toss
 * (S8b U2, D431). See front/mpcbcast.h. */
#include <string.h>

#include "front/mpcbcast.h"
#include "front/mpcfault.h"

static const uint8_t ds_tag[4] = {'C', 'M', 'D', 'S'};
static const uint8_t cert_tag[4] = {'C', 'M', 'P', 'R'};
static const uint8_t digest_tag[4] = {'C', 'M', 'P', 'D'};
static const uint8_t chain_tag[4] = {'C', 'M', 'P', 'H'};

static void put_le(uint8_t *out, uint64_t v, unsigned n) {
  unsigned i;
  for (i = 0; i < n; i++)
    out[i] = (uint8_t)(v >> (8u * i));
}

static uint64_t get_le(const uint8_t *in, unsigned n) {
  uint64_t v = 0;
  unsigned i;
  for (i = 0; i < n; i++)
    v |= ((uint64_t)in[i]) << (8u * i);
  return v;
}

static void decode_header(MpcMsgHeader *h, const uint8_t in[MPC_HEADER_BYTES]) {
  memcpy(h->domain, in, MPC_DOMAIN_BYTES);
  memcpy(h->session_id, in + 4, MPC_SESSION_BYTES);
  h->epoch = get_le(in + 36, 8);
  h->round = (uint32_t)get_le(in + 44, 4);
  h->kind = (uint16_t)get_le(in + 48, 2);
  h->sender = in[50];
  h->receiver = in[51];
  h->seq = (uint32_t)get_le(in + 52, 4);
  h->body_len = (uint32_t)get_le(in + 56, 4);
  memcpy(h->body_sha512, in + 60, SHA512_BYTES);
}

static int headers_equal(const MpcMsgHeader *a, const uint8_t sig_a[ED25519_SIG_BYTES], const MpcMsgHeader *b,
                         const uint8_t sig_b[ED25519_SIG_BYTES]) {
  uint8_t ba[MPC_HEADER_BYTES], bb[MPC_HEADER_BYTES];
  mpctrans_header_bytes(ba, a);
  mpctrans_header_bytes(bb, b);
  return memcmp(ba, bb, MPC_HEADER_BYTES) == 0 && memcmp(sig_a, sig_b, ED25519_SIG_BYTES) == 0;
}

static uint8_t *arena_alloc(MpcBcastParty *p, size_t n) {
  uint8_t *ptr;
  if (n > MPC_BCAST_ARENA_BYTES || p->out_used > MPC_BCAST_ARENA_BYTES - n)
    return NULL;
  ptr = p->out + p->out_used;
  p->out_used += n;
  return ptr;
}

static void ds_tuple(uint8_t out[MPC_DS_TUPLE_BYTES], const MpcRoster *r, uint32_t round, uint16_t kind,
                     uint8_t orig_sender, const uint8_t val_sha512[SHA512_BYTES]) {
  memcpy(out, ds_tag, 4);
  memcpy(out + 4, r->session_id, MPC_SESSION_BYTES);
  put_le(out + 36, r->epoch, 8);
  put_le(out + 44, round, 4);
  put_le(out + 48, kind, 2);
  out[50] = orig_sender;
  memcpy(out + 51, val_sha512, SHA512_BYTES);
}

static void cert_tuple(uint8_t out[MPC_ROUND_CERT_TUPLE_BYTES], const MpcRoster *r, uint32_t round,
                       const uint8_t D[SHA512_BYTES], const uint8_t H[SHA512_BYTES]) {
  memcpy(out, cert_tag, 4);
  memcpy(out + 4, r->session_id, MPC_SESSION_BYTES);
  put_le(out + 36, r->epoch, 8);
  put_le(out + 44, round, 4);
  memcpy(out + 48, D, SHA512_BYTES);
  memcpy(out + 112, H, SHA512_BYTES);
}

static void toss_commit_hash(uint8_t out[SHA512_BYTES], unsigned party, const uint8_t seed[TKEYGEN_SEED_BYTES]) {
  Sha512 s;
  uint8_t num[4];
  put_le(num, party, 4);
  sha512_init(&s);
  sha512_update(&s, num, 4);
  sha512_update(&s, seed, TKEYGEN_SEED_BYTES);
  sha512_final(&s, out);
}

static void cache_put(MpcBcastParty *p, uint32_t round, uint16_t kind, uint8_t orig_sender, uint8_t signer,
                      const uint8_t val_sha512[SHA512_BYTES], const uint8_t sig[ED25519_SIG_BYTES]) {
  MpcDsCacheEntry *e = &p->cache[p->cache_next];
  e->round = round;
  e->kind = kind;
  e->orig_sender = orig_sender;
  e->signer = signer;
  memcpy(e->val_sha512, val_sha512, SHA512_BYTES);
  memcpy(e->sig, sig, ED25519_SIG_BYTES);
  p->cache_next = (p->cache_next + 1u) % MPC_BCAST_CACHE_MAX;
  if (p->cache_count < MPC_BCAST_CACHE_MAX)
    p->cache_count++;
}

static int verify_cmds_cached(MpcBcastParty *p, uint32_t round, uint16_t kind, uint8_t orig_sender, uint8_t signer,
                              const uint8_t val_sha512[SHA512_BYTES], const uint8_t sig[ED25519_SIG_BYTES]) {
  uint8_t tuple[MPC_DS_TUPLE_BYTES];
  unsigned i;
  if (signer < 1 || signer > TSHARE_PARTIES)
    return 0;
  for (i = 0; i < p->cache_count; i++) {
    const MpcDsCacheEntry *e = &p->cache[i];
    if (e->round == round && e->kind == kind && e->orig_sender == orig_sender && e->signer == signer &&
        memcmp(e->val_sha512, val_sha512, SHA512_BYTES) == 0 && memcmp(e->sig, sig, ED25519_SIG_BYTES) == 0)
      return 1;
  }
  ds_tuple(tuple, &p->net->roster, round, kind, orig_sender, val_sha512);
  if (!ed25519_verify(p->net->roster.pk[signer - 1], tuple, sizeof tuple, sig))
    return 0;
  cache_put(p, round, kind, orig_sender, signer, val_sha512, sig);
  return 1;
}

static void record_evidence(MpcBcastParty *p, MpcBcastSlot *slot, const MpcMsgHeader *ha,
                            const uint8_t sa[ED25519_SIG_BYTES], const MpcMsgHeader *hb,
                            const uint8_t sb[ED25519_SIG_BYTES]) {
  MpcEvidence ev;
  if (slot->has_evidence)
    return;
  ev.hdr_a = *ha;
  memcpy(ev.sig_a, sa, ED25519_SIG_BYTES);
  ev.hdr_b = *hb;
  memcpy(ev.sig_b, sb, ED25519_SIG_BYTES);
  if (mpcbcast_evidence_verify(&p->net->roster, &ev) == MPC_OK) {
    slot->evidence = ev;
    slot->has_evidence = 1;
    slot->blamed = 1;
  }
}

static void lock_toss_commit(MpcBcastParty *p) {
  unsigned j;
  if (p->slot_kind != MPC_KIND_TOSS_COMMIT || !p->has_cert)
    return;
  p->toss_agreed = 1;
  p->toss_commit_round = p->round;
  memcpy(p->toss_commit_D, p->D, SHA512_BYTES);
  memcpy(p->toss_commit_H, p->H, SHA512_BYTES);
  p->toss_commit_cert = p->cert;
  for (j = 0; j < TSHARE_PARTIES; j++) {
    if (p->slot[j].status == MPC_SLOT_DECIDED && p->slot[j].count == 1 &&
        p->slot[j].item[0].val_len == SHA512_BYTES) {
      p->toss_commit_ok[j] = 1;
      memcpy(p->toss_commit[j], p->slot[j].item[0].val, SHA512_BYTES);
    } else {
      p->toss_commit_ok[j] = 0;
      memset(p->toss_commit[j], 0, SHA512_BYTES);
    }
  }
}

int mpcbcast_is_slot_kind(uint16_t kind) {
  return kind == MPC_KIND_VAL || kind == MPC_KIND_TOSS_COMMIT;
}

void mpcbcast_H0(uint8_t out[SHA512_BYTES], const MpcRoster *r) {
  uint8_t buf[4 + MPC_SESSION_BYTES + 8];
  memcpy(buf, chain_tag, 4);
  memcpy(buf + 4, r->session_id, MPC_SESSION_BYTES);
  put_le(buf + 36, r->epoch, 8);
  sha512(buf, sizeof buf, out);
}

void mpcbcast_H_step(uint8_t out[SHA512_BYTES], const uint8_t H_prev[SHA512_BYTES], const uint8_t D[SHA512_BYTES]) {
  Sha512 s;
  sha512_init(&s);
  sha512_update(&s, chain_tag, 4);
  sha512_update(&s, H_prev, SHA512_BYTES);
  sha512_update(&s, D, SHA512_BYTES);
  sha512_final(&s, out);
}

MpcErr mpcbcast_evidence_verify(const MpcRoster *r, const MpcEvidence *ev) {
  MpcErr e;
  int conflict;
  if ((!mpcbcast_is_slot_kind(ev->hdr_a.kind) && ev->hdr_a.kind != MPC_KIND_DEAL_COMMIT) ||
      ev->hdr_a.round != ev->hdr_b.round || ev->hdr_a.kind != ev->hdr_b.kind || ev->hdr_a.sender != ev->hdr_b.sender)
    return MPC_ERR_SLOT;
  conflict = memcmp(ev->hdr_a.body_sha512, ev->hdr_b.body_sha512, SHA512_BYTES) != 0 ||
             ev->hdr_a.body_len != ev->hdr_b.body_len ||
             (mpcbcast_is_slot_kind(ev->hdr_a.kind) && ev->hdr_a.receiver != ev->hdr_b.receiver);
  if (!conflict)
    return MPC_ERR_NO_CONFLICT;
  e = mpctrans_verify_header(r, &ev->hdr_a, ev->sig_a);
  if (e != MPC_OK)
    return e;
  e = mpctrans_verify_header(r, &ev->hdr_b, ev->sig_b);
  if (e != MPC_OK)
    return e;
  return MPC_OK;
}

void mpcbcast_evidence_encode(uint8_t out[MPC_EVIDENCE_BODY_BYTES], const MpcEvidence *ev) {
  mpctrans_header_bytes(out, &ev->hdr_a);
  memcpy(out + MPC_HEADER_BYTES, ev->sig_a, ED25519_SIG_BYTES);
  mpctrans_header_bytes(out + MPC_HEADER_BYTES + ED25519_SIG_BYTES, &ev->hdr_b);
  memcpy(out + 2 * MPC_HEADER_BYTES + ED25519_SIG_BYTES, ev->sig_b, ED25519_SIG_BYTES);
}

MpcErr mpcbcast_evidence_decode(MpcEvidence *ev, const uint8_t *in, size_t len) {
  if (in == NULL || len != MPC_EVIDENCE_BODY_BYTES)
    return MPC_ERR_SIZE;
  decode_header(&ev->hdr_a, in);
  memcpy(ev->sig_a, in + MPC_HEADER_BYTES, ED25519_SIG_BYTES);
  decode_header(&ev->hdr_b, in + MPC_HEADER_BYTES + ED25519_SIG_BYTES);
  memcpy(ev->sig_b, in + 2 * MPC_HEADER_BYTES + ED25519_SIG_BYTES, ED25519_SIG_BYTES);
  return MPC_OK;
}

MpcErr mpcbcast_cert_verify(const MpcRoster *r, const MpcRoundCert *cert, const uint8_t H_prev[SHA512_BYTES]) {
  uint8_t want_H[SHA512_BYTES], tuple[MPC_ROUND_CERT_TUPLE_BYTES];
  unsigned i, seen = 0;
  if (cert->count < MPC_BCAST_QUORUM || cert->count > TSHARE_PARTIES)
    return MPC_ERR_CERT;
  mpcbcast_H_step(want_H, H_prev, cert->D);
  if (memcmp(want_H, cert->H, SHA512_BYTES) != 0)
    return MPC_ERR_CERT;
  for (i = 0; i < cert->count; i++) {
    unsigned s = cert->signer[i];
    if (s < 1 || s > TSHARE_PARTIES)
      return MPC_ERR_CERT;
    if ((seen & (1u << (s - 1u))) != 0)
      return MPC_ERR_CERT;
    seen |= 1u << (s - 1u);
  }
  cert_tuple(tuple, r, cert->round, cert->D, cert->H);
  for (i = 0; i < cert->count; i++) {
    if (!ed25519_verify(r->pk[cert->signer[i] - 1], tuple, sizeof tuple, cert->sig[i]))
      return MPC_ERR_BAD_SIG;
  }
  return MPC_OK;
}

void mpcbcast_party_init(MpcBcastParty *p, MpcPartyNet *net) {
  memset(p, 0, sizeof *p);
  p->net = net;
  mpcbcast_H0(p->H, &net->roster);
  memcpy(p->H_prev, p->H, SHA512_BYTES);
}

void mpcbcast_round_begin(MpcBcastParty *p, uint32_t round, uint16_t slot_kind) {
  memcpy(p->H_prev, p->H, SHA512_BYTES);
  p->round = round;
  p->slot_kind = slot_kind;
  p->subround = 1;
  memset(p->D, 0, SHA512_BYTES);
  memset(p->slot, 0, sizeof p->slot);
  memset(&p->cert, 0, sizeof p->cert);
  p->has_cert = 0;
  p->cache_count = 0;
  p->cache_next = 0;
  p->out_used = 0;
  mpctrans_advance(p->net, round);
  p->net->inbox_count = 0;
}

void mpcbcast_arena_reset(MpcBcastParty *p) {
  p->out_used = 0;
}

MpcErr mpcbcast_send_val(MpcBcastParty *p, MpcMsg *out, unsigned receiver, const uint8_t *val, size_t val_len) {
  uint8_t val_sha512[SHA512_BYTES], tuple[MPC_DS_TUPLE_BYTES], cmds_sig[ED25519_SIG_BYTES];
  uint8_t *body;
  MpcErr e;
  MpcBcastSlot *slot;
  if (p->net == NULL || p->net->id == 0)
    return MPC_ERR_NO_KEY;
  if (!mpcbcast_is_slot_kind(p->slot_kind))
    return MPC_ERR_SLOT;
  if (val == NULL || val_len == 0 || val_len > MPC_BCAST_VAL_MAX)
    return MPC_ERR_SIZE;
  sha512(val, val_len, val_sha512);
  ds_tuple(tuple, &p->net->roster, p->round, p->slot_kind, (uint8_t)p->net->id, val_sha512);
  ed25519_sign(cmds_sig, p->net->seed, p->net->pk, tuple, sizeof tuple);
  body = arena_alloc(p, ED25519_SIG_BYTES + val_len);
  if (body == NULL)
    return MPC_ERR_FULL;
  memcpy(body, cmds_sig, ED25519_SIG_BYTES);
  memcpy(body + ED25519_SIG_BYTES, val, val_len);
  e = mpctrans_send(p->net, out, p->round, p->slot_kind, receiver, body, (uint32_t)(ED25519_SIG_BYTES + val_len));
  if (e != MPC_OK) {
    p->out_used -= ED25519_SIG_BYTES + val_len;
    return e;
  }
  cache_put(p, p->round, p->slot_kind, (uint8_t)p->net->id, (uint8_t)p->net->id, val_sha512, cmds_sig);
  slot = &p->slot[p->net->id - 1];
  if (slot->count == 0) {
    MpcDsItem *it = &slot->item[0];
    it->kind = p->slot_kind;
    it->orig_sender = (uint8_t)p->net->id;
    it->val_len = (uint16_t)val_len;
    memcpy(it->val, val, val_len);
    memcpy(it->val_sha512, val_sha512, SHA512_BYTES);
    it->chain_len = 1;
    it->chain[0].signer = (uint8_t)p->net->id;
    memcpy(it->chain[0].sig, cmds_sig, ED25519_SIG_BYTES);
    it->orig_hdr = out->hdr;
    memcpy(it->orig_sig, out->sig, ED25519_SIG_BYTES);
    it->relayed = 1;
    it->echo_mask = (uint8_t)(1u << (p->net->id - 1u));
    slot->count = 1;
  }
  return MPC_OK;
}

/* These receive steps consume messages accepted by mpctrans_recv. */
static MpcErr recv_val(MpcBcastParty *p, const MpcMsg *m) {
  uint8_t val_sha512[SHA512_BYTES];
  const uint8_t *val;
  size_t val_len;
  MpcBcastSlot *slot;
  unsigned i;
  if (m->hdr.round != p->round || m->hdr.kind != p->slot_kind)
    return MPC_ERR_SLOT;
  if (m->hdr.sender < 1 || m->hdr.sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (m->body == NULL || m->hdr.body_len < ED25519_SIG_BYTES + 1u ||
      m->hdr.body_len > ED25519_SIG_BYTES + MPC_BCAST_VAL_MAX)
    return MPC_ERR_CHAIN;
  val = m->body + ED25519_SIG_BYTES;
  val_len = m->hdr.body_len - ED25519_SIG_BYTES;
  sha512(val, val_len, val_sha512);
  if (!verify_cmds_cached(p, p->round, p->slot_kind, m->hdr.sender, m->hdr.sender, val_sha512, m->body))
    return MPC_ERR_CHAIN;
  slot = &p->slot[m->hdr.sender - 1];
  for (i = 0; i < slot->count; i++) {
    if (memcmp(slot->item[i].val_sha512, val_sha512, SHA512_BYTES) == 0) {
      if (!headers_equal(&slot->item[i].orig_hdr, slot->item[i].orig_sig, &m->hdr, m->sig))
        record_evidence(p, slot, &slot->item[i].orig_hdr, slot->item[i].orig_sig, &m->hdr, m->sig);
      return MPC_OK;
    }
  }
  if (slot->count < MPC_BCAST_SLOT_CAP) {
    MpcDsItem *it = &slot->item[slot->count++];
    it->kind = p->slot_kind;
    it->orig_sender = m->hdr.sender;
    it->val_len = (uint16_t)val_len;
    memcpy(it->val, val, val_len);
    memcpy(it->val_sha512, val_sha512, SHA512_BYTES);
    it->chain_len = 1;
    it->chain[0].signer = m->hdr.sender;
    memcpy(it->chain[0].sig, m->body, ED25519_SIG_BYTES);
    it->orig_hdr = m->hdr;
    memcpy(it->orig_sig, m->sig, ED25519_SIG_BYTES);
    it->relayed = 0;
    it->echo_mask = (uint8_t)(1u << (m->hdr.sender - 1u));
    if (slot->count == 2)
      record_evidence(p, slot, &slot->item[0].orig_hdr, slot->item[0].orig_sig, &slot->item[1].orig_hdr,
                      slot->item[1].orig_sig);
  }
  return MPC_OK;
}

unsigned mpcbcast_step_val(MpcBcastParty *p) {
  unsigned i, refused = 0;
  for (i = 0; i < p->net->inbox_count; i++)
    refused += recv_val(p, &p->net->inbox[i]) != MPC_OK;
  p->net->inbox_count = 0;
  p->subround = 2;
  return refused;
}

static int chain_has_signer(const MpcDsLink *chain, unsigned len, unsigned signer) {
  unsigned i;
  for (i = 0; i < len; i++)
    if (chain[i].signer == signer)
      return 1;
  return 0;
}

MpcErr mpcbcast_send_relay(MpcBcastParty *p, MpcMsg *out, unsigned subround, unsigned receiver, int *sent) {
  size_t total = 1;
  unsigned s, k, j, item_count = 0;
  MpcDsItem *sent_items[TSHARE_PARTIES * MPC_BCAST_SLOT_CAP];
  uint8_t *body, *w;
  uint16_t msg_kind;
  MpcErr e;
  *sent = 0;
  if (p->net == NULL || p->net->id == 0)
    return MPC_ERR_NO_KEY;
  if (subround < 2u || subround > MPC_BCAST_DS_ROUNDS)
    return MPC_ERR_CHAIN;
  for (s = 0; s < TSHARE_PARTIES; s++) {
    for (k = 0; k < p->slot[s].count; k++) {
      const MpcDsItem *it = &p->slot[s].item[k];
      if (!it->relayed && it->chain_len == subround - 1u && !chain_has_signer(it->chain, it->chain_len, p->net->id)) {
        item_count++;
        total += 2u + 1u + 2u + it->val_len + 1u + subround * (1u + ED25519_SIG_BYTES) + MPC_HEADER_BYTES +
                 ED25519_SIG_BYTES;
      }
    }
  }
  if (item_count == 0)
    return MPC_OK;
  body = arena_alloc(p, total);
  if (body == NULL)
    return MPC_ERR_FULL;
  w = body;
  *w++ = (uint8_t)item_count;
  item_count = 0;
  for (s = 0; s < TSHARE_PARTIES; s++) {
    for (k = 0; k < p->slot[s].count; k++) {
      MpcDsItem *it = &p->slot[s].item[k];
      uint8_t tuple[MPC_DS_TUPLE_BYTES], my_sig[ED25519_SIG_BYTES];
      if (it->relayed || it->chain_len != subround - 1u || chain_has_signer(it->chain, it->chain_len, p->net->id))
        continue;
      ds_tuple(tuple, &p->net->roster, p->round, it->kind, it->orig_sender, it->val_sha512);
      ed25519_sign(my_sig, p->net->seed, p->net->pk, tuple, sizeof tuple);
      cache_put(p, p->round, it->kind, it->orig_sender, (uint8_t)p->net->id, it->val_sha512, my_sig);
      put_le(w, it->kind, 2);
      w += 2;
      *w++ = it->orig_sender;
      put_le(w, it->val_len, 2);
      w += 2;
      memcpy(w, it->val, it->val_len);
      w += it->val_len;
      *w++ = (uint8_t)subround;
      for (j = 0; j < it->chain_len; j++) {
        *w++ = it->chain[j].signer;
        memcpy(w, it->chain[j].sig, ED25519_SIG_BYTES);
        w += ED25519_SIG_BYTES;
      }
      *w++ = (uint8_t)p->net->id;
      memcpy(w, my_sig, ED25519_SIG_BYTES);
      w += ED25519_SIG_BYTES;
      mpctrans_header_bytes(w, &it->orig_hdr);
      w += MPC_HEADER_BYTES;
      memcpy(w, it->orig_sig, ED25519_SIG_BYTES);
      w += ED25519_SIG_BYTES;
      sent_items[item_count++] = it;
    }
  }
  msg_kind = subround == 2u ? (uint16_t)MPC_KIND_ECHO : (uint16_t)MPC_KIND_DS_RELAY;
  e = mpctrans_send(p->net, out, p->round, msg_kind, receiver, body, (uint32_t)total);
  if (e != MPC_OK) {
    p->out_used -= total;
    return e;
  }
  for (j = 0; j < item_count; j++) {
    sent_items[j]->relayed = 1;
    sent_items[j]->echo_mask |= (uint8_t)(1u << (p->net->id - 1u));
  }
  *sent = 1;
  return MPC_OK;
}

static MpcErr recv_relay(MpcBcastParty *p, const MpcMsg *m, unsigned subround) {
  MpcBcastSlot slots[TSHARE_PARTIES];
  uint16_t want_kind;
  size_t pos, len;
  unsigned item_idx, item_count;
  if (subround < 2u || subround > MPC_BCAST_DS_ROUNDS)
    return MPC_ERR_CHAIN;
  want_kind = subround == 2u ? (uint16_t)MPC_KIND_ECHO : (uint16_t)MPC_KIND_DS_RELAY;
  if (m->hdr.round != p->round || m->hdr.kind != want_kind)
    return MPC_ERR_SLOT;
  if (m->body == NULL || m->hdr.body_len < 1u)
    return MPC_ERR_CHAIN;
  len = m->hdr.body_len;
  item_count = m->body[0];
  if (item_count == 0 || item_count > TSHARE_PARTIES * MPC_BCAST_SLOT_CAP)
    return MPC_ERR_CHAIN;
  memcpy(slots, p->slot, sizeof slots);
  pos = 1;
  for (item_idx = 0; item_idx < item_count; item_idx++) {
    uint16_t kind, val_len;
    uint8_t orig_sender, chain_len;
    const uint8_t *val;
    uint8_t val_sha512[SHA512_BYTES], body_hash[SHA512_BYTES];
    MpcDsLink chain[MPC_BCAST_DS_ROUNDS];
    MpcMsgHeader orig_hdr;
    uint8_t orig_sig[ED25519_SIG_BYTES];
    unsigned j, seen_mask = 0;
    int found = -1;
    MpcBcastSlot *slot;
    Sha512 sh;

    if (pos + 5u > len)
      return MPC_ERR_CHAIN;
    kind = (uint16_t)get_le(m->body + pos, 2);
    pos += 2;
    orig_sender = m->body[pos++];
    val_len = (uint16_t)get_le(m->body + pos, 2);
    pos += 2;
    if (kind != p->slot_kind)
      return MPC_ERR_SLOT;
    if (orig_sender < 1 || orig_sender > TSHARE_PARTIES)
      return MPC_ERR_CHAIN;
    if (val_len == 0 || val_len > MPC_BCAST_VAL_MAX || pos + val_len + 1u > len)
      return MPC_ERR_CHAIN;
    val = m->body + pos;
    pos += val_len;
    chain_len = m->body[pos++];
    if (chain_len != subround)
      return MPC_ERR_CHAIN;
    if (pos + (size_t)chain_len * (1u + ED25519_SIG_BYTES) + MPC_HEADER_BYTES + ED25519_SIG_BYTES > len)
      return MPC_ERR_CHAIN;
    for (j = 0; j < chain_len; j++) {
      chain[j].signer = m->body[pos++];
      memcpy(chain[j].sig, m->body + pos, ED25519_SIG_BYTES);
      pos += ED25519_SIG_BYTES;
      if (chain[j].signer < 1 || chain[j].signer > TSHARE_PARTIES)
        return MPC_ERR_CHAIN;
      if ((seen_mask & (1u << (chain[j].signer - 1u))) != 0)
        return MPC_ERR_CHAIN;
      seen_mask |= 1u << (chain[j].signer - 1u);
    }
    if (chain[0].signer != orig_sender)
      return MPC_ERR_CHAIN;
    decode_header(&orig_hdr, m->body + pos);
    pos += MPC_HEADER_BYTES;
    memcpy(orig_sig, m->body + pos, ED25519_SIG_BYTES);
    pos += ED25519_SIG_BYTES;

    if (orig_hdr.round != p->round || orig_hdr.kind != kind || orig_hdr.sender != orig_sender ||
        orig_hdr.body_len != (uint32_t)(ED25519_SIG_BYTES + val_len))
      return MPC_ERR_CHAIN;
    sha512(val, val_len, val_sha512);
    sha512_init(&sh);
    sha512_update(&sh, chain[0].sig, ED25519_SIG_BYTES);
    sha512_update(&sh, val, val_len);
    sha512_final(&sh, body_hash);
    if (memcmp(body_hash, orig_hdr.body_sha512, SHA512_BYTES) != 0)
      return MPC_ERR_CHAIN;

    slot = &slots[orig_sender - 1];
    for (j = 0; j < slot->count; j++) {
      if (memcmp(slot->item[j].val_sha512, val_sha512, SHA512_BYTES) == 0) {
        found = (int)j;
        break;
      }
    }
    for (j = 0; j < chain_len; j++) {
      if (!verify_cmds_cached(p, p->round, kind, orig_sender, chain[j].signer, val_sha512, chain[j].sig))
        return MPC_ERR_CHAIN;
    }
    if (found >= 0) {
      MpcDsItem *existing = &slot->item[found];
      if (!headers_equal(&existing->orig_hdr, existing->orig_sig, &orig_hdr, orig_sig)) {
        if (mpctrans_verify_header(&p->net->roster, &orig_hdr, orig_sig) != MPC_OK)
          return MPC_ERR_CHAIN;
        record_evidence(p, slot, &existing->orig_hdr, existing->orig_sig, &orig_hdr, orig_sig);
      }
      if (subround == 2u)
        existing->echo_mask |= (uint8_t)(1u << (chain[1].signer - 1u));
      continue;
    }
    if (mpctrans_verify_header(&p->net->roster, &orig_hdr, orig_sig) != MPC_OK)
      return MPC_ERR_CHAIN;
    if (slot->count >= MPC_BCAST_SLOT_CAP)
      continue;
    {
      MpcDsItem *it = &slot->item[slot->count++];
      it->kind = kind;
      it->orig_sender = orig_sender;
      it->val_len = val_len;
      memcpy(it->val, val, val_len);
      memcpy(it->val_sha512, val_sha512, SHA512_BYTES);
      it->chain_len = chain_len;
      for (j = 0; j < chain_len; j++)
        it->chain[j] = chain[j];
      it->orig_hdr = orig_hdr;
      memcpy(it->orig_sig, orig_sig, ED25519_SIG_BYTES);
      it->relayed = 0;
      it->echo_mask = (uint8_t)seen_mask;
      if (slot->count == 2)
        record_evidence(p, slot, &slot->item[0].orig_hdr, slot->item[0].orig_sig, &slot->item[1].orig_hdr,
                        slot->item[1].orig_sig);
    }
  }
  if (pos != len)
    return MPC_ERR_CHAIN;
  memcpy(p->slot, slots, sizeof slots);
  return MPC_OK;
}

unsigned mpcbcast_step_relay(MpcBcastParty *p, unsigned subround) {
  unsigned i, refused = 0;
  for (i = 0; i < p->net->inbox_count; i++)
    refused += recv_relay(p, &p->net->inbox[i], subround) != MPC_OK;
  p->net->inbox_count = 0;
  if (subround >= 2u && subround <= MPC_BCAST_DS_ROUNDS)
    p->subround = subround + 1u;
  return refused;
}

void mpcbcast_finalize_round(MpcBcastParty *p) {
  Sha512 s;
  uint8_t num[8];
  unsigned i;
  sha512_init(&s);
  sha512_update(&s, digest_tag, 4);
  sha512_update(&s, p->net->roster.session_id, MPC_SESSION_BYTES);
  put_le(num, p->net->roster.epoch, 8);
  sha512_update(&s, num, 8);
  put_le(num, p->round, 4);
  sha512_update(&s, num, 4);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    MpcBcastSlot *slot = &p->slot[i];
    uint8_t st;
    if (slot->count == 1) {
      slot->status = MPC_SLOT_DECIDED;
      memcpy(slot->hash, slot->item[0].val_sha512, SHA512_BYTES);
    } else if (slot->count == 0) {
      slot->status = MPC_SLOT_BOT_MISSING;
      memset(slot->hash, 0, SHA512_BYTES);
    } else {
      slot->status = MPC_SLOT_BOT_EQUIV;
      memset(slot->hash, 0, SHA512_BYTES);
      slot->blamed = 1;
    }
    st = (uint8_t)slot->status;
    sha512_update(&s, &st, 1);
    sha512_update(&s, slot->hash, SHA512_BYTES);
  }
  sha512_final(&s, p->D);
  mpcbcast_H_step(p->H, p->H_prev, p->D);
  p->subround = 4;
  memset(&p->cert, 0, sizeof p->cert);
  p->cert.round = p->round;
  memcpy(p->cert.D, p->D, SHA512_BYTES);
  memcpy(p->cert.H, p->H, SHA512_BYTES);
  p->has_cert = 0;
}

static int cert_has_signer(const MpcRoundCert *c, unsigned signer) {
  unsigned i;
  for (i = 0; i < c->count; i++)
    if (c->signer[i] == signer)
      return 1;
  return 0;
}

MpcErr mpcbcast_send_digest(MpcBcastParty *p, MpcMsg *out) {
  uint8_t tuple[MPC_ROUND_CERT_TUPLE_BYTES], cmpr_sig[ED25519_SIG_BYTES];
  uint8_t *body;
  MpcErr e;
  if (p->net == NULL || p->net->id == 0)
    return MPC_ERR_NO_KEY;
  if (p->subround != 4u)
    return MPC_ERR_ORDER;
  cert_tuple(tuple, &p->net->roster, p->round, p->D, p->H);
  ed25519_sign(cmpr_sig, p->net->seed, p->net->pk, tuple, sizeof tuple);
  body = arena_alloc(p, MPC_ROUND_DIGEST_BODY_BYTES);
  if (body == NULL)
    return MPC_ERR_FULL;
  put_le(body, p->round, 4);
  memcpy(body + 4, p->D, SHA512_BYTES);
  memcpy(body + 68, p->H, SHA512_BYTES);
  memcpy(body + 132, cmpr_sig, ED25519_SIG_BYTES);
  e = mpctrans_send(p->net, out, p->round, MPC_KIND_ROUND_DIGEST, 0, body, MPC_ROUND_DIGEST_BODY_BYTES);
  if (e != MPC_OK)
    return e;
  if (!cert_has_signer(&p->cert, p->net->id) && p->cert.count < TSHARE_PARTIES) {
    p->cert.signer[p->cert.count] = (uint8_t)p->net->id;
    memcpy(p->cert.sig[p->cert.count], cmpr_sig, ED25519_SIG_BYTES);
    p->cert.count++;
    if (p->cert.count >= MPC_BCAST_QUORUM) {
      p->has_cert = 1;
      lock_toss_commit(p);
    }
  }
  return MPC_OK;
}

static MpcErr recv_digest(MpcBcastParty *p, const MpcMsg *m) {
  uint8_t tuple[MPC_ROUND_CERT_TUPLE_BYTES];
  uint32_t msg_round;
  if (p->subround != 4u)
    return MPC_ERR_ORDER;
  if (m->hdr.round != p->round || m->hdr.kind != MPC_KIND_ROUND_DIGEST)
    return MPC_ERR_SLOT;
  if (m->hdr.receiver != 0)
    return MPC_ERR_RECEIVER;
  if (m->hdr.sender < 1 || m->hdr.sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (m->body == NULL || m->hdr.body_len != MPC_ROUND_DIGEST_BODY_BYTES)
    return MPC_ERR_CERT;
  msg_round = (uint32_t)get_le(m->body, 4);
  if (msg_round != p->round || memcmp(m->body + 4, p->D, SHA512_BYTES) != 0 ||
      memcmp(m->body + 68, p->H, SHA512_BYTES) != 0)
    return MPC_ERR_CERT;
  cert_tuple(tuple, &p->net->roster, p->round, p->D, p->H);
  if (!ed25519_verify(p->net->roster.pk[m->hdr.sender - 1], tuple, sizeof tuple, m->body + 132))
    return MPC_ERR_BAD_SIG;
  if (!cert_has_signer(&p->cert, m->hdr.sender) && p->cert.count < TSHARE_PARTIES) {
    p->cert.signer[p->cert.count] = m->hdr.sender;
    memcpy(p->cert.sig[p->cert.count], m->body + 132, ED25519_SIG_BYTES);
    p->cert.count++;
    if (p->cert.count >= MPC_BCAST_QUORUM) {
      p->has_cert = 1;
      lock_toss_commit(p);
    }
  }
  return MPC_OK;
}

unsigned mpcbcast_step_digest(MpcBcastParty *p) {
  unsigned i, refused = 0;
  for (i = 0; i < p->net->inbox_count; i++)
    refused += recv_digest(p, &p->net->inbox[i]) != MPC_OK;
  p->net->inbox_count = 0;
  return refused;
}

MpcErr mpcbcast_set_cert(MpcBcastParty *p, const MpcRoundCert *cert) {
  MpcErr e;
  if (p->subround != 4u)
    return MPC_ERR_ORDER;
  if (cert->round != p->round || memcmp(cert->D, p->D, SHA512_BYTES) != 0 ||
      memcmp(cert->H, p->H, SHA512_BYTES) != 0)
    return MPC_ERR_CERT;
  e = mpcbcast_cert_verify(&p->net->roster, cert, p->H_prev);
  if (e != MPC_OK)
    return e;
  p->cert = *cert;
  p->has_cert = 1;
  lock_toss_commit(p);
  return MPC_OK;
}

MpcErr mpcbcast_toss_commit(MpcBcastParty *p, MpcMsg *out, TfheDrbg *drbg) {
  TkeygenToss tmp;
  TfheDrbg next;
  MpcErr e;
  unsigned id;
  if (p->net == NULL || p->net->id == 0)
    return MPC_ERR_NO_KEY;
  if (p->slot_kind != MPC_KIND_TOSS_COMMIT)
    return MPC_ERR_SLOT;
  id = p->net->id;
  if (p->subround != 1u || p->slot[id - 1].count != 0)
    return MPC_ERR_ORDER;
  memset(&tmp, 0, sizeof tmp);
  next = *drbg;
  if (!tkeygen_toss_draw(&tmp, id, &next))
    return MPC_ERR_BAD_PARTY;
  e = mpcbcast_send_val(p, out, 0, tmp.commit[id - 1], SHA512_BYTES);
  if (e != MPC_OK)
    return e;
  *drbg = next;
  memcpy(p->toss_own_seed, tmp.seed[id - 1], TKEYGEN_SEED_BYTES);
  memcpy(p->toss_own_commit, tmp.commit[id - 1], SHA512_BYTES);
  p->toss_drawn = 1;
  p->toss_agreed = 0;
  memset(p->toss_commit_ok, 0, sizeof p->toss_commit_ok);
  memset(p->toss_reveal_ok, 0, sizeof p->toss_reveal_ok);
  memset(p->toss_blamed, 0, sizeof p->toss_blamed);
  return MPC_OK;
}

MpcErr mpcbcast_toss_reveal(MpcBcastParty *p, MpcMsg *out, uint32_t reveal_round) {
  uint8_t *body;
  MpcErr e;
  if (p->net == NULL || p->net->id == 0)
    return MPC_ERR_NO_KEY;
  if (!p->toss_drawn || !p->toss_agreed || p->toss_commit_cert.count < MPC_BCAST_QUORUM ||
      !p->toss_commit_ok[p->net->id - 1])
    return MPC_ERR_NOT_AGREED;
  if (reveal_round <= p->toss_commit_round)
    return MPC_ERR_ORDER;
  mpctrans_advance(p->net, reveal_round);
  body = arena_alloc(p, MPC_TOSS_REVEAL_BODY_BYTES);
  if (body == NULL)
    return MPC_ERR_FULL;
  put_le(body, p->net->id, 4);
  memcpy(body + 4, p->toss_own_seed, TKEYGEN_SEED_BYTES);
  memcpy(body + 4 + TKEYGEN_SEED_BYTES, p->toss_commit_H, SHA512_BYTES);
  e = mpctrans_send(p->net, out, reveal_round, MPC_KIND_TOSS_REVEAL, 0, body, MPC_TOSS_REVEAL_BODY_BYTES);
  if (e != MPC_OK)
    return e;
  memcpy(p->toss_seed[p->net->id - 1], p->toss_own_seed, TKEYGEN_SEED_BYTES);
  p->toss_reveal_ok[p->net->id - 1] = 1;
  return MPC_OK;
}

static MpcErr recv_reveal(MpcBcastParty *p, const MpcMsg *m, int authenticated) {
  uint8_t digest[SHA512_BYTES];
  uint32_t pid;
  MpcErr e;
  if (!p->toss_agreed || p->toss_commit_cert.count < MPC_BCAST_QUORUM)
    return MPC_ERR_NOT_AGREED;
  if (m->hdr.kind != MPC_KIND_TOSS_REVEAL)
    return MPC_ERR_SLOT;
  if (m->hdr.round <= p->toss_commit_round)
    return MPC_ERR_ORDER;
  if (m->hdr.sender < 1 || m->hdr.sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (!p->toss_commit_ok[m->hdr.sender - 1])
    return MPC_ERR_NOT_AGREED;
  if (m->hdr.receiver != 0)
    return MPC_ERR_RECEIVER;
  if (!authenticated) {
    e = mpctrans_verify(&p->net->roster, m);
    if (e != MPC_OK)
      return e;
  }
  if (m->body == NULL || m->hdr.body_len != MPC_TOSS_REVEAL_BODY_BYTES) {
    p->toss_blamed[m->hdr.sender - 1] = 1;
    return MPC_ERR_REVEAL;
  }
  pid = (uint32_t)get_le(m->body, 4);
  if (pid != m->hdr.sender) {
    p->toss_blamed[m->hdr.sender - 1] = 1;
    return MPC_ERR_REVEAL;
  }
  if (memcmp(m->body + 4 + TKEYGEN_SEED_BYTES, p->toss_commit_H, SHA512_BYTES) != 0) {
    p->toss_blamed[pid - 1] = 1;
    return MPC_ERR_REVEAL;
  }
  toss_commit_hash(digest, pid, m->body + 4);
  if (memcmp(digest, p->toss_commit[pid - 1], SHA512_BYTES) != 0) {
    p->toss_blamed[pid - 1] = 1;
    return MPC_ERR_REVEAL;
  }
  memcpy(p->toss_seed[pid - 1], m->body + 4, TKEYGEN_SEED_BYTES);
  p->toss_reveal_ok[pid - 1] = 1;
  return MPC_OK;
}

MpcErr mpcbcast_recv_reveal(MpcBcastParty *p, const MpcMsg *m) {
  return recv_reveal(p, m, 0);
}

unsigned mpcbcast_step_reveal(MpcBcastParty *p) {
  unsigned i, refused = 0;
  for (i = 0; i < p->net->inbox_count; i++)
    refused += recv_reveal(p, &p->net->inbox[i], 1) != MPC_OK;
  p->net->inbox_count = 0;
  return refused;
}

MpcErr mpcbcast_toss_finish(const MpcBcastParty *p, uint8_t joint[SHA512_BYTES], TfheDrbg *masks) {
  TkeygenToss t;
  unsigned j;
  if (!p->toss_agreed || p->toss_commit_cert.count < MPC_BCAST_QUORUM)
    return MPC_ERR_NOT_AGREED;
  for (j = 0; j < TSHARE_PARTIES; j++) {
    if (!p->toss_commit_ok[j] || !p->toss_reveal_ok[j] || p->toss_blamed[j])
      return MPC_ERR_NOT_AGREED;
    memcpy(t.commit[j], p->toss_commit[j], SHA512_BYTES);
    memcpy(t.seed[j], p->toss_seed[j], TKEYGEN_SEED_BYTES);
  }
  if (!tkeygen_toss_joint(joint, masks, &t))
    return MPC_ERR_REVEAL;
  return MPC_OK;
}
