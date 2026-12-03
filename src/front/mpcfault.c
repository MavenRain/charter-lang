/* Complaint-and-reveal, equivocation exclusion, masked degree-2t share
 * recovery, and quorum abort for the S8b MPC protocol (U3, D435). See
 * front/mpcfault.h. */
#include <string.h>

#include "front/mpcfault.h"

static const uint8_t commit_tag[4] = {'C', 'H', 'F', 'C'};
static const uint8_t table_tag[4] = {'C', 'H', 'F', 'T'};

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

static int fe_is_canonical(TshareFe a) {
  uint64_t max64 = ~(uint64_t)0;
  if (a.w[2] == max64 && a.w[1] == max64 && a.w[0] >= (uint64_t)0u - (uint64_t)TSHARE_FOLD)
    return 0;
  return 1;
}

int mpcfault_fe_decode(TshareFe *out, const uint8_t in[TSHARE_BYTES]) {
  TshareFe a;
  unsigned i;
  for (i = 0; i < TSHARE_LIMBS; i++)
    a.w[i] = get_le(in + 8u * i, 8);
  if (!fe_is_canonical(a))
    return 0;
  *out = a;
  return 1;
}

void mpcfault_share_commit(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t round, unsigned dealer,
                           unsigned recipient, uint16_t slot, TshareFe share,
                           const uint8_t opening[MPC_FAULT_OPENING_BYTES]) {
  uint8_t buf[MPC_FAULT_COMMIT_INPUT_BYTES];
  memcpy(buf, commit_tag, 4);
  memcpy(buf + 4, r->session_id, MPC_SESSION_BYTES);
  put_le(buf + 36, r->epoch, 8);
  put_le(buf + 44, round, 4);
  buf[48] = (uint8_t)dealer;
  buf[49] = (uint8_t)recipient;
  put_le(buf + 50, slot, 2);
  tshare_bytes(buf + 52, share);
  memcpy(buf + 76, opening, MPC_FAULT_OPENING_BYTES);
  sha512(buf, sizeof buf, out);
}

MpcErr mpcfault_share_verify(const MpcRoster *r, uint32_t round, unsigned dealer, unsigned recipient, uint16_t slot,
                             TshareFe share, const uint8_t opening[MPC_FAULT_OPENING_BYTES],
                             const uint8_t expected[SHA512_BYTES]) {
  uint8_t got[SHA512_BYTES];
  if (dealer < 1 || dealer > TSHARE_PARTIES || recipient < 1 || recipient > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS)
    return MPC_ERR_SLOT;
  if (!fe_is_canonical(share))
    return MPC_ERR_COMMIT;
  mpcfault_share_commit(got, r, round, dealer, recipient, slot, share, opening);
  if (memcmp(got, expected, SHA512_BYTES) != 0)
    return MPC_ERR_COMMIT;
  return MPC_OK;
}

void mpcfault_commit_digest(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t round, unsigned dealer,
                            const uint8_t commit[MPC_FAULT_SLOTS][TSHARE_PARTIES][SHA512_BYTES]) {
  Sha512 s;
  uint8_t hdr[4 + MPC_SESSION_BYTES + 8 + 4 + 1];
  unsigned slot, i;
  memcpy(hdr, table_tag, 4);
  memcpy(hdr + 4, r->session_id, MPC_SESSION_BYTES);
  put_le(hdr + 36, r->epoch, 8);
  put_le(hdr + 44, round, 4);
  hdr[48] = (uint8_t)dealer;
  sha512_init(&s);
  sha512_update(&s, hdr, sizeof hdr);
  for (slot = 0; slot < MPC_FAULT_SLOTS; slot++)
    for (i = 0; i < TSHARE_PARTIES; i++)
      sha512_update(&s, commit[slot][i], SHA512_BYTES);
  sha512_final(&s, out);
}

static void draw_opening(uint8_t out[MPC_FAULT_OPENING_BYTES], TfheDrbg *drbg) {
  unsigned w;
  for (w = 0; w < MPC_FAULT_OPENING_BYTES / 8; w++)
    put_le(out + 8u * w, tfhe_uniform(drbg), 8);
}

MpcErr mpcfault_deal_slot(MpcFaultDeal *deal, const MpcRoster *r, uint32_t round, unsigned dealer, uint16_t slot,
                          TshareFe secret, unsigned degree, TfheDrbg *drbg) {
  TshareFe coef[2 * TSHARE_THRESHOLD + 1];
  unsigned e, i;
  if (dealer < 1 || dealer > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS)
    return MPC_ERR_SLOT;
  if (degree > 2u * TSHARE_THRESHOLD)
    return MPC_ERR_DEGREE;
  coef[0] = secret;
  for (e = 1; e <= degree; e++)
    coef[e] = tshare_random(drbg);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    TshareFe x = tshare_from_u64(i + 1), y = coef[degree];
    for (e = degree; e > 0; e--)
      y = tshare_add(tshare_mul(y, x), coef[e - 1]);
    deal->share[slot][i] = y;
    draw_opening(deal->opening[slot][i], drbg);
    mpcfault_share_commit(deal->commit[slot][i], r, round, dealer, i + 1, slot, y, deal->opening[slot][i]);
  }
  return MPC_OK;
}

MpcErr mpcfault_deal_mask(MpcFaultDeal *deal, const MpcRoster *r, uint32_t round, unsigned dealer, TfheDrbg *drbg) {
  TshareFe c0 = tshare_random(drbg);
  return mpcfault_deal_slot(deal, r, round, dealer, MPC_FAULT_SLOT_MASK, c0, TSHARE_THRESHOLD - 1u, drbg);
}

void mpcfault_set_init(MpcFaultSet *fs) {
  memset(fs, 0, sizeof *fs);
}

int mpcfault_is_excluded(const MpcFaultSet *fs, unsigned party) {
  if (party < 1 || party > TSHARE_PARTIES)
    return 0;
  return (fs->mask >> (party - 1)) & 1;
}

unsigned mpcfault_excluded_count(const MpcFaultSet *fs) {
  unsigned i, c = 0;
  for (i = 0; i < TSHARE_PARTIES; i++)
    c += (fs->mask >> i) & 1u;
  return c;
}

MpcErr mpcfault_quorum(const MpcFaultSet *fs, unsigned t) {
  if (mpcfault_excluded_count(fs) > t)
    return MPC_ERR_QUORUM;
  return MPC_OK;
}

static void exclude_party(MpcFaultSet *fs, unsigned party, MpcFaultReason reason) {
  uint8_t bit;
  if (party < 1 || party > TSHARE_PARTIES)
    return;
  bit = (uint8_t)(1u << (party - 1));
  if (!(fs->mask & bit)) {
    fs->mask |= bit;
    fs->reason[party - 1] = (uint8_t)reason;
  }
}

MpcErr mpcfault_evidence_exclude(MpcFaultSet *fs, const MpcRoster *r, const MpcEvidence *ev) {
  MpcErr e;
  unsigned sender;
  e = mpcbcast_evidence_verify(r, ev);
  if (e != MPC_OK)
    return e;
  sender = ev->hdr_a.sender;
  if (sender < 1 || sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  exclude_party(fs, sender, MPC_FAULT_EQUIVOCATION);
  fs->has_evidence[sender - 1] = 1;
  fs->evidence[sender - 1] = *ev;
  return MPC_OK;
}

MpcErr mpcfault_send_complaint(MpcPartyNet *victim_net, MpcMsg *out, uint8_t body[MPC_FAULT_COMPLAINT_BODY_BYTES],
                               uint32_t msg_round, uint32_t deal_round, unsigned dealer, uint16_t slot) {
  if (dealer < 1 || dealer > TSHARE_PARTIES || dealer == victim_net->id)
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS)
    return MPC_ERR_SLOT;
  put_le(body, deal_round, 4);
  body[4] = (uint8_t)dealer;
  body[5] = (uint8_t)victim_net->id;
  put_le(body + 6, slot, 2);
  return mpctrans_send(victim_net, out, msg_round, MPC_KIND_COMPLAINT, 0, body, MPC_FAULT_COMPLAINT_BODY_BYTES);
}

MpcErr mpcfault_send_defense(MpcPartyNet *dealer_net, MpcMsg *out, uint8_t body[MPC_FAULT_DEFENSE_BODY_BYTES],
                             uint32_t msg_round, uint32_t deal_round, unsigned victim, uint16_t slot, TshareFe share,
                             const uint8_t opening[MPC_FAULT_OPENING_BYTES]) {
  if (victim < 1 || victim > TSHARE_PARTIES || victim == dealer_net->id)
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS)
    return MPC_ERR_SLOT;
  put_le(body, deal_round, 4);
  body[4] = (uint8_t)dealer_net->id;
  body[5] = (uint8_t)victim;
  put_le(body + 6, slot, 2);
  tshare_bytes(body + MPC_FAULT_COMPLAINT_BODY_BYTES, share);
  memcpy(body + MPC_FAULT_COMPLAINT_BODY_BYTES + TSHARE_BYTES, opening, MPC_FAULT_OPENING_BYTES);
  return mpctrans_send(dealer_net, out, msg_round, MPC_KIND_DEFENSE, 0, body, MPC_FAULT_DEFENSE_BODY_BYTES);
}

MpcErr mpcfault_judge(MpcFaultSet *fs, const MpcRoster *r,
                      const uint8_t dealer_commit[MPC_FAULT_SLOTS][TSHARE_PARTIES][SHA512_BYTES],
                      uint32_t deal_round, unsigned dealer,
                      const MpcMsg *complaint, const MpcMsg *defense, TshareFe *adopted) {
  MpcErr e;
  unsigned victim;
  uint16_t slot;
  TshareFe share;
  if (complaint == NULL)
    return MPC_ERR_SIZE;
  e = mpctrans_verify(r, complaint);
  if (e != MPC_OK)
    return e;
  if (complaint->hdr.kind != MPC_KIND_COMPLAINT)
    return MPC_ERR_SLOT;
  if (complaint->hdr.receiver != 0)
    return MPC_ERR_RECEIVER;
  if (complaint->hdr.body_len != MPC_FAULT_COMPLAINT_BODY_BYTES)
    return MPC_ERR_SIZE;
  victim = complaint->body[5];
  slot = (uint16_t)get_le(complaint->body + 6, 2);
  if (dealer < 1 || dealer > TSHARE_PARTIES || victim < 1 || victim > TSHARE_PARTIES || dealer == victim ||
      victim != complaint->hdr.sender)
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS || deal_round != get_le(complaint->body, 4) || dealer != complaint->body[4])
    return MPC_ERR_SLOT;
  if (mpcfault_is_excluded(fs, victim))
    return MPC_ERR_EXCLUDED;
  if (defense == NULL) {
    exclude_party(fs, dealer, MPC_FAULT_NO_DEFENSE);
    return MPC_ERR_DEFENSE;
  }
  e = mpctrans_verify(r, defense);
  if (e != MPC_OK)
    return e;
  if (defense->hdr.receiver != 0)
    return MPC_ERR_RECEIVER;
  if (defense->hdr.kind != MPC_KIND_DEFENSE || defense->hdr.sender != dealer ||
      defense->hdr.body_len < MPC_FAULT_COMPLAINT_BODY_BYTES ||
      memcmp(defense->body, complaint->body, MPC_FAULT_COMPLAINT_BODY_BYTES) != 0)
    return MPC_ERR_SLOT;
  if (defense->hdr.body_len != MPC_FAULT_DEFENSE_BODY_BYTES ||
      !mpcfault_fe_decode(&share, defense->body + MPC_FAULT_COMPLAINT_BODY_BYTES)) {
    exclude_party(fs, dealer, MPC_FAULT_BAD_DEFENSE);
    return MPC_ERR_DEFENSE;
  }
  if (mpcfault_share_verify(r, deal_round, dealer, victim, slot, share,
                            defense->body + MPC_FAULT_COMPLAINT_BODY_BYTES + TSHARE_BYTES,
                            dealer_commit[slot][victim - 1]) != MPC_OK) {
    exclude_party(fs, dealer, MPC_FAULT_BAD_DEFENSE);
    return MPC_ERR_DEFENSE;
  }
  fs->blamed |= (uint8_t)(1u << (victim - 1));
  if (adopted != NULL)
    *adopted = share;
  return MPC_OK;
}

MpcErr mpcfault_interp(TshareFe *out, const unsigned *xs, const TshareFe *ys, unsigned m, unsigned x) {
  TshareFe sum = tshare_from_u64(0), xfe = tshare_from_u64(x);
  unsigned i, j;
  if (m == 0 || m > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  for (i = 0; i < m; i++)
    for (j = 0; j < i; j++)
      if (xs[j] == xs[i])
        return MPC_ERR_BAD_PARTY;
  for (i = 0; i < m; i++) {
    TshareFe xi = tshare_from_u64(xs[i]);
    TshareFe num = tshare_from_u64(1), den = tshare_from_u64(1);
    for (j = 0; j < m; j++) {
      TshareFe xj;
      if (j == i)
        continue;
      xj = tshare_from_u64(xs[j]);
      num = tshare_mul(num, tshare_sub(xfe, xj));
      den = tshare_mul(den, tshare_sub(xi, xj));
    }
    sum = tshare_add(sum, tshare_mul(ys[i], tshare_mul(num, tshare_inverse(den))));
  }
  *out = sum;
  return MPC_OK;
}

TshareFe mpcfault_mask_point(unsigned i, unsigned k, TshareFe g_ji) {
  TshareFe factor = tshare_from_i64((int64_t)i - (int64_t)k);
  return tshare_mul(factor, g_ji);
}

MpcErr mpcfault_mask_check(const TshareFe u[TSHARE_PARTIES], unsigned k) {
  static const unsigned base_xs[TSHARE_THRESHOLD + 1] = {1, 2, 3};
  unsigned x;
  if (k < 1 || k > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (!tshare_eq(u[k - 1], tshare_from_u64(0)))
    return MPC_ERR_DEGREE;
  for (x = TSHARE_THRESHOLD + 2; x <= TSHARE_PARTIES; x++) {
    TshareFe pred;
    MpcErr e = mpcfault_interp(&pred, base_xs, u, TSHARE_THRESHOLD + 1, x);
    if (e != MPC_OK)
      return e;
    if (!tshare_eq(pred, u[x - 1]))
      return MPC_ERR_DEGREE;
  }
  return MPC_OK;
}

MpcErr mpcfault_mask_combine(TshareFe masked[TSHARE_PARTIES], const TshareFe r_shares[TSHARE_PARTIES],
                             const MpcFaultDeal mask_deals[TSHARE_PARTIES],
                             const uint8_t agreed_commit[TSHARE_PARTIES][TSHARE_PARTIES][SHA512_BYTES],
                             const MpcRoster *r, uint32_t mask_round, const MpcFaultSet *fs, unsigned k) {
  MpcErr e;
  unsigned active[TSHARE_PARTIES], count = 0, i, j, a;
  TshareFe combined[TSHARE_PARTIES];
  e = mpcfault_quorum(fs, TSHARE_THRESHOLD);
  if (e != MPC_OK)
    return e;
  if (k < 1 || k > TSHARE_PARTIES || !mpcfault_is_excluded(fs, k))
    return MPC_ERR_BAD_PARTY;
  for (i = 1; i <= TSHARE_PARTIES; i++) {
    combined[i - 1] = tshare_from_u64(0);
    if (!mpcfault_is_excluded(fs, i)) {
      active[count++] = i;
      combined[i - 1] = r_shares[i - 1];
    }
  }
  for (j = 1; j <= TSHARE_PARTIES; j++) {
    TshareFe factor[TSHARE_THRESHOLD];
    if (mpcfault_is_excluded(fs, j))
      continue;
    for (a = 0; a < count; a++) {
      TshareFe g_ji;
      i = active[a];
      g_ji = mask_deals[j - 1].share[MPC_FAULT_SLOT_MASK][i - 1];
      e = mpcfault_share_verify(r, mask_round, j, i, MPC_FAULT_SLOT_MASK, g_ji,
                                mask_deals[j - 1].opening[MPC_FAULT_SLOT_MASK][i - 1], agreed_commit[j - 1][i - 1]);
      if (e != MPC_OK)
        return e;
      if (a < TSHARE_THRESHOLD) {
        factor[a] = g_ji;
      } else {
        TshareFe expected;
        e = mpcfault_interp(&expected, active, factor, TSHARE_THRESHOLD, i);
        if (e != MPC_OK)
          return e;
        if (!tshare_eq(expected, g_ji))
          return MPC_ERR_DEGREE;
      }
      combined[i - 1] = tshare_add(combined[i - 1], mpcfault_mask_point(i, k, g_ji));
    }
  }
  memcpy(masked, combined, sizeof combined);
  return MPC_OK;
}

MpcErr mpcfault_recover_point(TshareFe *out, const TshareFe masked[TSHARE_PARTIES], const MpcFaultSet *fs,
                              unsigned k) {
  MpcErr e;
  unsigned xs[TSHARE_PARTIES], i, m = 0;
  TshareFe ys[TSHARE_PARTIES];
  e = mpcfault_quorum(fs, TSHARE_THRESHOLD);
  if (e != MPC_OK)
    return e;
  if (k < 1 || k > TSHARE_PARTIES || !mpcfault_is_excluded(fs, k))
    return MPC_ERR_BAD_PARTY;
  for (i = 1; i <= TSHARE_PARTIES; i++) {
    if (!mpcfault_is_excluded(fs, i)) {
      xs[m] = i;
      ys[m] = masked[i - 1];
      m++;
    }
  }
  if (m <= TSHARE_THRESHOLD)
    return MPC_ERR_QUORUM;
  for (i = TSHARE_THRESHOLD + 1; i < m; i++) {
    TshareFe pred;
    e = mpcfault_interp(&pred, xs, ys, TSHARE_THRESHOLD + 1, xs[i]);
    if (e != MPC_OK)
      return e;
    if (!tshare_eq(pred, ys[i]))
      return MPC_ERR_DEGREE;
  }
  return mpcfault_interp(out, xs, ys, TSHARE_THRESHOLD + 1, k);
}

MpcErr mpcfault_recover_dealer_sum(TshareFe *out, unsigned k, uint16_t slot,
                                   const TshareFe dealer_share[TSHARE_PARTIES],
                                   const uint8_t dealer_opening[TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES],
                                   const uint8_t dealer_commit[TSHARE_PARTIES][SHA512_BYTES], const MpcRoster *r,
                                   uint32_t deal_round, const MpcFaultSet *fs) {
  MpcErr e;
  TshareFe sum = tshare_from_u64(0);
  unsigned j;
  e = mpcfault_quorum(fs, TSHARE_THRESHOLD);
  if (e != MPC_OK)
    return e;
  if (k < 1 || k > TSHARE_PARTIES || !mpcfault_is_excluded(fs, k))
    return MPC_ERR_BAD_PARTY;
  if (slot >= MPC_FAULT_SLOTS)
    return MPC_ERR_SLOT;
  for (j = 1; j <= TSHARE_PARTIES; j++) {
    if (mpcfault_is_excluded(fs, j))
      continue;
    e = mpcfault_share_verify(r, deal_round, j, k, slot, dealer_share[j - 1], dealer_opening[j - 1],
                              dealer_commit[j - 1]);
    if (e != MPC_OK)
      return e;
    sum = tshare_add(sum, dealer_share[j - 1]);
  }
  *out = sum;
  return MPC_OK;
}

MpcErr mpcfault_open_t(TshareFe *out, const TshareFe s[TSHARE_PARTIES], const MpcFaultSet *fs) {
  MpcErr e;
  unsigned xs[TSHARE_PARTIES], i, m = 0;
  TshareFe ys[TSHARE_PARTIES];
  e = mpcfault_quorum(fs, TSHARE_THRESHOLD);
  if (e != MPC_OK)
    return e;
  for (i = 1; i <= TSHARE_PARTIES; i++) {
    if (!mpcfault_is_excluded(fs, i)) {
      xs[m] = i;
      ys[m] = s[i - 1];
      m++;
    }
  }
  if (m <= TSHARE_THRESHOLD)
    return MPC_ERR_QUORUM;
  for (i = TSHARE_THRESHOLD + 1; i < m; i++) {
    TshareFe pred;
    e = mpcfault_interp(&pred, xs, ys, TSHARE_THRESHOLD + 1, xs[i]);
    if (e != MPC_OK)
      return e;
    if (!tshare_eq(pred, ys[i]))
      return MPC_ERR_DEGREE;
  }
  return mpcfault_interp(out, xs, ys, TSHARE_THRESHOLD + 1, 0);
}

MpcErr mpcfault_open_2t(TshareFe *out, const TshareFe w[TSHARE_PARTIES], const MpcFaultSet *fs) {
  static const int64_t lambda[TSHARE_PARTIES] = {5, -10, 10, -5, 1};
  TshareFe sum = tshare_from_u64(0);
  unsigned i;
  if (fs != NULL) {
    MpcErr e = mpcfault_quorum(fs, TSHARE_THRESHOLD);
    if (e != MPC_OK)
      return e;
  }
  for (i = 0; i < TSHARE_PARTIES; i++)
    sum = tshare_add(sum, tshare_mul(tshare_from_i64(lambda[i]), w[i]));
  *out = sum;
  return MPC_OK;
}
