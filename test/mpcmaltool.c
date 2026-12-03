/* S8b U4 malicious-security MPC attack matrix + S7 Ligero ZK proof hooks
 * (make check-mpc-mal, build/mpcmaltool, cc -O2). Exercises every message kind
 * from U1 (1..4), U2 (0x01xx), U3 (0x02xx), and U4 (0x0301) over authenticated
 * MpcBus + broadcast/digest chain + complaint/defense/exclusion/recovery +
 * real S7 Ligero proofs (lig_prove / lig_prove_forced / lig_verify) across all
 * 6 S7 MPC statement families. Peak memory stays well below 4 GiB by freeing
 * each ZkCircuit, weight array, LigProof, and serialized body immediately after
 * each row. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "front/ed25519.h"
#include "front/lig.h"
#include "front/mpcbcast.h"
#include "front/mpcfault.h"
#include "front/mpctrans.h"
#include "front/mpczk.h"
#include "front/poseidon2.h"
#include "front/sha512.h"
#include "front/squash.h"
#include "front/tdec.h"
#include "front/tfhe.h"
#include "front/tkeygen.h"
#include "front/tshare.h"
#include "front/zk.h"

static unsigned fails;
static unsigned passes;
static uint32_t lig_seed_seq;

static void check_cond(int cond, const char *row) {
  if (cond) {
    passes++;
    return;
  }
  printf("FAIL mpcmal %s\n", row);
  fails++;
}

static void expect_err(const char *row, MpcErr got, MpcErr want) {
  if (got == want) {
    passes++;
    return;
  }
  printf("FAIL mpcmal %s: got %d want %d\n", row, (int)got, (int)want);
  fails++;
}

static void next_lig_seed(uint8_t seed[LIG_SEED_BYTES]) {
  uint32_t i;
  lig_seed_seq++;
  memset(seed, 0, LIG_SEED_BYTES);
  for (i = 0; i < 4; i++)
    seed[i] = (uint8_t)((lig_seed_seq >> (8u * i)) & 0xffu);
  seed[4] = 0x5Au;
  seed[5] = 0x4Bu;
}

static uint64_t be64(const uint8_t *b) {
  uint64_t v = 0;
  uint32_t i;
  for (i = 0; i < 8; i++)
    v = (v << 8) | b[i];
  return v;
}

static uint64_t fr_lo64(const ZkFr *f) {
  return (uint64_t)f->limb[0] | ((uint64_t)f->limb[1] << 32);
}

static ZkFr fr_inc(const ZkFr *x) {
  const ZkFr one = zk_fr_u64(1);
  return zk_fr_add(x, &one);
}

static ZkFr p2_zk(const Fr *a) {
  ZkFr out;
  unsigned i;
  for (i = 0; i < ZK_LIMBS; i++)
    out.limb[i] = (uint32_t)a->limb[i];
  return out;
}

static ZkFr p2_fr(uint64_t tag, const ZkFr *x, uint32_t n) {
  const uint32_t blocks = n == 0 ? 1 : n / 2 + n % 2;
  uint64_t wd[FR_WORDS];
  ZkFr s[POSEIDON2_T];
  Fr f[POSEIDON2_T];
  uint32_t b, i, j;
  memset(s, 0, sizeof s);
  s[2] = zk_fr_u64(n);
  s[2].limb[2] = (uint32_t)tag;
  s[2].limb[3] = (uint32_t)(tag >> 32);
  for (b = 0; b < blocks; b++) {
    for (i = 0; i < 2; i++)
      if (2 * b + i < n)
        s[i] = zk_fr_add(&s[i], &x[2 * b + i]);
    for (i = 0; i < POSEIDON2_T; i++) {
      for (j = 0; j < FR_WORDS; j++)
        wd[j] = (uint64_t)s[i].limb[2 * j] | ((uint64_t)s[i].limb[2 * j + 1] << 32);
      (void)fr_from_words(&f[i], wd);
    }
    poseidon2_permute(f);
    for (i = 0; i < POSEIDON2_T; i++) {
      fr_to_words(&f[i], wd);
      for (j = 0; j < FR_WORDS; j++) {
        s[i].limb[2 * j] = (uint32_t)wd[j];
        s[i].limb[2 * j + 1] = (uint32_t)(wd[j] >> 32);
      }
    }
  }
  return s[0];
}

static void fe_to_limbs(ZkFr out[3], TshareFe a) {
  uint32_t i;
  for (i = 0; i < 3; i++)
    out[i] = zk_fr_u64(a.w[i]);
}

static ZkFr make_K_standin(void) {
  uint64_t kw[9];
  Fr ref;
  uint32_t i;
  for (i = 0; i < 9; i++)
    kw[i] = i + 1;
  poseidon2_hash(ZK_K_TAG, kw, 9, &ref);
  return p2_zk(&ref);
}

static void setup_committee(MpcRoster *r, MpcPartyNet party[TSHARE_PARTIES], MpcBus *bus, uint64_t epoch,
                            uint8_t sess_tag) {
  uint8_t seed[TSHARE_PARTIES][ED25519_KEY_BYTES];
  MpcPartyNet *ptrs[TSHARE_PARTIES];
  unsigned i;
  memset(r, 0, sizeof *r);
  for (i = 0; i < MPC_SESSION_BYTES; i++)
    r->session_id[i] = (uint8_t)(sess_tag ^ (uint8_t)(i * 13u + 7u));
  r->epoch = epoch;
  r->n = TSHARE_PARTIES;
  r->t = TSHARE_THRESHOLD;
  for (i = 0; i < TSHARE_PARTIES; i++) {
    memset(seed[i], (int)(0x30u + sess_tag + i * 17u), ED25519_KEY_BYTES);
    seed[i][0] = (uint8_t)(i + 1u);
    seed[i][31] = sess_tag;
    ed25519_keypair(r->pk[i], seed[i]);
  }
  expect_err("setup roster check", mpctrans_roster_check(r), MPC_OK);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    expect_err("setup party init", mpctrans_party_init(&party[i], r, i + 1u, seed[i]), MPC_OK);
    ptrs[i] = &party[i];
  }
  mpcbus_init(bus, ptrs);
}

static MpcMsg *latest_inbox(MpcPartyNet *p) {
  if (p->inbox_count == 0)
    return NULL;
  return &p->inbox[p->inbox_count - 1];
}

static void drain_inboxes(MpcPartyNet party[TSHARE_PARTIES]) {
  unsigned i;
  for (i = 0; i < TSHARE_PARTIES; i++)
    party[i].inbox_count = 0;
}

/* Shared helper: delivers a broadcast MpcMsg from sender to one honest
 * receiver over MpcBus and returns the inbox copy. */
static MpcMsg *deliver_one(MpcBus *bus, MpcPartyNet *rx, const MpcMsg *msg, const char *row) {
  rx->inbox_count = 0;
  expect_err(row, mpcbus_deliver(bus, msg, rx->id, MPC_ATTACK_NONE), MPC_OK);
  return latest_inbox(rx);
}

/* =========================================================================
 * Attack Group 1: Transport attacks (U1 message kinds 1..4)
 * ========================================================================= */
static void group1_transport(void) {
  static MpcPartyNet p_a[TSHARE_PARTIES], p_b[TSHARE_PARTIES], p_e[TSHARE_PARTIES];
  static MpcBus bus_a, bus_b, bus_e;
  MpcRoster r_a, r_b, r_e;
  MpcMsg m1, m2, m3, m_sess, m_epoch, m_bcast;
  static const uint8_t body1[6] = {'t', 'r', 'a', 'n', 's', '1'};
  static const uint8_t body2[6] = {'t', 'r', 'a', 'n', 's', '2'};
  static const uint8_t body3[6] = {'t', 'r', 'a', 'n', 's', '3'};
  unsigned inbox_before;

  setup_committee(&r_a, p_a, &bus_a, 100, 0x11);
  setup_committee(&r_b, p_b, &bus_b, 100, 0x22);
  setup_committee(&r_e, p_e, &bus_e, 101, 0x11);

  /* Valid broadcast (kind 1) and point-to-point (kind 2). */
  expect_err("g1 send bcast", mpctrans_send(&p_a[0], &m_bcast, 1, 1, 0, body1, sizeof body1), MPC_OK);
  expect_err("g1 post bcast", mpcbus_post(&bus_a, &m_bcast), MPC_OK);
  check_cond(mpcbus_flush(&bus_a) == 0, "g1 flush bcast 0 refusals");
  check_cond(p_a[0].inbox_count == 0 && p_a[1].inbox_count == 1 && p_a[4].inbox_count == 1, "g1 bcast delivered 4");
  drain_inboxes(p_a);

  expect_err("g1 send p2p m1", mpctrans_send(&p_a[0], &m1, 1, 2, 2, body1, sizeof body1), MPC_OK);
  expect_err("g1 send p2p m2", mpctrans_send(&p_a[0], &m2, 1, 3, 2, body2, sizeof body2), MPC_OK);

  /* Bad sig, tampered header, tampered body, forged sender, wrong receiver. */
  expect_err("g1 bad sig", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_SIG), MPC_ERR_BAD_SIG);
  expect_err("g1 tampered header", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_HEADER), MPC_ERR_BAD_SIG);
  expect_err("g1 tampered body", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_BODY), MPC_ERR_BAD_BODY_HASH);
  expect_err("g1 forged sender", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_FORGE_SENDER), MPC_ERR_BAD_SIG);
  expect_err("g1 wrong receiver", mpcbus_deliver(&bus_a, &m1, 3, MPC_ATTACK_NONE), MPC_ERR_RECEIVER);

  /* Drop: returns MPC_OK and leaves receiver inbox untouched. */
  inbox_before = p_a[1].inbox_count;
  expect_err("g1 drop", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_DROP), MPC_OK);
  check_cond(p_a[1].inbox_count == inbox_before, "g1 drop did not deliver");

  /* Reorder (m2 before m1) and replay (m2 twice). */
  expect_err("g1 deliver m2", mpcbus_deliver(&bus_a, &m2, 2, MPC_ATTACK_NONE), MPC_OK);
  expect_err("g1 replay m2", mpcbus_deliver(&bus_a, &m2, 2, MPC_ATTACK_NONE), MPC_ERR_REPLAY);
  expect_err("g1 reorder m1", mpcbus_deliver(&bus_a, &m1, 2, MPC_ATTACK_NONE), MPC_ERR_ORDER);

  /* Out-of-round delivery and sending in an old round (kind 4). */
  expect_err("g1 send m3 r1", mpctrans_send(&p_a[2], &m3, 1, 4, 2, body3, sizeof body3), MPC_OK);
  mpctrans_advance(&p_a[1], 2);
  expect_err("g1 out-of-round recv", mpcbus_deliver(&bus_a, &m3, 2, MPC_ATTACK_NONE), MPC_ERR_ORDER);
  expect_err("g1 out-of-round send", mpctrans_send(&p_a[1], &m3, 1, 4, 3, body3, sizeof body3), MPC_ERR_ORDER);

  /* Cross-session and cross-epoch messages (both genuine other-roster and mutated). */
  expect_err("g1 send sess B", mpctrans_send(&p_b[0], &m_sess, 2, 2, 2, body1, sizeof body1), MPC_OK);
  expect_err("g1 cross-session", mpcbus_deliver(&bus_a, &m_sess, 2, MPC_ATTACK_NONE), MPC_ERR_SESSION);
  expect_err("g1 attack session rewrite", mpcbus_deliver(&bus_a, &m_sess, 2, MPC_ATTACK_SESSION), MPC_ERR_BAD_SIG);

  expect_err("g1 send epoch 101", mpctrans_send(&p_e[0], &m_epoch, 2, 2, 2, body1, sizeof body1), MPC_OK);
  expect_err("g1 cross-epoch", mpcbus_deliver(&bus_a, &m_epoch, 2, MPC_ATTACK_NONE), MPC_ERR_EPOCH);
  expect_err("g1 attack epoch rewrite", mpcbus_deliver(&bus_a, &m_epoch, 2, MPC_ATTACK_EPOCH), MPC_ERR_BAD_SIG);

  printf("group1 transport: ok (%u checks)\n", passes);
}

/* =========================================================================
 * Attack Group 2: Broadcast / digest chain / coin-toss attacks (U2 0x01xx)
 * ========================================================================= */
static void group2_bcast_toss(void) {
  static MpcPartyNet net[TSHARE_PARTIES];
  static MpcBcastParty bp[TSHARE_PARTIES];
  static MpcBus bus;
  MpcRoster r;
  TfheDrbg pdrbg[TSHARE_PARTIES], masks;
  MpcMsg msg, msg_a, msg_b, raw_rev;
  MpcEvidence ev, ev_dec, bad_ev;
  MpcRoundCert cert, bad_cert;
  uint8_t h0[SHA512_BYTES], bad_h[SHA512_BYTES], ev_wire[MPC_EVIDENCE_BODY_BYTES];
  uint8_t rev_body[MPC_TOSS_REVEAL_BODY_BYTES], joint0[SHA512_BYTES], joint_i[SHA512_BYTES];
  unsigned i, j;
  int sent;

  setup_committee(&r, net, &bus, 200, 0x21);
  mpcbcast_H0(h0, &r);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    uint8_t ds[TFHE_SEED_BYTES];
    memset(ds, (int)(0x40u + i), sizeof ds);
    tfhe_drbg_init(&pdrbg[i], ds);
    mpcbcast_party_init(&bp[i], &net[i]);
  }

  /* 2a: Coin toss commit round 1 + premature reveal refusals + clean finish. */
  for (i = 0; i < TSHARE_PARTIES; i++)
    mpcbcast_round_begin(&bp[i], 1, MPC_KIND_TOSS_COMMIT);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    expect_err("g2 toss commit", mpcbcast_toss_commit(&bp[i], &msg, &pdrbg[i]), MPC_OK);
    expect_err("g2 post commit", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "g2 commit flush");
  for (i = 0; i < TSHARE_PARTIES; i++)
    check_cond(mpcbcast_step_val(&bp[i]) == 0, "g2 commit step_val");

  /* Premature reveal before D_commit cert. */
  expect_err("g2 premature reveal sender", mpcbcast_toss_reveal(&bp[0], &raw_rev, 2), MPC_ERR_NOT_AGREED);
  memset(&raw_rev, 0, sizeof raw_rev);
  raw_rev.hdr.round = 2;
  raw_rev.hdr.kind = MPC_KIND_TOSS_REVEAL;
  raw_rev.hdr.sender = 1;
  raw_rev.hdr.body_len = MPC_TOSS_REVEAL_BODY_BYTES;
  memset(rev_body, 0, sizeof rev_body);
  rev_body[0] = 1;
  memcpy(rev_body + 4, bp[0].toss_own_seed, TKEYGEN_SEED_BYTES);
  raw_rev.body = rev_body;
  expect_err("g2 premature reveal receiver", mpcbcast_recv_reveal(&bp[1], &raw_rev), MPC_ERR_NOT_AGREED);

  /* Sub-round 2 ECHO + sub-round 3 clean DS_RELAY + finalize + cert. */
  for (i = 0; i < TSHARE_PARTIES; i++) {
    expect_err("g2 echo send", mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent), MPC_OK);
    check_cond(sent == 1, "g2 echo sent");
    expect_err("g2 echo post", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "g2 echo flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_relay(&bp[i], 2) == 0, "g2 echo step");
    expect_err("g2 ds3 clean", mpcbcast_send_relay(&bp[i], &msg, 3, 0, &sent), MPC_OK);
    check_cond(sent == 0, "g2 ds3 empty on clean round");
    check_cond(mpcbcast_step_relay(&bp[i], 3) == 0, "g2 ds3 step");
    mpcbcast_finalize_round(&bp[i]);
  }
  expect_err("g2 premature reveal pre-cert", mpcbcast_toss_reveal(&bp[0], &raw_rev, 2), MPC_ERR_NOT_AGREED);

  for (i = 0; i < TSHARE_PARTIES; i++) {
    expect_err("g2 send digest", mpcbcast_send_digest(&bp[i], &msg), MPC_OK);
    expect_err("g2 post digest", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "g2 digest flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_digest(&bp[i]) == 0 && bp[i].has_cert && bp[i].toss_agreed, "g2 cert agreed");
  }
  cert = bp[0].cert;
  expect_err("g2 cert verify valid", mpcbcast_cert_verify(&r, &cert, h0), MPC_OK);

  /* Forged / stale MpcRoundCert attacks. */
  memcpy(bad_h, h0, SHA512_BYTES);
  bad_h[0] ^= 1u;
  expect_err("g2 cert bad H_prev", mpcbcast_cert_verify(&r, &cert, bad_h), MPC_ERR_CERT);
  bad_cert = cert;
  bad_cert.count = 2;
  expect_err("g2 cert under quorum", mpcbcast_cert_verify(&r, &bad_cert, h0), MPC_ERR_CERT);
  bad_cert = cert;
  bad_cert.signer[1] = bad_cert.signer[0];
  expect_err("g2 cert duplicate signer", mpcbcast_cert_verify(&r, &bad_cert, h0), MPC_ERR_CERT);
  bad_cert = cert;
  bad_cert.sig[0][0] ^= 1u;
  expect_err("g2 cert bad sig", mpcbcast_cert_verify(&r, &bad_cert, h0), MPC_ERR_BAD_SIG);

  /* Mismatched reveal attack (flipped seed byte) before honest reveals. */
  {
    MpcBcastParty probe = bp[1];
    MpcMsg bad_rev;
    uint8_t bad_body[MPC_TOSS_REVEAL_BODY_BYTES];
    MpcPartyNet spoof_p5 = net[4];
    expect_err("g2 honest reveal probe", mpcbcast_toss_reveal(&bp[4], &msg, 2), MPC_OK);
    memcpy(bad_body, msg.body, sizeof bad_body);
    bad_body[4] ^= 0x80u; /* flip seed byte 0 */
    expect_err("g2 sign bad reveal",
               mpctrans_send(&spoof_p5, &bad_rev, 2, MPC_KIND_TOSS_REVEAL, 0, bad_body, sizeof bad_body), MPC_OK);
    expect_err("g2 mismatched reveal refused", mpcbcast_recv_reveal(&probe, &bad_rev), MPC_ERR_REVEAL);
    check_cond(probe.toss_blamed[4] == 1, "g2 mismatched reveal blamed sender");
    /* Wrong H_{r_c} in reveal body. */
    probe = bp[1];
    memcpy(bad_body, msg.body, sizeof bad_body);
    bad_body[4 + TKEYGEN_SEED_BYTES] ^= 1u;
    expect_err("g2 sign bad H_rc reveal",
               mpctrans_send(&spoof_p5, &bad_rev, 2, MPC_KIND_TOSS_REVEAL, 0, bad_body, sizeof bad_body), MPC_OK);
    expect_err("g2 bad H_rc reveal refused", mpcbcast_recv_reveal(&probe, &bad_rev), MPC_ERR_REVEAL);
  }
  /* Clean coin-toss finish (parties 1..4 reveal, party 5's already signed above). */
  expect_err("g2 post reveal p5", mpcbus_post(&bus, &msg), MPC_OK);
  for (i = 0; i < 4; i++) {
    expect_err("g2 toss reveal", mpcbcast_toss_reveal(&bp[i], &msg, 2), MPC_OK);
    expect_err("g2 post reveal", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "g2 reveal flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_reveal(&bp[i]) == 0, "g2 step reveal");
    expect_err("g2 toss finish", mpcbcast_toss_finish(&bp[i], i == 0 ? joint0 : joint_i, &masks), MPC_OK);
    if (i > 0)
      check_cond(memcmp(joint0, joint_i, SHA512_BYTES) == 0, "g2 joint seed agreement");
  }

  /* 2b: Equivocation in sub-round 1 (P1 sends vA to P2,P3 and vB to P4,P5). */
  {
    static const uint8_t va[5] = {'v', 'a', 'l', '-', 'A'};
    static const uint8_t vb[5] = {'v', 'a', 'l', '-', 'B'};
    for (i = 0; i < TSHARE_PARTIES; i++)
      mpcbcast_round_begin(&bp[i], 3, MPC_KIND_VAL);
    expect_err("g2 eq1 send vA", mpcbcast_send_val(&bp[0], &msg_a, 0, va, sizeof va), MPC_OK);
    expect_err("g2 eq1 send vB", mpcbcast_send_val(&bp[0], &msg_b, 0, vb, sizeof vb), MPC_OK);
    expect_err("g2 eq1 vA->P2", mpcbus_deliver(&bus, &msg_a, 2, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 eq1 vA->P3", mpcbus_deliver(&bus, &msg_a, 3, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 eq1 vB->P4", mpcbus_deliver(&bus, &msg_b, 4, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 eq1 vB->P5", mpcbus_deliver(&bus, &msg_b, 5, MPC_ATTACK_NONE), MPC_OK);
    for (i = 1; i < TSHARE_PARTIES; i++)
      check_cond(mpcbcast_step_val(&bp[i]) == 0, "g2 eq1 step_val");
    for (i = 1; i < TSHARE_PARTIES; i++) {
      expect_err("g2 eq1 echo send", mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent), MPC_OK);
      for (j = 1; j < TSHARE_PARTIES; j++)
        if (j != i)
          expect_err("g2 eq1 echo deliver", mpcbus_deliver(&bus, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    for (i = 1; i < TSHARE_PARTIES; i++)
      check_cond(mpcbcast_step_relay(&bp[i], 2) == 0, "g2 eq1 step echo");
    for (i = 1; i < TSHARE_PARTIES; i++) {
      expect_err("g2 eq1 ds3 send", mpcbcast_send_relay(&bp[i], &msg, 3, 0, &sent), MPC_OK);
      for (j = 1; j < TSHARE_PARTIES; j++)
        if (j != i)
          expect_err("g2 eq1 ds3 deliver", mpcbus_deliver(&bus, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    for (i = 1; i < TSHARE_PARTIES; i++) {
      check_cond(mpcbcast_step_relay(&bp[i], 3) == 0, "g2 eq1 step ds3");
      mpcbcast_finalize_round(&bp[i]);
      check_cond(bp[i].slot[0].status == MPC_SLOT_BOT_EQUIV && bp[i].slot[0].has_evidence, "g2 eq1 bot equiv");
      check_cond(memcmp(bp[i].D, bp[1].D, SHA512_BYTES) == 0 && memcmp(bp[i].H, bp[1].H, SHA512_BYTES) == 0,
                 "g2 eq1 digest agreement");
    }
    ev = bp[1].slot[0].evidence;
    expect_err("g2 evidence verify", mpcbcast_evidence_verify(&r, &ev), MPC_OK);
    mpcbcast_evidence_encode(ev_wire, &ev);
    expect_err("g2 evidence send msg", mpctrans_send(&net[1], &msg, 3, MPC_KIND_EVIDENCE, 0, ev_wire, sizeof ev_wire),
               MPC_OK);
    expect_err("g2 evidence deliver", mpcbus_deliver(&bus, &msg, 3, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 evidence decode", mpcbcast_evidence_decode(&ev_dec, ev_wire, sizeof ev_wire), MPC_OK);
    expect_err("g2 evidence decoded verify", mpcbcast_evidence_verify(&r, &ev_dec), MPC_OK);
    drain_inboxes(net);

    /* Forged MpcEvidence refusals. */
    bad_ev = ev;
    bad_ev.hdr_b = ev.hdr_a;
    memcpy(bad_ev.sig_b, ev.sig_a, ED25519_SIG_BYTES);
    expect_err("g2 forged ev identical", mpcbcast_evidence_verify(&r, &bad_ev), MPC_ERR_NO_CONFLICT);
    bad_ev = ev;
    bad_ev.sig_a[0] ^= 1u;
    expect_err("g2 forged ev bad sig", mpcbcast_evidence_verify(&r, &bad_ev), MPC_ERR_BAD_SIG);
    bad_ev = ev;
    bad_ev.hdr_b.sender = 2;
    expect_err("g2 forged ev wrong sender", mpcbcast_evidence_verify(&r, &bad_ev), MPC_ERR_SLOT);
  }

  /* 2c: Late sub-round 3 relay equivocation (corrupt P1 + accomplice P2 send
   * vA to P3..P5 in s1, vB to P2 in s1 -> P2 relays vB to P3 in s2 -> P3
   * relays vB to P4,P5 in s3; all 3 honest P3..P5 decide BOT_EQUIV). */
  {
    static const uint8_t va[6] = {'l', 'a', 't', 'e', '-', 'A'};
    static const uint8_t vb[6] = {'l', 'a', 't', 'e', '-', 'B'};
    MpcMsg m_p2_s2, m_p3_s3;
    for (i = 0; i < TSHARE_PARTIES; i++)
      mpcbcast_round_begin(&bp[i], 4, MPC_KIND_VAL);
    expect_err("g2 late send vA", mpcbcast_send_val(&bp[0], &msg_a, 0, va, sizeof va), MPC_OK);
    expect_err("g2 late send vB", mpcbcast_send_val(&bp[0], &msg_b, 0, vb, sizeof vb), MPC_OK);
    expect_err("g2 late vA->P3", mpcbus_deliver(&bus, &msg_a, 3, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 late vA->P4", mpcbus_deliver(&bus, &msg_a, 4, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 late vA->P5", mpcbus_deliver(&bus, &msg_a, 5, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 late vB->P2", mpcbus_deliver(&bus, &msg_b, 2, MPC_ATTACK_NONE), MPC_OK);
    for (i = 1; i < TSHARE_PARTIES; i++)
      check_cond(mpcbcast_step_val(&bp[i]) == 0, "g2 late step_val");
    /* Sub-round 2: honest P3..P5 echo vA; corrupt P2 relays vB only to P3. */
    for (i = 2; i < TSHARE_PARTIES; i++) {
      expect_err("g2 late honest echo", mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent), MPC_OK);
      for (j = 2; j < TSHARE_PARTIES; j++)
        if (j != i)
          expect_err("g2 late echo deliver", mpcbus_deliver(&bus, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    expect_err("g2 late P2 s2 vB", mpcbcast_send_relay(&bp[1], &m_p2_s2, 2, 0, &sent), MPC_OK);
    expect_err("g2 late P2->P3 s2", mpcbus_deliver(&bus, &m_p2_s2, 3, MPC_ATTACK_NONE), MPC_OK);
    for (i = 2; i < TSHARE_PARTIES; i++)
      check_cond(mpcbcast_step_relay(&bp[i], 2) == 0, "g2 late step s2");
    /* Sub-round 3: P3 now relays vB (3-link DS chain) to P4 and P5. */
    expect_err("g2 late P3 s3 send", mpcbcast_send_relay(&bp[2], &m_p3_s3, 3, 0, &sent), MPC_OK);
    check_cond(sent == 1, "g2 late P3 s3 sent");
    expect_err("g2 late P3->P4 s3", mpcbus_deliver(&bus, &m_p3_s3, 4, MPC_ATTACK_NONE), MPC_OK);
    expect_err("g2 late P3->P5 s3", mpcbus_deliver(&bus, &m_p3_s3, 5, MPC_ATTACK_NONE), MPC_OK);
    for (i = 2; i < TSHARE_PARTIES; i++) {
      check_cond(mpcbcast_step_relay(&bp[i], 3) == 0, "g2 late step s3");
      mpcbcast_finalize_round(&bp[i]);
      check_cond(bp[i].slot[0].status == MPC_SLOT_BOT_EQUIV && bp[i].slot[0].has_evidence,
                 "g2 late s3 all honest BOT_EQUIV");
      check_cond(memcmp(bp[i].D, bp[2].D, SHA512_BYTES) == 0, "g2 late s3 digest agreement");
    }
  }

  /* 2d: Unagreed commit reveal refused (P5 omits commit -> slot BOT_MISSING).
   * Fresh committee so toss_agreed starts at 0 and H_0 matches across P1..P4. */
  {
    static MpcPartyNet net2d[TSHARE_PARTIES];
    static MpcBcastParty bp2d[TSHARE_PARTIES];
    static MpcBus bus2d;
    MpcRoster r2d;
    MpcMsg rev5;
    uint8_t rb[MPC_TOSS_REVEAL_BODY_BYTES];
    setup_committee(&r2d, net2d, &bus2d, 201, 0x29);
    for (i = 0; i < TSHARE_PARTIES; i++) {
      mpcbcast_party_init(&bp2d[i], &net2d[i]);
      mpcbcast_round_begin(&bp2d[i], 1, MPC_KIND_TOSS_COMMIT);
    }
    for (i = 0; i < 4; i++) {
      expect_err("g2 unagreed commit", mpcbcast_toss_commit(&bp2d[i], &msg, &pdrbg[i]), MPC_OK);
      expect_err("g2 unagreed post", mpcbus_post(&bus2d, &msg), MPC_OK);
    }
    check_cond(mpcbus_flush(&bus2d) == 0, "g2 unagreed flush");
    for (i = 0; i < 4; i++)
      check_cond(mpcbcast_step_val(&bp2d[i]) == 0, "g2 unagreed step_val");
    for (i = 0; i < 4; i++) {
      expect_err("g2 unagreed echo", mpcbcast_send_relay(&bp2d[i], &msg, 2, 0, &sent), MPC_OK);
      for (j = 0; j < 4; j++)
        if (j != i)
          expect_err("g2 unagreed echo del", mpcbus_deliver(&bus2d, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    for (i = 0; i < 4; i++) {
      check_cond(mpcbcast_step_relay(&bp2d[i], 2) == 0, "g2 unagreed step s2");
      check_cond(mpcbcast_step_relay(&bp2d[i], 3) == 0, "g2 unagreed step s3");
      mpcbcast_finalize_round(&bp2d[i]);
    }
    for (i = 0; i < 4; i++) {
      expect_err("g2 unagreed dig", mpcbcast_send_digest(&bp2d[i], &msg), MPC_OK);
      for (j = 0; j < 4; j++)
        if (j != i)
          expect_err("g2 unagreed dig del", mpcbus_deliver(&bus2d, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    for (i = 0; i < 4; i++)
      check_cond(mpcbcast_step_digest(&bp2d[i]) == 0 && bp2d[i].toss_agreed, "g2 unagreed cert");
    memset(rb, 0, sizeof rb);
    rb[0] = 5;
    memcpy(rb + 4 + TKEYGEN_SEED_BYTES, bp2d[0].toss_commit_H, SHA512_BYTES);
    expect_err("g2 unagreed p5 sign rev", mpctrans_send(&net2d[4], &rev5, 2, MPC_KIND_TOSS_REVEAL, 0, rb, sizeof rb),
               MPC_OK);
    expect_err("g2 unagreed reveal refused", mpcbcast_recv_reveal(&bp2d[0], &rev5), MPC_ERR_NOT_AGREED);
  }

  printf("group2 bcast+toss: ok (%u checks)\n", passes);
}

/* =========================================================================
 * Attack Group 3: Complaint / fault / recovery attacks (U3 0x02xx)
 * ========================================================================= */
static void group3_fault_recovery(void) {
  static MpcPartyNet net[TSHARE_PARTIES];
  static MpcBus bus;
  static MpcFaultDeal deal[TSHARE_PARTIES], mdeal[TSHARE_PARTIES];
  MpcRoster r;
  MpcFaultSet fs;
  TfheDrbg drbg;
  uint8_t dseed[TFHE_SEED_BYTES] = {0x67, 0x33, 0x66, 0x61, 0x75, 0x6C, 0x74};
  uint8_t cbody[MPC_FAULT_COMPLAINT_BODY_BYTES], dbody[MPC_FAULT_DEFENSE_BODY_BYTES];
  uint8_t wire_dig[TSHARE_PARTIES][SHA512_BYTES], wire_sh[TSHARE_BYTES + MPC_FAULT_OPENING_BYTES], wire_fe[TSHARE_BYTES];
  uint8_t agreed_mask_commit[TSHARE_PARTIES][TSHARE_PARTIES][SHA512_BYTES];
  uint8_t z_commit[TSHARE_PARTIES][SHA512_BYTES], z_open[TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES];
  TshareFe r_shares[TSHARE_PARTIES], z_shares[TSHARE_PARTIES], masked[TSHARE_PARTIES];
  TshareFe adopted, rec_r, rec_z, bad_u[TSHARE_PARTIES];
  MpcMsg msg, comp, def;
  unsigned i, j;

  setup_committee(&r, net, &bus, 300, 0x31);
  tfhe_drbg_init(&drbg, dseed);
  mpcfault_set_init(&fs);

  /* Deal r (degree t) and z (degree 2t, secret 0) for all 5 dealers and send
   * MPC_KIND_DEAL_COMMIT + MPC_KIND_SHARE over authenticated MpcBus. */
  for (i = 0; i < TSHARE_PARTIES; i++) {
    TshareFe sr = tshare_random(&drbg), nil = tshare_from_u64(0);
    expect_err("g3 deal r", mpcfault_deal_slot(&deal[i], &r, 1, i + 1u, MPC_FAULT_SLOT_R, sr, TSHARE_THRESHOLD, &drbg),
               MPC_OK);
    expect_err("g3 deal z",
               mpcfault_deal_slot(&deal[i], &r, 1, i + 1u, MPC_FAULT_SLOT_Z, nil, 2u * TSHARE_THRESHOLD, &drbg),
               MPC_OK);
    mpcfault_commit_digest(wire_dig[i], &r, 1, i + 1u, deal[i].commit);
    expect_err("g3 send deal commit", mpctrans_send(&net[i], &msg, 1, MPC_KIND_DEAL_COMMIT, 0, wire_dig[i], SHA512_BYTES),
               MPC_OK);
    expect_err("g3 post deal commit", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "g3 deal commit flush");
  drain_inboxes(net);

  /* Exercise MPC_KIND_SHARE transport delivery. */
  tshare_bytes(wire_sh, deal[0].share[MPC_FAULT_SLOT_R][1]);
  memcpy(wire_sh + TSHARE_BYTES, deal[0].opening[MPC_FAULT_SLOT_R][1], MPC_FAULT_OPENING_BYTES);
  expect_err("g3 send share", mpctrans_send(&net[0], &msg, 1, MPC_KIND_SHARE, 2, wire_sh, sizeof wire_sh), MPC_OK);
  expect_err("g3 deliver share", mpcbus_deliver(&bus, &msg, 2, MPC_ATTACK_NONE), MPC_OK);
  drain_inboxes(net);

  /* 3a: Bad share + missing defense -> dealer 5 excluded with NO_DEFENSE. */
  expect_err("g3 bad share verify",
             mpcfault_share_verify(&r, 1, 5, 1, MPC_FAULT_SLOT_R, tshare_add(deal[4].share[MPC_FAULT_SLOT_R][0], tshare_from_u64(1)),
                                   deal[4].opening[MPC_FAULT_SLOT_R][0], deal[4].commit[MPC_FAULT_SLOT_R][0]),
             MPC_ERR_COMMIT);
  expect_err("g3 send comp p5", mpcfault_send_complaint(&net[0], &comp, cbody, 2, 1, 5, MPC_FAULT_SLOT_R), MPC_OK);
  expect_err("g3 deliver comp p5", mpcbus_deliver(&bus, &comp, 2, MPC_ATTACK_NONE), MPC_OK);
  expect_err("g3 judge missing def", mpcfault_judge(&fs, &r, deal[4].commit, 1, 5, latest_inbox(&net[1]), NULL, &adopted),
             MPC_ERR_DEFENSE);
  check_cond(mpcfault_is_excluded(&fs, 5) && fs.reason[4] == MPC_FAULT_NO_DEFENSE, "g3 p5 excluded NO_DEFENSE");

  /* 3b: Bad share + wrong opening defense -> dealer 4 excluded with BAD_DEFENSE. */
  expect_err("g3 send comp p4", mpcfault_send_complaint(&net[0], &comp, cbody, 2, 1, 4, MPC_FAULT_SLOT_R), MPC_OK);
  {
    uint8_t bad_open[MPC_FAULT_OPENING_BYTES];
    memcpy(bad_open, deal[3].opening[MPC_FAULT_SLOT_R][0], sizeof bad_open);
    bad_open[0] ^= 1u;
    expect_err("g3 send bad def p4",
               mpcfault_send_defense(&net[3], &def, dbody, 2, 1, 1, MPC_FAULT_SLOT_R, deal[3].share[MPC_FAULT_SLOT_R][0],
                                     bad_open),
               MPC_OK);
  }
  expect_err("g3 judge bad def", mpcfault_judge(&fs, &r, deal[3].commit, 1, 4, &comp, &def, &adopted), MPC_ERR_DEFENSE);
  check_cond(mpcfault_is_excluded(&fs, 4) && fs.reason[3] == MPC_FAULT_BAD_DEFENSE, "g3 p4 excluded BAD_DEFENSE");

  /* 3c: False complaint against honest dealer 1 -> dealer 1 NOT excluded,
   * complainer (party 2) blamed, adopted share equals honest share. */
  expect_err("g3 false comp vs p1", mpcfault_send_complaint(&net[1], &comp, cbody, 2, 1, 1, MPC_FAULT_SLOT_R), MPC_OK);
  {
    MpcEvidence pair;
    uint8_t other_body[MPC_FAULT_COMPLAINT_BODY_BYTES];
    expect_err("g3 second complaint in same round",
               mpcfault_send_complaint(&net[1], &msg, other_body, 2, 1, 3, MPC_FAULT_SLOT_R), MPC_OK);
    pair.hdr_a = comp.hdr;
    pair.hdr_b = msg.hdr;
    memcpy(pair.sig_a, comp.sig, ED25519_SIG_BYTES);
    memcpy(pair.sig_b, msg.sig, ED25519_SIG_BYTES);
    expect_err("g3 complaints can have distinct dealers", mpcbcast_evidence_verify(&r, &pair), MPC_ERR_SLOT);
  }
  expect_err("g3 honest def p1",
             mpcfault_send_defense(&net[0], &def, dbody, 2, 1, 2, MPC_FAULT_SLOT_R, deal[0].share[MPC_FAULT_SLOT_R][1],
                                   deal[0].opening[MPC_FAULT_SLOT_R][1]),
             MPC_OK);
  expect_err("g3 judge false comp", mpcfault_judge(&fs, &r, deal[0].commit, 1, 1, &comp, &def, &adopted), MPC_OK);
  check_cond(!mpcfault_is_excluded(&fs, 1), "g3 honest p1 not excluded");
  check_cond((fs.blamed & (1u << 1)) != 0, "g3 false complainer p2 blamed");
  check_cond(tshare_eq(adopted, deal[0].share[MPC_FAULT_SLOT_R][1]), "g3 adopted share matches honest");

  /* 3d: Bad masked-share degree + bad dealer-opened z_{j,k}.
   * Reset to 1 excluded party (party 5) so 4 active parties have redundancy for
   * degree-t check. Also exercise MPC_KIND_MASK_DEAL / MASK_OPEN / DEALER_OPEN / OPEN_SHARE. */
  mpcfault_set_init(&fs);
  expect_err("g3 comp p5 only", mpcfault_send_complaint(&net[0], &comp, cbody, 3, 1, 5, MPC_FAULT_SLOT_R), MPC_OK);
  expect_err("g3 exclude p5 only", mpcfault_judge(&fs, &r, deal[4].commit, 1, 5, &comp, NULL, NULL), MPC_ERR_DEFENSE);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    r_shares[i] = tshare_from_u64(0);
    for (j = 0; j < 4; j++)
      r_shares[i] = tshare_add(r_shares[i], deal[j].share[MPC_FAULT_SLOT_R][i]);
  }
  for (j = 0; j < 4; j++) {
    expect_err("g3 deal mask", mpcfault_deal_mask(&mdeal[j], &r, 3, j + 1u, &drbg), MPC_OK);
    for (i = 0; i < TSHARE_PARTIES; i++)
      memcpy(agreed_mask_commit[j][i], mdeal[j].commit[MPC_FAULT_SLOT_MASK][i], SHA512_BYTES);
    mpcfault_commit_digest(wire_dig[j], &r, 3, j + 1u, mdeal[j].commit);
    expect_err("g3 send mask deal", mpctrans_send(&net[j], &msg, 3, MPC_KIND_MASK_DEAL, 0, wire_dig[j], SHA512_BYTES),
               MPC_OK);
    expect_err("g3 deliver mask deal", mpcbus_deliver(&bus, &msg, ((j + 1u) % 4u) + 1u, MPC_ATTACK_NONE), MPC_OK);
  }
  drain_inboxes(net);
  /* Verify mask self-check refuses tampered mask point (u(5) != 0 / bad degree). */
  for (i = 0; i < TSHARE_PARTIES; i++)
    bad_u[i] = mpcfault_mask_point(i + 1u, 5, mdeal[0].share[MPC_FAULT_SLOT_MASK][i]);
  expect_err("g3 mask check ok", mpcfault_mask_check(bad_u, 5), MPC_OK);
  bad_u[0] = tshare_add(bad_u[0], tshare_from_u64(1));
  expect_err("g3 mask check bad degree", mpcfault_mask_check(bad_u, 5), MPC_ERR_DEGREE);

  expect_err("g3 mask combine", mpcfault_mask_combine(masked, r_shares, mdeal, agreed_mask_commit, &r, 3, &fs, 5),
             MPC_OK);
  {
    MpcFaultDeal linear_deal = mdeal[0];
    TfheDrbg probe = drbg;
    expect_err("g3 degree-t sharing for mask test",
               mpcfault_deal_slot(&mdeal[0], &r, 3, 1, MPC_FAULT_SLOT_MASK, tshare_from_u64(0), TSHARE_THRESHOLD,
                                  &probe),
               MPC_OK);
    memcpy(agreed_mask_commit[0], mdeal[0].commit[MPC_FAULT_SLOT_MASK], sizeof agreed_mask_commit[0]);
    expect_err("g3 mask factors must have degree below t",
               mpcfault_mask_combine(masked, r_shares, mdeal, agreed_mask_commit, &r, 3, &fs, 5), MPC_ERR_DEGREE);
    mdeal[0] = linear_deal;
    memcpy(agreed_mask_commit[0], mdeal[0].commit[MPC_FAULT_SLOT_MASK], sizeof agreed_mask_commit[0]);
  }
  tshare_bytes(wire_fe, masked[0]);
  expect_err("g3 send mask open", mpctrans_send(&net[0], &msg, 3, MPC_KIND_MASK_OPEN, 0, wire_fe, TSHARE_BYTES), MPC_OK);
  expect_err("g3 deliver mask open", mpcbus_deliver(&bus, &msg, 2, MPC_ATTACK_NONE), MPC_OK);
  expect_err("g3 recover point ok", mpcfault_recover_point(&rec_r, masked, &fs, 5), MPC_OK);
  check_cond(tshare_eq(rec_r, r_shares[4]), "g3 recovered r_5 exact");
  /* Tamper one active masked share -> MPC_ERR_DEGREE. */
  masked[3] = tshare_add(masked[3], tshare_from_u64(1));
  expect_err("g3 bad masked-share degree", mpcfault_recover_point(&rec_r, masked, &fs, 5), MPC_ERR_DEGREE);

  /* Bad dealer-opened z_{j,5} -> MPC_ERR_COMMIT. */
  for (j = 0; j < TSHARE_PARTIES; j++) {
    z_shares[j] = deal[j].share[MPC_FAULT_SLOT_Z][4];
    memcpy(z_open[j], deal[j].opening[MPC_FAULT_SLOT_Z][4], MPC_FAULT_OPENING_BYTES);
    memcpy(z_commit[j], deal[j].commit[MPC_FAULT_SLOT_Z][4], SHA512_BYTES);
  }
  tshare_bytes(wire_sh, z_shares[0]);
  memcpy(wire_sh + TSHARE_BYTES, z_open[0], MPC_FAULT_OPENING_BYTES);
  expect_err("g3 send dealer open", mpctrans_send(&net[0], &msg, 3, MPC_KIND_DEALER_OPEN, 0, wire_sh, sizeof wire_sh),
             MPC_OK);
  expect_err("g3 send open share", mpctrans_send(&net[0], &msg, 3, MPC_KIND_OPEN_SHARE, 0, wire_fe, TSHARE_BYTES),
             MPC_OK);
  expect_err("g3 dealer sum ok",
             mpcfault_recover_dealer_sum(&rec_z, 5, MPC_FAULT_SLOT_Z, z_shares, z_open, z_commit, &r, 1, &fs), MPC_OK);
  z_shares[1] = tshare_add(z_shares[1], tshare_from_u64(1));
  expect_err("g3 bad dealer-opened z_{2,5}",
             mpcfault_recover_dealer_sum(&rec_z, 5, MPC_FAULT_SLOT_Z, z_shares, z_open, z_commit, &r, 1, &fs),
             MPC_ERR_COMMIT);
  drain_inboxes(net);

  printf("group3 fault+recovery: ok (%u checks)\n", passes);
}

/* =========================================================================
 * S7 witness builders + Ligero proof helpers for Attack Groups 4 & 5
 * ========================================================================= */

typedef struct GdealBuilt {
  MpcZkSpec spec;
  ZkFr input[3];
  ZkFr out[ZK_GDEAL_PARTIES];
  ZkFr *wt;
  uint32_t mw;
} GdealBuilt;

static void gdeal_built_free(GdealBuilt *g) {
  free(g->wt);
  g->wt = NULL;
}

/* Builds one S7 gdeal witness (m = 1).
 * mode 0: honest for cls (ZK_GDEAL_NOISE / R / ZERO)
 * mode 1: NOISE out-of-range e = 2^(b-1) + 1
 * mode 2: ZERO with non-zero secret x = 1
 * mode 3: R dealt at degree 2t while claiming degree t (top = 2)
 * mode 4: honest ZK_GDEAL_R witness with secret x = 1, top = 4, I_fam = 8 (for ZERO bypass)
 * mode 5: honest ZK_GDEAL_R witness with out-of-range e = 2^(b-1) + 1, top = 2, I_fam = 1 (for NOISE bypass) */
static int build_gdeal(GdealBuilt *g, uint32_t cls, uint32_t top, uint32_t b, uint8_t dealer, uint32_t stmt_round,
                       int mode, uint8_t seed_tag) {
  uint8_t dseed[TFHE_SEED_BYTES];
  TfheDrbg d, r;
  TshareFe sec[1], sh[ZK_GDEAL_PARTIES];
  ZkFr xl[3], cl[3 * 4], yl[3 * ZK_GDEAL_PARTIES], salt[ZK_GDEAL_PARTIES], hx[8];
  int64_t ev[1] = {0};
  uint64_t eu[1] = {0};
  uint32_t i, j, fam, build_cls;
  TkeygenDegree deg = top == 2 ? TKEYGEN_DEGREE_T : TKEYGEN_DEGREE_2T;

  memset(g, 0, sizeof *g);
  build_cls = (mode == 4 || mode == 5) ? ZK_GDEAL_R : cls;
  fam = cls == ZK_GDEAL_NOISE ? 1u : cls == ZK_GDEAL_R ? 7u : 8u;
  g->spec.tag = cls == ZK_GDEAL_NOISE ? MPC_ZK_GDEAL_NOISE : cls == ZK_GDEAL_R ? MPC_ZK_GDEAL_R : MPC_ZK_GDEAL_ZERO;
  g->spec.statement_round = stmt_round;
  g->spec.subject = dealer;
  g->spec.top = top;
  g->spec.count = 1;
  g->spec.bound_bits = cls == ZK_GDEAL_NOISE ? b : 0;

  g->mw = zk_gdeal_weights(build_cls, top, 1, build_cls == ZK_GDEAL_NOISE ? b : 0);
  if (g->mw == 0)
    return 0;
  memset(dseed, seed_tag, sizeof dseed);
  dseed[0] = dealer;
  dseed[1] = (uint8_t)cls;
  tfhe_drbg_init(&d, dseed);

  g->input[0] = make_K_standin();
  g->input[1] = zk_fr_u64(((uint64_t)fam << 40) | ((uint64_t)3 << 20));
  g->input[2] = zk_fr_u64(dealer);

  if (mode == 1 || mode == 5) {
    eu[0] = (1ull << (b - 1u)) + 1ull;
    sec[0] = tkeygen_lift(eu[0]);
    ev[0] = (int64_t)eu[0];
    r = d;
    tkeygen_deal(sh, sec, 1, deg, &d);
  } else if (mode == 2 || mode == 4) {
    sec[0] = tshare_from_u64(1);
    r = d;
    tkeygen_deal(sh, sec, 1, TKEYGEN_DEGREE_2T, &d);
  } else if (cls == ZK_GDEAL_NOISE) {
    r = d;
    tkeygen_noise(sh, eu, 1, b, deg, &d);
    (void)tfhe_tuniform(&r, b - 1u);
    sec[0] = tkeygen_lift(eu[0]);
    ev[0] = (int64_t)eu[0];
  } else {
    sec[0] = cls == ZK_GDEAL_R ? tshare_random(&d) : tshare_from_u64(0);
    r = d;
    tkeygen_deal(sh, sec, 1, mode == 3 ? TKEYGEN_DEGREE_2T : deg, &d);
  }

  for (j = 0; j < top; j++)
    fe_to_limbs(cl + 3 * j, tshare_random(&r));
  fe_to_limbs(xl, sec[0]);
  for (i = 0; i < ZK_GDEAL_PARTIES; i++)
    fe_to_limbs(yl + 3 * i, sh[i]);
  for (i = 0; i < ZK_GDEAL_PARTIES; i++) {
    salt[i] = zk_fr_u64(tfhe_uniform(&d));
    hx[0] = salt[i];
    hx[1] = g->input[0];
    hx[2] = g->input[1];
    hx[3] = g->input[2];
    hx[4] = zk_fr_u64(i + 1u);
    memcpy(hx + 5, yl + 3 * i, 3 * sizeof hx[0]);
    g->out[i] = p2_fr(ZK_CD_TAG, hx, 8);
  }
  g->wt = calloc(g->mw, sizeof *g->wt);
  if (g->wt == NULL)
    return 0;
  zk_gdeal_fill(g->wt, build_cls, top, 1, build_cls == ZK_GDEAL_NOISE ? b : 0, xl, ev, cl, yl, salt);
  return 1;
}

typedef struct GwordBuilt {
  MpcZkSpec spec;
  ZkFr input[3 * ZK_GDEAL_PARTIES];
  ZkFr out[2];
  ZkFr *wt;
  uint32_t mw;
} GwordBuilt;

static void gword_built_free(GwordBuilt *g) {
  free(g->wt);
  g->wt = NULL;
}

static int build_gword_from_shares(GwordBuilt *g, uint32_t words, uint32_t stmt_round, const TshareFe sh[TSHARE_PARTIES],
                                   int tamper_share) {
  static const int64_t lam[TSHARE_PARTIES] = {5, -10, 10, -5, 1};
  TshareFe v = tshare_from_u64(0);
  Squash128 sq;
  uint32_t i;

  memset(g, 0, sizeof *g);
  g->spec.tag = MPC_ZK_GWORD;
  g->spec.statement_round = stmt_round;
  g->spec.subject = 0;
  g->spec.word_count = words;
  g->mw = zk_gword_weights(words);
  if (g->mw == 0)
    return 0;
  for (i = 0; i < TSHARE_PARTIES; i++) {
    v = tshare_add(v, tshare_mul(tshare_from_i64(lam[i]), sh[i]));
    fe_to_limbs(g->input + 3 * i, sh[i]);
  }
  sq = tkeygen_word128(v);
  g->out[0] = zk_fr_u64(words == 1 ? tkeygen_word64(v) : sq.lo);
  g->out[1] = zk_fr_u64(sq.hi);
  g->wt = calloc(g->mw, sizeof *g->wt);
  if (g->wt == NULL)
    return 0;
  zk_gword_fill(g->wt, words, g->input, v.w);
  if (tamper_share)
    g->input[0] = fr_inc(&g->input[0]);
  return 1;
}

static MpcErr send_forced_proof(MpcPartyNet *sender_net, MpcMsg *out_msg, uint8_t **out_body, uint32_t msg_round,
                                const MpcZkSpec *spec, const ZkWitness *wit) {
  ZkCircuit c;
  LigProof pr = {NULL, 0};
  uint8_t seed[LIG_SEED_BYTES];
  uint8_t *body = NULL;
  uint32_t body_len = 0;
  MpcErr e;
  LigErr le;

  *out_body = NULL;
  e = mpczk_build_circuit(&c, spec);
  if (e != MPC_OK)
    return e;
  check_cond(zk_check(&c, wit) == ZK_ERR_UNSAT, "forced proof witness is unsat");
  next_lig_seed(seed);
  le = lig_prove_forced(&c, wit, seed, NULL, 0, &pr);
  if (le != LIG_OK) {
    lig_proof_free(&pr);
    zk_free(&c);
    return MPC_ERR_PROOF;
  }
  e = mpczk_pack_body(&body, &body_len, &sender_net->roster, msg_round, sender_net->id, spec, wit->input, wit->inputs,
                      wit->output, wit->outputs, &pr);
  lig_proof_free(&pr);
  zk_free(&c);
  if (e != MPC_OK)
    return e;
  e = mpctrans_send(sender_net, out_msg, msg_round, MPC_KIND_ZK_PROOF, 0, body, body_len);
  if (e != MPC_OK) {
    free(body);
    return e;
  }
  *out_body = body;
  return MPC_OK;
}

/* =========================================================================
 * Attack Group 4: S7 ZK relation proof attacks (all 6 families + m1..m4)
 * ========================================================================= */
static void group4_zk_proofs(void) {
  static MpcPartyNet net[TSHARE_PARTIES];
  static MpcBus bus;
  MpcRoster r;
  MpcFaultSet fs;
  uint8_t lig_seed[LIG_SEED_BYTES];
  uint32_t map = 0;
  MpcMsg msg, *rx;
  uint8_t *body = NULL;

  setup_committee(&r, net, &bus, 400, 0x41);
  mpcfault_set_init(&fs);

  /* --- 4a1: gtoss form 0 (valid PASS + mismatched public input refusal) --- */
  {
    static const uint8_t dseed[TFHE_SEED_BYTES] = {0x67, 0x74, 0x6F, 0x73, 0x73};
    TkeygenToss toss;
    TfheDrbg d, masks;
    uint8_t tmsg[TSHARE_PARTIES * TKEYGEN_SEED_BYTES], joint[SHA512_BYTES];
    uint64_t words[9];
    ZkFr input[49], out[1], *wt, bad_in[17];
    ZkMatrix mat;
    ZkWitness w;
    MpcZkSpec spec;
    Fr ref;
    uint32_t i, p, mw;
    MpcFaultSet fs_bad;

    tfhe_drbg_init(&d, dseed);
    for (p = 1; p <= TSHARE_PARTIES; p++)
      check_cond(tkeygen_toss_draw(&toss, p, &d) == 1, "g4 gtoss draw");
    check_cond(tkeygen_toss_check(&toss) == 1 && tkeygen_toss_joint(joint, &masks, &toss) == 1, "g4 gtoss joint");

    /* Form 0 (party 2). */
    mw = zk_gtoss_weights(0);
    wt = calloc(mw, sizeof *wt);
    check_cond(wt != NULL, "g4 gtoss0 alloc");
    for (i = 0; i < 4; i++)
      tmsg[i] = (uint8_t)((2u >> (8u * i)) & 0xffu);
    memcpy(tmsg + 4, toss.seed[1], TKEYGEN_SEED_BYTES);
    input[0] = zk_fr_u64(2);
    for (i = 0; i < 8; i++) {
      input[1 + i] = zk_fr_u64(be64(toss.commit[1] + 8 * i));
      input[9 + i] = zk_fr_u64(be64(toss.seed[1] + 8 * i));
    }
    zk_gtoss_fill(wt, 0, tmsg);
    memset(&spec, 0, sizeof spec);
    spec.tag = MPC_ZK_GTOSS_0;
    spec.statement_round = 1;
    spec.subject = 2;
    mat.rows = 1;
    mat.cols = mw;
    mat.entry = wt;
    w.inputs = 17;
    w.input = input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = 0;
    w.output = NULL;
    next_lig_seed(lig_seed);
    expect_err("g4a gtoss0 prove_send", mpczk_prove_send(&net[1], &msg, &body, 1, &spec, &w, lig_seed), MPC_OK);
    free(wt);
    rx = deliver_one(&bus, &net[0], &msg, "g4a gtoss0 deliver");
    expect_err("g4a gtoss0 verify PASS", mpczk_verify(&fs, &r, rx, &spec, input, 17, NULL, 0), MPC_OK);
    check_cond(fs.mask == 0, "g4a gtoss0 fs clean");

    /* Transport tamper on real MPC_KIND_ZK_PROOF must not frame honest party 2. */
    {
      MpcMsg bad_sig = msg;
      bad_sig.sig[0] ^= 1u;
      expect_err("g4a gtoss0 bad sig no blame", mpczk_verify(&fs, &r, &bad_sig, &spec, input, 17, NULL, 0),
                 MPC_ERR_BAD_SIG);
      check_cond(fs.mask == 0, "g4a gtoss0 bad sig fs unchanged");
    }

    /* Mismatched commit public input against valid gtoss0 proof -> refused + excluded. */
    memcpy(bad_in, input, sizeof bad_in);
    bad_in[1] = fr_inc(&bad_in[1]);
    mpcfault_set_init(&fs_bad);
    expect_err("g4d gtoss0 commit mismatch", mpczk_verify(&fs_bad, &r, rx, &spec, bad_in, 17, NULL, 0), MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs_bad, 2) && fs_bad.reason[1] == MPC_ZK_FAULT_BAD_PROOF,
               "g4d gtoss0 mismatch excluded");
    free(body);
    body = NULL;

    /* Form 1 (joint coin-toss K, sent by party 1). */
    mw = zk_gtoss_weights(1);
    wt = calloc(mw, sizeof *wt);
    check_cond(wt != NULL, "g4 gtoss1 alloc");
    for (p = 0; p < TSHARE_PARTIES; p++)
      memcpy(tmsg + TKEYGEN_SEED_BYTES * p, toss.seed[p], TKEYGEN_SEED_BYTES);
    for (i = 0; i < 40; i++)
      input[i] = zk_fr_u64(be64(tmsg + 8 * i));
    for (i = 0; i < 8; i++) {
      words[i] = be64(joint + 8 * i);
      input[40 + i] = zk_fr_u64(words[i]);
    }
    words[8] = r.epoch;
    input[48] = zk_fr_u64(r.epoch);
    poseidon2_hash(ZK_K_TAG, words, 9, &ref);
    out[0] = p2_zk(&ref);
    zk_gtoss_fill(wt, 1, tmsg);
    memset(&spec, 0, sizeof spec);
    spec.tag = MPC_ZK_GTOSS_1;
    spec.statement_round = 1;
    spec.subject = 0;
    mat.cols = mw;
    mat.entry = wt;
    w.inputs = 49;
    w.input = input;
    w.outputs = 1;
    w.output = out;
    next_lig_seed(lig_seed);
    expect_err("g4a gtoss1 prove_send", mpczk_prove_send(&net[0], &msg, &body, 1, &spec, &w, lig_seed), MPC_OK);
    free(wt);
    rx = deliver_one(&bus, &net[1], &msg, "g4a gtoss1 deliver");
    expect_err("g4a gtoss1 verify PASS", mpczk_verify(&fs, &r, rx, &spec, input, 49, out, 1), MPC_OK);
    check_cond(fs.mask == 0, "g4a gtoss1 fs clean");
    free(body);
    body = NULL;
  }

  /* --- 4a2: gdeal NOISE, R, ZERO valid PASS + cross-party gdeal substitution --- */
  {
    GdealBuilt gd;
    ZkMatrix mat;
    ZkWitness w;
    uint32_t cls_list[3] = {ZK_GDEAL_NOISE, ZK_GDEAL_R, ZK_GDEAL_ZERO};
    uint32_t top_list[3] = {2, 2, 4};
    const char *names[3] = {"g4a gdeal NOISE verify PASS", "g4a gdeal R verify PASS", "g4a gdeal ZERO verify PASS"};
    uint32_t k;

    for (k = 0; k < 3; k++) {
      check_cond(build_gdeal(&gd, cls_list[k], top_list[k], 45, 2, 2, 0, (uint8_t)(0x50 + k)), "g4a gdeal build");
      mat.rows = 1;
      mat.cols = gd.mw;
      mat.entry = gd.wt;
      w.inputs = 3;
      w.input = gd.input;
      w.matrices = 1;
      w.matrix = &mat;
      w.maps = 1;
      w.map = &map;
      w.outputs = ZK_GDEAL_PARTIES;
      w.output = gd.out;
      next_lig_seed(lig_seed);
      expect_err("g4a gdeal prove_send", mpczk_prove_send(&net[1], &msg, &body, 2, &gd.spec, &w, lig_seed), MPC_OK);
      gdeal_built_free(&gd);
      rx = deliver_one(&bus, &net[0], &msg, "g4a gdeal deliver");
      expect_err(names[k], mpczk_verify(&fs, &r, rx, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_OK);

      /* On gdeal R, test cross-party substitution:
       * (a) routing P2's honest message to P3's slot -> MPC_ERR_SLOT, P2 NOT excluded.
       * (b) P3 re-wrapping P2's LigProof under P3's binding and key -> MPC_ERR_PROOF, P3 excluded. */
      if (k == 1) {
        GdealBuilt gd3;
        MpcFaultSet fs_sub;
        LigProof stolen;
        uint8_t *sub_body = NULL;
        uint32_t sub_len = 0;
        MpcMsg sub_msg;
        check_cond(build_gdeal(&gd3, ZK_GDEAL_R, 2, 45, 3, 2, 0, 0x59), "g4f gdeal3 build");
        mpcfault_set_init(&fs_sub);
        expect_err("g4f route P2 msg to P3 slot",
                   mpczk_verify(&fs_sub, &r, rx, &gd3.spec, gd3.input, 3, gd3.out, ZK_GDEAL_PARTIES), MPC_ERR_SLOT);
        check_cond(fs_sub.mask == 0, "g4f route mismatch does not exclude honest P2");

        stolen.byte = body + MPC_ZK_BODY_HDR_BYTES;
        stolen.count = msg.hdr.body_len - MPC_ZK_BODY_HDR_BYTES;
        expect_err("g4f pack stolen proof as P3",
                   mpczk_pack_body(&sub_body, &sub_len, &r, 2, 3, &gd3.spec, gd3.input, 3, gd3.out, ZK_GDEAL_PARTIES,
                                   &stolen),
                   MPC_OK);
        expect_err("g4f sign stolen as P3",
                   mpctrans_send(&net[2], &sub_msg, 2, MPC_KIND_ZK_PROOF, 0, sub_body, sub_len), MPC_OK);
        expect_err("g4f gdeal cross-party sub refused",
                   mpczk_verify(&fs_sub, &r, &sub_msg, &gd3.spec, gd3.input, 3, gd3.out, ZK_GDEAL_PARTIES),
                   MPC_ERR_PROOF);
        check_cond(mpcfault_is_excluded(&fs_sub, 3) && fs_sub.reason[2] == MPC_ZK_FAULT_BAD_PROOF,
                   "g4f gdeal cross-party sub P3 excluded");
        free(sub_body);
        gdeal_built_free(&gd3);
      }
      free(body);
      body = NULL;
    }
  }

  /* --- 4a3: gbit valid PASS + gbit wrong opening (lig_prove_forced) --- */
  {
    static const uint8_t sseed[TFHE_SEED_BYTES] = {0x67, 0x62, 0x73};
    const uint32_t pi = 3;
    const uint64_t bj = 5, vid = 0;
    TfheDrbg party[TSHARE_PARTIES], replay[TSHARE_PARTIES], sd;
    TshareFe rd[TSHARE_PARTIES][TSHARE_PARTIES], zd[TSHARE_PARTIES][TSHARE_PARTIES];
    TshareFe rv, nil = tshare_from_u64(0), ri, zi, root, half, wv;
    TkeygenBit bt;
    ZkFr input[10], out[11], rs[15], zs[15], wl[3], bl[3], salt[11], hx[8], *wt;
    ZkMatrix mat;
    ZkWitness w;
    MpcZkSpec spec;
    uint32_t i, d, mw = zk_gbit_weights();
    int ok_bit = 0, pass;

    for (d = 0; d < TSHARE_PARTIES; d++) {
      uint8_t s[TFHE_SEED_BYTES] = {0x67, 0x62, 0x69, 0x74};
      s[4] = (uint8_t)(d + 1u);
      tfhe_drbg_init(&party[d], s);
    }
    for (i = 0; i < 64 && !ok_bit; i++) {
      memcpy(replay, party, sizeof replay);
      ok_bit = tkeygen_bit_try(&bt, party);
    }
    check_cond(ok_bit == 1, "g4 gbit try");
    for (d = 0; d < TSHARE_PARTIES; d++) {
      rv = tshare_random(&replay[d]);
      tkeygen_deal(rd[d], &rv, 1, TKEYGEN_DEGREE_T, &replay[d]);
    }
    for (d = 0; d < TSHARE_PARTIES; d++)
      tkeygen_deal(zd[d], &nil, 1, TKEYGEN_DEGREE_2T, &replay[d]);
    ri = nil;
    zi = nil;
    for (d = 0; d < TSHARE_PARTIES; d++) {
      ri = tshare_add(ri, rd[d][pi - 1]);
      zi = tshare_add(zi, zd[d][pi - 1]);
      fe_to_limbs(rs + 3 * d, rd[d][pi - 1]);
      fe_to_limbs(zs + 3 * d, zd[d][pi - 1]);
    }
    check_cond(tshare_sqrt(&root, bt.square) == 1, "g4 gbit sqrt");
    half = tshare_inverse(tshare_from_u64(2));
    wv = tshare_mul(tshare_inverse(root), half);
    input[0] = make_K_standin();
    input[1] = zk_fr_u64(bj);
    input[2] = zk_fr_u64(pi);
    fe_to_limbs(wl, wv);
    memcpy(input + 3, wl, sizeof wl);
    fe_to_limbs(input + 6, bt.opened[pi - 1]);
    input[9] = zk_fr_u64(vid);
    fe_to_limbs(bl, bt.bit[pi - 1]);
    tfhe_drbg_init(&sd, sseed);
    for (i = 0; i < 11; i++)
      salt[i] = zk_fr_u64(tfhe_uniform(&sd));

    memset(&spec, 0, sizeof spec);
    spec.tag = MPC_ZK_GBIT;
    spec.statement_round = 3;
    spec.subject = (uint8_t)pi;

    for (pass = 0; pass < 2; pass++) {
      MpcFaultSet fs_local;
      if (pass == 1)
        zs[0] = fr_inc(&zs[0]); /* wrong z_0 opening -> r_i^2 + z_i != o_i */
      hx[1] = input[0];
      hx[4] = input[2];
      for (d = 0; d < TSHARE_PARTIES; d++) {
        hx[3] = zk_fr_u64(d + 1u);
        hx[0] = salt[d];
        hx[2] = zk_fr_u64(((uint64_t)7 << 40) | (bj << 20));
        memcpy(hx + 5, rs + 3 * d, 3 * sizeof hx[0]);
        out[d] = p2_fr(ZK_CD_TAG, hx, 8);
        hx[0] = salt[TSHARE_PARTIES + d];
        hx[2] = zk_fr_u64(((uint64_t)8 << 40) | (bj << 20));
        memcpy(hx + 5, zs + 3 * d, 3 * sizeof hx[0]);
        out[TSHARE_PARTIES + d] = p2_fr(ZK_CD_TAG, hx, 8);
      }
      hx[0] = salt[10];
      hx[2] = zk_fr_u64(((uint64_t)6 << 40) | (bj << 20) | vid);
      hx[3] = input[2];
      memcpy(hx + 4, bl, sizeof bl);
      out[10] = p2_fr(ZK_CB_TAG, hx, 7);

      wt = calloc(mw, sizeof *wt);
      check_cond(wt != NULL, "g4 gbit wt alloc");
      zk_gbit_fill(wt, rs, zs, wl, salt);
      mat.rows = 1;
      mat.cols = mw;
      mat.entry = wt;
      w.inputs = 10;
      w.input = input;
      w.matrices = 1;
      w.matrix = &mat;
      w.maps = 1;
      w.map = &map;
      w.outputs = 11;
      w.output = out;
      if (pass == 0) {
        next_lig_seed(lig_seed);
        expect_err("g4a gbit prove_send", mpczk_prove_send(&net[pi - 1], &msg, &body, 3, &spec, &w, lig_seed), MPC_OK);
        free(wt);
        rx = deliver_one(&bus, &net[0], &msg, "g4a gbit deliver");
        expect_err("g4a gbit verify PASS", mpczk_verify(&fs, &r, rx, &spec, input, 10, out, 11), MPC_OK);
      } else {
        mpcfault_set_init(&fs_local);
        expect_err("g4d gbit forced send", send_forced_proof(&net[pi - 1], &msg, &body, 3, &spec, &w), MPC_OK);
        free(wt);
        rx = deliver_one(&bus, &net[0], &msg, "g4d gbit deliver");
        expect_err("g4d gbit bad opening refused", mpczk_verify(&fs_local, &r, rx, &spec, input, 10, out, 11),
                   MPC_ERR_PROOF);
        check_cond(mpcfault_is_excluded(&fs_local, pi) && fs_local.reason[pi - 1] == MPC_ZK_FAULT_BAD_PROOF,
                   "g4d gbit bad opening excluded");
      }
      free(body);
      body = NULL;
    }
  }

  /* --- 4a4: gopen KSK (l=1, keys=0) valid PASS + wrong share opening (lig_prove_forced) --- */
  {
    static const uint8_t kseed[TFHE_SEED_BYTES] = {0x67, 0x6F, 0x6B};
    static const uint8_t sseed[TFHE_SEED_BYTES] = {0x67, 0x6F, 0x73};
    static TshareFe key[TSHARE_PARTIES * TFHE_LWE_N], bit[TFHE_LWE_N];
    static uint64_t ct[TFHE_LWE_N + 1], sl[3 * TFHE_LWE_N];
    static ZkFr input[6 + TFHE_LWE_N];
    const uint32_t l = 1, pi = 3, nin = 6 + TFHE_LWE_N, nout = TSHARE_PARTIES;
    const uint32_t mw = zk_gopen_weights(ZK_GOPEN_KSK, l, 0);
    const uint64_t bj = 7;
    uint8_t ms[TFHE_SEED_BYTES] = {0x67, 0x6F, 0x70, 0x6E};
    TfheDrbg kd, masks, party[TSHARE_PARTIES], pcopy[TSHARE_PARTIES], sd;
    TshareFe xs[TSHARE_PARTIES], plain[TSHARE_PARTIES], sh[TSHARE_PARTIES], deal[TSHARE_PARTIES], xb, a, g;
    uint64_t xl[3], nz[15], vl[3], esum, en, ix;
    ZkFr lb[3], hx[8], out[TSHARE_PARTIES], salt[TSHARE_PARTIES], *wt;
    ZkMatrix mat;
    ZkWitness w;
    MpcZkSpec spec;
    uint32_t i, d, k;
    int pass;

    tfhe_drbg_init(&kd, kseed);
    for (k = 0; k < TFHE_LWE_N; k++)
      bit[k] = tshare_from_u64(tfhe_uniform(&kd) & 1u);
    tshare_share(key, bit, TFHE_LWE_N, &kd);
    xb = tshare_from_u64(1);
    tshare_share(xs, &xb, 1, &kd);
    g = tshare_from_u64((uint64_t)1 << (64 - 4 * l));
    for (i = 0; i < TSHARE_PARTIES; i++)
      plain[i] = tshare_mul(g, xs[i]);
    tfhe_drbg_init(&masks, ms);
    for (d = 0; d < TSHARE_PARTIES; d++) {
      ms[4] = (uint8_t)(d + 1u);
      tfhe_drbg_init(&party[d], ms);
    }
    memcpy(pcopy, party, sizeof pcopy);
    tkeygen_lwe_row(ct, &esum, key, TFHE_LWE_N, plain, TFHE_LWE_NOISE, &masks, party);
    memcpy(sh, plain, sizeof sh);
    for (k = 0; k < TFHE_LWE_N; k++) {
      a = tshare_from_u64(ct[k]);
      for (i = 0; i < TSHARE_PARTIES; i++)
        sh[i] = tshare_add(sh[i], tshare_mul(a, key[i * TFHE_LWE_N + k]));
    }
    for (d = 0; d < TSHARE_PARTIES; d++) {
      tkeygen_noise(deal, &en, 1, TFHE_LWE_NOISE, TKEYGEN_DEGREE_T, &pcopy[d]);
      fe_to_limbs(lb, deal[pi - 1]);
      for (k = 0; k < 3; k++)
        nz[3 * d + k] = fr_lo64(&lb[k]);
      for (i = 0; i < TSHARE_PARTIES; i++)
        sh[i] = tshare_add(sh[i], deal[i]);
    }
    for (k = 0; k < TFHE_LWE_N; k++) {
      fe_to_limbs(lb, key[(pi - 1) * TFHE_LWE_N + k]);
      for (d = 0; d < 3; d++)
        sl[3 * k + d] = fr_lo64(&lb[d]);
    }
    fe_to_limbs(lb, xs[pi - 1]);
    for (k = 0; k < 3; k++)
      xl[k] = fr_lo64(&lb[k]);
    fe_to_limbs(input + 3, sh[pi - 1]);
    for (k = 0; k < 3; k++)
      vl[k] = fr_lo64(&input[3 + k]);
    input[0] = make_K_standin();
    input[1] = zk_fr_u64(bj);
    input[2] = zk_fr_u64(pi);
    for (k = 0; k < TFHE_LWE_N; k++)
      input[6 + k] = zk_fr_u64(ct[k]);
    tfhe_drbg_init(&sd, sseed);
    for (k = 0; k < nout; k++)
      salt[k] = zk_fr_u64(tfhe_uniform(&sd));
    ix = ((uint64_t)1 << 40) + ((uint64_t)(l - 1) << 20) + (bj << 22);
    hx[1] = input[0];
    hx[2] = zk_fr_u64(ix);
    hx[4] = input[2];
    for (d = 0; d < TSHARE_PARTIES; d++) {
      hx[0] = salt[d];
      hx[3] = zk_fr_u64(d + 1u);
      for (k = 0; k < 3; k++)
        hx[5 + k] = zk_fr_u64(nz[3 * d + k]);
      out[d] = p2_fr(ZK_CD_TAG, hx, 8);
    }

    memset(&spec, 0, sizeof spec);
    spec.tag = MPC_ZK_GOPEN;
    spec.statement_round = 4;
    spec.subject = (uint8_t)pi;
    spec.open_fam = ZK_GOPEN_KSK;
    spec.open_level = l;
    spec.open_keys = 0;

    for (pass = 0; pass < 2; pass++) {
      MpcFaultSet fs_local;
      wt = calloc(mw, sizeof *wt);
      check_cond(wt != NULL, "g4 gopen wt alloc");
      zk_gopen_fill(wt, ZK_GOPEN_KSK, l, 0, ct, sl, xl, nz, vl, salt);
      if (pass == 1)
        input[3] = fr_inc(&input[3]); /* wrong share_i opening */
      mat.rows = 1;
      mat.cols = mw;
      mat.entry = wt;
      w.inputs = nin;
      w.input = input;
      w.matrices = 1;
      w.matrix = &mat;
      w.maps = 1;
      w.map = &map;
      w.outputs = nout;
      w.output = out;
      if (pass == 0) {
        next_lig_seed(lig_seed);
        expect_err("g4a gopen prove_send", mpczk_prove_send(&net[pi - 1], &msg, &body, 4, &spec, &w, lig_seed), MPC_OK);
        free(wt);
        rx = deliver_one(&bus, &net[0], &msg, "g4a gopen deliver");
        expect_err("g4a gopen verify PASS", mpczk_verify(&fs, &r, rx, &spec, input, nin, out, nout), MPC_OK);
      } else {
        mpcfault_set_init(&fs_local);
        expect_err("g4d gopen forced send", send_forced_proof(&net[pi - 1], &msg, &body, 4, &spec, &w), MPC_OK);
        free(wt);
        rx = deliver_one(&bus, &net[0], &msg, "g4d gopen deliver");
        expect_err("g4d gopen wrong share refused", mpczk_verify(&fs_local, &r, rx, &spec, input, nin, out, nout),
                   MPC_ERR_PROOF);
        check_cond(mpcfault_is_excluded(&fs_local, pi) && fs_local.reason[pi - 1] == MPC_ZK_FAULT_BAD_PROOF,
                   "g4d gopen wrong share excluded");
      }
      free(body);
      body = NULL;
    }
  }

  /* --- 4a5 + 4b + 4d + 4f: gword64 & gword128 PASS, forged LigProof (m1/m3),
   * cross-party/cross-round substitution (m2), wrong word (lig_prove_forced) --- */
  {
    static const uint8_t dseed[TFHE_SEED_BYTES] = {0x67, 0x77, 0x6F, 0x72, 0x64};
    TfheDrbg d;
    TshareFe sec, sh[TSHARE_PARTIES];
    GwordBuilt gw;
    ZkMatrix mat;
    ZkWitness w;
    MpcFaultSet fs_local;

    tfhe_drbg_init(&d, dseed);
    sec = tshare_random(&d);
    tshare_share(sh, &sec, 1, &d);

    /* Valid gword64 (words = 1) sent by Party 1. */
    check_cond(build_gword_from_shares(&gw, 1, 5, sh, 0), "g4a gword64 build");
    mat.rows = 1;
    mat.cols = gw.mw;
    mat.entry = gw.wt;
    w.inputs = 3 * ZK_GDEAL_PARTIES;
    w.input = gw.input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = 1;
    w.output = gw.out;
    next_lig_seed(lig_seed);
    expect_err("g4a gword64 prove_send", mpczk_prove_send(&net[0], &msg, &body, 5, &gw.spec, &w, lig_seed), MPC_OK);
    gword_built_free(&gw);
    rx = deliver_one(&bus, &net[1], &msg, "g4a gword64 deliver");
    expect_err("g4a gword64 verify PASS", mpczk_verify(&fs, &r, rx, &gw.spec, gw.input, 15, gw.out, 1), MPC_OK);

    /* 4b (KILLS m1 and m3): bit-flipped LigProof with VALID binding & Ed25519 sig from Party 5. */
    {
      LigProof forged;
      uint8_t *fbytes = malloc(msg.hdr.body_len - MPC_ZK_BODY_HDR_BYTES);
      uint8_t *fbody = NULL;
      uint32_t flen = 0;
      MpcMsg fmsg;
      check_cond(fbytes != NULL, "row4b alloc forged");
      memcpy(fbytes, body + MPC_ZK_BODY_HDR_BYTES, msg.hdr.body_len - MPC_ZK_BODY_HDR_BYTES);
      fbytes[80] ^= 0x01u; /* flip 1 bit inside Ligero proof payload */
      forged.byte = fbytes;
      forged.count = msg.hdr.body_len - MPC_ZK_BODY_HDR_BYTES;
      expect_err("row4b pack forged",
                 mpczk_pack_body(&fbody, &flen, &r, 5, 5, &gw.spec, gw.input, 15, gw.out, 1, &forged), MPC_OK);
      free(fbytes);
      expect_err("row4b sign forged", mpctrans_send(&net[4], &fmsg, 5, MPC_KIND_ZK_PROOF, 0, fbody, flen), MPC_OK);
      mpcfault_set_init(&fs_local);
      expect_err("row4b forged LigProof", mpczk_verify(&fs_local, &r, &fmsg, &gw.spec, gw.input, 15, gw.out, 1),
                 MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 5) && fs_local.reason[4] == MPC_ZK_FAULT_BAD_PROOF,
                 "row4b forged LigProof exclude");
      free(fbody);

      /* Missing proof + truncated body from Party 4. */
      expect_err("row4b missing proof", mpczk_note_missing(&fs_local, &r, 4), MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 4) && fs_local.reason[3] == MPC_ZK_FAULT_BAD_PROOF,
                 "row4b missing proof exclude");
      {
        uint8_t trunc[16];
        MpcMsg tmsg;
        MpcFaultSet fs_tr;
        memset(trunc, 0, sizeof trunc);
        mpcfault_set_init(&fs_tr);
        expect_err("row4b sign trunc", mpctrans_send(&net[3], &tmsg, 5, MPC_KIND_ZK_PROOF, 0, trunc, sizeof trunc),
                   MPC_OK);
        expect_err("row4b truncated body refused", mpczk_verify(&fs_tr, &r, &tmsg, &gw.spec, gw.input, 15, gw.out, 1),
                   MPC_ERR_PROOF);
        check_cond(mpcfault_is_excluded(&fs_tr, 4), "row4b truncated body excluded");
      }
    }

    /* 4f1 (KILLS m2): Cross-party substitution of Party 1's valid gword64 body
     * re-signed under Party 2's key (same round, same public inputs/outputs, so
     * lig_verify WOULD PASS; ONLY binding detects sender=1 != sender=2!). */
    {
      MpcMsg sub_msg;
      mpcfault_set_init(&fs_local);
      expect_err("row4f sign cross-party sub",
                 mpctrans_send(&net[1], &sub_msg, 5, MPC_KIND_ZK_PROOF, 0, body, msg.hdr.body_len), MPC_OK);
      expect_err("row4f cross-party gword substitution",
                 mpczk_verify(&fs_local, &r, &sub_msg, &gw.spec, gw.input, 15, gw.out, 1), MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 2) && fs_local.reason[1] == MPC_ZK_FAULT_BAD_PROOF,
                 "row4f cross-party gword sub excluded");
    }

    /* 4f2 (also KILLS m2): Cross-round substitution of Party 1's valid gword64
     * proof re-signed in round 6 with updated wire statement_round = 6 but
     * round-5 binding digest (lig_verify WOULD PASS; ONLY binding refuses!). */
    {
      uint8_t *r6_body = malloc(msg.hdr.body_len);
      MpcMsg r6_msg;
      MpcZkSpec spec_r6 = gw.spec;
      spec_r6.statement_round = 6;
      check_cond(r6_body != NULL, "row4f2 alloc");
      memcpy(r6_body, body, msg.hdr.body_len);
      r6_body[MPC_ZK_OFF_ROUND] = 6;
      r6_body[MPC_ZK_OFF_ROUND + 1] = 0;
      r6_body[MPC_ZK_OFF_ROUND + 2] = 0;
      r6_body[MPC_ZK_OFF_ROUND + 3] = 0;
      mpcfault_set_init(&fs_local);
      expect_err("row4f2 sign cross-round",
                 mpctrans_send(&net[0], &r6_msg, 6, MPC_KIND_ZK_PROOF, 0, r6_body, msg.hdr.body_len), MPC_OK);
      expect_err("row4f2 cross-round gword substitution",
                 mpczk_verify(&fs_local, &r, &r6_msg, &spec_r6, gw.input, 15, gw.out, 1), MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 1) && fs_local.reason[0] == MPC_ZK_FAULT_BAD_PROOF,
                 "row4f2 cross-round excluded");
      free(r6_body);
    }

    /* Wrong extracted word (mismatched public output). */
    {
      ZkFr bad_out[1];
      bad_out[0] = fr_inc(&gw.out[0]);
      mpcfault_set_init(&fs_local);
      expect_err("g4d gword wrong output refused", mpczk_verify(&fs_local, &r, rx, &gw.spec, gw.input, 15, bad_out, 1),
                 MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 1), "g4d gword wrong output excluded");
    }
    free(body);
    body = NULL;

    /* Valid gword128 (words = 2). */
    check_cond(build_gword_from_shares(&gw, 2, 5, sh, 0), "g4a gword128 build");
    mat.cols = gw.mw;
    mat.entry = gw.wt;
    w.input = gw.input;
    w.outputs = 2;
    w.output = gw.out;
    next_lig_seed(lig_seed);
    expect_err("g4a gword128 prove_send", mpczk_prove_send(&net[0], &msg, &body, 5, &gw.spec, &w, lig_seed), MPC_OK);
    gword_built_free(&gw);
    rx = deliver_one(&bus, &net[1], &msg, "g4a gword128 deliver");
    expect_err("g4a gword128 verify PASS", mpczk_verify(&fs, &r, rx, &gw.spec, gw.input, 15, gw.out, 2), MPC_OK);
    free(body);
    body = NULL;

    /* gword64 false witness via lig_prove_forced (tampered share). */
    check_cond(build_gword_from_shares(&gw, 1, 5, sh, 1), "g4d gword forced build");
    mat.cols = gw.mw;
    mat.entry = gw.wt;
    w.input = gw.input;
    w.outputs = 1;
    w.output = gw.out;
    mpcfault_set_init(&fs_local);
    expect_err("g4d gword forced send", send_forced_proof(&net[4], &msg, &body, 5, &gw.spec, &w), MPC_OK);
    gword_built_free(&gw);
    expect_err("g4d gword forced refused", mpczk_verify(&fs_local, &r, &msg, &gw.spec, gw.input, 15, gw.out, 1),
               MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs_local, 5), "g4d gword forced excluded");
    free(body);
    body = NULL;
  }

  /* --- 4a6 + 4d: gflood valid PASS + wrong degree (2t) via lig_prove_forced --- */
  {
    static const uint8_t dseed[TFHE_SEED_BYTES] = {0x67, 0x66, 0x6C, 0x6F, 0x6F, 0x64};
    const uint32_t mw = zk_gflood_weights(), dealer = 2;
    const uint64_t top = 1ull << (TDEC_FLOOD_LOG - 64);
    TshareFe sh[TSHARE_PARTIES], m;
    TfheDrbg d, rr, ss;
    uint64_t u[2];
    ZkFr input[1], out[ZK_GDEAL_PARTIES], xl[3], cl[6], yl[15], hx[5], *wt;
    ZkMatrix mat;
    ZkWitness w;
    MpcZkSpec spec;
    uint32_t i;
    int pass;

    memset(&spec, 0, sizeof spec);
    spec.tag = MPC_ZK_GFLOOD;
    spec.statement_round = 6;
    spec.subject = (uint8_t)dealer;

    for (pass = 0; pass < 2; pass++) {
      MpcFaultSet fs_local;
      tfhe_drbg_init(&d, dseed);
      rr = d;
      tdec_flood(sh, &d);
      u[0] = tfhe_uniform(&rr);
      u[1] = tfhe_uniform(&rr) & ((1ull << (TDEC_FLOOD_LOG + 1 - 64)) - 1u);
      ss = rr;
      for (i = 0; i < 2; i++)
        fe_to_limbs(cl + 3 * i, tshare_random(&rr));
      m.w[2] = 0;
      if (u[1] >= top) {
        m.w[0] = u[0];
        m.w[1] = u[1] - top;
      } else {
        m.w[0] = 0 - u[0];
        m.w[1] = top - u[1] - (u[0] != 0);
        m = tshare_sub(tshare_from_u64(0), m);
      }
      fe_to_limbs(xl, m);
      if (pass == 1)
        tkeygen_deal(sh, &m, 1, TKEYGEN_DEGREE_2T, &ss); /* wrong degree 2t */
      for (i = 0; i < ZK_GDEAL_PARTIES; i++) {
        fe_to_limbs(yl + 3 * i, sh[i]);
        hx[0] = zk_fr_u64(i + 1u);
        hx[1] = zk_fr_u64(dealer);
        memcpy(hx + 2, yl + 3 * i, 3 * sizeof hx[0]);
        out[i] = p2_fr(ZK_CN_TAG, hx, 5);
      }
      input[0] = zk_fr_u64(dealer);
      wt = calloc(mw, sizeof *wt);
      check_cond(wt != NULL, "g4 gflood wt alloc");
      zk_gflood_fill(wt, u, xl, cl, yl);
      mat.rows = 1;
      mat.cols = mw;
      mat.entry = wt;
      w.inputs = 1;
      w.input = input;
      w.matrices = 1;
      w.matrix = &mat;
      w.maps = 1;
      w.map = &map;
      w.outputs = ZK_GDEAL_PARTIES;
      w.output = out;
      if (pass == 0) {
        next_lig_seed(lig_seed);
        expect_err("g4a gflood prove_send", mpczk_prove_send(&net[dealer - 1], &msg, &body, 6, &spec, &w, lig_seed),
                   MPC_OK);
        free(wt);
        rx = deliver_one(&bus, &net[0], &msg, "g4a gflood deliver");
        expect_err("g4a gflood verify PASS", mpczk_verify(&fs, &r, rx, &spec, input, 1, out, ZK_GDEAL_PARTIES),
                   MPC_OK);
      } else {
        mpcfault_set_init(&fs_local);
        expect_err("g4d gflood forced send", send_forced_proof(&net[dealer - 1], &msg, &body, 6, &spec, &w), MPC_OK);
        free(wt);
        expect_err("g4d gflood wrong degree refused",
                   mpczk_verify(&fs_local, &r, &msg, &spec, input, 1, out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
        check_cond(mpcfault_is_excluded(&fs_local, dealer) && fs_local.reason[dealer - 1] == MPC_ZK_FAULT_BAD_PROOF,
                   "g4d gflood wrong degree excluded");
      }
      free(body);
      body = NULL;
    }
  }

  /* --- 4c: gdeal NOISE out-of-range, gdeal ZERO non-zero z(0), gdeal R wrong
   * degree (via lig_prove_forced AND honest ZK_GDEAL_R bypass killing m4!) --- */
  {
    GdealBuilt gd;
    ZkMatrix mat;
    ZkWitness w;
    MpcFaultSet fs_local;

    /* 4c1: NOISE out-of-range e = 2^44 + 1 via lig_prove_forced. */
    check_cond(build_gdeal(&gd, ZK_GDEAL_NOISE, 2, 45, 5, 7, 1, 0x61), "row4c1 build");
    mat.rows = 1;
    mat.cols = gd.mw;
    mat.entry = gd.wt;
    w.inputs = 3;
    w.input = gd.input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = ZK_GDEAL_PARTIES;
    w.output = gd.out;
    mpcfault_set_init(&fs_local);
    expect_err("row4c1 noise forced send", send_forced_proof(&net[4], &msg, &body, 7, &gd.spec, &w), MPC_OK);
    gdeal_built_free(&gd);
    expect_err("row4c1 gdeal NOISE out-of-range refused",
               mpczk_verify(&fs_local, &r, &msg, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs_local, 5) && fs_local.reason[4] == MPC_ZK_FAULT_BAD_PROOF,
               "row4c1 gdeal NOISE excluded");
    free(body);
    body = NULL;

    /* 4c1b: NOISE out-of-range e = 2^44 + 1 proved honestly under ZK_GDEAL_R,
     * submitted under MPC_ZK_GDEAL_NOISE. */
    {
      ZkCircuit c_r;
      LigProof pr = {NULL, 0};
      uint8_t *b_body = NULL;
      uint32_t b_len = 0;
      check_cond(build_gdeal(&gd, ZK_GDEAL_NOISE, 2, 45, 5, 7, 5, 0x62), "row4c1b build");
      mat.cols = gd.mw;
      mat.entry = gd.wt;
      w.input = gd.input;
      w.output = gd.out;
      zk_init(&c_r, 3, gd.mw, ZK_GDEAL_PARTIES);
      zk_gdeal(&c_r, ZK_GDEAL_R, 2, 1, 0);
      check_cond(zk_check(&c_r, &w) == ZK_OK, "row4c1b R witness sat");
      next_lig_seed(lig_seed);
      check_cond(lig_prove(&c_r, &w, lig_seed, &pr) == LIG_OK, "row4c1b R lig_prove");
      zk_free(&c_r);
      gdeal_built_free(&gd);
      expect_err("row4c1b pack as NOISE",
                 mpczk_pack_body(&b_body, &b_len, &r, 7, 5, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES, &pr),
                 MPC_OK);
      lig_proof_free(&pr);
      expect_err("row4c1b sign", mpctrans_send(&net[4], &msg, 7, MPC_KIND_ZK_PROOF, 0, b_body, b_len), MPC_OK);
      mpcfault_set_init(&fs_local);
      expect_err("row4c1b gdeal NOISE R-proof bypass refused",
                 mpczk_verify(&fs_local, &r, &msg, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 5), "row4c1b excluded");
      free(b_body);
    }

    /* 4c2a: ZERO non-zero z(0) = 1 via lig_prove_forced. */
    check_cond(build_gdeal(&gd, ZK_GDEAL_ZERO, 4, 45, 5, 7, 2, 0x63), "row4c2a build");
    mat.cols = gd.mw;
    mat.entry = gd.wt;
    w.input = gd.input;
    w.output = gd.out;
    mpcfault_set_init(&fs_local);
    expect_err("row4c2a zero forced send", send_forced_proof(&net[4], &msg, &body, 7, &gd.spec, &w), MPC_OK);
    gdeal_built_free(&gd);
    expect_err("row4c2a gdeal ZERO forced refused",
               mpczk_verify(&fs_local, &r, &msg, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs_local, 5), "row4c2a excluded");
    free(body);
    body = NULL;

    /* 4c2 (KILLS m4): ZERO non-zero z(0) = 1 proved HONESTLY under ZK_GDEAL_R
     * degree 4 and submitted under MPC_ZK_GDEAL_ZERO. If verifier skips
     * ZK_GDEAL_ZERO (z(0) == 0), this invalid dealing escapes with MPC_OK! */
    {
      ZkCircuit c_r;
      LigProof pr = {NULL, 0};
      uint8_t *b_body = NULL;
      uint32_t b_len = 0;
      check_cond(build_gdeal(&gd, ZK_GDEAL_ZERO, 4, 45, 5, 7, 4, 0x64), "row4c2 build");
      mat.cols = gd.mw;
      mat.entry = gd.wt;
      w.input = gd.input;
      w.output = gd.out;
      zk_init(&c_r, 3, gd.mw, ZK_GDEAL_PARTIES);
      zk_gdeal(&c_r, ZK_GDEAL_R, 4, 1, 0);
      check_cond(zk_check(&c_r, &w) == ZK_OK, "row4c2 R degree-4 witness sat");
      next_lig_seed(lig_seed);
      check_cond(lig_prove(&c_r, &w, lig_seed, &pr) == LIG_OK, "row4c2 R degree-4 lig_prove");
      zk_free(&c_r);
      gdeal_built_free(&gd);
      expect_err("row4c2 pack as ZERO",
                 mpczk_pack_body(&b_body, &b_len, &r, 7, 5, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES, &pr),
                 MPC_OK);
      lig_proof_free(&pr);
      expect_err("row4c2 sign", mpctrans_send(&net[4], &msg, 7, MPC_KIND_ZK_PROOF, 0, b_body, b_len), MPC_OK);
      mpcfault_set_init(&fs_local);
      expect_err("row4c2 gdeal ZERO non-zero bypass",
                 mpczk_verify(&fs_local, &r, &msg, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
      check_cond(mpcfault_is_excluded(&fs_local, 5) && fs_local.reason[4] == MPC_ZK_FAULT_BAD_PROOF,
                 "row4c2 gdeal ZERO bypass excluded");
      free(b_body);
    }

    /* 4d1: gdeal R wrong degree (dealt degree 2t while claiming degree t). */
    check_cond(build_gdeal(&gd, ZK_GDEAL_R, 2, 45, 5, 7, 3, 0x65), "row4d1 build");
    mat.cols = gd.mw;
    mat.entry = gd.wt;
    w.input = gd.input;
    w.output = gd.out;
    mpcfault_set_init(&fs_local);
    expect_err("row4d1 r wrong-deg forced", send_forced_proof(&net[4], &msg, &body, 7, &gd.spec, &w), MPC_OK);
    gdeal_built_free(&gd);
    expect_err("row4d1 gdeal R wrong degree refused",
               mpczk_verify(&fs_local, &r, &msg, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs_local, 5), "row4d1 excluded");
    free(body);
    body = NULL;
  }

  printf("group4 S7 ZK proofs: ok (%u checks)\n", passes);
}

/* =========================================================================
 * Attack Group 5: End-to-end continuation and abort under 0/1/2/3 cheaters
 * ========================================================================= */
static Squash128 sq128_add(Squash128 a, Squash128 b) {
  Squash128 r;
  r.lo = a.lo + b.lo;
  r.hi = a.hi + b.hi + (r.lo < a.lo ? 1ull : 0ull);
  return r;
}

typedef struct E2eOut {
  uint8_t joint[SHA512_BYTES];
  TshareFe open_s;
  TshareFe open_v;
  uint64_t word64;
  Squash128 phase;
  unsigned decoded;
} E2eOut;

static void run_e2e_scenario(int cheaters, const E2eOut *baseline, E2eOut *out) {
  static MpcPartyNet net[TSHARE_PARTIES];
  static MpcBcastParty bp[TSHARE_PARTIES];
  static MpcBus bus;
  static MpcFaultDeal deal[TSHARE_PARTIES], mdeal[TSHARE_PARTIES];
  static TshareFe sq_secret[SQUASH_BIG_N], sq_shares[TSHARE_PARTIES * SQUASH_BIG_N];
  static Squash128 sq_mask[SQUASH_BIG_N];
  MpcRoster r;
  MpcFaultSet fs;
  TfheDrbg pdrbg[TSHARE_PARTIES], setup_drbg, mask_drbg, masks;
  uint8_t sseed[TFHE_SEED_BYTES] = {0x65, 0x32, 0x65, 0x5F, 0x30, 0x31};
  uint8_t mseed[TFHE_SEED_BYTES] = {0x65, 0x32, 0x65, 0x5F, 0x6D, 0x6B};
  uint8_t agreed_mask_commit[TSHARE_PARTIES][TSHARE_PARTIES][SHA512_BYTES];
  uint8_t z_commit[TSHARE_PARTIES][SHA512_BYTES], z_open[TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES];
  TshareFe r_shares[TSHARE_PARTIES], s_shares[TSHARE_PARTIES], w_shares[TSHARE_PARTIES];
  TshareFe z_dealer[TSHARE_PARTIES], masked[TSHARE_PARTIES], flood_noise[3 * TSHARE_PARTIES];
  TshareFe partial[TSHARE_PARTIES];
  unsigned subset[TSHARE_PARTIES], sub_n = 0;
  Squash128 inner = {0, 0}, body_ct;
  MpcMsg msg, msg_a, msg_b, *rx;
  uint8_t *zbody = NULL;
  uint8_t lig_seed[LIG_SEED_BYTES];
  uint32_t map = 0;
  unsigned i, j, k;
  int sent;
  const unsigned want_msg = 19;

  memset(out, 0, sizeof *out);
  setup_committee(&r, net, &bus, 500, 0x51);
  mpcfault_set_init(&fs);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    uint8_t ds[TFHE_SEED_BYTES];
    memset(ds, (int)(0x70u + i), sizeof ds);
    tfhe_drbg_init(&pdrbg[i], ds);
    mpcbcast_party_init(&bp[i], &net[i]);
  }

  /* Phase A: Authenticated commit-agree-reveal coin toss (identical baseline). */
  for (i = 0; i < TSHARE_PARTIES; i++)
    mpcbcast_round_begin(&bp[i], 1, MPC_KIND_TOSS_COMMIT);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    expect_err("e2e toss commit", mpcbcast_toss_commit(&bp[i], &msg, &pdrbg[i]), MPC_OK);
    expect_err("e2e post commit", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "e2e commit flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_val(&bp[i]) == 0, "e2e step_val");
    expect_err("e2e send echo", mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent), MPC_OK);
    expect_err("e2e post echo", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "e2e echo flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_relay(&bp[i], 2) == 0, "e2e step echo");
    check_cond(mpcbcast_step_relay(&bp[i], 3) == 0, "e2e step ds3");
    mpcbcast_finalize_round(&bp[i]);
    expect_err("e2e send dig", mpcbcast_send_digest(&bp[i], &msg), MPC_OK);
    expect_err("e2e post dig", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "e2e dig flush");
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check_cond(mpcbcast_step_digest(&bp[i]) == 0 && bp[i].toss_agreed, "e2e dig cert");
    expect_err("e2e reveal", mpcbcast_toss_reveal(&bp[i], &msg, 2), MPC_OK);
    expect_err("e2e post rev", mpcbus_post(&bus, &msg), MPC_OK);
  }
  check_cond(mpcbus_flush(&bus) == 0, "e2e rev flush");
  for (i = 0; i < TSHARE_PARTIES; i++)
    check_cond(mpcbcast_step_reveal(&bp[i]) == 0, "e2e step rev");
  expect_err("e2e toss finish", mpcbcast_toss_finish(&bp[0], out->joint, &masks), MPC_OK);

  /* Phase B: Pre-dealt committee shares (r degree t, z degree 2t zero, s key bit,
   * squash key + 3 honest-dealer floods) so baseline outputs are invariant to
   * later party faults & recovery. */
  tfhe_drbg_init(&setup_drbg, sseed);
  tfhe_drbg_init(&mask_drbg, mseed);
  for (j = 0; j < TSHARE_PARTIES; j++) {
    TshareFe sr = tshare_random(&setup_drbg);
    TshareFe ss = tshare_from_u64(tfhe_uniform(&setup_drbg) & 1u);
    TshareFe nil = tshare_from_u64(0);
    expect_err("e2e deal r", mpcfault_deal_slot(&deal[j], &r, 3, j + 1u, MPC_FAULT_SLOT_R, sr, TSHARE_THRESHOLD, &setup_drbg),
               MPC_OK);
    expect_err("e2e deal z",
               mpcfault_deal_slot(&deal[j], &r, 3, j + 1u, MPC_FAULT_SLOT_Z, nil, 2u * TSHARE_THRESHOLD, &setup_drbg),
               MPC_OK);
    expect_err("e2e deal s", mpcfault_deal_slot(&deal[j], &r, 3, j + 1u, MPC_FAULT_SLOT_E, ss, TSHARE_THRESHOLD, &setup_drbg),
               MPC_OK);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    r_shares[i] = tshare_from_u64(0);
    s_shares[i] = tshare_from_u64(0);
    for (j = 0; j < TSHARE_PARTIES; j++) {
      r_shares[i] = tshare_add(r_shares[i], deal[j].share[MPC_FAULT_SLOT_R][i]);
      s_shares[i] = tshare_add(s_shares[i], deal[j].share[MPC_FAULT_SLOT_E][i]);
    }
  }
  for (i = 0; i < SQUASH_BIG_N; i++) {
    uint64_t bitv = tfhe_drbg_bytes(&setup_drbg, 1) & 1u;
    sq_secret[i] = tshare_from_u64(bitv);
    sq_mask[i].lo = tfhe_uniform(&setup_drbg);
    sq_mask[i].hi = tfhe_uniform(&setup_drbg);
    if (bitv)
      inner = sq128_add(inner, sq_mask[i]);
  }
  tshare_share(sq_shares, sq_secret, SQUASH_BIG_N, &setup_drbg);
  for (j = 0; j < 3; j++)
    tdec_flood(flood_noise + j * TSHARE_PARTIES, &setup_drbg);
  body_ct = inner;
  body_ct.hi += (uint64_t)want_msg << (123u - 64u);

  /* Phase C: Inject faults according to cheaters = 0, 1, 2, or 3. */
  if (cheaters >= 1) {
    /* Cheater 1 (Party 5): submits forced invalid gdeal ZERO proof (z(0) = 1). */
    GdealBuilt gd;
    ZkMatrix mat;
    ZkWitness w;
    check_cond(build_gdeal(&gd, ZK_GDEAL_ZERO, 4, 45, 5, 4, 2, 0x81), "e2e c1 build");
    mat.rows = 1;
    mat.cols = gd.mw;
    mat.entry = gd.wt;
    w.inputs = 3;
    w.input = gd.input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = ZK_GDEAL_PARTIES;
    w.output = gd.out;
    expect_err("e2e c1 forced send", send_forced_proof(&net[4], &msg, &zbody, 4, &gd.spec, &w), MPC_OK);
    gdeal_built_free(&gd);
    rx = deliver_one(&bus, &net[0], &msg, "e2e c1 deliver");
    expect_err("e2e c1 bad ZK proof refused",
               mpczk_verify(&fs, &r, rx, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES), MPC_ERR_PROOF);
    check_cond(mpcfault_is_excluded(&fs, 5) && fs.reason[4] == MPC_ZK_FAULT_BAD_PROOF, "e2e c1 P5 excluded");
    free(zbody);
    zbody = NULL;
  }

  if (cheaters >= 2) {
    /* Cheater 2 (Party 4): equivocates in broadcast round 5 -> MpcEvidence exclusion. */
    static const uint8_t va[4] = {'e', 'q', '-', '1'};
    static const uint8_t vb[4] = {'e', 'q', '-', '2'};
    for (i = 0; i < TSHARE_PARTIES; i++)
      mpcbcast_round_begin(&bp[i], 5, MPC_KIND_VAL);
    expect_err("e2e c2 eq vA", mpcbcast_send_val(&bp[3], &msg_a, 0, va, sizeof va), MPC_OK);
    expect_err("e2e c2 eq vB", mpcbcast_send_val(&bp[3], &msg_b, 0, vb, sizeof vb), MPC_OK);
    expect_err("e2e c2 vA->P1", mpcbus_deliver(&bus, &msg_a, 1, MPC_ATTACK_NONE), MPC_OK);
    expect_err("e2e c2 vB->P2", mpcbus_deliver(&bus, &msg_b, 2, MPC_ATTACK_NONE), MPC_OK);
    expect_err("e2e c2 vB->P3", mpcbus_deliver(&bus, &msg_b, 3, MPC_ATTACK_NONE), MPC_OK);
    for (i = 0; i < 3; i++)
      check_cond(mpcbcast_step_val(&bp[i]) == 0, "e2e c2 step_val");
    for (i = 0; i < 3; i++) {
      expect_err("e2e c2 echo", mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent), MPC_OK);
      for (j = 0; j < 3; j++)
        if (j != i)
          expect_err("e2e c2 echo del", mpcbus_deliver(&bus, &msg, j + 1u, MPC_ATTACK_NONE), MPC_OK);
    }
    for (i = 0; i < 3; i++) {
      check_cond(mpcbcast_step_relay(&bp[i], 2) == 0, "e2e c2 step echo");
      check_cond(mpcbcast_step_relay(&bp[i], 3) == 0, "e2e c2 step ds3");
      mpcbcast_finalize_round(&bp[i]);
    }
    check_cond(bp[0].slot[3].status == MPC_SLOT_BOT_EQUIV && bp[0].slot[3].has_evidence, "e2e c2 P4 equiv");
    expect_err("e2e c2 exclude P4", mpcfault_evidence_exclude(&fs, &r, &bp[0].slot[3].evidence), MPC_OK);
    check_cond(mpcfault_is_excluded(&fs, 4) && fs.reason[3] == MPC_FAULT_EQUIVOCATION, "e2e c2 P4 excluded");
    check_cond(fs.mask == ((1u << 3) | (1u << 4)), "e2e c2 exact 2-bit mask 0x18");
  }

  if (cheaters >= 3) {
    /* Cheater 3 (Party 3): submits forced invalid gdeal NOISE proof -> |E|=3 > t ->
     * mpczk_verify returns MPC_ERR_QUORUM (KILLS m5!) with exact 3-bit mask 0x1C. */
    GdealBuilt gd;
    ZkMatrix mat;
    ZkWitness w;
    MpcErr qe;
    check_cond(build_gdeal(&gd, ZK_GDEAL_NOISE, 2, 45, 3, 6, 1, 0x83), "row5d build");
    mat.rows = 1;
    mat.cols = gd.mw;
    mat.entry = gd.wt;
    w.inputs = 3;
    w.input = gd.input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = ZK_GDEAL_PARTIES;
    w.output = gd.out;
    expect_err("row5d c3 forced send", send_forced_proof(&net[2], &msg, &zbody, 6, &gd.spec, &w), MPC_OK);
    gdeal_built_free(&gd);
    rx = deliver_one(&bus, &net[0], &msg, "row5d c3 deliver");
    qe = mpczk_verify(&fs, &r, rx, &gd.spec, gd.input, 3, gd.out, ZK_GDEAL_PARTIES);
    expect_err("row5d 3-cheater quorum abort", qe, MPC_ERR_QUORUM);
    check_cond(fs.mask == ((1u << 2) | (1u << 3) | (1u << 4)), "row5d exact 3-bit mask 0x1C");
    check_cond(fs.reason[2] == MPC_ZK_FAULT_BAD_PROOF && fs.reason[3] == MPC_FAULT_EQUIVOCATION &&
                   fs.reason[4] == MPC_ZK_FAULT_BAD_PROOF,
               "row5d exact 3 fault reasons");
    expect_err("row5d open_t abort", mpcfault_open_t(&out->open_s, s_shares, &fs), MPC_ERR_QUORUM);
    expect_err("row5d open_2t abort", mpcfault_open_2t(&out->open_v, r_shares, &fs), MPC_ERR_QUORUM);
    free(zbody);
    return;
  }

  /* Phase D (0, 1, or 2 cheaters): Active honest parties recover any excluded
   * party's r_k (via 1-round masked share recovery) and active dealers' z_k
   * (sum of active dealers' zero shares still has constant term 0!), then open
   * r^2, extract word64 with a real Ligero gword64 proof, open s, and run
   * threshold decryption tdec_combine! */
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (!mpcfault_is_excluded(&fs, i + 1u)) {
      TshareFe zi = tshare_from_u64(0);
      for (j = 0; j < TSHARE_PARTIES; j++)
        if (!mpcfault_is_excluded(&fs, j + 1u))
          zi = tshare_add(zi, deal[j].share[MPC_FAULT_SLOT_Z][i]);
      w_shares[i] = tshare_add(tshare_mul(r_shares[i], r_shares[i]), zi);
    } else {
      TshareFe rk, zk;
      for (j = 0; j < TSHARE_PARTIES; j++) {
        if (!mpcfault_is_excluded(&fs, j + 1u)) {
          expect_err("e2e deal mask", mpcfault_deal_mask(&mdeal[j], &r, 6u + i, j + 1u, &mask_drbg), MPC_OK);
          for (k = 0; k < TSHARE_PARTIES; k++)
            memcpy(agreed_mask_commit[j][k], mdeal[j].commit[MPC_FAULT_SLOT_MASK][k], SHA512_BYTES);
        }
        z_dealer[j] = deal[j].share[MPC_FAULT_SLOT_Z][i];
        memcpy(z_open[j], deal[j].opening[MPC_FAULT_SLOT_Z][i], MPC_FAULT_OPENING_BYTES);
        memcpy(z_commit[j], deal[j].commit[MPC_FAULT_SLOT_Z][i], SHA512_BYTES);
      }
      expect_err("e2e mask combine", mpcfault_mask_combine(masked, r_shares, mdeal, agreed_mask_commit, &r, 6u + i, &fs, i + 1u),
                 MPC_OK);
      expect_err("e2e recover r_k", mpcfault_recover_point(&rk, masked, &fs, i + 1u), MPC_OK);
      check_cond(tshare_eq(rk, r_shares[i]), "e2e recovered r_k exact");
      expect_err("e2e recover z_k",
                 mpcfault_recover_dealer_sum(&zk, i + 1u, MPC_FAULT_SLOT_Z, z_dealer, z_open, z_commit, &r, 3, &fs),
                 MPC_OK);
      w_shares[i] = tshare_add(tshare_mul(rk, rk), zk);
    }
  }

  /* Open shared key bit s, open degree-2t r^2, verify real gword64 proof! */
  expect_err("e2e open_t s", mpcfault_open_t(&out->open_s, s_shares, &fs), MPC_OK);
  expect_err("e2e open_2t r^2", mpcfault_open_2t(&out->open_v, w_shares, &fs), MPC_OK);
  out->word64 = tkeygen_word64(out->open_v);

  {
    GwordBuilt gw;
    ZkMatrix mat;
    ZkWitness w;
    check_cond(build_gword_from_shares(&gw, 1, 12, w_shares, 0), "e2e gword build");
    check_cond(fr_lo64(&gw.out[0]) == out->word64, "e2e gword matches word64");
    mat.rows = 1;
    mat.cols = gw.mw;
    mat.entry = gw.wt;
    w.inputs = 3 * ZK_GDEAL_PARTIES;
    w.input = gw.input;
    w.matrices = 1;
    w.matrix = &mat;
    w.maps = 1;
    w.map = &map;
    w.outputs = 1;
    w.output = gw.out;
    next_lig_seed(lig_seed);
    expect_err("e2e gword prove_send", mpczk_prove_send(&net[0], &msg, &zbody, 12, &gw.spec, &w, lig_seed), MPC_OK);
    gword_built_free(&gw);
    rx = deliver_one(&bus, &net[1], &msg, "e2e gword deliver");
    expect_err("e2e gword verify PASS", mpczk_verify(&fs, &r, rx, &gw.spec, gw.input, 15, gw.out, 1), MPC_OK);
    free(zbody);
    zbody = NULL;
  }

  /* Threshold decryption partial + combine over active parties. */
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (!mpcfault_is_excluded(&fs, i + 1u)) {
      check_cond(tdec_partial(&partial[sub_n], sq_shares + i * SQUASH_BIG_N, sq_mask, flood_noise, 3, i + 1u) == 1,
                 "e2e tdec partial");
      subset[sub_n++] = i + 1u;
    }
  }
  check_cond(tdec_combine(&out->phase, body_ct, partial, subset, sub_n) == 1, "e2e tdec combine");
  out->decoded = tdec_decode(out->phase);
  check_cond(out->decoded == want_msg, "e2e tdec decode == 19");

  /* Compare against 0-cheater baseline when cheaters is 1 or 2. */
  if (baseline != NULL) {
    check_cond(memcmp(out->joint, baseline->joint, SHA512_BYTES) == 0, "e2e joint matches baseline");
    check_cond(tshare_eq(out->open_s, baseline->open_s), "e2e open_s matches baseline");
    check_cond(tshare_eq(out->open_v, baseline->open_v), "e2e open_v (r^2) matches baseline");
    check_cond(out->word64 == baseline->word64, "e2e word64 matches baseline");
    check_cond(out->phase.lo == baseline->phase.lo && out->phase.hi == baseline->phase.hi,
               "e2e tdec phase matches baseline");
    check_cond(out->decoded == baseline->decoded, "e2e tdec decoded matches baseline");
  }
}

static void group5_e2e_faults(void) {
  E2eOut base, r1, r2, r3;
  run_e2e_scenario(0, NULL, &base);
  run_e2e_scenario(1, &base, &r1);
  run_e2e_scenario(2, &base, &r2);
  run_e2e_scenario(3, NULL, &r3);
  printf("group5 e2e 0/1/2/3 cheaters: ok (%u checks)\n", passes);
}

int main(void) {
  group1_transport();
  group2_bcast_toss();
  group3_fault_recovery();
  group4_zk_proofs();
  group5_e2e_faults();
  if (fails != 0) {
    printf("mpcmaltool: %u FAIL (%u passed)\n", fails, passes);
    return 1;
  }
  printf("mpcmaltool: passed (%u checks, 0 FAIL)\n", passes);
  return 0;
}
