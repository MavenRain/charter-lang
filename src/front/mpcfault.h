/* Complaint-and-reveal, equivocation exclusion, masked degree-2t share
 * recovery, and quorum abort for the S8b MPC protocol (U3, Q-S8b-4, Q-S8b-7,
 * Q-S8b-8, D435). Layered on front/mpctrans.h, front/mpcbcast.h, and
 * front/tshare.h without modifying U1/U2 structs or rows. */
#ifndef LANG_MPCFAULT_H
#define LANG_MPCFAULT_H
#include <stddef.h>
#include <stdint.h>

#include "front/mpcbcast.h"
#include "front/mpctrans.h"
#include "front/sha512.h"
#include "front/tfhe.h"
#include "front/tshare.h"

enum {
  /* Protocol message kinds (0x02xx, disjoint from U1 1..4 and U2 0x01xx). */
  MPC_KIND_DEAL_COMMIT = 0x0201,
  MPC_KIND_SHARE = 0x0202,
  MPC_KIND_COMPLAINT = 0x0203,
  MPC_KIND_DEFENSE = 0x0204,
  MPC_KIND_MASK_DEAL = 0x0205,
  MPC_KIND_MASK_OPEN = 0x0206,
  MPC_KIND_DEALER_OPEN = 0x0207,
  MPC_KIND_OPEN_SHARE = 0x0208,

  /* Per-dealer commitment slots. */
  MPC_FAULT_SLOT_R = 0,    /* degree-t sharing r */
  MPC_FAULT_SLOT_Z = 1,    /* degree-2t zero sharing z (z(0) = 0) */
  MPC_FAULT_SLOT_E = 2,    /* degree-2t dealer noise e (API only in U3) */
  MPC_FAULT_SLOT_MASK = 3, /* degree-(t - 1) mask factor g for recovery */
  MPC_FAULT_SLOTS = 4,

  /* Wire and commitment sizes. */
  MPC_FAULT_OPENING_BYTES = 32,
  /* "CHFC"(4) || session_id(32) || epoch(8) || round(4) || dealer(1) ||
   * recipient(1) || slot(2) || share(24) || opening(32) = 108 bytes */
  MPC_FAULT_COMMIT_INPUT_BYTES = 4 + MPC_SESSION_BYTES + 8 + 4 + 1 + 1 + 2 + TSHARE_BYTES + MPC_FAULT_OPENING_BYTES,
  /* le32 deal_round || u8 dealer || u8 victim || le16 slot = 8 bytes */
  MPC_FAULT_COMPLAINT_BODY_BYTES = 8,
  /* complaint header (8) || share(24) || opening(32) = 64 bytes */
  MPC_FAULT_DEFENSE_BODY_BYTES = 8 + TSHARE_BYTES + MPC_FAULT_OPENING_BYTES
};

/* Why a party was added to the excluded set E. */
typedef enum MpcFaultReason {
  MPC_FAULT_NONE = 0,
  MPC_FAULT_NO_DEFENSE = 1,
  MPC_FAULT_BAD_DEFENSE = 2,
  MPC_FAULT_EQUIVOCATION = 3,
  MPC_FAULT_BAD_OPEN = 4
} MpcFaultReason;

/* One dealer's shares, random openings, and SHA-512 commitments across all
 * 4 slots and 5 recipients. */
typedef struct MpcFaultDeal {
  TshareFe share[MPC_FAULT_SLOTS][TSHARE_PARTIES];
  uint8_t opening[MPC_FAULT_SLOTS][TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES];
  uint8_t commit[MPC_FAULT_SLOTS][TSHARE_PARTIES][SHA512_BYTES];
} MpcFaultDeal;

/* Tracked excluded set E (5-bit mask, bit i - 1 = party i), false-complainer
 * blame mask, per-party exclusion reason, and retained equivocation proof. */
typedef struct MpcFaultSet {
  uint8_t mask;
  uint8_t blamed;
  uint8_t reason[TSHARE_PARTIES];
  uint8_t has_evidence[TSHARE_PARTIES];
  MpcEvidence evidence[TSHARE_PARTIES];
} MpcFaultSet;

/* Decodes 24 little-endian bytes to a canonical F_p element (< p). Returns 1
 * on success, 0 if non-canonical. */
int mpcfault_fe_decode(TshareFe *out, const uint8_t in[TSHARE_BYTES]);

/* C = SHA-512("CHFC" || session_id || le64(epoch) || le32(round) ||
 * u8(dealer) || u8(recipient) || le16(slot) || share[24] || opening[32]). */
void mpcfault_share_commit(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t round, unsigned dealer,
                           unsigned recipient, uint16_t slot, TshareFe share,
                           const uint8_t opening[MPC_FAULT_OPENING_BYTES]);

/* Verifies (share, opening) against EXPECTED for (round, dealer, recipient,
 * slot). Returns MPC_OK, MPC_ERR_BAD_PARTY, MPC_ERR_SLOT, or MPC_ERR_COMMIT. */
MpcErr mpcfault_share_verify(const MpcRoster *r, uint32_t round, unsigned dealer, unsigned recipient, uint16_t slot,
                             TshareFe share, const uint8_t opening[MPC_FAULT_OPENING_BYTES],
                             const uint8_t expected[SHA512_BYTES]);

/* SHA-512 digest of one dealer's 4x5 commit table ("CHFT" || session_id ||
 * le64(epoch) || le32(round) || u8(dealer) || commit[0..3][0..4]), suitable
 * as the 64-byte VAL of a U2 broadcast slot. */
void mpcfault_commit_digest(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t round, unsigned dealer,
                            const uint8_t commit[MPC_FAULT_SLOTS][TSHARE_PARTIES][SHA512_BYTES]);

/* Deals SECRET in SLOT with a polynomial of degree DEGREE (0..2t) from DRBG,
 * populating DEAL->share[slot], DEAL->opening[slot], and DEAL->commit[slot]. */
MpcErr mpcfault_deal_slot(MpcFaultDeal *deal, const MpcRoster *r, uint32_t round, unsigned dealer, uint16_t slot,
                          TshareFe secret, unsigned degree, TfheDrbg *drbg);

/* Deals a random degree-(t - 1) mask factor g_j in MPC_FAULT_SLOT_MASK. */
MpcErr mpcfault_deal_mask(MpcFaultDeal *deal, const MpcRoster *r, uint32_t round, unsigned dealer, TfheDrbg *drbg);

/* Initializes an empty excluded set. */
void mpcfault_set_init(MpcFaultSet *fs);

/* 1 when PARTY (1..5) is in FS->mask, else 0. */
int mpcfault_is_excluded(const MpcFaultSet *fs, unsigned party);

/* Number of excluded parties in FS->mask (0..5). */
unsigned mpcfault_excluded_count(const MpcFaultSet *fs);

/* MPC_ERR_QUORUM when |E| > T, else MPC_OK. */
MpcErr mpcfault_quorum(const MpcFaultSet *fs, unsigned t);

/* Verifies EV via mpcbcast_evidence_verify(R, EV); on MPC_OK excludes
 * ev->hdr_a.sender with reason MPC_FAULT_EQUIVOCATION and retains EV. On
 * refusal returns that MpcErr without modifying FS. */
MpcErr mpcfault_evidence_exclude(MpcFaultSet *fs, const MpcRoster *r, const MpcEvidence *ev);

/* Signs a broadcast COMPLAINT (receiver 0) naming DEALER for (deal_round, slot).
 * Caller owns BODY for the lifetime of OUT. */
MpcErr mpcfault_send_complaint(MpcPartyNet *victim_net, MpcMsg *out, uint8_t body[MPC_FAULT_COMPLAINT_BODY_BYTES],
                               uint32_t msg_round, uint32_t deal_round, unsigned dealer, uint16_t slot);

/* Signs a broadcast DEFENSE (receiver 0) opening VICTIM's share for
 * (deal_round, slot). Caller owns BODY for the lifetime of OUT. */
MpcErr mpcfault_send_defense(MpcPartyNet *dealer_net, MpcMsg *out, uint8_t body[MPC_FAULT_DEFENSE_BODY_BYTES],
                             uint32_t msg_round, uint32_t deal_round, unsigned victim, uint16_t slot, TshareFe share,
                             const uint8_t opening[MPC_FAULT_OPENING_BYTES]);

/* Judges a signed COMPLAINT against the agreed table for DEAL_ROUND and
 * DEALER, with an optional signed DEFENSE (NULL after the defense deadline):
 * - Bad authentication or unrelated messages leave FS unchanged.
 * - A missing defense or an invalid opening signed by the named dealer
 *   excludes that dealer with NO_DEFENSE/BAD_DEFENSE and returns MPC_ERR_DEFENSE.
 * - Verified defense: dealer is NOT excluded, victim is marked in FS->blamed,
 *   *ADOPTED (if non-NULL) receives the verified share, returns MPC_OK. */
MpcErr mpcfault_judge(MpcFaultSet *fs, const MpcRoster *r,
                      const uint8_t dealer_commit[MPC_FAULT_SLOTS][TSHARE_PARTIES][SHA512_BYTES],
                      uint32_t deal_round, unsigned dealer,
                      const MpcMsg *complaint, const MpcMsg *defense, TshareFe *adopted);

/* Evaluates at X the unique polynomial of degree < M through (XS[i], YS[i]). */
MpcErr mpcfault_interp(TshareFe *out, const unsigned *xs, const TshareFe *ys, unsigned m, unsigned x);

/* u_j(i) = (i - k) * g_j(i) in F_p, vanishing at x = k by construction. */
TshareFe mpcfault_mask_point(unsigned i, unsigned k, TshareFe g_ji);

/* Dealer self-check: verifies U[0..4] lie on one degree-t polynomial with
 * U(k) = 0. Returns MPC_OK or MPC_ERR_DEGREE. */
MpcErr mpcfault_mask_check(const TshareFe u[TSHARE_PARTIES], unsigned k);

/* Forms masked[i - 1] = r_shares[i - 1] + sum_{j active} (i - k) * g_j(i)
 * for each active party i, checking each active dealer j's MASK share against
 * agreed_commit[j - 1][i - 1] and verifying each g_j has degree below t.
 * Calls mpcfault_quorum(FS, t) first. Leaves MASKED unchanged on failure. */
MpcErr mpcfault_mask_combine(TshareFe masked[TSHARE_PARTIES], const TshareFe r_shares[TSHARE_PARTIES],
                             const MpcFaultDeal mask_deals[TSHARE_PARTIES],
                             const uint8_t agreed_commit[TSHARE_PARTIES][TSHARE_PARTIES][SHA512_BYTES],
                             const MpcRoster *r, uint32_t mask_round, const MpcFaultSet *fs, unsigned k);

/* Recovers f(k) for an excluded party k from active parties' masked shares.
 * Calls mpcfault_quorum(FS, t) first; interpolates at x = k from the first
 * t + 1 active points and checks every remaining active point lies on the
 * same degree-t polynomial (MPC_ERR_DEGREE). */
MpcErr mpcfault_recover_point(TshareFe *out, const TshareFe masked[TSHARE_PARTIES], const MpcFaultSet *fs,
                              unsigned k);

/* Sums active dealers' opened shares for (SLOT, K), verifying each active
 * dealer j against agreed dealer_commit[j - 1] (MPC_ERR_COMMIT on mismatch)
 * and omitting excluded dealers. Calls mpcfault_quorum(FS, t) first. */
MpcErr mpcfault_recover_dealer_sum(TshareFe *out, unsigned k, uint16_t slot,
                                   const TshareFe dealer_share[TSHARE_PARTIES],
                                   const uint8_t dealer_opening[TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES],
                                   const uint8_t dealer_commit[TSHARE_PARTIES][SHA512_BYTES], const MpcRoster *r,
                                   uint32_t deal_round, const MpcFaultSet *fs);

/* Degree-t opening at x = 0 from active parties in S[0..4]. Calls
 * mpcfault_quorum(FS, t) first; interpolates from the first t + 1 active
 * points and verifies all remaining active points lie on the same degree-t
 * polynomial (MPC_ERR_DEGREE). */
MpcErr mpcfault_open_t(TshareFe *out, const TshareFe s[TSHARE_PARTIES], const MpcFaultSet *fs);

/* Degree-2t opening at x = 0 from all 5 points W[0..4] (5-point Lagrange).
 * When FS is non-NULL, calls mpcfault_quorum(FS, t) first. */
MpcErr mpcfault_open_2t(TshareFe *out, const TshareFe w[TSHARE_PARTIES], const MpcFaultSet *fs);
#endif
