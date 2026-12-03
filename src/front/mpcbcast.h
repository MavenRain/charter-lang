/* Signed echo / bounded Dolev-Strong (t + 1 = 3)-round broadcast, per-round
 * signed commitment digest chain (D_r, H_r), self-verifying equivocation
 * evidence (MpcEvidence), and commit-agree-reveal coin toss (S8b U2, Q-S8b-3,
 * D431). Layered on front/mpctrans.h without reading another party's state. */
#ifndef LANG_MPCBCAST_H
#define LANG_MPCBCAST_H
#include <stddef.h>
#include <stdint.h>

#include "front/mpctrans.h"
#include "front/sha512.h"
#include "front/tkeygen.h"

enum {
  /* Protocol message kinds (0x01xx, disjoint from U1 transport tests). */
  MPC_KIND_VAL = 0x0101,
  MPC_KIND_ECHO = 0x0102,
  MPC_KIND_DS_RELAY = 0x0103,
  MPC_KIND_ROUND_DIGEST = 0x0104,
  MPC_KIND_TOSS_COMMIT = 0x0105,
  MPC_KIND_TOSS_REVEAL = 0x0106,
  MPC_KIND_EVIDENCE = 0x0107,

  MPC_BCAST_QUORUM = TSHARE_PARTIES - TSHARE_THRESHOLD, /* n - t = 3 */
  MPC_BCAST_DS_ROUNDS = TSHARE_THRESHOLD + 1,           /* t + 1 = 3 */
  MPC_BCAST_VAL_MAX = 256,
  MPC_BCAST_SLOT_CAP = 2,
  MPC_BCAST_CACHE_MAX = 64,
  MPC_BCAST_ARENA_BYTES = 16384,

  /* Canonical wire sizes. */
  MPC_DS_TUPLE_BYTES = 4 + MPC_SESSION_BYTES + 8 + 4 + 2 + 1 + SHA512_BYTES,              /* 115 */
  MPC_ROUND_CERT_TUPLE_BYTES = 4 + MPC_SESSION_BYTES + 8 + 4 + SHA512_BYTES + SHA512_BYTES, /* 176 */
  MPC_ROUND_DIGEST_BODY_BYTES = 4 + SHA512_BYTES + SHA512_BYTES + ED25519_SIG_BYTES,       /* 196 */
  MPC_TOSS_REVEAL_BODY_BYTES = 4 + TKEYGEN_SEED_BYTES + SHA512_BYTES,                      /* 132 */
  MPC_EVIDENCE_BODY_BYTES = 2 * (MPC_HEADER_BYTES + ED25519_SIG_BYTES)                     /* 376 */
};

/* Per-slot broadcast decision after sub-round t + 1 = 3. */
typedef enum MpcSlotStatus {
  MPC_SLOT_DECIDED = 0,
  MPC_SLOT_BOT_MISSING = 1,
  MPC_SLOT_BOT_EQUIV = 2
} MpcSlotStatus;

/* Self-verifying equivocation proof: two signed headers for the same
 * (round, kind, sender) with conflicting payload (or conflicting receiver on
 * a broadcast slot kind). Reused unchanged by U3. */
typedef struct MpcEvidence {
  MpcMsgHeader hdr_a;
  uint8_t sig_a[ED25519_SIG_BYTES];
  MpcMsgHeader hdr_b;
  uint8_t sig_b[ED25519_SIG_BYTES];
} MpcEvidence;

/* One link in a Dolev-Strong CMDS signature chain. */
typedef struct MpcDsLink {
  uint8_t signer;
  uint8_t sig[ED25519_SIG_BYTES];
} MpcDsLink;

/* One extracted value for a broadcast slot (at most 2 kept per slot). */
typedef struct MpcDsItem {
  uint16_t kind;
  uint8_t orig_sender;
  uint16_t val_len;
  uint8_t val[MPC_BCAST_VAL_MAX];
  uint8_t val_sha512[SHA512_BYTES];
  uint8_t chain_len;
  MpcDsLink chain[MPC_BCAST_DS_ROUNDS];
  MpcMsgHeader orig_hdr;
  uint8_t orig_sig[ED25519_SIG_BYTES];
  uint8_t relayed;
  uint8_t echo_mask;
} MpcDsItem;

/* Broadcast state and outcome for one sender slot (orig_sender = index + 1). */
typedef struct MpcBcastSlot {
  unsigned count;
  MpcDsItem item[MPC_BCAST_SLOT_CAP];
  MpcSlotStatus status;
  uint8_t hash[SHA512_BYTES];
  uint8_t blamed;
  uint8_t has_evidence;
  MpcEvidence evidence;
} MpcBcastSlot;

/* Per-round commitment certificate: >= n - t = 3 distinct valid CMPR
 * signatures over (session_id, epoch, round, D, H). */
typedef struct MpcRoundCert {
  uint32_t round;
  uint8_t D[SHA512_BYTES];
  uint8_t H[SHA512_BYTES];
  unsigned count;
  uint8_t signer[TSHARE_PARTIES];
  uint8_t sig[TSHARE_PARTIES][ED25519_SIG_BYTES];
} MpcRoundCert;

/* Cached verified CMDS signature link for one party and round. */
typedef struct MpcDsCacheEntry {
  uint32_t round;
  uint16_t kind;
  uint8_t orig_sender;
  uint8_t signer;
  uint8_t val_sha512[SHA512_BYTES];
  uint8_t sig[ED25519_SIG_BYTES];
} MpcDsCacheEntry;

/* Per-party broadcast, digest chain, and coin-toss state. */
typedef struct MpcBcastParty {
  MpcPartyNet *net;
  uint32_t round;
  uint16_t slot_kind;
  unsigned subround; /* 0 = idle, 1 = VAL, 2 = ECHO, 3 = DS_RELAY, 4 = FINALIZED */
  uint8_t H_prev[SHA512_BYTES];
  uint8_t D[SHA512_BYTES];
  uint8_t H[SHA512_BYTES];
  MpcBcastSlot slot[TSHARE_PARTIES];
  MpcRoundCert cert;
  uint8_t has_cert;

  MpcDsCacheEntry cache[MPC_BCAST_CACHE_MAX];
  unsigned cache_count;
  unsigned cache_next;

  /* Commit-agree-reveal coin toss state. */
  uint8_t toss_drawn;
  uint8_t toss_own_seed[TKEYGEN_SEED_BYTES];
  uint8_t toss_own_commit[SHA512_BYTES];
  uint8_t toss_agreed;
  uint32_t toss_commit_round;
  uint8_t toss_commit_D[SHA512_BYTES];
  uint8_t toss_commit_H[SHA512_BYTES];
  MpcRoundCert toss_commit_cert;
  uint8_t toss_commit_ok[TSHARE_PARTIES];
  uint8_t toss_commit[TSHARE_PARTIES][SHA512_BYTES];
  uint8_t toss_reveal_ok[TSHARE_PARTIES];
  uint8_t toss_seed[TSHARE_PARTIES][TKEYGEN_SEED_BYTES];
  uint8_t toss_blamed[TSHARE_PARTIES];

  uint8_t out[MPC_BCAST_ARENA_BYTES];
  size_t out_used;
} MpcBcastParty;

/* 1 when KIND is a broadcast slot kind (MPC_KIND_VAL or MPC_KIND_TOSS_COMMIT). */
int mpcbcast_is_slot_kind(uint16_t kind);

/* H_0 = SHA-512("CMPH" || session_id || le64(epoch)). */
void mpcbcast_H0(uint8_t out[SHA512_BYTES], const MpcRoster *r);

/* H_r = SHA-512("CMPH" || H_prev || D_r). */
void mpcbcast_H_step(uint8_t out[SHA512_BYTES], const uint8_t H_prev[SHA512_BYTES], const uint8_t D[SHA512_BYTES]);

/* Stateless verification of equivocation evidence EV under roster R.
 * Only VAL, TOSS_COMMIT and DEAL_COMMIT have one value per sender and round.
 * Both headers must verify under R and conflict on the same slot's payload
 * or, for VAL and TOSS_COMMIT, receiver. */
MpcErr mpcbcast_evidence_verify(const MpcRoster *r, const MpcEvidence *ev);

void mpcbcast_evidence_encode(uint8_t out[MPC_EVIDENCE_BODY_BYTES], const MpcEvidence *ev);
MpcErr mpcbcast_evidence_decode(MpcEvidence *ev, const uint8_t *in, size_t len);

/* Stateless verification of a round certificate CERT chained from H_PREV:
 * count >= 3, distinct signers in 1..5, H == SHA-512("CMPH" || H_prev || D),
 * and every CMPR signature valid under R. */
MpcErr mpcbcast_cert_verify(const MpcRoster *r, const MpcRoundCert *cert, const uint8_t H_prev[SHA512_BYTES]);

/* Initializes party broadcast state on top of NET (H = H_0). */
void mpcbcast_party_init(MpcBcastParty *p, MpcPartyNet *net);

/* Starts broadcast round ROUND for SLOT_KIND (VAL or TOSS_COMMIT), chaining
 * H_prev from the current H and advancing NET to ROUND. */
void mpcbcast_round_begin(MpcBcastParty *p, uint32_t round, uint16_t slot_kind);

/* Resets the outgoing message body arena. */
void mpcbcast_arena_reset(MpcBcastParty *p);

/* Sub-round 1: signs CMDS tuple and wraps VAL (1..MPC_BCAST_VAL_MAX bytes) in
 * a transport message to RECEIVER (0 = broadcast for honest parties). */
MpcErr mpcbcast_send_val(MpcBcastParty *p, MpcMsg *out, unsigned receiver, const uint8_t *val, size_t val_len);

/* Processes all sub-round 1 messages in p->net->inbox, drains the inbox,
 * and moves p->subround to 2. Returns the number of refused messages. */
unsigned mpcbcast_step_val(MpcBcastParty *p);

/* Sub-round 2 (ECHO) or 3 (DS_RELAY): batches all newly extracted items whose
 * chain length is SUBROUND - 1, appending this party's CMDS signature. Sets
 * *SENT to 0 when there is nothing to relay (clean sub-round 3). */
MpcErr mpcbcast_send_relay(MpcBcastParty *p, MpcMsg *out, unsigned subround, unsigned receiver, int *sent);

/* Processes all SUBROUND messages in p->net->inbox, drains the inbox, and
 * moves p->subround to SUBROUND + 1. A batch applies only after every chain
 * of length SUBROUND verifies. Returns the number of refused messages. */
unsigned mpcbcast_step_relay(MpcBcastParty *p, unsigned subround);

/* Decides each slot (1 hash = DECIDED, 0 = BOT_MISSING, >= 2 = BOT_EQUIV) and
 * computes (D_r, H_r). */
void mpcbcast_finalize_round(MpcBcastParty *p);

/* Signs (round, D_r, H_r) with CMPR, records own signature in p->cert, and
 * emits a broadcast MPC_KIND_ROUND_DIGEST message. */
MpcErr mpcbcast_send_digest(MpcBcastParty *p, MpcMsg *out);

/* Processes MPC_KIND_ROUND_DIGEST messages in p->net->inbox and drains it.
 * Three distinct valid CMPR signatures certify the round and lock an agreed
 * toss commitment. Returns the number of refused messages. */
unsigned mpcbcast_step_digest(MpcBcastParty *p);

/* Verifies an external round certificate CERT against H_prev and (round, D, H)
 * and installs it into P. */
MpcErr mpcbcast_set_cert(MpcBcastParty *p, const MpcRoundCert *cert);

/* Coin toss commit: draws a 64-byte seed via tkeygen_toss_draw and emits one
 * broadcast TOSS_COMMIT per party and round. A refused send preserves DRBG. */
MpcErr mpcbcast_toss_commit(MpcBcastParty *p, MpcMsg *out, TfheDrbg *drbg);

/* Coin toss reveal (sender side): refuses with MPC_ERR_NOT_AGREED unless P
 * holds a verified D_commit certificate. Emits le32(id) || seed || H_{r_c}. */
MpcErr mpcbcast_toss_reveal(MpcBcastParty *p, MpcMsg *out, uint32_t reveal_round);

/* Checks an authenticated broadcast reveal against the certified commitment.
 * Returns MPC_ERR_NOT_AGREED if the certificate or sender's commitment is
 * missing. An authenticated invalid opening blames the sender. */
MpcErr mpcbcast_recv_reveal(MpcBcastParty *p, const MpcMsg *m);

/* Processes MPC_KIND_TOSS_REVEAL messages in p->net->inbox and drains it.
 * Returns the number of refused messages. */
unsigned mpcbcast_step_reveal(MpcBcastParty *p);

/* Combines all 5 verified reveals via S6b tkeygen_toss_joint if no sender
 * was blamed during the reveal. */
MpcErr mpcbcast_toss_finish(const MpcBcastParty *p, uint8_t joint[SHA512_BYTES], TfheDrbg *masks);
#endif
