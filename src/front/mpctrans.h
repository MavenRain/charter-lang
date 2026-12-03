/* The authenticated transport of the S8b MPC protocol (U1, Q-S8b-1,
 * Q-S8b-2): one C process, 5 isolated party states, and a simulated bus
 * (Q-S6-9). Each message has a canonical fixed header (explicit little-endian
 * bytes, no struct padding on the wire) signed with RFC 8032 Ed25519 under the
 * enact roster key of its sender. A receiver refuses a message that is not
 * for this session, epoch or receiver, that has a bad signature or body hash,
 * or that is a replay or out of order. The signatures are publicly
 * verifiable (mpctrans_verify), so U2 (echo broadcast, digest chain, coin
 * toss) and U3 (complaints, equivocation proofs) can relay them as evidence.
 * Ed25519 here is variable time (front/ed25519.h): a protocol reference, not
 * a hardened network stack. */
#ifndef LANG_MPCTRANS_H
#define LANG_MPCTRANS_H
#include <stddef.h>
#include <stdint.h>

#include "front/ed25519.h"
#include "front/tshare.h"

enum {
  MPC_DOMAIN_BYTES = 4,
  MPC_SESSION_BYTES = 32,
  /* domain 4, session 32, epoch 8, round 4, kind 2, sender 1, receiver 1,
   * seq 4, body_len 4, body_sha512 64 */
  MPC_HEADER_BYTES = 124,
  MPC_BODY_MAX = 1 << 23,
  MPC_INBOX_MAX = 64,
  MPC_SEEN_MAX = 256,
  MPC_QUEUE_MAX = 64,
  MPC_SCRATCH_BYTES = 4096
};

/* The refusal codes. MPC_OK is 0. */
typedef enum MpcErr {
  MPC_OK = 0,
  MPC_ERR_BAD_PARTY,     /* sender not 1..n, receiver not 0..n, or receiver = sender */
  MPC_ERR_BAD_SIG,       /* the header signature does not verify under the sender key */
  MPC_ERR_BAD_BODY_HASH, /* SHA-512 of the body is not body_sha512 */
  MPC_ERR_SESSION,       /* domain tag or session_id is not the roster value */
  MPC_ERR_EPOCH,         /* epoch is not the roster value */
  MPC_ERR_RECEIVER,      /* a point-to-point message for another party */
  MPC_ERR_REPLAY,        /* the slot (round, kind, sender, receiver, seq) was accepted */
  MPC_ERR_ORDER,         /* round below the current round, or seq not above the last seq */
  MPC_ERR_SIZE,          /* body_len above MPC_BODY_MAX, or a body of NULL */
  MPC_ERR_FULL,          /* the inbox, the seen slots, the queue or seq is full */
  MPC_ERR_NO_KEY,        /* a roster key that is bad or not distinct, or a seed of another key */
  MPC_ERR_SLOT,          /* different (round, kind, sender), or unexpected slot/kind */
  MPC_ERR_NO_CONFLICT,   /* evidence headers have identical payload and receiver */
  MPC_ERR_CHAIN,         /* bad Dolev-Strong chain (length, signer, signature, or wire format) */
  MPC_ERR_CERT,          /* round certificate under n - t valid signers or bad H link */
  MPC_ERR_NOT_AGREED,    /* coin-toss reveal before verified D_commit cert or unagreed commit */
  MPC_ERR_REVEAL,        /* coin-toss reveal hash mismatch or wrong H_{r_c} */
  MPC_ERR_COMMIT,        /* share or opening does not match the agreed commitment */
  MPC_ERR_DEFENSE,       /* missing or bad defense: dealer excluded */
  MPC_ERR_EXCLUDED,      /* message from or about a party in the excluded set */
  MPC_ERR_DEGREE,        /* active openings not on one degree-t polynomial or bad mask */
  MPC_ERR_QUORUM,        /* more than t parties excluded: identifiable quorum abort */
  MPC_ERR_PROOF          /* missing, malformed, unbound, or invalid Ligero ZK proof */
} MpcErr;

/* The enact committee (kappaMembers order; party i has key pk[i - 1]).
 * n = TSHARE_PARTIES and t = TSHARE_THRESHOLD. */
typedef struct MpcRoster {
  uint8_t session_id[MPC_SESSION_BYTES];
  uint64_t epoch;
  unsigned n;
  unsigned t;
  uint8_t pk[TSHARE_PARTIES][ED25519_KEY_BYTES];
} MpcRoster;

/* receiver 0 = broadcast to all parties except the sender. */
typedef struct MpcMsgHeader {
  uint8_t domain[MPC_DOMAIN_BYTES];
  uint8_t session_id[MPC_SESSION_BYTES];
  uint64_t epoch;
  uint32_t round;
  uint16_t kind;
  uint8_t sender;
  uint8_t receiver;
  uint32_t seq;
  uint32_t body_len;
  uint8_t body_sha512[64];
} MpcMsgHeader;

/* SIG signs the MPC_HEADER_BYTES canonical bytes of HDR. BODY is a slice of
 * hdr.body_len bytes that the caller owns: it must stay alive while the
 * message is in a queue or an inbox. */
typedef struct MpcMsg {
  MpcMsgHeader hdr;
  uint8_t sig[ED25519_SIG_BYTES];
  const uint8_t *body;
} MpcMsg;

/* One accepted slot of the replay tracker. */
typedef struct MpcSlot {
  uint32_t round;
  uint32_t seq;
  uint16_t kind;
  uint8_t sender;
  uint8_t receiver;
} MpcSlot;

/* The state of one party. Only the functions below with this party as
 * argument read it; no party and no bus reads the seed of another party. */
typedef struct MpcPartyNet {
  unsigned id;
  uint8_t seed[ED25519_KEY_BYTES];
  uint8_t pk[ED25519_KEY_BYTES];
  MpcRoster roster;
  uint32_t round;
  uint32_t send_seq;
  uint32_t last_seq[TSHARE_PARTIES];
  MpcSlot seen[MPC_SEEN_MAX];
  unsigned seen_count;
  MpcMsg inbox[MPC_INBOX_MAX];
  unsigned inbox_count;
} MpcPartyNet;

/* The canonical header bytes: the fields in the order of MpcMsgHeader,
 * integers little-endian. */
void mpctrans_header_bytes(uint8_t out[MPC_HEADER_BYTES], const MpcMsgHeader *h);

/* MPC_OK when n = 5, t = 2 and the 5 keys pass ed25519_key_ok and are
 * distinct. */
MpcErr mpctrans_roster_check(const MpcRoster *r);

/* Sets up party ID (1..n) of the roster R with its SEED. MPC_ERR_NO_KEY when
 * the key of SEED is not pk[ID - 1]. On a refusal P is all 0. */
MpcErr mpctrans_party_init(MpcPartyNet *p, const MpcRoster *r, unsigned id, const uint8_t seed[ED25519_KEY_BYTES]);

/* Writes to OUT the message of the LEN bytes BODY from P to RECEIVER (0 =
 * broadcast) at ROUND with KIND and the next seq of P, and signs it. */
MpcErr mpctrans_send(MpcPartyNet *p, MpcMsg *out, uint32_t round, uint16_t kind, unsigned receiver,
                     const uint8_t *body, uint32_t len);

/* The checks that need no party state: party ids, size, domain, session,
 * epoch, signature and body hash, in that order. */
MpcErr mpctrans_verify(const MpcRoster *r, const MpcMsg *m);

/* Stateless header-only check (for evidence with no body): party ids,
 * body_len bound, domain, session, epoch, and Ed25519 signature over the
 * canonical 124-byte header. */
MpcErr mpctrans_verify_header(const MpcRoster *r, const MpcMsgHeader *h, const uint8_t sig[ED25519_SIG_BYTES]);

/* Party P receives M: the checks of mpctrans_verify, the receiver check
 * before the signature, then the replay and order checks. On MPC_OK M is
 * copied to the inbox. */
MpcErr mpctrans_recv(MpcPartyNet *p, const MpcMsg *m);

/* Sets the current round of P to ROUND (no step back) and drops the seen
 * slots below it (the order check refuses those rounds). */
void mpctrans_advance(MpcPartyNet *p, uint32_t round);

/* The adversarial hooks of mpcbus_deliver, applied to a copy of the message.
 * Replay, reorder, wrong receiver and cross-session or cross-epoch replay are
 * the order and the target of the deliveries. */
typedef enum MpcAttack {
  MPC_ATTACK_NONE,
  MPC_ATTACK_HEADER,       /* flip bit 0 of kind */
  MPC_ATTACK_BODY,         /* flip bit 0 of body byte 0 (a copy in the scratch) */
  MPC_ATTACK_SIG,          /* flip bit 0 of sig byte 32 */
  MPC_ATTACK_FORGE_SENDER, /* claim the sender before the true one (2 -> 1, 1 -> 5) */
  MPC_ATTACK_SESSION,      /* rewrite session_id to the session of the receiver */
  MPC_ATTACK_EPOCH,        /* rewrite epoch to the epoch of the receiver */
  MPC_ATTACK_DROP          /* do not deliver */
} MpcAttack;

/* The simulated bus: pointers to the 5 parties and a FIFO queue. It reads
 * only the public roster of a receiver. */
typedef struct MpcBus {
  MpcPartyNet *party[TSHARE_PARTIES];
  MpcMsg queue[MPC_QUEUE_MAX];
  unsigned count;
  uint8_t scratch[MPC_SCRATCH_BYTES];
} MpcBus;

void mpcbus_init(MpcBus *b, MpcPartyNet *const party[TSHARE_PARTIES]);

/* Adds M to the queue (MPC_ERR_FULL when full). */
MpcErr mpcbus_post(MpcBus *b, const MpcMsg *m);

/* Delivers M to party TO with ATTACK. MPC_OK for MPC_ATTACK_DROP. */
MpcErr mpcbus_deliver(MpcBus *b, const MpcMsg *m, unsigned to, MpcAttack attack);

/* Delivers the queue in order (a broadcast to each party except its sender)
 * and empties it. Returns the number of refusals. */
unsigned mpcbus_flush(MpcBus *b);
#endif
