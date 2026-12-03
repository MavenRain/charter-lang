/* S7 Ligero ZK proof protocol verifier hook for the S8b malicious-security MPC
 * protocol (U4, Q-S8b-4, Q-S8b-5, Q-S8b-7, Q-S8b-8, D439). Attaches real S7
 * Ligero proofs (lig_prove / lig_verify) over authenticated MpcMsg transport
 * (MPC_KIND_ZK_PROOF = 0x0301) for all 6 S7 MPC statement families (gtoss,
 * gdeal NOISE/R/ZERO, gbit, gopen, gword, gflood), binds each proof's public
 * inputs and outputs to (session_id, epoch, round, sender, tag,
 * statement_round, subject), and hooks verification failures into MpcFaultSet
 * with identifiable quorum abort when |E| > t = 2. */
#ifndef LANG_MPCZK_H
#define LANG_MPCZK_H
#include <stddef.h>
#include <stdint.h>

#include "front/lig.h"
#include "front/mpcfault.h"
#include "front/mpctrans.h"
#include "front/sha512.h"
#include "front/zk.h"

enum {
  /* Protocol message kind (0x03xx, disjoint from U1 1..4, U2 0x01xx, U3 0x02xx). */
  MPC_KIND_ZK_PROOF = 0x0301,

  /* Exclusion reason stored in MpcFaultSet.reason[] (uint8_t) on missing,
   * malformed, unbound, or invalid ZK proof (D439a). */
  MPC_ZK_FAULT_BAD_PROOF = 5,

  /* Canonical wire header of an MPC_KIND_ZK_PROOF body:
   * le16 tag (2) || le32 statement_round (4) || u8 subject (1) ||
   * binding[64] (64) || le32 proof_len (4) = 75 bytes, followed by proof_len
   * raw Ligero proof bytes. */
  MPC_ZK_OFF_TAG = 0,
  MPC_ZK_OFF_ROUND = 2,
  MPC_ZK_OFF_SUBJECT = 6,
  MPC_ZK_OFF_BINDING = 7,
  MPC_ZK_OFF_PROOF_LEN = 71,
  MPC_ZK_BODY_HDR_BYTES = 75
};

/* Statement tags covering all 6 S7 MPC proof families (D439b). */
typedef enum MpcZkTag {
  MPC_ZK_GTOSS_0 = 1,
  MPC_ZK_GTOSS_1 = 2,
  MPC_ZK_GDEAL_NOISE = 3,
  MPC_ZK_GDEAL_R = 4,
  MPC_ZK_GDEAL_ZERO = 5,
  MPC_ZK_GBIT = 6,
  MPC_ZK_GOPEN = 7,
  MPC_ZK_GWORD = 8,
  MPC_ZK_GFLOOD = 9
} MpcZkTag;

/* Statement shape descriptor used by both prover and verifier to build the
 * expected S7 ZkCircuit locally (never accepting a circuit from the prover). */
typedef struct MpcZkSpec {
  MpcZkTag tag;
  uint32_t statement_round;
  uint8_t subject;     /* 1..5 for per-party statements, 0 for joint (GTOSS_1, GWORD) */
  uint32_t top;        /* gdeal: 2 (degree t) or 4 (degree 2t) */
  uint32_t count;      /* gdeal: secret count m (1..ZK_GDEAL_MAX) */
  uint32_t bound_bits; /* gdeal NOISE: noise bound log b (1..62) */
  uint32_t open_fam;   /* gopen: ZK_GOPEN_KSK, ZK_GOPEN_CAST, etc. */
  uint32_t open_level; /* gopen: KSK/CAST level l (1..4) or GLWE index */
  uint32_t open_keys;  /* gopen: 0 or 1 */
  uint32_t word_count; /* gword: 1 (64-bit) or 2 (128-bit) */
} MpcZkSpec;

/* Builds the canonical S7 ZkCircuit for SPEC into C (caller frees with
 * zk_free). Returns MPC_OK on success or MPC_ERR_SLOT / MPC_ERR_SIZE on an
 * invalid shape or circuit builder error (leaving C zeroed). */
MpcErr mpczk_build_circuit(ZkCircuit *c, const MpcZkSpec *spec);

/* Computes the 64-byte binding digest:
 * SHA-512("CHZB" || session_id || le64(epoch) || le32(msg_round) ||
 * u8(sender) || le16(tag) || le32(statement_round) || u8(subject) ||
 * le32(inputs) || le32_limbs(input[0..inputs-1]) ||
 * le32(outputs) || le32_limbs(output[0..outputs-1])).
 * Refuses non-canonical ZkFr entries with MPC_ERR_SIZE. */
MpcErr mpczk_binding(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t msg_round, unsigned sender,
                     const MpcZkSpec *spec, const ZkFr *input, uint32_t inputs, const ZkFr *output, uint32_t outputs);

/* Packs an MPC_KIND_ZK_PROOF wire body (75-byte header + Ligero proof bytes)
 * into a freshly allocated buffer *OUT_BODY of length *OUT_LEN (caller owns
 * and frees *OUT_BODY). */
MpcErr mpczk_pack_body(uint8_t **out_body, uint32_t *out_len, const MpcRoster *r, uint32_t msg_round, unsigned sender,
                       const MpcZkSpec *spec, const ZkFr *input, uint32_t inputs, const ZkFr *output, uint32_t outputs,
                       const LigProof *proof);

/* Honest prover helper: builds the S7 circuit for SPEC, runs lig_prove on WIT
 * with LIG_SEED, packs the bound body into *OUT_BODY, frees the temporary
 * ZkCircuit and LigProof immediately (keeping peak memory minimal), and signs
 * a broadcast MPC_KIND_ZK_PROOF message into OUT_MSG via mpctrans_send.
 * Caller owns and frees *OUT_BODY while OUT_MSG is alive. */
MpcErr mpczk_prove_send(MpcPartyNet *net, MpcMsg *out_msg, uint8_t **out_body, uint32_t msg_round,
                        const MpcZkSpec *spec, const ZkWitness *wit, const uint8_t lig_seed[LIG_SEED_BYTES]);

/* Protocol verifier hook (D439c):
 * 1. Verifies transport authenticity via mpctrans_verify(R, MSG) (does not
 *    modify FS on bad signature / tampered header / bad body hash / wrong
 *    session or epoch).
 * 2. Checks the proof is a broadcast MPC_KIND_ZK_PROOF, quorum is intact,
 *    and the sender is active and matches any per-party subject.
 * 3. Builds the expected S7 ZkCircuit locally from SPEC and validates expected
 *    public inputs against SPEC and msg->hdr.sender (never trusting prover
 *    claimed public values).
 * 4. Checks wire header (tag, statement_round, subject, proof_len), recomputes
 *    and compares binding[64], and calls lig_verify on the expected public
 *    inputs and outputs.
 * 5. Frees the temporary ZkCircuit before returning. A local allocation
 *    failure during verification returns MPC_ERR_FULL and leaves FS unchanged.
 * On any signed proof defect (malformed body, unbound digest, or lig_verify
 * refusal): excludes msg->hdr.sender in FS with reason MPC_ZK_FAULT_BAD_PROOF,
 * runs mpcfault_quorum(FS, R->t), and returns MPC_ERR_QUORUM if |E| > t else
 * MPC_ERR_PROOF. */
MpcErr mpczk_verify(MpcFaultSet *fs, const MpcRoster *r, const MpcMsg *msg, const MpcZkSpec *spec,
                    const ZkFr *expected_input, uint32_t inputs, const ZkFr *expected_output, uint32_t outputs);

/* Records a missing proof from SENDER (1..5): excludes SENDER in FS with
 * reason MPC_ZK_FAULT_BAD_PROOF, checks mpcfault_quorum(FS, R->t), and returns
 * MPC_ERR_QUORUM when |E| > t else MPC_ERR_PROOF. */
MpcErr mpczk_note_missing(MpcFaultSet *fs, const MpcRoster *r, unsigned sender);
#endif
