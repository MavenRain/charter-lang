# Charter-Lang Malicious-Security MPC Argument (S8b)

This document records the threat model, wire architecture, phase-by-phase
simulation sketch, 1-to-1 attack-to-gate-row matrix, and explicit non-claims
for the S8b malicious-security MPC key-generation, threshold-decryption, and
masked re-encryption protocol (`n = 5, t = 2`) in `charter-lang`.

It is an engineering security argument backed by executable refusal suites
(`make check`, `make check-mpc-mal`, `make check-mpc`) and 20 killed
implementation mutants across Units U1 to U4 (D429, D433, D437, D442).

## 1. Threat Model and Cryptographic Assumptions

### 1.1 Adversary and Network Model
- **Committee geometry**: `n = 5` enact-committee members (`kappaMembers` order,
  party IDs `1..5`), threshold `t = 2`, honest majority `n - t = 3`.
- **Static malicious adversary**: an adversary `A` chooses a corrupted subset
  `C` of size `|C| <= t = 2` before the ceremony begins. Corrupted parties may
  deviate arbitrarily from the protocol: send malformed messages, drop
  messages, equivocate across recipients, deal inconsistent or out-of-range
  shares, submit false complaints, withhold or forge defenses, or submit
  forged, truncated, or substituted zero-knowledge proofs.
- **Identifiable quorum abort**: when faults exceed the honest-majority bound
  (`|E| > t = 2`, so at least 3 parties are excluded), honest parties abort
  cleanly with `MPC_ERR_QUORUM` and retain the exact exclusion mask and
  per-party fault reasons (`MpcFaultSet`).
- **Synchronous rounds with bounded relay**: the protocol runs in discrete
  synchronous rounds (`round = 1, 2, ...`). Broadcast slots use a 3-subround
  signed echo / bounded Dolev-Strong relay (`t + 1 = 3` sub-rounds: `VAL`,
  `ECHO`, `DS_RELAY`) so that even with `t = 2` colluding senders and
  relayers, all honest parties reach identical per-slot decisions
  (`MPC_SLOT_DECIDED`, `MPC_SLOT_BOT_MISSING`, or `MPC_SLOT_BOT_EQUIV`).
- **Private share delivery**: the model restricts each point-to-point share
  to its sender and intended recipient. The simulated bus routes messages
  in one process and uses signatures for authenticity. A deployment needs
  confidential channels for this assumption to hold.

### 1.2 Cryptographic Primitives and Parameters
- **Enact-committee PKI (`MpcRoster`)**: RFC 8032 Ed25519 keys
  (`src/front/ed25519.h`, `src/front/ed25519.c`). `mpctrans_roster_check`
  verifies `n = 5`, `t = 2`, `ed25519_key_ok` (canonical curve point decode and
  not small order), and pairwise distinctness across all 5 public keys.
- **Hash and commitment functions**:
  - SHA-512 (modeled as a Random Oracle, `src/front/sha512.h`/`.c`) for
    message body digests (`body_sha512`), broadcast digest chaining
    (`CMPD`/`CMPH`), coin-toss commitments, per-dealer share commitments
    (`CHFC`/`CHFT`), ZK binding digests (`CHZB`), and re-encryption mask
    commitments (`CHRE`).
  - Poseidon2 over BN254 `Fr` (`src/front/poseidon2.h`/`.c`) inside the S7 ZK
    statement circuits (`gtoss`, `gdeal`, `gbit`, `gopen`, `gword`, `gflood`)
    and Ligero Merkle trees.
- **Zero-knowledge proof system (S7 Ligero)**: interactive-oracle / Fiat-Shamir
  argument over BN254 `Fr` (`src/front/lig.h`/`.c`, `src/front/zk.h`/`.c`)
  with soundness error `(3/4)^309 + negl` (Q-L1 / Q-L5) and zero-knowledge
  blinding rows, attached to the protocol through `src/front/mpczk.h`/`.c`.
- **Shamir secret sharing over `F_p`**: prime field
  `p = c * 2^13 + 1 = 2^192 - 1253375` (`src/front/tshare.h`/`.c`), evaluation
  points `1..5`, degree `t = 2` for linear shares and degree `2t = 4` for
  product openings and zero-sharings.
- **TFHE / noise-squashing flooding**: 128-bit squash LWE parameters
  (`SQUASH_BIG_N = 4096`, `SQUASH_NOISE = 30`, `Delta_128 = 2^123`), with
  threshold-decryption flooding noise `TDEC_FLOOD_LOG = 106` (uniform in
  `[-2^106, 2^106)`). Against the squash noise bound `B = 2^66`, a single
  honest flood dealer yields statistical distance at most `B / 2^107 = 2^-41`
  per threshold decryption (`src/front/tdec.h`/`.c`).

## 2. Protocol Architecture and Message Grammar

The protocol is organized into five strictly layered components. No party
reads another party's private state or signing seed; every cross-party
interaction passes through canonical signed `MpcMsg` values on `MpcBus`.

### 2.1 U1: Authenticated Transport (`src/front/mpctrans.h`, `src/front/mpctrans.c`)
- **Party state**: isolated `MpcPartyNet` per party (own ID `1..5`, signing
  seed, public key, copy of `MpcRoster`, current `round`, monotonic `send_seq`,
  per-sender `last_seq[5]`, bounded replay table `seen[256]`, `inbox[64]`).
- **Canonical 124-byte signed header (`MPC_HEADER_BYTES = 124`)**: explicit
  little-endian encoding (`mpctrans_header_bytes`, zero struct padding):
  `domain[4] ("CMP1") || session_id[32] || le64(epoch) || le32(round) ||
  le16(kind) || u8(sender) || u8(receiver) || le32(seq) || le32(body_len) ||
  body_sha512[64]`.
  `receiver = 0` denotes broadcast to all parties except `sender`; `1..5`
  denotes point-to-point delivery.
- **Verification order (`mpctrans_recv`)**: party IDs (`MPC_ERR_BAD_PARTY`),
  body size bound `<= MPC_BODY_MAX` (`MPC_ERR_SIZE`), domain and `session_id`
  (`MPC_ERR_SESSION`), `epoch` (`MPC_ERR_EPOCH`), receiver match
  (`MPC_ERR_RECEIVER`), Ed25519 signature over the 124-byte header
  (`MPC_ERR_BAD_SIG`), SHA-512 body digest (`MPC_ERR_BAD_BODY_HASH`), replay
  slot check (`MPC_ERR_REPLAY`), and round/sequence order check
  (`MPC_ERR_ORDER`). Stateless `mpctrans_verify` and `mpctrans_verify_header`
  enable public third-party evidence verification.
- **Transport test kinds**: `1..4`.
- **Refusal codes (`MpcErr`, 0..23)**: `MPC_OK (0)`, `MPC_ERR_BAD_PARTY (1)`,
  `MPC_ERR_BAD_SIG (2)`, `MPC_ERR_BAD_BODY_HASH (3)`, `MPC_ERR_SESSION (4)`,
  `MPC_ERR_EPOCH (5)`, `MPC_ERR_RECEIVER (6)`, `MPC_ERR_REPLAY (7)`,
  `MPC_ERR_ORDER (8)`, `MPC_ERR_SIZE (9)`, `MPC_ERR_FULL (10)`,
  `MPC_ERR_NO_KEY (11)`, `MPC_ERR_SLOT (12)`, `MPC_ERR_NO_CONFLICT (13)`,
  `MPC_ERR_CHAIN (14)`, `MPC_ERR_CERT (15)`, `MPC_ERR_NOT_AGREED (16)`,
  `MPC_ERR_REVEAL (17)`, `MPC_ERR_COMMIT (18)`, `MPC_ERR_DEFENSE (19)`,
  `MPC_ERR_EXCLUDED (20)`, `MPC_ERR_DEGREE (21)`, `MPC_ERR_QUORUM (22)`,
  `MPC_ERR_PROOF (23)`.

### 2.2 U2: Broadcast, Digest Chain, Evidence, and Coin Toss (`src/front/mpcbcast.h`, `.c`)
- **Message kinds (`0x01xx`)**:
  - `0x0101` `MPC_KIND_VAL`: sub-round 1 signed slot value (max 256 B) with
    1-link `CMDS` signature.
  - `0x0102` `MPC_KIND_ECHO`: sub-round 2 batched relay (exact chain length 2).
  - `0x0103` `MPC_KIND_DS_RELAY`: sub-round 3 bounded Dolev-Strong relay
    (exact chain length 3; empty on clean rounds).
  - `0x0104` `MPC_KIND_ROUND_DIGEST`: 196-byte body
    `le32(round) || D_r[64] || H_r[64] || sig_CMPR[64]`.
  - `0x0105` `MPC_KIND_TOSS_COMMIT`: sub-round 1 coin-toss commitment slot
    (`SHA-512(le32(party) || seed[64])`, matching S6b `tkeygen_toss_draw`).
  - `0x0106` `MPC_KIND_TOSS_REVEAL`: 132-byte body
    `le32(party) || seed[64] || H_{r_c}[64]`.
  - `0x0107` `MPC_KIND_EVIDENCE`: 376-byte wire encoding of `MpcEvidence`
    (`2 * (124 B header + 64 B sig)`).
- **Domain tags**:
  - `CMDS` (115 B signed tuple): `"CMDS" || session_id || le64(epoch) ||
    le32(round) || le16(kind) || u8(orig_sender) || val_sha512[64]`.
  - `CMPD`: per-round digest `D_r` over all 5 canonical slot decisions
    (`DECIDED`, `BOT_MISSING`, `BOT_EQUIV`).
  - `CMPH`: `H_0 = SHA-512("CMPH" || session_id || le64(epoch))`, chained per
    round as `H_r = SHA-512("CMPH" || H_{r-1} || D_r)`.
  - `CMPR` (176 B signed tuple): `"CMPR" || session_id || le64(epoch) ||
    le32(round) || D_r[64] || H_r[64]`.
- **Certificates and evidence**: `MpcRoundCert` requires `>= n - t = 3`
  distinct valid `CMPR` signers and matching `H_r = H_step(H_prev, D_r)`.
  `MpcEvidence` holds two validly signed headers for the same single-value
  `(round, kind, sender)` slot (`VAL`, `TOSS_COMMIT`, or `DEAL_COMMIT`).
  Conflicts are checked on `body_sha512`, `body_len`, or, for `VAL` and
  `TOSS_COMMIT`, `receiver`.

### 2.3 U3: Fault Handling, Masked Recovery, and Quorum Abort (`src/front/mpcfault.h`, `.c`)
- **Message kinds (`0x02xx`)**:
  - `0x0201` `MPC_KIND_DEAL_COMMIT`, `0x0202` `MPC_KIND_SHARE`,
  - `0x0203` `MPC_KIND_COMPLAINT` (8 B body: `le32(deal_round) || u8(dealer) ||
    u8(victim) || le16(slot)`),
  - `0x0204` `MPC_KIND_DEFENSE` (64 B body: 8 B complaint tuple ||
    `share[24]` || `opening[32]`),
  - `0x0205` `MPC_KIND_MASK_DEAL`, `0x0206` `MPC_KIND_MASK_OPEN`,
  - `0x0207` `MPC_KIND_DEALER_OPEN`, `0x0208` `MPC_KIND_OPEN_SHARE`.
- **Share commitment tags**:
  - `CHFC` (108 B input): `"CHFC" || session_id || le64(epoch) || le32(round) ||
    u8(dealer) || u8(recipient) || le16(slot) || share[24] || opening[32]`.
  - `CHFT`: dealer digest over all `4 x 5` slot commitments (`R`, `Z`, `E`,
    `MASK`) suitable as a 64-byte U2 broadcast `VAL`.
- **Fault tracking (`MpcFaultSet`)**: 5-bit excluded set `mask`, 5-bit
  false-complainer `blamed` mask, per-party `reason[5]` (`MPC_FAULT_NONE = 0`,
  `NO_DEFENSE = 1`, `BAD_DEFENSE = 2`, `EQUIVOCATION = 3`, `BAD_OPEN = 4`),
  and retained `MpcEvidence`.
- **Masked recovery**: for each excluded party `k in E`, active dealers
  `j not in E` sample random degree-`(t - 1)` polynomials `g_j(x)` and form
  `u_j(i) = (i - k) * g_j(i)` (degree `t`, vanishing at `x = k`).
  `mpcfault_mask_check` verifies degree `t` and `u(k) = 0`;
  `mpcfault_mask_combine` verifies each active dealer's mask shares against
  agreed commitments and checks degree `t - 1` before adding its contribution;
  `mpcfault_recover_point` interpolates at `x = k` from `t + 1` active points
  while checking degree-`t` consistency across all remaining active points.

### 2.4 U4: S7 ZK Relation Verifier Hook (`src/front/mpczk.h`, `src/front/mpczk.c`)
- **Message kind (`0x03xx`)**: `0x0301` `MPC_KIND_ZK_PROOF`.
- **Wire body**: 75-byte canonical header
  `le16(tag) || le32(statement_round) || u8(subject) || binding[64] ||
  le32(proof_len)` followed by `proof_len` raw Ligero proof bytes.
- **Statement tags (`MpcZkTag`, `1..9`)**:
  `MPC_ZK_GTOSS_0 (1)`, `MPC_ZK_GTOSS_1 (2)`, `MPC_ZK_GDEAL_NOISE (3)`,
  `MPC_ZK_GDEAL_R (4)`, `MPC_ZK_GDEAL_ZERO (5)`, `MPC_ZK_GBIT (6)`,
  `MPC_ZK_GOPEN (7)`, `MPC_ZK_GWORD (8)`, `MPC_ZK_GFLOOD (9)`.
- **Binding digest (`CHZB`)**:
  `SHA-512("CHZB" || session_id || le64(epoch) || le32(msg_round) ||
  u8(sender) || le16(tag) || le32(statement_round) || u8(subject) ||
  le32(inputs) || le32_limbs(input[...]) || le32(outputs) ||
  le32_limbs(output[...]))`.
- **Verifier discipline (`mpczk_verify`)**:
  1. Stateless `mpctrans_verify` first (transport tamper never frames an honest
     sender in `MpcFaultSet`).
  2. Requires a broadcast proof, an intact quorum, and an active sender that
     matches the subject of a per-party statement.
  3. Builds the canonical S7 `ZkCircuit` locally from `MpcZkSpec` (never
     trusting a prover-supplied circuit or prover-claimed public inputs/outputs)
     and validates expected public inputs against `spec` and `sender`.
  4. Recomputes `CHZB` over expected values and runs `lig_verify`.
  5. On any signed proof defect (malformed body, unbound `CHZB`, or `lig_verify`
     refusal), excludes `msg->hdr.sender` with reason
     `MPC_ZK_FAULT_BAD_PROOF = 5`, then calls `mpcfault_quorum(fs, r->t)` so
     crossing `|E| > t` returns `MPC_ERR_QUORUM` immediately.

### 2.5 U5: Authenticated 2-Epoch Ceremony (`test/mpctool.c`)
- Separate `MpcRoster` per enact epoch (`epoch = 1`, `sess_tag = 0x51`;
  `epoch = 2`, `sess_tag = 0x52`), distinct `session_id` bindings, and isolated
  `MpcPartyNet` / `MpcBcastParty` states on `MpcBus`.
- Per-phase signed digest rounds chained from `H_0` through `MpcRoundCert`:
  coin toss (`rounds 1..2`), private key share commitments `CHSR` (`rounds
  3..6`: `lwe`, `glwe`, `pke`, `squash`) with full degree-`t` verification on
  every coefficient, public-output digest `CHPK` (`round 7`: KSK, BSK, pk,
  cast KSK, and all 8262 squash BSK row digests), `tdec` partial digests `CHTD`
  (`round 8`), and masked re-encryption mask commitments `CHRE` (`round 9`).
- Per D444 item 5, `MPC_TOOL` does not link `mpczk.c` or invoke Ligero proofs
  (which run across all 6 S7 statement families in `make check-mpc-mal`),
  keeping `make check-mpc` within the S6b runtime and 4 GiB RSS envelope.

## 3. Phase-by-Phase Simulation Sketch (`|C| <= t = 2`)

We sketch a straight-line simulator `Sim` in the hybrid model with authenticated
Ed25519 channels, SHA-512 ROM, and the ideal functionality `F_ceremony` that
outputs the epoch public keys `(KSK, BSK, pk, CKSK, squash BSK)`, threshold
decryption phases, and masked re-encryption openings (or an identifiable abort
set `E` when `|E| > t = 2`). Let `H = {1..5} \ C` (`|H| >= 3`) be the honest
parties.

### 3.1 Setup and Authenticated Transport
- `Sim` generates honest Ed25519 keypairs for `i in H` and receives the roster
  public keys for `c in C`. `mpctrans_roster_check` rejects invalid, small-order,
  or duplicate keys before round 1.
- Every message is bound by its Ed25519 signature to the canonical 124-byte
  header `(CMP1, session_id, epoch, round, kind, sender, receiver, seq,
  body_len, body_sha512)`. Under EUF-CMA security of Ed25519 and collision
  resistance of SHA-512, `A` cannot forge a message from `i in H`, alter its
  header or body, redirect a point-to-point message, replay a prior slot, or
  replay a message from another session or epoch.

### 3.2 Commit-Agree-Reveal Coin Toss
- In round 1 (`MPC_KIND_TOSS_COMMIT`), each honest party commits to a uniform
  64-byte seed `seed_i` via `SHA-512(le32(i) || seed_i)`.
- Bounded Dolev-Strong relay (`VAL`, `ECHO`, `DS_RELAY`) guarantees that after
  sub-round 3 all `i in H` compute identical slot statuses and identical
  `(D_1, H_1)`. Because `|H| >= 3 = n - t`, honest parties form a valid
  `MpcRoundCert` on `(1, D_1, H_1)` chained from `H_0`.
- `mpcbcast_toss_reveal` and `mpcbcast_recv_reveal` refuse any reveal with
  `MPC_ERR_NOT_AGREED` until `toss_agreed` holds under a verified `D_commit`
  certificate. Hence `A` must fix every corrupted commitment `commit_c` before
  observing any honest `seed_i`.
- **Simulation**: in the ROM, `Sim` observes `A`'s hash queries to extract
  corrupted seeds `seed_c` when committed, commits honestly on behalf of
  `i in H`, and programs the final SHA-512 combination
  `joint = SHA-512(seed_1 || ... || seed_5)` in the random oracle model.
  A completed toss requires all five verified reveals. Any corrupted party that
  equivocates in round 1 yields self-verifying `MpcEvidence`; any corrupted
  party that sends a wrong seed or wrong `H_{r_c}` in round 2 fails
  `mpcbcast_recv_reveal` (`MPC_ERR_REVEAL`) and is blamed/identifiably caught.
  `gtoss` Ligero proofs (`MPC_ZK_GTOSS_0`, `MPC_ZK_GTOSS_1`) further prove
  consistency of each reveal and the joint Poseidon2 transcript.

### 3.3 Dealing (`gdeal` NOISE / R / ZERO) and Complaint/Defense Adjudication
- For each secret sharing `r` (degree `t`), zero-sharing `z` (degree `2t`,
  `z(0) = 0`), or noise sharing `e` (bounded `TUniform(b - 1)`, degree `t` or
  `2t`), dealer `j` broadcasts its `CHFT` commitment digest in a U2 round,
  delivers private `(share, opening)` pairs over point-to-point `MPC_KIND_SHARE`,
  and attaches a bound `gdeal` Ligero proof (`MPC_ZK_GDEAL_NOISE`,
  `MPC_ZK_GDEAL_R`, or `MPC_ZK_GDEAL_ZERO`).
- **Soundness**: because `mpczk_verify` builds the exact S7 circuit locally
  from `MpcZkSpec` (never trusting a prover-supplied circuit) and binds all
  expected public inputs/outputs into `CHZB`, a corrupted dealer cannot pass an
  out-of-range noise (`gdeal NOISE`), a non-zero constant term `z(0) != 0`
  (`gdeal ZERO`), a wrong polynomial degree (`gdeal R`), or substitute a valid
  proof from another class, party, or round.
- **Complaint and defense**: if honest recipient `i` receives a share failing
  `mpcfault_share_verify`, `i` broadcasts a signed `MPC_KIND_COMPLAINT`.
  `mpcfault_judge` requires a validly signed `MPC_KIND_DEFENSE` opening the
  exact `CHFC` commitment for the expected dealer and deal round. A missing
  defense at the deadline or an invalid opening signed by the named dealer
  excludes that dealer (`MPC_FAULT_NO_DEFENSE` / `MPC_FAULT_BAD_DEFENSE`).
- **False-complaint protection**: if a corrupted party `c` complains against
  an honest dealer `j in H`, `j` replies with its valid `(share, opening)` for
  `c`; `mpcfault_judge` verifies the `CHFC` commitment, leaves `j` active,
  records `c` in `fs->blamed`, and outputs the adopted share.
- **Simulation**: because `|C| <= t = 2`, any degree-`t` (or `2t`) honest
  dealing reveals at most `t` evaluations to `A`, which are uniformly random
  and independent of the secret. `Sim` samples uniform shares for `c in C`
  and can recover a degree-`t` secret from three consistent shares to `H`.
  For degree-`2t` zero-sharings the `gdeal ZERO` relation enforces the
  constant term. Determining a general degree-`2t` polynomial takes five
  shares. Honest `gdeal` proofs are simulated using Ligero zero knowledge.

### 3.4 Shared Random Bits (`gbit`) and 1-Round Masked Share Recovery
- Each key bit is produced from `r = sum r_j` (degree `t`) and `z = sum z_j`
  (degree `2t`, `z(0) = 0`) by opening `w_i = r_i^2 + z_i` (degree `2t`) to
  obtain `v = r^2`, taking a canonical square root `c`, and setting
  `b_i = (r_i * c^-1 + 1) * 2^-1`. `MPC_ZK_GBIT` proves each party's local
  algebraic step.
- **Recovery when `1 <= |E| <= 2`**: a degree-`2t` opening needs all 5 points
  `w_1..w_5`. For each excluded party `k in E`:
  1. Active dealers `j not in E` sample random degree-`(t - 1)` mask factors
     `g_j(x)` and contribute `u_j(i) = (i - k) * g_j(i)` (checked by
     `mpcfault_mask_check`: degree `t` and `u_j(k) = 0`).
  2. Each active party `i not in E` publishes `masked_i = r_i + sum_{j active}
     u_j(i)`. Because at least 3 active dealers are honest, `sum_{j active}
     u_j(x)` is a uniform degree-`t` polynomial conditioned solely on vanishing
     at `x = k`. Thus the `masked_i` points reveal `r(k)` via interpolation at
     `x = k` (`mpcfault_recover_point`, which also verifies degree-`t`
     consistency across all active points) and leak zero information about
     honest shares `r_i` for `i != k` (in `Sim`, given `r(k)` and `r_c` for
     `c in C`, `Sim` samples a uniform degree-`t` polynomial through `(k, r(k))`
     and sets honest `masked_i` accordingly, matching the real distribution
     identically).
  3. Active dealers `j not in E` open their `z_{j, k}` shares against the
     agreed `CHFC` commitments (`mpcfault_recover_dealer_sum`), omitting
     excluded dealers. Because `z_j(0) = 0` for every active dealer, the
     active sum still has constant term `0`, so `mpcfault_open_2t` yields
     `r^2` for the agreed sharing. The same recovery preserves the constant
     term of an agreed squash/BSK product row.

### 3.5 Key Openings (`gopen`) and Word Extraction (`gword`)
- Public masks for KSK, BSK, pk, cast KSK, and squash BSK are expanded
  deterministically from the coin-toss `masks` DRBG.
- Linear rows (KSK, pk, cast KSK, BSK/squash row `K`) have degree `t` and open
  directly via `mpcfault_open_t` over the `>= 3` active parties, rejecting any
  degree-`t` inconsistency with `MPC_ERR_DEGREE`.
- Product rows (BSK row 0, squash rows `r < K`) have degree `2t` and use the
  masked recovery path above when `1 <= |E| <= 2` before `mpcfault_open_2t`.
- `MPC_ZK_GOPEN` proves each party's linear/product body share against its
  committed key shares and noise, and `MPC_ZK_GWORD` proves centered-lift
  extraction (`tkeygen_word64` / `tkeygen_word128`) from the 5 opened shares.
- In `Sim`, honest key shares are consistent with `F_ceremony`'s public keys:
  because each opening is masked by honest dealer noise and zero-sharings, the
  opened public keys match `F_ceremony` identically and reveal no honest key
  bit shares to `A`.

### 3.6 Threshold Decryption (`gflood`, `tdec`) and Masked Re-Encryption
- For each squash LWE ciphertext `(mask, body)`, active parties deal flooding
  noise `e_j` in `[-2^106, 2^106)` at degree `t` (proved via `MPC_ZK_GFLOOD`),
  compute `partial_i = <mask, s_i> + sum e_{j, i}`, and combine via
  `mpcfault_open_t` / `tdec_combine`.
- Because `|H| >= 3`, at least one honest dealer contributes fresh `TUniform`
  / uniform `2^106` flooding noise, ensuring statistical distance `<= 2^-41`
  between the opened phase `body - (<mask, s> + E)` and a simulated phase
  computed solely from the decrypted plaintext `m` plus fresh flooding noise.
  Corrupted partials are either detected by degree-`t` checking
  (`MPC_ERR_DEGREE`) or ignored once the corrupted party is excluded in `E`.
- At epoch rollover (`epoch e -> epoch e+1`), each member draws random masks
  `r_j in {0..3}` for all 36 re-encryption blocks (`4` message blocks + `32`
  credit `q2` blocks), commits via signed broadcast (`CHRE`, round 9) before
  epoch `e+1` keygen, homomorphically adds `r_j` under `pk_e`, threshold
  decrypts `(m + sum r_j) mod 4`, verifies reveals against the pre-keygen
  commitments, re-encrypts under `pk_{e+1}`, and removes `r_j` homomorphically.
  Because `|H| >= 3` honest masks are uniform and committed before epoch `e+1`,
  `reenc_open` is uniform in `Z/4Z` and reveals nothing about `m` or `q2`.

### 3.7 Identifiable Abort (`|E| > t = 2`)
- Every fault exclusion path (`mpcfault_evidence_exclude`, `mpcfault_judge`,
  `mpczk_verify`, `mpczk_note_missing`) records the excluded party bit in
  `fs->mask` and its specific reason (`1..5`).
- `mpcfault_quorum(fs, TSHARE_THRESHOLD)` checks `popcount(fs->mask) > 2` and
  returns `MPC_ERR_QUORUM` before any opening (`mpcfault_open_t`,
  `mpcfault_open_2t`), recovery (`mpcfault_mask_combine`,
  `mpcfault_recover_point`, `mpcfault_recover_dealer_sum`), or post-exclusion
  ZK verification proceeds. All honest parties hold identical signed evidence
  / transcripts and agree on the exact excluded set `E`.

## 4. 1-to-1 Attack-to-Gate-Row Matrix

| Attack Class | Code Location | Refusal / Fault Reason | Gate Row (`checktool.c` / `mpcmaltool.c` / `mpctool.c`) | Mutant Killer |
| :--- | :--- | :--- | :--- | :--- |
| Bad Ed25519 scalar clamping / RFC 8032 vectors | `src/front/ed25519.c` `seed_expand`, `ed25519_sign` | Verify failure / test mismatch | `checktool.c`: `ed25519_sign_regressions` (RFC 8032 7.1 TEST 1..3) | U1 `m1` (D429) |
| Invalid / duplicate / small-order roster key or wrong `n` | `src/front/mpctrans.c` `mpctrans_roster_check`, `mpctrans_party_init` | `MPC_ERR_NO_KEY`, `MPC_ERR_BAD_PARTY` | `checktool.c`: `roster duplicate key`, `roster small-order key`, `roster n = 4`, `init seed of party 2 as party 1` | U1 gate (D428/D430) |
| Bad Ed25519 signature / tampered header / forged sender | `src/front/mpctrans.c` `sig_body_check`, `mpctrans_verify` | `MPC_ERR_BAD_SIG` | `checktool.c`: `bad signature`, `tampered header`, `forged sender`; `mpcmaltool.c` G1: `g1 bad sig`, `g1 tampered header`, `g1 forged sender` | U1 `m2` (D429) |
| Tampered message body (hash mismatch) | `src/front/mpctrans.c` `sig_body_check` | `MPC_ERR_BAD_BODY_HASH` | `checktool.c`: `tampered body`; `mpcmaltool.c` G1: `g1 tampered body` | U1 gate (D428/D430) |
| Cross-session or cross-epoch replay / header rewrite | `src/front/mpctrans.c` `mpctrans_header_bytes`, `mpctrans_verify` | `MPC_ERR_SESSION`, `MPC_ERR_EPOCH`, `MPC_ERR_BAD_SIG` | `checktool.c`: `cross-session replay`, `cross-session rewritten`, `cross-epoch replay`, `cross-epoch rewritten`; `mpcmaltool.c` G1: `g1 cross-session`, `g1 attack session rewrite`, `g1 cross-epoch`, `g1 attack epoch rewrite` | U1 `m3` (D429) |
| Point-to-point message redirected to wrong receiver | `src/front/mpctrans.c` `mpctrans_recv` | `MPC_ERR_RECEIVER` | `checktool.c`: `wrong receiver`; `mpcmaltool.c` G1: `g1 wrong receiver` | U1 `m4` (D429) |
| Duplicate replay, dropped/reordered seq, out-of-round msg | `src/front/mpctrans.c` `order_check`, `mpctrans_recv`, `mpctrans_send` | `MPC_ERR_REPLAY`, `MPC_ERR_ORDER` | `checktool.c`: `duplicate replay`, `reorder: earlier second`, `out of round`, `send in old round`; `mpcmaltool.c` G1: `g1 drop`, `g1 replay m2`, `g1 reorder m1`, `g1 out-of-round recv`, `g1 out-of-round send` | U1 `m5` (D429) |
| Oversized body or invalid party ID (0, 6, self) | `src/front/mpctrans.c` `mpctrans_recv`, `mpctrans_send` | `MPC_ERR_SIZE`, `MPC_ERR_BAD_PARTY` | `checktool.c`: `sender 0`, `sender 6`, `receiver 6`, `oversized body`, `send oversized`, `send to self` | U1 gate (D428/D430) |
| Sub-round 1 equivocation and `MpcEvidence` verification | `src/front/mpcbcast.c` `mpcbcast_step_val`, `mpcbcast_evidence_verify` | `MPC_SLOT_BOT_EQUIV`, `MPC_OK` on real proof, `MPC_ERR_NO_CONFLICT` / `MPC_ERR_BAD_SIG` / `MPC_ERR_SLOT` on forged proof | `checktool.c`: `mpcbcast` row 2 + row 4 (`identical evidence`, `bad sig_a`, `bad sig_b`, `mismatched round`, `mismatched sender`); `mpcmaltool.c` G2: `g2 evidence verify`, `g2 forged ev identical`, `g2 forged ev bad sig`, `g2 forged ev wrong sender`; `mpctool.c`: `au_fault_sets` (`fault eq2 ev verify`) | U2 `m1` (D433) |
| Late colluding equivocation requiring 3-hop DS relay (sub-round 3) | `src/front/mpcbcast.c` `mpcbcast_send_relay`, `mpcbcast_recv_relay` | All honest decide `MPC_SLOT_BOT_EQUIV` after sub-round `t + 1 = 3` | `checktool.c`: `mpcbcast` row 3 (`row3 send P3 s3`, `row3 P3->P4 s3`, `row3 P3->P5 s3`); `mpcmaltool.c` G2: `g2 late honest echo`, `g2 late ds3` | U2 `m2` (D433) |
| Forged / stale `MpcRoundCert` (bad `H_prev`, `< 3` signers, dup signer, bad sig) | `src/front/mpcbcast.c` `mpcbcast_H_step`, `mpcbcast_cert_verify` | `MPC_ERR_CERT`, `MPC_ERR_BAD_SIG` | `checktool.c`: `mpcbcast` row 5 (`wrong H_prev`, `under 3 signers`, `duplicate signer`, `tampered D_r`); `mpcmaltool.c` G2: `g2 cert bad H_prev`, `g2 cert under quorum`, `g2 cert duplicate signer`, `g2 cert bad sig` | U2 `m3` (D433) |
| Premature coin-toss reveal before `D_commit` cert or unagreed commit | `src/front/mpcbcast.c` `mpcbcast_toss_reveal`, `mpcbcast_recv_reveal` | `MPC_ERR_NOT_AGREED` | `checktool.c`: `premature reveal sender pre-echo`, `premature reveal receiver pre-echo`, `row6 unagreed commit`; `mpcmaltool.c` G2: `g2 premature reveal sender`, `g2 premature reveal receiver`, `g2 premature reveal pre-cert`, `g2 unagreed reveal refused` | U2 `m4` (D433) |
| Mismatched coin-toss reveal (flipped seed or wrong `H_{r_c}`) | `src/front/mpcbcast.c` `mpcbcast_recv_reveal` | `MPC_ERR_REVEAL` + `toss_blamed[sender]` | `checktool.c`: `row6 mismatched reveal`, `row6 wrong H reveal`; `mpcmaltool.c` G2: `g2 mismatched reveal refused`, `g2 bad H_rc reveal refused` | U2 `m5` (D433) |
| Bad share dealing + missing defense or wrong opening defense | `src/front/mpcfault.c` `mpcfault_share_verify`, `mpcfault_judge` | `MPC_ERR_COMMIT`, `MPC_ERR_DEFENSE` (`MPC_FAULT_NO_DEFENSE` / `MPC_FAULT_BAD_DEFENSE`) | `checktool.c`: `mpcfault` row 2 (`row2 bad defense judge`), row 3 (`row3 missing defense judge`); `mpcmaltool.c` G3: `g3 judge missing def`, `g3 judge bad def`; `mpctool.c`: `fault p4 judge no defense`, `fault p5 judge bad def` | U3 `m1` (D437) |
| False complaint against honest dealer / bad complaint sig / excluded complainer | `src/front/mpcfault.c` `mpcfault_judge` | `MPC_OK` (dealer kept, victim in `blamed`), `MPC_ERR_BAD_SIG`, `MPC_ERR_EXCLUDED` | `checktool.c`: `row4 false complaint judge`, `row4 bad complaint sig`, `row2 excluded complaint refused`; `mpcmaltool.c` G3: `g3 judge false comp` | U3 `m2` (D437) |
| Bad mask polynomial (`u(k) != 0` or wrong degree) / bad masked-share degree / bad dealer `z_{j,k}` | `src/front/mpcfault.c` `mpcfault_mask_point`, `mpcfault_mask_check`, `mpcfault_recover_point`, `mpcfault_recover_dealer_sum`, `mpcfault_open_t` | `MPC_ERR_DEGREE`, `MPC_ERR_COMMIT` | `checktool.c`: `row1 mask check nonzero at k`, `row1 mask check bad degree`, `row2 open_t degree mismatch`, `row2 recover degree mismatch`, `row2 dealer open mismatch`; `mpcmaltool.c` G3: `g3 mask check bad degree`, `g3 bad masked-share degree`; `mpctool.c`: `au_share_row` (all coeffs), `au_recover_share` | U3 `m3` (D437) |
| Forged equivocation proof passed to exclusion | `src/front/mpcfault.c` `mpcfault_evidence_exclude` | `MPC_ERR_BAD_SIG` (leaves `fs` unchanged) | `checktool.c`: `row3 forged sig evidence`, `row3 forged sender evidence` | U3 `m4` (D437) |
| Quorum exceeded (`\|E\| = 3 > t = 2`) | `src/front/mpcfault.c` `mpcfault_quorum`, `mpcfault_open_t`, `mpcfault_open_2t`, `mpcfault_recover_point`; `src/front/mpczk.c` `mpczk_verify` | `MPC_ERR_QUORUM` | `checktool.c`: `row5 quorum abort`, `row5 open_t abort`, `row5 open_2t abort`, `row5 recover abort`; `mpcmaltool.c` G5: `row5d 3-cheater quorum abort`, `row5d open_t abort`, `row5d open_2t abort`; `mpctool.c`: `fault quorum abort \|E\|=3`, `auth tdec quorum E={2,4,5}`, `squash2t quorum abort` | U3 `m5` (D437), U4 `m5` (D442) |
| Forged bit-flipped `LigProof`, missing proof, truncated ZK body | `src/front/mpczk.c` `mpczk_verify`, `mpczk_note_missing` | `MPC_ERR_PROOF` + exclude `MPC_ZK_FAULT_BAD_PROOF (5)` | `mpcmaltool.c` G4: `row4b forged LigProof`, `row4b missing proof`, `row4b truncated body refused` | U4 `m1`, `m3` (D442) |
| Cross-party or cross-round ZK proof substitution (valid `LigProof`, wrong `CHZB` or slot) | `src/front/mpczk.c` `mpczk_binding`, `mpczk_verify` | `MPC_ERR_PROOF` + exclude `MPC_ZK_FAULT_BAD_PROOF (5)` (or `MPC_ERR_SLOT` on slot hijack) | `mpcmaltool.c` G4: `row4f cross-party gword substitution`, `row4f2 cross-round gword substitution`, `g4f gdeal cross-party sub refused`, `g4f route P2 msg to P3 slot` | U4 `m2` (D442) |
| Transport tamper on `MPC_KIND_ZK_PROOF` (must not frame honest sender) | `src/front/mpczk.c` `mpczk_verify` (runs `mpctrans_verify` before fault mutation) | `MPC_ERR_BAD_SIG` (`fs` unchanged) | `mpcmaltool.c` G4: `g4a gtoss0 bad sig no blame` | U4 gate (D441/D443) |
| `gdeal NOISE` out-of-range noise or `gdeal R` proof bypass | `src/front/mpczk.c` `mpczk_build_circuit`, `mpczk_verify` | `MPC_ERR_PROOF` + exclude `MPC_ZK_FAULT_BAD_PROOF (5)` | `mpcmaltool.c` G4: `row4c1 gdeal NOISE out-of-range refused`, `row4c1b gdeal NOISE R-proof bypass refused` | U4 `m1` / U4 gate (D442/D443) |
| `gdeal ZERO` non-zero `z(0) = 1` or `gdeal R` degree-4 circuit bypass | `src/front/mpczk.c` `mpczk_build_circuit`, `mpczk_verify` | `MPC_ERR_PROOF` + exclude `MPC_ZK_FAULT_BAD_PROOF (5)` | `mpcmaltool.c` G4: `row4c2a gdeal ZERO forced refused`, `row4c2 gdeal ZERO non-zero bypass` | U4 `m4` (D442) |
| Wrong degree / wrong opening / mismatched public input across `gtoss`, `gdeal R`, `gbit`, `gopen`, `gword`, `gflood` | `src/front/mpczk.c` `mpczk_build_circuit`, `mpczk_verify` | `MPC_ERR_PROOF` + exclude `MPC_ZK_FAULT_BAD_PROOF (5)` | `mpcmaltool.c` G4: `g4d gtoss0 commit mismatch`, `row4d1 gdeal R wrong degree refused`, `g4d gbit bad opening refused`, `g4d gopen wrong share refused`, `g4d gword wrong output refused`, `g4d gword forced refused`, `g4d gflood wrong degree refused` | U4 `m1` (D442) |
| End-to-end 0, 1, 2 cheaters (honest output bit-identical) and 3 cheaters (abort) | `src/front/mpcbcast.c`, `mpcfault.c`, `mpczk.c`, `tdec.c`, `tkeygen.c` | 0/1/2 cheaters: `MPC_OK`, bit-identical `joint`, `open_s`, `open_v`, `word64`, `tdec` phase, squash `r < K` opening; 3 cheaters: `MPC_ERR_QUORUM` | `mpcmaltool.c` G5: `group5_e2e_faults` (`0/1/2/3` cheaters with real `gword64` + forced `gdeal` proofs); `mpctool.c`: full 2-epoch TFHE keygen + chain + `tdec` (`E={}`, `{2}`, `{2,4}`, `{2,4,5}`) + squash row `r < K` degree-`2t` masked recovery + masked re-encryption | U1..U4 `m1..m5` + U5 gate |

## 5. Explicit Non-Claims

The S8b implementation and this document explicitly do **NOT** claim any of
the following:

1. **No real network stack or DoS / asynchronous defense**: all parties execute
   inside a single C process over the simulated FIFO bus `MpcBus`. TCP/TLS
   framing, peer discovery, eclipse/sybil mitigation, DoS rate limiting, clock
   synchronization, and asynchronous network delivery are out of scope.
2. **No side-channel hardening**: the Ed25519 signer (`ed25519_keypair`,
   `ed25519_sign` in `src/front/ed25519.c`) and field / TFHE routines are
   variable-time protocol references. They are NOT hardened against local
   timing, cache, branch, or power side-channel attacks.
3. **Static honest-majority classical assumptions only**: security assumes a
   static adversary corrupting at most `t = 2` of `n = 5` parties. Adaptive
   corruption, dishonest majority (`t >= 3`), and post-quantum security for
   Ed25519 or BN254 are NOT claimed.
4. **Representative-row ZK coverage, not per-coefficient full-ceremony Ligero
   proving**: `make check-mpc-mal` proves and verifies real S7 Ligero proofs
   across all 6 statement families (`gtoss`, `gdeal` NOISE/R/ZERO, `gbit`,
   `gopen`, `gword`, `gflood`) on representative rows and in the E2E
   mini-ceremony, while `make check-mpc` verifies the full 2-epoch TFHE keygen
   ceremony (authenticated transport, broadcast/digest chains, degree-`t`
   checks, and fault recovery) without running thousands of full Ligero proofs
   per key coefficient (D444 item 5). Batching and scaling Ligero proofs over
   every coefficient of an 812 MB squash BSK remains outside single-host CI
   runtime budgets.
5. **No machine-checked distributed protocol proof**: this document is an
   engineering simulation sketch backed by executable refusal suites and
   mutation testing, not a machine-checked UC, EasyCrypt, or Lean 4 proof of
   the distributed MPC protocol.
6. **Out-of-scope carried items**: carried S8 items (5c3: the other 4 FHE
   stages in `charter-node.wasm`; 5e: long transcripts in `make check-node`),
   distributed FROST threshold signing / DKG, and any relabeling of historical
   semi-honest S6b records remain outside S8b scope (O10 is CLOSED at the S8b
   U6 close for the S8b scope only; see items 1..7).
7. **No honest-entropy proof and no fair coin toss (Q-S8b-6)**: (a) security
   assumes that each honest party seeds its DRBG from a good entropy source.
   Local relation proofs (Ligero or otherwise) cannot show honest entropy, so
   a party with a weak or leaked seed counts as corrupted. (b) The
   commit-agree-reveal coin toss (`gtoss`) gives identifiable abort, not
   guaranteed output delivery (GOD) and not fairness: a corrupted party that
   sees the honest reveals first can decide whether the committed result is
   delivered or the toss aborts. `mpcbcast_toss_finish` requires all five
   verified reveals. Selection by abort can bias the distribution among
   ceremonies that finish.
