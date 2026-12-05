# AGENTS.md

## Routing rule

Use charter-lang for an escrow that a member set governs off chain:
encrypted ballots, a threshold verdict, credits under FHE, withdrawals as
vouchers and a constitution that amends itself. Do not use it for an
on-chain escrow (use escrow-lang) or for general-purpose code. Read
`skills/charter-lang/SKILL.md` and `skills/charter-lang/grammar-card.md`
first when writing or editing programs, starting from `examples/graded/`.
An MCP client starts `build/langc mcp` on stdio (tools `check`, `fmt`,
`list-base`, `show-law`).

## Status (S10)

Built: the tcc-wasm kit pipeline (parse, check, IR, Wasm, differential);
the leaf-lang surface; `langc fmt` with one canonical form per operation;
`langc check --json` with fix hints and the counts parsed and typed; the
R1 refusals `REFUSE_CELL` and `REFUSE_DATA`; the base data of
`domain/domain.lang` (`DecE`, `BallotA`, `DecA`, `Bit`, `Address`, `CMon`,
`Voucher M`, `Claim M`, `FreeMon A`); the dependent eliminator `ind` for
`ℕ` and for each domain family; a recursive field with the uniform
parameters of its family; the R1 free monoid class; `natCMon` in
`examples/assets.lang`; the `laws` count of `langc check --json` (S2a).
S2b: the dependent `ind` on the host `Option`; in `domain/domain.lang`,
`Kappa` with the checks W1 and W2, `Tally`, `TallyA`, `tau`, `theta_t`,
`Amd_tA`, `F = theta o tau`, `T M Z` with its Kleisli laws, and the
transcript fold `tSem` with Thm 3.1; the S2b law rows of `docs/PLAN.md`
section 6 in `examples/kappa.lang`.
S2c: in `domain/domain.lang`, the escrow state `St M`, `Receipt M`,
`Ledger M`, `Motion`, `Vote`, `Escrow M`, the 10 operations (`runDeposit`
to `runEnact`, `Op M`, `opStep`) and Thm 4.3 as a general proof
(`enactEscrow`); in `examples/escrow.lang`, the S2c law rows of
`docs/PLAN.md` section 6: law points for Invariant I, Cor 4.2,
Conservation and Thm 4.5 on one valid transcript, and the S2c law points
of Prop 3.3 and 3.4.
S2d: in `examples/escrow.lang`, the Prop 3.3 tests on a view with `pos`
erased (D73) and the Prop 3.4 quorum law points (178 of 178 laws); the
open items O-off-1 to O-off-8 ruled (`docs/PLAN.md` section 10); `SPEC.md`
sections 1, 3, 4, 7 and 8 filled.
S3: the Wasm for the clear meaning; theta as the data type `Rule`
(Q-S3-1); each run-path `ind` lowered as its paramorphism; a word-stream
codec for each domain type with a stream form, and the stream entries of
`--words` (`SPEC.md` section 7); `langc eval --words`; the node entry
points in `examples/node.lang` and the client entry points in
`examples/client.lang`.
S4: the core types `Digest`, `Key`, `VKey` and `Sig`; `hashOf tag T x`,
the Poseidon2 hash (BN254, t = 3, Q-C4) of the word stream of `x : T`
with a domain tag 1 to 5 (Q-S4-1, Q-S4-2); `merkleRoot` (fixed depth 16,
Q-S4-3); `Entry` and the hash chain step `chainStep` in
`domain/domain.lang` (Q-S4-9, Q-S4-16); `frostVerify vk T msg sig`, the
FROST(Ed25519, SHA-512) verify with the cofactored check (Q-C1, Q-S4-12,
Q-S4-14; verify only, Q-S4-4); a C meaning for each, and the Wasm kernels
of `langc build` (Q-C6).
S5: the C TFHE core `src/front/tfhe.c` (CGGI over Z/2^64, the tfhe-rs
1.8.0 set of Q-S5-1; Q-C2); the Wasm TFHE kernels of `src/wasm.c` (the
f64 FFT, the key switch, the modulus switch and the PBS; Q-S5-2); the
`u64` radix of 32 blocks (Q-S5-7); the FHE circuit IR as a C circuit
table in `src/front/fhe.c` and `langc fhe N` (Q-S5-6); the public-key
ballot encryption of `build/tfhe-client.wasm` (Q-S5-4, Q-S5-8, Q-S5-9);
the equation (1.1) differential on the encrypted chain at N 7 in
`make check` (Q-S5-3, Q-S5-10).
S6a: the key shares over the 192-bit prime field in `src/front/tshare.c`
(Q-S6-2, Q-S6-4, Q-S6-8; n 5, t 2, Q-S6-9); the squash set to 2^128 and
the squash PBS in `src/front/squash.c` (Q-S6-1, Q-S6-12;
`make check-squash`, Q-S6-13); the threshold decryption with dealt flood
noise in `src/front/tdec.c` (Q-C7, Q-S6-14, Q-S6-15), with C test keys.
S6b: the MPC key generation in `src/front/tkeygen.c` with 5 semi-honest
parties (Q-S6-3 (c), Q-S6-9, O10): the coin toss for the public masks, the
shared random bits and the party noise TUniform(b - 1) (Q-S6-10); the
openings into the KSK, BSK, pk, cast KSK and squash BSK; the S5 chain and
the threshold decryption under the MPC keys (Q-S6-18); the masked
re-encryption from epoch e to epoch e+1 (Q-S6-6 (c), Q-S6-19 (b),
Q-S6-20 (a)); `make check-mpc` (Q-S6-17).
S7: the ZK circuit IR and native C Ligero prover (`src/front/zk.c`,
`zkread.c`, `fr.c`, `ntt.c`, `merkle.c`, `lig.c`) across membership, ballots,
shares, and MPC openings; `build/tfhe-client.wasm`; `make check-lig`
(DONE 2026-11-20).
S8: the Wasm Ligero verifier `build/lig-kernel.wasm` and member node / public
verifier `build/charter-node.wasm`; recorded transcript tests in
`test/nodetr.h`; `make check-node` (DONE 2026-12-02; carried: 5c3 other 4 FHE
stages in `charter-node.wasm`, 5e long transcripts in `make check-node`, both
post-S10 limits per Q-S10-1 and Q-S10-2).
S8b: protocol-level malicious-security layer over the S6b MPC (DONE
2026-12-03, USER ruling; historical S6b rows remain semi-honest): RFC 8032
Ed25519 signer (`src/front/ed25519.{h,c}`), authenticated simulated transport
(`src/front/mpctrans.{h,c}`), echo / bounded Dolev-Strong broadcast with
digest chain and commit-agree-reveal coin toss (`src/front/mpcbcast.{h,c}`),
complaint/defense + equivocation exclusion + masked degree-2t recovery +
quorum abort (`src/front/mpcfault.{h,c}`), S7 Ligero ZK protocol hooks
(`src/front/mpczk.{h,c}`), full attack matrix (`make check-mpc-mal`,
`build/mpcmaltool`), migrated 2-epoch ceremony (`make check-mpc`,
`build/mpctool`), and security argument (`docs/MPC-SECURITY.md`). U6 close
gate (D448, D449): `check-clang` 0 warnings (9 targets), `check-mpc-mal`
1048 checks 0 FAIL (98.15 s, peak 315264 KiB), `check-mpc` passed (613.71 s,
peak 1032896 KiB / 1.0 GiB), A/B `make check` 4/4 EXIT 0 (a1 422.93 / b1
404.74 s, a2 409.42 / b2 399.90 s; +4.49%/+2.38% accepted D449; pbs < 138 ms),
`wasm-validate` 3/3 unchanged. O10 CLOSED 2026-12-03 (USER ruling D450) for
S8b scope only, referencing `docs/MPC-SECURITY.md` Section 5 Non-Claims.
S9: agent adoption deliverables (DONE 2026-12-04, U1..U6): U1 re-gate of S8b
commit `63f415d8` / tree `86183480` PASS (`make check-mpc-mal` 1052 checks,
`make check-mpc`, `make check`); five graded examples in `examples/graded/`
(4 valid + 1 refused + `expect.txt`) and `skills/charter-lang/{SKILL.md,
grammar-card.md}`; stdio JSON-RPC 2.0 MCP server `langc mcp` (`src/mcp.{h,c}`,
tools `check`, `fmt`, `list-base`, `show-law`); C MCP harness `test/mcptool.c`
and `test/mcp/{requests,responses}.jsonl` (`mcp: 33 checked`); offline proxy
token counter `test/tokcount.c`, `docs/TOKEN-BASELINE.md`, and
`docs/token-baseline/{escrow-task.lang,escrow_task.py,escrow_task.rs}` (642 vs
1700 tokens, ratio 2.65 half up); 11/11 mutants killed across U2/U4/U5. U6
close gate + ruling (d) close A/B (D469): `check-clang` 0 warnings (11
targets), A/B `make check` 4/4 EXIT 0 (A 78 lines, B 72 lines; a1 545.69 / b1
570.82 s, -4.40%; a2 493.28 / b2 625.76 s, -21.17%; pbs 80.5..98.0 ms < 138
ms; peak <= 494352 KiB < 4 GiB), `wasm-validate` 3/3 unchanged. O7 CLOSED
2026-12-04 per Q-S9-6 (a); at S9, O6 stayed OPEN and 5c3 and 5e were carried
to S10 (Q-S9-8).
S10: close (DONE 2026-12-05, U1..U4; docs only, no C, Wasm or gate code
change). U1 re-gate of S9 commit `6cbe5ed9` / tree `35761611` PASS
(`check-clang` 11 targets, `sh test/gate.sh` `gate: 0 failures`); U2
`docs/STATUS.md` and `docs/VALIDATION.md` `## S0` to `## S8`; U3 final gate
on the full matrix (Q-S10-6 (a), 4 GiB watcher): 9 serial steps EXIT 0,
0 FAIL (`check-clang` 11 targets, `check` 78 lines pbs 74.1 ms,
`check-squash`, `check-mpc-mal` 1052 checks, `check-mpc`, `check-node` 7
sets peak 2850688 KiB, `check-lig` 1115 rows peak 2841696 KiB,
`wasm-validate` 3/3 unchanged); U4 close docs and `docs/VALIDATION.md`
`## S10`. The plan is CLOSED (no later slice in `docs/PLAN.md` section 9).

Planned or out of scope (`docs/PLAN.md` sections 7, 9, 10 and
`docs/MPC-SECURITY.md` Section 5). Do not cite these as built:
- the S8b Non-Claims in `docs/MPC-SECURITY.md` Section 5 (real OS network,
  side-channel hardening, per-coefficient full-ceremony Ligero, mechanized
  proof, FROST DKG, honest-entropy proof / GOD coin toss).
- post-S10 limits (Q-S10-1 to Q-S10-4):
  - 5c3: the other 4 FHE stages in `charter-node.wasm` (Q-S10-1).
  - 5e: long transcripts in `make check-node` (Q-S10-2; records: S8 U3
    D301 and the S10 U3 gate).
  - O6: OPEN, a post-S10 design limit (Q-S10-3). A change of FHE scheme or
    proof system is outside `enact`, and there is no proof that `sem` does
    not change (L636).
  - the general proofs of Invariant I and Conservation: OPEN (Q-S10-4). The
    law points in `examples/escrow.lang` are the checked evidence.

## Commands that work now

- `make check`: build `build/langc` with tcc and run the gate.
- `make check-clang`: compile all 11 C targets with clang and repo flags.
- `make check-mpc-mal`: build `build/mpcmaltool` (`cc -O2`) and run the S8b
  malicious-security MPC attack matrix and S7 Ligero ZK hooks (not in
  `make check`, Q-S8b-7).
- `make check-mpc`: build `build/mpctool` (`cc -O2`) and run the 2-epoch MPC
  ceremony over the S8b protocol (not in `make check`, Q-S6-17).
- `make check-squash`, `make check-lig`, `make check-node`: standalone heavy
  gates (not in `make check`).
- `build/langc check PROG`: check a program.
- `build/langc check --json PROG`: the same check, with JSON diagnostics
  and a progress line.
- `build/langc fmt PROG`: print the canonical text of the program.
- `build/langc eval PROG NAME [ARGS...]`: print the normal form of `NAME`.
- `build/langc ir PROG` and `build/langc abi PROG`: print the IR and the
  entry names.
- `build/langc build PROG -o OUT`: write the Wasm module.
- `build/langc fhe N`: print the FHE circuit table at N ballots (1 to 8).
- `build/langc mcp`: run the stdio JSON-RPC 2.0 MCP server (tools `check`,
  `fmt`, `list-base`, `show-law`).
- `build/mcptool`: run the 33 MCP stdio checks (`test/mcp/{requests,responses}.jsonl`
  and computed graded/refusal rows; part of `make check`).
- `build/tokcount`: print the offline proxy token table for
  `docs/token-baseline/` (checked against `docs/TOKEN-BASELINE.md` in
  `make check`).

## Rules for a change

- `design/DESIGN.md` sections 1 and 2 are USER text. Do not edit them. Do
  not edit `design/OFFCHAIN-ESCROWDAO.html`.
- Admit no type constructor that `docs/PLAN.md` section 2 does not list.
- Admit no base name that `docs/PLAN.md` section 3 does not list.
- No em-dash or en-dash outside the two design files. The gate checks it.
