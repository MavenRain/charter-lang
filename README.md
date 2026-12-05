# charter-lang

charter-lang is a language for an escrow that a member set governs off
chain. A program states the meaning of the Off-Chain EscrowDAO note:
deposits, encrypted votes, settlement by a threshold of members,
withdrawals as vouchers, and a constitution that amends itself. The host
is TinyCC. The planned targets are Wasm (client, member node and public
verifier), a ZK circuit IR and an FHE circuit IR.

## Status (S10)

S1, S2a, S2b, S2c, S2d, S3, S4, S5, S6a, S6b, S7, S8, S8b, S9 and S10 are built; S10 closed the plan (plan CLOSED). The front end has the leaf-lang surface. `langc fmt`
prints the one canonical form, and `langc check --json` gives a JSON
diagnostic with a fix hint and the counts parsed, typed and laws (the law
definitions that type-check, as `k of m`). Rule R1 is enforced: a domain
family is a cell signature or a free monoid, or it gets `REFUSE_CELL`, and
a program cannot declare data (`REFUSE_DATA`). The checker has the
dependent eliminator `ind` for `ℕ` and for each domain family, and a
recursive field with the uniform parameters of its family (`SPEC.md` 2.7).
`domain/domain.lang` has the base data: the enums `DecE`, `BallotA`,
`DecA` and `Bit`, `Address`, the asset structure `CMon`, the records
`Voucher M` and `Claim M`, and `FreeMon A` with its monoid laws.
`FreeMon A` replaces the kit `Stack`; the kit `Tree` stays as a regression
subject. `examples/assets.lang` has `natCMon`, the `ℕ` instance of `CMon`,
with its seven laws.

S2b adds the dependent `ind` on the host `Option` (`SPEC.md` 2.7) and
these definitions in `domain/domain.lang`: the constitution `Kappa` with
the checks W1 and W2, the tallies `Tally` and `TallyA` with `tau`, the
rules `theta_t` and `Amd_tA`, `F = theta o tau`, the partial writer
`T M Z = Option (Z × FreeMon (Voucher M))` with its Kleisli laws, and the
transcript fold `tSem` with Thm 3.1 (`SPEC.md` sections 5 and 6).
`examples/kappa.lang` discharges the S2b law rows of `docs/PLAN.md`
section 6 (54 of 54 laws).

S2c adds the escrow state `St M` (`kappa`, the epoch, the entry position,
ledger, credit, the open claims, the spent receipt keys, `Gamma_E` and
`Gamma_A`; `SPEC.md` section 5) and the 10 operations of `docs/PLAN.md`
3.2 with their fit to `tSem` (`opStep`; `SPEC.md` section 6).
`examples/escrow.lang` discharges the S2c law rows of `docs/PLAN.md`
section 6 (152 of 152 laws). Thm 4.3 has a general proof (`enactEscrow`).
Invariant I, Cor 4.2, Conservation and Thm 4.5 have law points on one
valid transcript from `S_0`. Their general proofs are open.

S2d adds the tests of Prop 3.3 and 3.4 in `examples/escrow.lang` (178 of
178 laws). The Prop 3.3 tests compare a view of the state, with the
position `pos` erased (D73): two independent operations commute on the
view. Prop 3.4 has quorum law points, and its honest-signer part is a test
of S8. The open items O-off-1 to O-off-8 are ruled (`docs/PLAN.md` section
10, Q10 (a)). `SPEC.md` sections 1, 3, 4, 7 and 8 are filled. The crypto
parts are not built. `make check` passes. `docs/PLAN.md` section 9 gives
the slices.

S3 adds the Wasm for the clear meaning. `Kappa` holds theta as the data
type `Rule` (Q-S3-1). `langc build` lowers each run-path `ind` as its
paramorphism (Q-S3-5). Each domain type with a stream form has a codec in
the IR: a word stream in prefix order (`SPEC.md` section 7). With the flag
`--words`, `langc ir`, `abi` and `build` make each program def with a
stream form a stream entry, and `langc eval --words` prints the same
words. `examples/node.lang` has the node entry points (`nodeInit`,
`nodeStep`, `nodeFold`), and `examples/client.lang` has the client entry
points (the 10 run functions at `natCMon` and `clientVerdict`). The gate
compares `langc eval --words` and Wasm on 41 entry stream rows.

S4 adds the hash and the signature check. The core types `Digest` and
`Key` are elements of the BN254 scalar field. `hashOf tag T x` is the
Poseidon2 hash (BN254, t = 3, Q-C4) of the word stream of `x : T`
(`SPEC.md` section 7), with the domain tag `tag`, a literal 1 to 5
(Q-S4-1, Q-S4-2). `merkleRoot xs` gives the root of a Merkle tree of
fixed depth 16 over `xs : FreeMon Digest` (Q-S4-3). In
`domain/domain.lang`, `chainStep` gives the step of the hash chain over an
`Entry` (Q-S4-9, Q-S4-16). `frostVerify vk T msg sig` verifies the
signature `sig : Sig` on the word stream of `msg : T` under the group key
`vk : VKey`: FROST(Ed25519, SHA-512) with the cofactored check (Q-C1,
Q-S4-12, Q-S4-14). Verification rejects pure small-order public keys. Only
the verify is built (Q-S4-4). Each operation has a C meaning for
`langc eval`, and `langc build` emits Wasm kernels for
Poseidon2, SHA-512 and Ed25519 (Q-C6). The gate checks the published
vectors: the HorizenLabs Poseidon2 BN254 t = 3 vector and the RFC 9591
Appendix E.1 signature.

S5 adds the TFHE runtime and the FHE circuit IR. `src/front/tfhe.c` has
the C TFHE core: CGGI over the torus Z/2^64 with the tfhe-rs 1.8.0 set
`V1_4_PARAM_MESSAGE_2_CARRY_2_KS_PBS_TUNIFORM_2M128` (n 918, N 2048,
TUniform noise; Q-C2, Q-S5-1). `src/wasm.c` emits the Wasm TFHE kernels:
the negacyclic f64 FFT (Q-S5-2), the key switch, the modulus switch, the
blind rotation and the PBS. An encrypted value of `A` is a `u64` radix of
32 blocks of 2-bit message and 2-bit carry (Q-S5-7). `src/front/fhe.c`
gives the FHE circuit IR (`docs/PLAN.md` 5.3) as a C circuit table
(Q-S5-6): `tally4`, `tally3`, `theta`, `settle`, `credit`, `withdraw` and
`amd`, each with a static PBS count. `langc fhe N` prints the table. The
client module `build/tfhe-client.wasm` encrypts a ballot under the public
key (Q-S5-4, Q-S5-8) and casts it to the Q-S5-1 keys (Q-S5-9). The gate
runs the equation (1.1) differential on the full encrypted chain at N 7
(Q-S5-3, Q-S5-10): the cast is 113 PBS, and the 7 circuits are 1503 Wasm
PBS. One Wasm PBS takes 74.5 ms (arm64), and the budget is 138 ms (O4).

S6a adds the key shares, the squash set and the threshold decryption.
`src/front/tshare.c` (U1) shares a key over the 192-bit prime field
p = c x 2^13 + 1 (Q-S6-2, Q-S6-8) with n 5 and t 2 (Q-S6-9). The share
vector of each party has a SHA-512 commitment (Q-S6-4).
`src/front/squash.c` (U2) has the squash set to 2^128 (Q-S6-1) and the
squash PBS (Q-S6-12). `src/front/tdec.c` (U3) gives the threshold
decryption of a squash LWE. Each party in the set deals the shares of a
flood noise in [-2^106, 2^106), and the combine checks that the partials
are on one polynomial of degree t (Q-C7, Q-S6-14, Q-S6-15). The tests use
C test keys from a test dealer.

S6b adds the MPC key generation and the masked re-encryption at enact.
The 5 parties (n 5, t 2, Q-S6-9) are semi-honest (O10).
`src/front/tkeygen.c` (U4a) has the coin toss for the public masks, the
shared random bits for the key bits and the party noise TUniform(b - 1)
(Q-S6-10). U4b opens the shares into the KSK, the BSK, pk, the cast KSK
and the squash BSK. U4c runs the S5 chain and the threshold decryption
under the MPC keys (Q-S6-18). U5 does the masked re-encryption from
epoch e to epoch e+1 (Q-S6-6 (c), Q-S6-19 (b), Q-S6-20 (a)): the members
add a joint random r, the epoch e members decrypt m + r, and epoch e+1
gets Enc(m + r) - Enc(r). There is no switch key.

S7 adds the ZK circuit IR and native C Ligero prover (`src/front/zk.c`,
`src/front/zkread.c`, `src/front/fr.c`, `src/front/ntt.c`,
`src/front/merkle.c`, `src/front/lig.c`) across the four statement families
(membership, ballots, shares, and MPC openings), the client Wasm module
`build/tfhe-client.wasm`, and `make check-lig` (DONE 2026-11-20).

S8 adds the Wasm Ligero verifier `build/lig-kernel.wasm`, the member node and
public verifier module `build/charter-node.wasm`, recorded transcript tests
(`test/nodetr.h`), and `make check-node` (DONE 2026-12-02; carried: 5c3 other
4 FHE stages in `charter-node.wasm`, 5e long transcripts in `make check-node`,
both post-S10 limits per Q-S10-1 and Q-S10-2).

S8b adds the protocol-level malicious-security layer over the S6b MPC
(n 5, t 2; DONE 2026-12-03, USER ruling; historical S6b rows remain labeled
semi-honest). It adds RFC 8032 Ed25519 signing (`src/front/ed25519.{h,c}`),
an authenticated simulated message bus (`src/front/mpctrans.{h,c}`), signed
echo / bounded Dolev-Strong broadcast with a per-round digest chain and
commit-agree-reveal coin toss (`src/front/mpcbcast.{h,c}`), complaint/defense
adjudication with equivocation exclusion, 1-round masked degree-2t share
recovery and identifiable quorum abort (`src/front/mpcfault.{h,c}`), S7
Ligero ZK relation hooks (`src/front/mpczk.{h,c}`), the malicious attack
matrix (`test/mpcmaltool.c`, `make check-mpc-mal`), the migrated 2-epoch
ceremony (`test/mpctool.c`, `make check-mpc`), and the security argument in
`docs/MPC-SECURITY.md`. At the U6 close gate (D448, 4 GiB watcher):
`make check-clang` passed with 0 warnings (9 targets), `make check-mpc-mal`
passed (1048 checks, 0 FAIL, 98.15 s, peak 315264 KiB), `make check-mpc`
passed (613.71 s, peak 1032896 KiB / 1.0 GiB), same-session A/B `make check`
passed 4/4 (a1 422.93 / b1 404.74 s, a2 409.42 / b2 399.90 s; +4.49%/+2.38%
accepted by USER ruling D449 under ruling (d); pbs 74.6..78.1 ms < 138 ms),
and `wasm-validate` passed 3/3 unchanged (`0e867d23`, `b6e08269`, `7ddead25`).
O10 is CLOSED 2026-12-03 (USER ruling D450) for the S8b scope only, subject
to the explicit Non-Claims in `docs/MPC-SECURITY.md` Section 5 (items 1..7).

S9 adds the agent-adoption deliverables (DONE 2026-12-04, U1..U6): U1 re-gated
the S8b commit `63f415d8` (tree `86183480`) PASS across `make check-clang`,
`make check`, `make check-mpc-mal` (1052 checks, 0 FAIL), and `make check-mpc`.
U2..U5 add five graded examples (`examples/graded/1-deposit-settle.lang`
through `4-motion-enact.lang`, `5-refused.lang`, and `expect.txt`), the agent
skill (`skills/charter-lang/SKILL.md` and `grammar-card.md`), the stdio
JSON-RPC 2.0 MCP server `langc mcp` (`src/mcp.{h,c}`, `src/main.c`, tools
`check`, `fmt`, `list-base`, and `show-law` over in-memory `source`), the
C MCP test harness (`test/mcptool.c`, `test/mcp/{requests,responses}.jsonl`,
`mcp: 33 checked (15 golden, 13 computed, 1 list-base, 4 show-law)`), and the
offline proxy token baseline (`test/tokcount.c`, `docs/TOKEN-BASELINE.md`,
`docs/token-baseline/{escrow-task.lang,escrow_task.py,escrow_task.rs}`: 642
tokens in charter-lang vs 733 Python + 967 Rust = 1700 combined, ratio 2.65
half up). Mutation testing killed 11 of 11 mutants across U2 (2), U4 (5), and
U5 (4). U4 A/B (D464) was USER-accepted, and at the U6 close gate (D469, 4 GiB
watcher): `make check-clang` passed with 0 warnings across all 11 targets,
same-session ruling (d) close A/B `make check` passed 4/4 (A 78 lines, B 72
lines; a1 545.69 / b1 570.82 s, -4.40%; a2 493.28 / b2 625.76 s, -21.17%; mean
-13.17% real / -6.11% user; pbs 80.5..98.0 ms < 138 ms; peak
457216..494352 KiB < 4 GiB), and `wasm-validate` passed 3/3 unchanged
(`0e867d23`, `b6e08269`, `7ddead25`). O7 is CLOSED 2026-12-04 per Q-S9-6 (a);
at S9, O6 remained OPEN and S8 items 5c3 and 5e were carried to S10
(Q-S9-8).

S10 closes the plan (DONE 2026-12-05, U1..U4). S10 changes no C, Wasm or
gate code, so it has no mutant loop and no ruling (d) A/B. U1 re-gated the
S9 commit `6cbe5ed9` (tree `35761611`) PASS: `make check-clang` (11
targets, 0 stderr) and `sh test/gate.sh` (`gate: 0 failures`, 66.20 s,
peak 243984 KiB). U2 wrote `docs/STATUS.md` and the `## S0` to `## S8`
sections of `docs/VALIDATION.md`. U3 ran the final gate on the full matrix
(Q-S10-6 (a), 4 GiB watcher; 9 serial steps, each EXIT 0, 0 FAIL):
`make check-clang` (11 targets), `make check` (78 lines, pbs 74.1 ms <
138 ms), `make check-squash`, `make check-mpc-mal` (1052 checks),
`make check-mpc`, `make check-node` (7 sets, 253 rows `wasm = native`,
1 skip in `pke`, peak 2850688 KiB), `make check-lig` (1115 rows: 762
accept, 347 refuse, 6 no row; peak 2841696 KiB), and `wasm-validate` 3/3
unchanged (`0e867d23`, `b6e08269`, `7ddead25`). U4 wrote the close docs
and `docs/VALIDATION.md` `## S10`. The plan is CLOSED. The post-S10 limits
(Q-S10-1 to Q-S10-4):
- 5c3: the other 4 FHE stages in `charter-node.wasm` (theta, amd, credit,
  withdraw) are not built.
- 5e: long transcripts in `make check-node` are not added (records: S8 U3
  D301 and the S10 U3 gate).
- O6: OPEN, a post-S10 design limit. A change of FHE scheme or proof
  system is not an `enact`, and there is no proof that `sem` does not
  change.
- Invariant I and Conservation: the general proofs are OPEN. The law
  points in `examples/escrow.lang` are the checked evidence.

## When to reach for charter-lang

| Task | charter-lang? |
|---|---|
| state an escrow with deposit, settle by vote, withdraw and amend, and check its laws | yes (S2b to S2d) |
| run the clear meaning of a transcript in Wasm | yes (S3) |
| hash a value, make a Merkle root or a hash chain step, and verify a FROST signature, in `langc eval` and in Wasm | yes (S4) |
| tally encrypted ballots and update encrypted credits under TFHE, in C and in Wasm | yes (S5) |
| decrypt with a threshold of members | yes (S6a) |
| make the epoch keys at enact | yes (S6b semi-honest; S8b malicious-secure layer, O10 CLOSED for S8b scope) |
| prove membership and ballot well-formedness in a circuit | yes (S7) |
| verify a transcript as a member node or as a public verifier | yes (S8) |
| write a charter-lang program from graded examples and an agent skill | yes (S9, `skills/charter-lang/SKILL.md` and `examples/graded/`) |
| check, format, list base declarations, or inspect laws from an MCP client through `langc mcp` | yes (S9, tools `check`, `fmt`, `list-base`, `show-law`) |
| compare token counts for one escrow task against Python and Rust | yes (S9, `docs/TOKEN-BASELINE.md`) |
| an on-chain escrow on EVM | no: use escrow-lang |
| general-purpose code, strings, clocks, payment on a rail | no: excluded (`docs/PLAN.md` 3.3) |

The S8 Wasm verifier takes an approved circuit registry from the host.
Load the registry into the module's memory and pass its byte address to
`check(n, registry)` or `node_check(vk, ek, t, n, proofs, out, registry)`.
Use trusted configuration for the registry. The memory range, entry
encoding and refusal code are documented in `src/wasm_kernel.h`.

## Files

- `design/DESIGN.md`: the USER ask, the rulings and the S0 facts.
- `design/OFFCHAIN-ESCROWDAO.html`: the design note, the only domain
  source.
- `docs/PLAN.md`: rulings, the R1 reading, the base signature, the crypto
  layer, targets, laws, agent adoption, slices and questions.
- `docs/MPC-SECURITY.md`: threat model, simulation sketch, 1-to-1
  attack-to-gate-row matrix, and explicit Non-Claims for the S8b
  malicious-security MPC protocol.
- `docs/TOKEN-BASELINE.md` and `docs/token-baseline/`: offline proxy token
  counts comparing `escrow-task.lang` with `escrow_task.py` and
  `escrow_task.rs` (O7).
- `skills/charter-lang/`: `SKILL.md` and `grammar-card.md` for agents
  writing charter-lang programs.
- `examples/graded/`: four valid graded examples (`1-deposit-settle.lang` to
  `4-motion-enact.lang`) and one refused example (`5-refused.lang`,
  `expect.txt`).
- `AGENTS.md`: how an agent uses this repository.
- `SPEC.md`, `formers/`, `probe/`, `docs/STATUS.md`, `docs/VALIDATION.md`,
  `docs/host/README.md`: the kit files. The slices fill them.

## Build

`make check` builds `build/langc` with tcc and runs the gate (including
`build/mcptool` for the `mcp:` checks and `build/tokcount` for the
`token baseline:` check). `build/langc mcp` runs the stdio JSON-RPC 2.0 MCP
server (`check`, `fmt`, `list-base`, `show-law`). The gate needs node,
wasm-validate, wasm-objdump and wasm-interp.
`make check-clang` compiles the same sources (all 11 targets) with clang and
the repo flags. `make check-squash` builds `build/squashtool` with `cc -O2`
and runs the full squash PBS rows and the tdec squash rows. It makes one
squash BSK (812 MB) and takes about 104 s on a quiet machine. It is not
part of `make check` (Q-S6-13).
`make check-mpc` builds `build/mpctool` with `cc -O2`. It runs the full
2-epoch MPC keygen (epoch e and epoch e+1), the S5 chain, threshold
decryption, and masked re-encryption over the S8b authenticated protocol
(U5; U6 gate: 613.71 s, peak 1032896 KiB / 1.0 GiB). It is not part of
`make check` (Q-S6-17).
`make check-mpc-mal` builds `build/mpcmaltool` with `cc -O2` and runs the S8b
malicious-security MPC attack matrix, S7 Ligero ZK protocol hooks across all
6 statement families (`gtoss`, `gdeal`, `gbit`, `gopen`, `gword`, `gflood`),
and 0/1/2/3-cheater E2E tests (U6 gate: 1048 checks, 0 FAIL, 98.15 s, peak
315264 KiB). It is not part of `make check` (Q-S8b-7).
`make check-lig` runs the S7 Ligero proof modes (`build/ligzk`), and
`make check-node` runs Wasm Ligero verification over `build/lig-kernel.wasm`
(neither is part of `make check`).

## License

MIT OR Apache-2.0.
