# Validation

This file is the gate record of charter-lang. It has one section for each
slice of `docs/PLAN.md` section 9, S0 to S10. Each section gives the scope
and the gate of the slice. The gate numbers of S0 to S8 are the numbers of
`docs/PLAN.md` section 9. The S10 close record includes the U1 re-gate,
the U2 docs gate, the U3 full-matrix run and the U4 post-doc gate.

The plan closed on 2026-12-05. S10 validated the runtime from S9 commit
`6cbe5ed90ae41f2ec7aee5d6d9821851a01cd3a0` on macOS arm64. TinyCC builds
`build/langc` and most test tools. Clang builds the optimized TFHE and
MPC tools. The recorded Wasm runs use Node v23.10.0 through
`test/run-wasm.mjs`. `wasm-validate` checks `build/tfhe-client.wasm`,
`build/lig-kernel.wasm` and `build/charter-node.wasm`.

Gate commands in the `Makefile` include `make check-clang` (C syntax and
warning checks) and `make check` (builds the tools and Wasm modules, then
runs `test/gate.sh`, `test/review.sh` and the C test tools). The member-node
transcript tests for `build/charter-node.wasm` run in `build/ligtool` under
`make check`. `make check-node` compares `build/lig-kernel.wasm` with the
native Ligero verifier across seven proof sets. Other standalone targets
are `make check-lig` (Ligero proof rows), `make check-squash`,
`make check-mpc` (MPC key generation) and `make check-mpc-mal`
(malicious-security attack matrix).

The recorded S10 runs were serial and used a fail-closed watcher outside
the sandbox. The watcher kills a run whose process tree exceeds 4 GiB
RSS (ruling 10-04, D159). The PBS budget is 138 ms for one Wasm PBS (O4).

## S0 (seed)

Scope: seed from the `tcc-wasm` kit; DESIGN, PLAN, README, AGENTS.

Gate: kit gate EXIT 0; dash scan clean.

## S1 (front end)

Scope: front end on the leaf surface (Q9); R1 cells and `REFUSE_CELL`,
`REFUSE_DATA`; base enums, `Nat`, `Bit`, `A` as `CMon` (Pi parameter, Q8),
records (Q1, Q2, Q4, Q6); `langc fmt`; `langc check --json` with fix hints
and counts.

Gate: fmt round-trip; one JSON shape test per refusal code; R1 refusal
rows; kit regressions pass.

## S2a (checker formers)

Scope (O8, O9; USER 2026-10-27 "Split S2a/S2b (Recommended)"): a dependent
`ind` for `Nat` and for each domain family; a recursive field with the
uniform parameters of its family; `FreeMon` in place of `Stack` and
`Tree`; the `Nat` instance of `CMon`; the `laws` count.

Gate: rows for `ind` and uniform recursion in the tools; a mutant of each
former is killed; kit regressions pass on `FreeMon`.

## S2b (domain prelude in the clear, part 1)

Scope (Q-S2b-1): `kappa` and W1 to W3; `Tally`, `theta` and `Amd` (Q7)
with orbit constancy; `T` as the composite with a dependent `ind` on
`Option` (Q5, Q-S2b-2) and the Kleisli laws; the transcript fold and
Thm 3.1; law discharge of the S2b rows (section 6).

Gate: each S2b law row discharged on the examples; mutants of `theta`, W1
and the `Option` `ind` reduction are killed.

## S2c (domain prelude in the clear, part 2)

Scope (Q-S2b-1, Q-S2c-1): the state types; the 10 operations (3.2) and
their `tSem` fit; Invariant I, Cor 4.2, Conservation, Thm 4.3, Thm 4.5;
the SPEC 5 and 6 rows of the S2c types and operations; law discharge of
the S2c rows (section 6).

Gate: each S2c law row discharged on the examples (Invariant I, Cor 4.2,
Conservation and Thm 4.5 as law points, D68; Thm 4.3 as a general proof);
the mutant of Invariant I is killed.

## S2d (domain prelude in the clear, part 3)

Scope (Q-S2c-1): Prop 3.3 and 3.4 (tests); O-off-1 to O-off-8 (Q10 (a));
SPEC stubs 1, 3, 4, 7 and 8; README and AGENTS.

Gate: each S2d law row discharged on the examples (Prop 3.3 as law points
on a view, D73; Prop 3.4 as quorum law points, the honest-signer part at
S8); the mutant M4 is killed; SPEC has no placeholder quote.

## S3 (Wasm for the clear meaning)

Scope: Wasm for the clear meaning (client and node entry points).

Gate: wasm-validate; differential against `langc eval`, 0 mismatches.

## S4 (hashes and signature checks)

Scope: Poseidon2 (Q-C4), Merkle root, PRF, hash chain; FROST verify
(Q-C1).

Gate: published test vectors (RFC 9591 Appendix E; Poseidon2 reference
vectors for the chosen field).

## S5 (TFHE runtime and FHE circuit IR, DONE 2026-10-31)

Scope (Q-C2, Q-C6): the TFHE runtime and the FHE circuit IR (5.3).

Gate: equation (1.1) differential on each FHE circuit; PBS time budget
recorded. The budget is 138 ms for one Wasm PBS (O4). The encrypted chain
at N 7 (1503 Wasm PBS) runs in `make check`. S5 gate: `make check`
307.82 s, checktool 234.81 s; a clean checktool 322.6 s (the USER accepted
it, Q-S5-10).

## S6a (TFHE key shares and threshold decryption, DONE 2026-11-01)

Scope: shares of the TFHE keys over the 192-bit prime field
p = c x 2^13 + 1 (Q-S6-2, Q-S6-8) with SHA-512 share commitments
(Q-S6-4); the squash set to 2^128 (Q-S6-1); threshold decryption with
noise flooding (Q-C7) with C test keys.

Gate: equation (1.3) test for decryption; decrypt after the squash equals
the clear value. S6a gate: `make check` 357.60 s (load average 10.33 at
the start), checktool 235.44 s, `make check-squash` 97.47 s (one squash
BSK, 812 MB). The tdec rows (n 5, t 2): the messages 0 to 15 with
S = {1, ..., 5}, the 10 sets of 3, the 32 blocks of p, no phase for a set
of 2, a bad set or one changed partial, the flood row and the flood sign
row (Q-S6-15).

## S6b (MPC key generation, DONE 2026-11-01)

Scope: MPC key generation at enact (Q-C5 (b), n 5, t 2; Q-S6-3, Q-S6-9,
Q-S6-10); masked re-encryption at enact (Q-S6-6).

Gate: decrypt after the key switch equals the clear value. S6b gate:
`make check` 310.71 s (load average 10.40 at the start), checktool
235.51 s, `make check-squash` 98.37 s, `make check-mpc` 551.79 s (load
average 7.93 at the start; two MPC key sets: keys 165.2 s, keys e+1
165.1 s; peak 0.94 GiB). The MPC rows (n 5, t 2): the coin toss, the
openings into the KSK, BSK, pk, cast KSK and squash BSK, the S5 chain
(1390 PBS) and the tdec rows under the MPC keys, the re-encryption rows
from epoch e to epoch e+1 (4 blocks of m and the 32 blocks of the credit
q2). These rows are semi-honest; S8b adds malicious security.

## S7 (ZK circuit IR and Ligero proofs, DONE 2026-11-20)

Scope: ZK circuit IR writer (5.2) and the four statement families:
membership, ballots, shares and MPC openings; seven units,
`W/S7-NOTES.md` (Q-S7-1 to Q-S7-4); PLANNED 2026-11-02.

Gate: each statement has a Ligero proof in C (Q-S7-1 re-ruled 2026-11-10,
Q-L1 to Q-L3): the prover refuses a false witness and a forged proof does
not verify; the proof rows are in `make check-lig`, cheap rows only in
`make check`. S7 gate (USER ruling, Ligero rulings (a), (c) and (d)):
`make check` 625.95 s, `make check-lig` 4617.45 s (8 modes, 1115 lig rows:
762 accept, 347 refuse, 6 no row, 0 FAIL; peak tree sum RSS 3797120 KiB),
`make check-clang` and wasm-validate passed. Ruling (c): all four
statement families pass `make check-lig`. Ruling (d): the relative A/B
rule replaces the 360 s cap of `make check`. Built at U7: the client
module `build/tfhe-client.wasm` (exports pkenc, vote and motion), the
native reader `src/front/zkread.c` and the client rows. Carried to S8:
Wasm verification of the proofs.

## S8 (member node and public verifier in Wasm, DONE 2026-12-02)

Scope: member node and public verifier in Wasm; six units,
`W/S8-NOTES.md` (Q-S8-1 to Q-S8-8); PLANNED 2026-11-22.

Gate: equation (1.2) on recorded transcripts; a changed entry is refused.
S8 gate (USER ruling, Q-S8-43): U1..U5 done (`build/lig-kernel.wasm`
45064 B, `build/charter-node.wasm` 304852 B, `test/wkframe.h`,
`test/nodetr.h`, `test/lig-gopenksk.txt`).

- D301 U3 `make check-node` 7 sets EXIT 0 (0 FAIL, 1 skip `pke` Q-S8-11,
  peak 2692032 KiB).
- D415 5d gate EXIT 0 (12 Wasm node calls including all 6 Q-S8-17
  re-signed mutations, 2 probes, single honest check 3504.872 ms arm64
  node v23.10.0, 0 FAIL).
- D417 5/5 U5 mutants KILLED and `make check-clang` 0 warnings.
- D418 U5 same-session A/B 4/4 `make check` EXIT 0 under the 4 GiB
  watcher (a1 417.20 s / b1 323.27 s, a2 465.80 s / b2 329.71 s,
  +29.06%/+41.28% delta accepted Q-S8-42, peaks 453..507 MiB,
  `words: 41 checked`, `wasm-validate` 3/3).
- D420 U5 close. Carried: 5c3 other 4 FHE stages (Q-S8-40), 5e long
  transcripts in `check-node` carried to S10 (Q-S8-41, Q-S8-43), O10
  protocol work to S8b (Q-S8-5).

## S8b (malicious-security MPC layer, DONE 2026-12-03)

Date: 2026-12-03. Base commit: `13d47e59720c20c979f1db679bc71269af58f577`
(tree `28dccc6255125754551c6c7f8a908b9be96e0758`). Host: macOS arm64, `tcc`,
`cc` (`clang`), `node` v23.10.0, `wasm-validate`. Security argument and
explicit Non-Claims: `docs/MPC-SECURITY.md`. Historical S6b rows remain
labeled semi-honest; S8b is the malicious-security layer on top of S6b.

Full S8b close gate (`W/s8b-u6-gate.zsh`, log `W/s8b-u6-gate.log`, D448,
outside sandbox, fail-closed `ps=739`, 4 GiB tree-RSS watcher) exited 0:

- `make check-clang`: rc 0, 0 stderr lines (0 warnings across all 9 targets).
- `make check-mpc-mal` (`build/mpcmaltool`, `cc -O2`, new S8b target,
  Q-S8b-7): EXIT 0, `mpcmaltool: passed (1048 checks, 0 FAIL)`, 98.15 s real
  (82.24 s user, 1.61 s sys), peak tree RSS 315264 KiB. Covers all 5 attack
  groups (transport, echo/Dolev-Strong broadcast + coin toss,
  complaint/defense + masked degree-2t recovery, real S7 Ligero proofs across
  all 6 statement families `gtoss`/`gdeal`/`gbit`/`gopen`/`gword`/`gflood`,
  and 0/1/2/3-cheater E2E continuation and quorum abort).
- `make check-mpc` (`build/mpctool`, `cc -O2`, migrated to S8b authenticated
  protocol in U5): EXIT 0, `mpc key set rows: passed`, 0 FAIL, 613.71 s real
  (578.80 s user, 10.64 s sys), peak tree RSS 1032896 KiB (1.0 GiB).
- Same-session A/B `make check` under ruling (d) (serial, order A1 B1 A2 B2;
  A = S8b tree, B = `git archive` of HEAD `13d47e59`): all 4 runs EXIT 0,
  0 FAIL. a1 422.93 s real (376.90 user, peak 591872 KiB, pbs 77.2 ms),
  b1 404.74 s real (373.26 user, peak 514656 KiB, pbs 76.4 ms),
  a2 409.42 s real (375.55 user, peak 510368 KiB, pbs 78.1 ms),
  b2 399.90 s real (371.28 user, peak 517600 KiB, pbs 74.6 ms). Deltas A - B:
  +18.19 s (+4.49%, user +3.64 s) and +9.52 s (+2.38%, user +4.27 s),
  accepted by USER ruling D449 (Q-S8b-7) as the S8b A/B record (no rerun);
  pbs < 138 ms budget in all 4 runs.
- `wasm-validate` 3/3 pre and post rc 0 on `build/tfhe-client.wasm`
  (`0e867d23`), `build/lig-kernel.wasm` (`b6e08269`), and
  `build/charter-node.wasm` (`7ddead25`), byte-identical to S8.
- Mutation testing across U1..U4 killed 20 of 20 implementation mutants
  (5 each in D429, D433, D437, D442).
- O10 ruling (D450, 2026-12-03, USER): O10 CLOSED in `docs/PLAN.md` for the
  S8b scope only, with explicit reference to `docs/MPC-SECURITY.md` Section 5
  Non-Claims (items 1..7); historical S6b rows remain semi-honest.

## S9 (agent adoption: SKILL.md, langc mcp, token baseline, DONE 2026-12-04)

Date: 2026-12-04. Base commit: `63f415d84b04150813397bb8d7edc192473ea7b5`
(tree `86183480a528e362d884edd6d7c69d2a7912e637`). Host: macOS arm64, `tcc`,
`cc` (`clang`), `node` v23.10.0, `wasm-validate`. Deliverables: graded
examples (`examples/graded/1..5` and `expect.txt`), agent skill
(`skills/charter-lang/{SKILL.md,grammar-card.md}`), stdio JSON-RPC 2.0 MCP
server `langc mcp` (`src/mcp.{h,c}`, `src/main.c`, tools `check`, `fmt`,
`list-base`, `show-law`), MCP test tool (`test/mcptool.c`,
`test/mcp/{requests,responses}.jsonl`), and offline proxy token baseline
(`test/tokcount.c`, `docs/TOKEN-BASELINE.md`,
`docs/token-baseline/{escrow-task.lang,escrow_task.py,escrow_task.rs}`).

- U1 re-gate of S8b commit `63f415d8` / tree `86183480` (`W/s9-u1-gate.zsh`,
  D456, outside sandbox, 4 GiB tree-RSS watcher) exited 0 (`U1 GATE EXIT 0`):
  `make check-clang` rc 0 (9 targets, 0 stderr), `make check` 72 lines EXIT 0
  (490.22 s real, pbs 80.8 ms, peak 504544 KiB), `make check-mpc-mal` EXIT 0
  (`mpcmaltool: passed (1052 checks, 0 FAIL)`, 380.00 s real, peak 301136 KiB),
  `make check-mpc` EXIT 0 (`mpc key set rows: passed`, 662.92 s real, peak
  1033232 KiB), and `wasm-validate` 3/3 unchanged.
- U4 ruling (d) A/B gate (`W/s9-u4-gate.zsh`, D464, 4 GiB watcher) exited 0:
  `make check-clang` rc 0 (10 targets, 0 stderr), direct `build/mcptool`
  1.01 s real (0.55 s user, `mcp: 33 checked`), A/B `make check` 4/4 EXIT 0
  (A 76 lines, B 72 lines: a1 470.05 / b1 446.71 s, +5.22%; a2 413.17 / b2
  409.78 s, +0.83%; mean +3.12% real / +3.35% user; accepted by USER ruling
  D464).
- Final S9 close gate + ruling (d) close A/B (`W/s9-u6-gate.zsh`, log
  `W/s9-u6-gate.log`, D469, outside sandbox, fail-closed `ps=836`, 4 GiB
  tree-RSS watcher) exited 0 (`U6 GATE EXIT 0`):
  - `make check-clang`: rc 0, 0 stderr lines (0 warnings across all 11
    targets).
  - Direct `build/mcptool`: EXIT 0, 1.02 s real (0.67 s user, 0.24 s sys),
    peak tree RSS 4368 KiB, `mcp: 33 checked (15 golden, 13 computed, 1
    list-base, 4 show-law)`.
  - Direct `build/tokcount`: EXIT 0, 0.00 s real (0.00 s user, 0.00 s sys),
    peak tree RSS 2688 KiB (`escrow-task.lang` 1777 bytes / 1707 code points /
    642 tokens vs `escrow_task.py` 733 + `escrow_task.rs` 967 = 1700 tokens,
    ratio 2.65 half up).
  - Same-session close A/B `make check` under ruling (d) (serial, order
    A1 B1 A2 B2; A = S9 tree, 78 lines; B = `git archive` of HEAD `63f415d8`,
    72 lines): all 4 runs EXIT 0, 0 FAIL, `gate: 0 failures`.
    a1 545.69 s real (468.53 user, 33.12 sys, peak 479712 KiB, pbs 98.0 ms),
    b1 570.82 s real (455.41 user, 30.47 sys, peak 494352 KiB, pbs 80.5 ms),
    a2 493.28 s real (432.54 user, 27.44 sys, peak 459216 KiB, pbs 91.5 ms),
    b2 625.76 s real (504.32 user, 34.56 sys, peak 457216 KiB, pbs 97.6 ms).
    Deltas A - B: pair 1 -25.13 s (-4.40% real, +13.12 s / +2.88% user),
    pair 2 -132.48 s (-21.17% real, -71.78 s / -14.23% user), mean -78.805 s
    (-13.17% real) and -29.33 s (-6.11% user). Ruling (d) passes (A faster
    than B in both pairs); pbs 80.5..98.0 ms < 138 ms budget in all 4 runs;
    peak tree RSS <= 494352 KiB < 4 GiB.
  - Added `make check` rows in A (78 vs B 72): 2 new `check-clang` targets
    (`test/mcptool.c`, `test/tokcount.c`), `graded: 4 checked, 0 failed`,
    `graded refusals: 1 checked`, `fmt: 72 canonical, 3 non-canonical pairs`
    (up from 67), `mcp: 33 checked (15 golden, 13 computed, 1 list-base, 4
    show-law)`, and `token baseline: escrow-task ok, counts match, ratio half
    up`.
- `wasm-validate` 3/3 pre and post rc 0 on `build/tfhe-client.wasm`
  (`0e867d23`), `build/lig-kernel.wasm` (`b6e08269`), and
  `build/charter-node.wasm` (`7ddead25`), byte-identical to S8 and S8b.
- Mutation testing across U2, U4, and U5 killed 11 of 11 mutants (2 in U2
  D459, 5 in U4 D463, 4 in U5 D466).
- O7 CLOSED 2026-12-04 per Q-S9-6 (a) (`test/tokcount.c`,
  `docs/TOKEN-BASELINE.md`); O6 stays OPEN; carried S8 items 5c3 and 5e stay
  carried to S10 (Q-S9-8).

## S10 (close: STATUS, VALIDATION, final gate, DONE 2026-12-05)

Date: 2026-12-05. Base commit: `6cbe5ed90ae41f2ec7aee5d6d9821851a01cd3a0`
(tree `3576161103a7e87b0c85b117fb65e9264bc14026`, the S9 commit with the
USER review fix of `test/gate.sh`, D472). Host: macOS arm64, `tcc`, `cc`
(`clang`), `node` v23.10.0, `wasm-validate`. S10 changes no C, Wasm or
gate code, so it has no mutant loop and no ruling (d) A/B. Deliverables:
`docs/STATUS.md`, this file (a real header and `## S0` to `## S8`, with
`## S8b` and `## S9` kept, and this section), and the S10 status in
`README.md`, `AGENTS.md` and `docs/PLAN.md`.

- U1 re-gate of S9 commit `6cbe5ed9` / tree `35761611` (D476,
  `W/s10-u1-gate.zsh`, log `W/s10-u1-gate.log` `72f0e1fc`, outside the
  sandbox, fail-closed `ps` guard, 4 GiB tree-RSS watcher) exited 0
  (`U1 GATE EXIT 0`, `killed=0` on all 3 steps):
  - `make check-clang`: rc 0, 11 targets, 0 stderr, 3.67 s real / 1.75 s
    user / 1.12 s sys, peak 39808 KiB.
  - `make` of the 10 `check` file prerequisites: rc 0, all up to date,
    0.01 s real, peak 1424 KiB.
  - `sh test/gate.sh`: rc 0, 17 lines, 0 FAIL, 66.20 s real / 42.82 s user
    / 17.44 s sys, peak 243984 KiB: `examples: 15 checked, 0 failed`,
    `graded: 4 checked, 0 failed`, `graded refusals: 1 checked`,
    `evals: 33 checked`, `differential: 1094 cases, 0 mismatches`,
    `wasm: 24 modules valid`, `mcp: 33 checked (15 golden, 13 computed, 1
    list-base, 4 show-law)`, `token baseline: escrow-task ok, counts match,
    ratio half up`, `gate: 0 failures`.
  - `git diff --check` rc 0; HEAD and tree unchanged.
- U2 docs gate (D479, `W/s10-u2-gate.zsh`, log `W/s10-u2-gate.log`
  `69f52ab1`, same guard and watcher) exited 0 (`U2 GATE EXIT 0`): the
  placeholder scan, the non-ASCII scan and the dash scan have no row; each
  repo path named in `docs/STATUS.md` and this file exists; the `## S0` to
  `## S8` numbers equal the section 9 rows; `make check-clang` rc 0 (11
  targets, 0 stderr, 4.08 s real, peak 51808 KiB); the `check` file
  prerequisites rc 0 (0.01 s real, peak 880 KiB); `sh test/gate.sh` rc 0
  (17 lines, 0 FAIL, 88.11 s real, peak 288256 KiB, `graded: 4 checked, 0
  failed`, `graded refusals: 1 checked`, `token baseline: escrow-task ok,
  counts match, ratio half up`, `gate: 0 failures`); `git diff --check`
  rc 0.
- U3 full-matrix gate on the S9 runtime with the U2 docs (Q-S10-6 (a), D482,
  `W/s10-u3-gate.zsh`, log `W/s10-u3-gate.log` `667f676a`, outside the
  sandbox, fail-closed `ps` guard, `os.setsid()` and `killpg`, 4 GiB
  tree-RSS watcher, 2026-12-04 18:39:24 to 2026-12-05 02:16:07) exited 0
  (`U3 GATE EXIT 0`; 9 serial steps, each rc 0, 0 FAIL, `killed=0`; HEAD,
  tree and the 3 doc shas the same at start and end):
  1. `wasm-validate` (pre): rc 0, 3/3 OK, 0.08 s real / 0.04 s user /
     0.02 s sys, peak 416 KiB.
  2. `make check-clang`: rc 0, 11 targets, 0 stderr, 3.20 s real / 1.68 s
     user / 0.98 s sys, peak 51664 KiB.
  3. `make check`: rc 0, 78 lines, 0 FAIL, 442.67 s real / 382.36 s user /
     23.65 s sys, peak 512832 KiB, `pbs: 74.1 ms (budget 138 ms)`,
     `examples: 15 checked, 0 failed`, `graded: 4 checked, 0 failed`,
     `graded refusals: 1 checked`, `fmt: 72 canonical, 3 non-canonical
     pairs`, `words: 41 checked`, `mcp: 33 checked (15 golden, 13 computed,
     1 list-base, 4 show-law)`, `token baseline: escrow-task ok, counts
     match, ratio half up`, `wasm kernel rows: passed (259 calls)`,
     `node check rows: passed (12 calls)`, `node transcript rows: passed (5
     entries)`, `gate: 0 failures`.
  4. `make check-squash`: rc 0, 6 lines, 0 FAIL, 111.91 s real / 102.75 s
     user / 3.09 s sys, peak 915168 KiB, `squash pbs noise: B below 2^66,
     2^40 B below 2^106, Delta_128 / 2 = 2^122`, `squash pbs rows: passed`,
     `tdec squash rows: passed`.
  5. `make check-mpc-mal`: rc 0, 9 lines, 0 FAIL, 77.27 s real / 74.01 s
     user / 1.21 s sys, peak 464624 KiB, groups 1 to 5 ok (43 / 323 / 397 /
     534 / 1052), `mpcmaltool: passed (1052 checks, 0 FAIL)`.
  6. `make check-mpc`: rc 0, 17 lines, 0 FAIL, 767.10 s real / 596.06 s
     user / 18.88 s sys, peak 1032144 KiB, `mpc keys: tkeygen_keys 170.1 s`,
     `mpc keys e+1: tkeygen_keys 171.8 s`, `mpc chain rows: 54.69 s, 1390
     PBS`, `mpc reenc rows: 190.85 s`, `mpc key set rows: passed`.
  7. `make check-node`: rc 0, 624 lines, 0 FAIL, 20913.92 s real (the wall
     time includes host sleep; CPU time 4646.47 s) / 4548.13 s user /
     98.34 s sys, peak 2850688 KiB; 7/7 sets passed (`member` 30/30, `full`
     1/1, `pke` 49/49 with 1 skip, `split` 105/105, `keygen` 22/22,
     `classes` 8/8, `client` 38/38): 253 rows verified `wasm = native`,
     1 skip in `pke` (`log k 15, above the Wasm cap 14`, Q-S8-11).
  8. `make check-lig`: rc 0, 1327 lines, 0 FAIL, 5077.27 s real /
     4691.67 s user / 67.85 s sys, peak 2841696 KiB (below the 4 GiB cap,
     4194304 KiB); 8 modes (`build/ligzk`, `member`, `full`, `pke`,
     `split`, `keygen`, `cases` 88 rows, `client`); 1115 lig rows: 762
     accept ok, 347 refuse ok, 6 no row (the same counts as S7).
  9. `wasm-validate` (post): rc 0, 3/3 OK and unchanged
     (`build/tfhe-client.wasm` `0e867d23`, `build/lig-kernel.wasm`
     `b6e08269`, `build/charter-node.wasm` `7ddead25`, the same as S9);
     `git diff --check` rc 0.
- U4 post-doc gate after updating `README.md`, `AGENTS.md`,
  `docs/PLAN.md`, `docs/STATUS.md` and this file (D485,
  log `W/s10-u4-gate.log` `6c019727`): `U4 GATE EXIT 0`.
  `make check-clang` passed all 11 targets with 0 stderr,
  `sh test/gate.sh` reported `gate: 0 failures` (76.60 s real,
  peak 368064 KiB), all three Wasm modules validated with unchanged
  hashes, and `git diff --check` passed.
- Rulings Q-S10-1 to Q-S10-6 (D473): 5c3 (the other 4 FHE stages in
  `charter-node.wasm`) is a post-S10 limit (Q-S10-1); 5e (long transcripts
  in `make check-node`) is a post-S10 limit, with the S8 U3 D301 record
  and the U3 record above (Q-S10-2); O6 stays OPEN as a post-S10 design
  limit (Q-S10-3); the general proofs of Invariant I and Conservation stay
  OPEN, and the law points are the checked evidence (Q-S10-4); this file
  is the full record S0 to S10 (Q-S10-5); the final gate is the full
  matrix (Q-S10-6). The plan is CLOSED.
