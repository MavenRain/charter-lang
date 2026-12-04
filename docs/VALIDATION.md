# Validation

Date: YYYY-MM-DD. <Tool>: <version>. Host executable: `<path>` at
<commit>.

`<gate command>` passes: <what the gate checks and builds>, and it runs <N>
tests with zero failures. The test runner reported <S> seconds.

> Write here: one paragraph for each slice, in this form.

The <slice> review adds <N> cases in `<test file>`. They check <the forms
and the cases that work>. Refusals cover <the cases that the compiler must
refuse>.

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
