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
