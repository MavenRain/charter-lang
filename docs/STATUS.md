# charter-lang status

charter-lang is a cubical type theory language for the Off-Chain EscrowDAO
note. `docs/PLAN.md` section 9 has the plan in slices S0 to S10. Slices S0
to S9 are built: the front end and checker (S1, S2a), the domain prelude in
the clear (S2b to S2d), Wasm for the clear meaning (S3), the hashes and
signature checks (S4), the TFHE runtime and FHE circuits (S5), shared TFHE
keys, threshold decryption and MPC key generation (S6a, S6b), Ligero ZK
proofs in C (S7), the member node and public verifier in Wasm (S8), the
malicious-security MPC layer (S8b), and agent adoption (S9). S10 (DONE
2026-12-05) is the close: this file, `docs/VALIDATION.md`, a final gate on
the full matrix of targets (EXIT 0), and a decision for each open item.
S10 adds no C, Wasm or gate code. The plan is CLOSED. The four items in "Carried and open items" stay open after S10.

## Implemented

- Type formers of `formers/FORMERS.md`: F1 product (records), F2
  coproduct, F3 `Option`, F5 monad (the partial writer `T`), F6 algebra
  fold (the dependent `ind` former, S2a), F9 nondependent Pi, F10 dependent
  Pi, F11 Sigma, F12 equality (`refl`, `symm`, `trans`), F13 transport and
  `cong`, and F14 universes. The domain free monoid `FreeMon` replaces
  F4's `List` (`SPEC.md`). F15 is partial:
  only `domain/domain.lang` can declare an indexed family. F7 (`unfold`)
  and F8 (`filter`) are not in the language (`SPEC.md`).
- Core types: base enums, `Nat`, `Bit`, `A` as `CMon`, records, `Option`,
  `FreeMon`, `FinSet`, `Trunc`, `Tally`, the epoch-indexed base types
  `CtA`, `CtOneHot`, `CtBit`, `DecShare` and `SigShare`, and the state
  types of the escrow domain.
- Front end (S1): lexer, parser, rule R1 cells with `REFUSE_CELL` and
  `REFUSE_DATA`, `langc fmt`, and `langc check --json` with fix hints.
- Checker formers (S2a): `ind` for `Nat` and each domain family, uniform
  recursive fields, `FreeMon`, the `Nat` instance of `CMon`, and the
  `laws` count.
- Domain prelude (S2b to S2d): `kappa`, W1 to W3, `Tally`, `theta`, `Amd`,
  `T` and the Kleisli laws, the transcript fold, the 10 operations, and the
  law rows of `docs/PLAN.md` section 6 (Thm 3.1, Invariant I, Cor 4.2,
  Conservation, Thm 4.3, Thm 4.5, Prop 3.3, Prop 3.4).
- Evaluator `langc eval`, IR and lowering, and Wasm code generation for
  the client module `build/tfhe-client.wasm`, the node module
  `build/charter-node.wasm` and the verifier kernel
  `build/lig-kernel.wasm`.
- Concrete cryptography in C: Poseidon2, Merkle root, PRF and hash chain,
  FROST verify, SHA-512, the Ed25519 signer (RFC 8032), the TFHE runtime
  and FHE circuit IR, key shares (`tshare`), threshold decryption with
  noise flooding (`tdec`), MPC key generation (`tkeygen`), and the squash.
- ZK: the circuit IR writer and a Ligero prover and verifier in C for the
  four statement families (membership, ballots, shares, MPC openings),
  and the Wasm verifier kernel (S8).
- Malicious-security MPC layer (S8b): authenticated transport, signed echo
  and bounded Dolev-Strong broadcast, the commit-agree-reveal coin toss,
  complaint and defense with masked degree-2t recovery and quorum abort,
  and Ligero proofs on the protocol rows.
- Agent adoption (S9): `langc mcp` (stdio JSON-RPC 2.0, tools `check`,
  `fmt`, `list-base` and `show-law`), the graded examples in
  `examples/graded`, the skill `skills/charter-lang`, and the offline token
  baseline in `docs/TOKEN-BASELINE.md`.

## Carried and open items

1. 5c3 (Q-S10-1): the other 4 FHE stages in `charter-node.wasm` (theta,
   amd, credit, withdraw: 506 Wasm PBS, Q-S8-40) are not built. This needs
   new node Wasm code and a new gate. It is a post-S10 limit.
2. 5e (Q-S10-2): long transcripts in `make check-node` (Q-S8-41,
   Q-S8-43) are not added. The record stays S8 U3 D301 (7 sets EXIT 0,
   peak 2692032 KiB). S10 U3 (D482) reran the Wasm Ligero verifier
   comparison against native verification: 7 sets EXIT 0, peak 2850688
   KiB. Long transcripts are a post-S10 limit.
3. O6 (Q-S10-3): a change of FHE scheme or proof system is not an `enact`.
   It needs a proof that `sem` does not change (L636). O6 stays OPEN as a
   post-S10 design limit.
4. Invariant I and Conservation (Q-S10-4): the checked evidence is law
   points on one valid transcript in `examples/escrow.lang`. The general
   proofs are OPEN and not written.

## Known limits

- The four items in "Carried and open items" above.
- MPC Non-Claims: `docs/MPC-SECURITY.md` Section 5, items 1 to 7 (no real
  network stack or DoS defense, no side-channel hardening, static
  honest-majority assumptions only, representative-row ZK coverage, no
  machine-checked protocol proof, the carried items, and no honest-entropy
  proof or fair coin toss). The historical S6b rows stay semi-honest.
- O-off-4: payee and amount privacy are not provided. The credit map is in
  the clear. They need a shielded rail and oblivious writes; this is a
  non-goal.
- PBS budget: 138 ms for one Wasm PBS (O4, arm64, node v23.10.0). The gate
  prints the median and the budget and does not fail on time.
- Run cap: each gate run stays under 4 GiB tree RSS (ruling 10-04, D159).
  A fail-closed watcher kills a run that passes the cap. `make check-lig`
  is the closest target (S7 peak 3797120 KiB).

## Internal boundaries

Driver and back end (`src/`): `src/main.c` is the `langc` command line
(`check`, `fmt`, `eval`, `ir`, `mcp`). `src/ir.h` holds the IR,
`src/wasm.c`, `src/target.h` and `src/wasm_kernel.h` emit Wasm, and
`src/mcp.c` is the MCP server. `test/mcptool.c` checks the MCP server
against `test/mcp/requests.jsonl` and `test/mcp/responses.jsonl`.

Front end and checker (`src/front/`): `lexer.c`, `parser.c`, `ast.h` and
`front.c` read a program; `check.c`, `base.c` and `core.h` check it and
give the refusal codes (`docs/DIAGNOSTICS.md`); `eval.c` is `langc eval`;
`fmt.c` is `langc fmt`; `lower.c` lowers to the IR. `test/gate.sh` checks
`examples/*.lang`, the graded examples, the refusal rows in `test/parse`
and `test/check`, the eval rows in `test/eval/expect.txt`, and the IR rows
in `test/ir`. A program cannot declare a data type (`REFUSE_DATA`) or name
`List`, `nil` or `cons`.

Cryptography, ZK and MPC (`src/front/`): `poseidon2.c`, `merkle.c`,
`sha512.c`, `ed25519.c`, `fr.c`, `ntt.c`, `tfhe.c`, `fhe.c`, `tshare.c`,
`tdec.c`, `tkeygen.c` and `squash.c` hold the cryptography; `zk.c`,
`zkread.c` and `lig.c` hold the ZK circuit IR, the native reader and the
Ligero prover and verifier; `mpctrans.c`, `mpcbcast.c`, `mpcfault.c` and
`mpczk.c` hold the S8b MPC layer. `make check` runs `build/checktool`,
`build/zktool` and `build/ligtool` (cheap rows); `make check-lig` and
`make check-node` run `build/ligzk`; `make check-squash`, `make check-mpc`
and `make check-mpc-mal` run `test/squashtool.c`, `test/mpctool.c` and
`test/mpcmaltool.c`.

Domain (`domain/`, `gen/`): `domain/domain.lang` is the only file that
declares families, the state types and the 10 operations.
`gen/embed.c` embeds it into `build/domain.c`.

Tests (`test/`): `test/gate.sh` is the `make check` driver;
`test/fronttool.c`, `test/checktool.c`, `test/zktool.c`,
`test/ligtool.c`, `test/mcptool.c` and `test/tokcount.c` are its tools;
`test/run-wasm.mjs` runs the Wasm modules under `node`; `test/wkframe.h`
and `test/nodetr.h` hold the node transcript frames.

Examples and skills (`examples/`, `skills/`): `examples/escrow.lang`
holds the law points of the escrow transcript; `examples/graded` holds
graded examples 1 to 5 and `expect.txt`; `skills/charter-lang/SKILL.md`
and `skills/charter-lang/grammar-card.md` are the agent skill.

Documents (`docs/`): `docs/PLAN.md` (plan, slices, open items, Q items),
`docs/VALIDATION.md` (gate record of each slice), `docs/MPC-SECURITY.md`
(MPC security argument and Non-Claims), `docs/DIAGNOSTICS.md` (refusal
codes), `docs/TOKEN-BASELINE.md` (token baseline over
`docs/token-baseline`), and `docs/host` (host capability notes).
