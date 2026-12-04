# Token baseline (S9 U5)

This file compares the size of one escrow task in charter-lang with the size
of the same task in Python and in Rust (PLAN row 6, O7). The numbers come
from build/tokcount (test/tokcount.c). The gate (test/gate.sh, row `token
baseline: escrow-task ok, counts match, ratio half up`) runs the same command
and compares its output with the table below. If a file changes, run the
command again and copy its output here.

## The task (Q-S9-7 (a))

The task has 4 steps:

1. deposit: the payer p deposits an amount (a receipt) for the payee q; this
   makes claim 0.
2. vote: the member m votes Release on claim 0. A member that is not in the
   member set or an unknown claim stops the step.
3. settle: the tally of the votes on claim 0 decides it. Release at or above
   the threshold pays the payee, Refund at or above the threshold pays the
   payer, else the claim holds.
4. withdraw: the payee takes the amount n only when the FROST group
   signature on the nonce 0 verifies under the group key, and the credit of
   the payee is n or more.

A last function (escrowRun, escrow_run) runs the 4 steps in order.

## The files

- charter-lang: docs/token-baseline/escrow-task.lang (all 4 steps; `build/langc
  check` gives `ok` with no warning, and the file is canonical under
  `build/langc fmt`).
- Python: docs/token-baseline/escrow_task.py (own minimal file, counted, not
  run).
- Rust: docs/token-baseline/escrow_task.rs (own minimal file, counted, not
  built).

On each side the crypto comes from a library. The FHE tally is fhe.tally in
Python and fhe::tally in Rust; the FROST check is frost.verify and
frost::verify (the APIs in the files are sketches). In charter-lang the FROST
check is the base operation frostVerify, and the tally is in runSettle, a step
of the escrow domain (domain/domain.lang). The FHE and MPC code is under the
language (the runtime), not in the task file.

The parity is not exact. The escrow domain (domain/domain.lang, built into
build/langc) gives charter-lang the state, the claims, the ledgers and the 4
steps runDeposit, runVote, runSettle and runWithdraw. Python and Rust have no
such library, thus their files write a minimal state, the member and claim
checks, the threshold rule and the credit ledger. The counts are for the task
code that a writer types in each language, not for the size of the escrow
logic. The domain file is not counted.

## The method (the proxy, Q-S9-6 (a))

The count is a fixed offline proxy, not the tokenizer of a model:

- A token is a run of ASCII letters, digits and `_`, or one ASCII
  punctuation character.
- A non-ASCII code point counts as its UTF-8 byte count (for example, the lambda
  sign U+03BB is 2 tokens, and the arrow U+2192 and the natural number sign
  U+2115 are 3 tokens each).
- Whitespace and control bytes are not tokens.

The tool counts all of each file, comments included. It also gives the bytes
and the code points of each file. The proxy is the leaf-lang S9 proxy
verbatim, and test/tokcount.c is the leaf-lang tool.

## The table

The command (from the kit directory):

```
build/tokcount docs/token-baseline/escrow-task.lang -- docs/token-baseline/escrow_task.py docs/token-baseline/escrow_task.rs
```

Total 1 is the charter-lang side. Total 2 is the sum of the Python file and
the Rust file: these are 2 separate versions of the task, not one program.
The ratio is the tokens of total 2 over the tokens of total 1, rounded half up
to 2 decimal places.

<!-- tokcount begin -->
| file | bytes | code points | tokens |
| :--- | ---: | ---: | ---: |
| docs/token-baseline/escrow-task.lang | 1777 | 1707 | 642 |
| total 1 | 1777 | 1707 | 642 |
| docs/token-baseline/escrow_task.py | 2493 | 2493 | 733 |
| docs/token-baseline/escrow_task.rs | 3269 | 3269 | 967 |
| total 2 | 5762 | 5762 | 1700 |

ratio of the tokens (total 2 over total 1): 2.65
<!-- tokcount end -->

From the file rows: the Python version takes 733 / 642 = 1.14 times the proxy
tokens of the charter-lang version, and the Rust version takes 967 / 642 =
1.51 times. The type signatures of charter-lang (each arrow U+2192 and each U+2115 is 3
proxy tokens) take a large part of its count.

## Non-claims

- The proxy is an offline lexical count. It is not the BPE tokenizer of a
  vendor model, and the ratios can differ under such a tokenizer.
- The Python and Rust files are counted only. They are not built, run or
  tested, and their crypto library APIs are sketches.
- The counts do not include domain/domain.lang (see "The files").
