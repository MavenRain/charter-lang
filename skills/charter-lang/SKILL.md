---
name: charter-lang
description: Write, check and format charter-lang programs for one escrow charter (the Off-Chain EscrowDAO note): deposits and claims, member votes and tallies, settlement, withdrawals, and motions that amend the constitution. Use the langc check and fmt loop or the tools of langc mcp.
---

# charter-lang

## When to use charter-lang

Use charter-lang for the steps and laws of one escrow charter: a deposit
and its claim, a vote and its tally, the settlement of a claim, a
withdrawal of credit, and a motion that enacts a new constitution. Do not
use it for general-purpose code.

## Before you start

- `make build` makes `build/langc`. Run `langc` from the repository root.
- `langc` exit codes: 0 is ok, 1 is a refused program, 2 is a usage or IO
  error.
- Read `grammar-card.md` (in this directory) for the forms and the domain
  names. Start from the graded example nearest to the task
  (`examples/graded/`).

## The loop

1. Write the program in a `.lang` file: for each definition, a signature
   line and a clause line.
2. Run `build/langc check --json PROG`. Each diagnostic is one JSON line
   (`docs/DIAGNOSTICS.md`, "The JSON record"). The error comes first (at
   most one), then the warning (at most one), then the progress object
   (`parsed`, `typed`, `laws`): the number of declarations that pass each
   stage.
3. Apply the `fix` of each diagnostic where `fix` is not `null`. For
   `W_NONCANON`, the `fix` is the canonical text: replace the `span` with
   it. Where `fix` is `null`, use `expected`, `found` and `message` to
   change the program. Where `retry` is `false`, a change to the program
   text cannot remove the diagnostic: stop and report it.
4. Run `check` again. Do steps 2 to 4 again until `build/langc check PROG`
   gives `ok` (exit 0) and no warning.
5. Run `build/langc fmt PROG` and write its output to the file. `fmt`
   prints only the canonical spellings.

Example (`examples/graded/5-refused.lang` uses the removed kit name
`pair`):

    $ build/langc check --json examples/graded/5-refused.lang
    {"code":"NAME_UNKNOWN",...,"expected":"pack","found":"pair","fix":"pack","retry":true,...}
    {"parsed":"1 of 1","typed":"0 of 1","laws":"0 of 0"}

Replace `pair` with `pack` and `check` gives `ok`.

## The tools of `langc mcp`

`langc mcp` is an MCP server on standard input and standard output. A
tool that takes program text reads it from the `source` argument:

| Tool | Input | Output |
|---|---|---|
| `check` | `source` (the program text) | the `langc check --json` lines |
| `fmt` | `source` | the canonical text, or the diagnostic as one JSON line |
| `list-base` | none | one JSON line: each domain declaration with its kind, slice and canonical type |
| `show-law` | `source` and `name`, both optional | one JSON line: each law of the domain and `source` with its origin, canonical type and status |

The loop with the tools: `check`, apply each `fix`, `check` again until
the program is ok, then `fmt`.

## Pointers

- `SPEC.md`: the language. Section 2 has the programs, the grammar, the
  aliases and the layout.
- `docs/DIAGNOSTICS.md`: the JSON record, the progress object and each
  code.
- `domain/domain.lang`: the domain (data types, steps and laws). Each
  name there is a core name.
- `grammar-card.md`: the short form of the grammar and the domain names.
- `examples/graded/`: 4 good examples, from easy (1) to the full task (4),
  and one refused example (5). `check` gives `ok` on examples 1 to 4.
