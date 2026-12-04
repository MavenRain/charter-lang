# charter-lang grammar card

The short form of `SPEC.md` section 2. When this card and `SPEC.md` are
different, `SPEC.md` is correct. Each example line is from
`examples/graded/` or `examples/`.

## Programs

A program is a list of definitions. Each definition is a signature line
and a clause line. The clause `f x y = t` is `f = λ x y → t`.

    creditOf : (M : CMon) → (a : Address) → (s : St M) → cmCarrier M
    creditOf M a s = ledgerGet M (stCredit M s) a

- A definition can refer only to an earlier definition. Recursion is only
  by `fold` or `ind`.
- `check` refuses these forms in a program: `data` (`REFUSE_DATA`),
  `postulate` (`REFUSE_AXIOM`), `rec` or a reference to the same or a later
  definition (`REFUSE_REC`), a core, domain or used name (`REFUSE_NAME`).
- A name that is not in scope is `NAME_UNKNOWN`. For a kit name that S1
  removed, `fix` is the new name: `Flag` is `Bool`, `flagYes` is `true`,
  `flagNo` is `false`, `pair` is `pack`, `first` is `witness`, `second` is
  `payload`.

## Declaration forms (SPEC.md 2.2)

    decl  := 'postulate' NAME ':' term
           | 'rec'? NAME ':' term NAME NAME* '=' term
           | 'data' NAME group* ':' 'Type' 'where' ctor+
    ctor  := NAME ':' term
    group := '(' NAME+ ':' term ')'

A program uses only the second form, with no `rec`.

## Term forms (SPEC.md 2.2)

    term := 'λ' (NAME | group)+ '→' term | prod ('→' term)?
    prod := group '→' term | group '×' prod | app ('×' prod)?
    app  := atom atom*
    atom := NAME | NAT | 'Type' NAT | '(' term ')'

- `×` binds tighter than `→`. Both nest to the right: `A → B → C` is
  `A → (B → C)`.
- Keywords: `rec`, `postulate`, `data`, `where`, `Type`, `fun`, `Sigma`.
- `NAT` is 0 to 2^64-1. `Type n` is a universe. The only non-ASCII
  characters are `→`, `λ`, `×` and `ℕ` (else `LEX_CHAR`).

| Form | Example line |
|---|---|
| dependent function | `withdrawAll : (M : CMon) → (a : Address) → (s : St M) → T M (St M)` |
| application | `withdrawAll M a s = runWithdraw M a (creditOf M a s) s` |
| lambda | `afterOr M s t = option s (λ (p : St M × FreeMon (Voucher M)) → witness p) t` |
| pair | `packed = pack 3 true` |
| law (refl) | `releasesTwo = refl` |
| universe | `T : (M : CMon) → (Z : Type 0) → Type 0` |

## Aliases (SPEC.md 2.3)

| Alias | Canonical |
|---|---|
| `->` | `→` |
| `\x -> t`, `fun x => t` | `λ x → t` |
| `A * B`, `Sigma (x : A) B` | `A × B`, `(x : A) × B` |
| `Nat` | `ℕ` |

`check` gives `W_NONCANON` for an alias, with the canonical text as the
`fix`. `fmt` prints only the canonical spellings.

## Layout and comments (SPEC.md 2.4, 2.5)

- A declaration starts at column 1.
- When a term continues on the next line, that line starts at column 2 or
  more.
- A comment is `--` on a full line directly above a declaration.

## Core and domain names

`langc mcp` tool `list-base` gives the full list. `domain/domain.lang`
has each domain name with its type.

| Sort | Names | Example line |
|---|---|---|
| `ℕ` | `natAdd`, `natSub`, `natMul`, `natEq`, `natLe`, `natLt` | `cheap a = natLe a 100` |
| `Bool` | `true`, `false`, `flagIf b x y` | `flagIf (kappaWellFormed k2) (runMotion M m k2 s) (tNone M (St M))` |
| `Option A` | `some`, `none`, `option d f o`, `bind`, `pure` | `option s (λ (p : St M × FreeMon (Voucher M)) → witness p) t` |
| `Sum A B` | `inl`, `inr`, `either f g x` | `leftFour = inl 4` |
| `A × B` | `pack`, `witness`, `payload` | `firstPair : Eq ℕ (witness packed) 3` |
| `Eq A x y` | `refl` | `subFloor : Eq ℕ (natSub 3 5) 0` |
| `FreeMon A` | `fmNil A`, `fmCons A x xs`, `fmLength A xs`, `fold` | `fmCons (Op M) (opSettle M 0) (fmNil (Op M))` |

Escrow data (`domain/domain.lang`): `Address` (`address n`), `DecE`
(`decRelease`, `decRefund`, `decHold`), `BallotA`, `DecA`, `Vote`
(`voteE d`, `voteA b`), `Kappa` (the constitution), `Tally n` (`tauE xs`),
`CMon` (the assets), `Receipt M`, `Ledger M`, `St M` (the state), `Op M`.

| Step | Type |
|---|---|
| `runDeposit M p q r s` | `T M (St M)` |
| `runVote M m u b s` | `T M (St M)` |
| `runSettle M c s` | `T M (St M)` |
| `runWithdraw M a n s` | `T M (St M)` |
| `runMotion M m k2 s` | `T M (St M)` |
| `runEnact M j s` | `T M (St M)` |
| `opStep M x s` | `T M (St M)`: the step of the op `x` |

`T M Z` is `Option (Z × FreeMon (Voucher M))`: `tNone M Z` is a stop,
`tRet M Z z` is a result with no output, `tBind M Y Z t f` runs `f` on the
result of `t`, and `tSem M (Op M) (St M) (opStep M) w s` runs the ops of
`w` in order. The laws `tUnitL`, `tUnitR` and `tAssoc` are in the domain.

    depositSettle M p q r s = tBind M (St M) (St M) (runDeposit M p q r s) (runSettle M 0)
    enactAfterRet M j s = tUnitL M (St M) (St M) s (runEnact M j)
