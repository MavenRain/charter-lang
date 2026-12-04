#!/bin/sh
# The kit gate. `make check` runs it from the kit directory after the build.
set -eu
fail=0
count=0
for prog in examples/*.lang; do
  out=$(build/langc check "$prog" 2>&1) || true
  count=$((count + 1))
  if [ "$out" != "ok" ]; then
    echo "FAIL $prog: $out"
    fail=$((fail + 1))
  fi
done
echo "examples: $count checked, $fail failed"

# The graded examples (skills/charter-lang): each one except 5-refused.lang
# gives `ok` with no warning. examples/graded/expect.txt holds the refusal.
graded=0
gfail=0
for prog in examples/graded/*.lang; do
  [ "$prog" = "examples/graded/5-refused.lang" ] && continue
  graded=$((graded + 1))
  if ! out=$(build/langc check "$prog" 2>&1) || [ "$out" != "ok" ]; then
    echo "FAIL $prog: $out"
    gfail=$((gfail + 1))
  fi
done
fail=$((fail + gfail))
echo "graded: $graded checked, $gfail failed"

tmp=${TMPDIR:-/tmp}/langc-gate.$$
mkdir -p "$tmp"
awk 'BEGIN { printf "deep : ℕ\ndeep = " } { } END {
  for (i = 0; i < 1100; i++) printf "("; printf "1"; for (i = 0; i < 1100; i++) printf ")"; print "" }' </dev/null >"$tmp/deep.lang"

# refusals DIR LABEL: each line of DIR/expect.txt is `FILE CODE`. `langc check`
# must exit 1 and print `langc: CODE: ...` on stderr.
refusals() {
  checked=0
  while read -r file code; do
    path="$1/$file"
    [ "$file" = "deep.lang" ] && path="$tmp/deep.lang"
    status=0
    build/langc check "$path" 2>"$tmp/err" >/dev/null || status=$?
    first=$(head -n 1 "$tmp/err")
    checked=$((checked + 1))
    case "$status:$first" in
      "1:langc: $code: "*) ;;
      *) echo "FAIL $file: want exit 1 and $code, got exit $status: $first"; fail=$((fail + 1)) ;;
    esac
  done <"$1/expect.txt"
  echo "$2 refusals: $checked checked"
}
refusals test/parse parse
refusals test/check check
refusals examples/graded graded

# A refl refusal shows both normal forms.
build/langc check test/check/bad-refl.lang 2>"$tmp/err" >/dev/null || true
if ! rg -q -F 'the left side normalizes to 1201, the right side normalizes to 1200' "$tmp/err"; then
  echo "FAIL bad-refl.lang: the message does not show both normal forms"
  fail=$((fail + 1))
fi

# Each line of test/eval/expect.txt is `FILE NAME [ARGS] => OUTPUT`. `langc eval`
# must exit 0 and print OUTPUT. A trap also prints `langc: EVAL_OVERFLOW: NAME: ...`
# on stderr.
evals=0
while IFS= read -r line; do
  want=${line#* => }
  set -- ${line%% => *}
  file=$1
  name=$2
  shift 2
  status=0
  got=$(build/langc eval "examples/$file.lang" "$name" "$@" 2>"$tmp/err") || status=$?
  first=$(head -n 1 "$tmp/err")
  want_err=""
  [ "$want" = "trap" ] && want_err="langc: EVAL_OVERFLOW: $name: "
  evals=$((evals + 1))
  case "$status|$got|$first" in
    "0|$want|$want_err"*) ;;
    *) echo "FAIL eval $file $name: want $want, got exit $status: $got $first"; fail=$((fail + 1)) ;;
  esac
done <test/eval/expect.txt
echo "evals: $evals checked"

# eval_refused STATUS CODE NAME [ARGS]: `langc eval examples/entries.lang NAME
# ARGS` must exit STATUS and print `langc: CODE: NAME: ...` on stderr.
eval_refused() {
  want_status=$1
  code=$2
  shift 2
  status=0
  build/langc eval examples/entries.lang "$@" 2>"$tmp/err" >/dev/null || status=$?
  case "$status:$(head -n 1 "$tmp/err")" in
    "$want_status:langc: $code: $1: "*) ;;
    *) echo "FAIL eval $*: want exit $want_status and $code, got exit $status"; fail=$((fail + 1)) ;;
  esac
}
eval_refused 2 EVAL_ARGS addPrice 1
eval_refused 2 EVAL_ARGS addPrice x 1
eval_refused 2 EVAL_ARGS addPrice 18446744073709551616 1
eval_refused 2 EVAL_ARGS pick 2 4 9
eval_refused 1 EVAL_ENTRY nope

status=0
build/langc 2>/dev/null || status=$?
[ "$status" -eq 2 ] || { echo "FAIL usage: want exit 2, got $status"; fail=$((fail + 1)); }
status=0
build/langc check "$tmp/missing.lang" 2>/dev/null || status=$?
[ "$status" -eq 2 ] || { echo "FAIL missing file: want exit 2, got $status"; fail=$((fail + 1)); }

# The IR: each example lowers, with one func line for each entry.
irs=0
for f in examples/*.lang; do
  irs=$((irs + 1))
  status=0
  build/langc ir "$f" > "$tmp/ir.txt" 2> "$tmp/ir.err" || status=$?
  funcs=$(rg -c '^func ' "$tmp/ir.txt" || echo 0)
  entries=$(build/langc abi "$f" | rg -c '.' || echo 0)
  [ "$status" -eq 0 ] && [ "$funcs" -eq "$entries" ] || { echo "FAIL ir $f: exit $status, $funcs funcs for $entries entries: $(head -n 1 "$tmp/ir.err")"; fail=$((fail + 1)); }
done
echo "ir: $irs lowered"
status=0
build/langc check test/ir/closure.lang > /dev/null || status=$?
[ "$status" -eq 0 ] || { echo "FAIL closure.lang: check exit $status"; fail=$((fail + 1)); }
status=0
first=$(build/langc ir test/ir/closure.lang 2>&1 > /dev/null) || status=$?
case "$status:$first" in
  "1:langc: REFUSE_RUNTIME_CLOSURE: "*) ;;
  *) echo "FAIL closure.lang: want exit 1 and REFUSE_RUNTIME_CLOSURE, got exit $status: $first"; fail=$((fail + 1)) ;;
esac
got=$(build/langc eval test/ir/lazy.lang lazy 3 2>&1) || true
[ "$got" = "3" ] || { echo "FAIL lazy.lang: want 3, got $got"; fail=$((fail + 1)); }
build/langc ir test/ir/lazy.lang > /dev/null || { echo "FAIL lazy.lang: ir"; fail=$((fail + 1)); }
for want in "fmSum 3:15" "fmTrap 0:7" "fmTrap 2:5" "fmDemand 0:trap" "fmDemand 2:trap"; do
  call=${want%%:*}
  got=$(build/langc eval test/ir/spine.lang ${call% *} ${call#* } 2>"$tmp/err") || true
  want_err=""
  [ "${want#*:}" = "trap" ] && want_err="langc: EVAL_OVERFLOW: ${call% *}: "
  case "$got|$(head -n 1 "$tmp/err")" in
    "${want#*:}|$want_err"*) ;;
    *) echo "FAIL spine.lang $call: want ${want#*:}, got $got"; fail=$((fail + 1)) ;;
  esac
done
build/langc ir test/ir/spine.lang > /dev/null || { echo "FAIL spine.lang: ir"; fail=$((fail + 1)); }
for want in "fmTotal 1:6" "fmCount 4:6"; do
  call=${want%%:*}
  got=$(build/langc eval test/ir/freemon.lang ${call% *} ${call#* } 2>&1) || true
  [ "$got" = "${want#*:}" ] || { echo "FAIL freemon.lang $call: want ${want#*:}, got $got"; fail=$((fail + 1)); }
done
{ build/langc ir test/ir/freemon.lang > "$tmp/ir.txt" && rg -q "^func fmCount " "$tmp/ir.txt" && rg -q -F "add(l0, 1)" "$tmp/ir.txt"; } || { echo "FAIL freemon.lang: ir"; fail=$((fail + 1)); }
status=0
build/langc check test/ir/tree.lang > /dev/null || status=$?
[ "$status" -eq 0 ] || { echo "FAIL tree.lang: check exit $status"; fail=$((fail + 1)); }
status=0
first=$(build/langc ir test/ir/tree.lang 2>&1 > /dev/null) || status=$?
case "$status:$first" in
  "1:langc: REFUSE_RUNTIME_TREE: "*) ;;
  *) echo "FAIL tree.lang: want exit 1 and REFUSE_RUNTIME_TREE, got exit $status: $first"; fail=$((fail + 1)) ;;
esac
status=0
build/langc check test/ir/ind.lang > /dev/null || status=$?
[ "$status" -eq 0 ] || { echo "FAIL ind.lang: check exit $status"; fail=$((fail + 1)); }
for want in "double 3:6" "bump 2:6"; do
  call=${want%%:*}
  got=$(build/langc eval test/ir/ind.lang ${call% *} ${call#* } 2>&1) || true
  [ "$got" = "${want#*:}" ] || { echo "FAIL ind.lang $call: want ${want#*:}, got $got"; fail=$((fail + 1)); }
done
status=0
build/langc ir test/ir/ind.lang >/dev/null 2>"$tmp/ir.err" || status=$?
[ "$status" -eq 0 ] || { echo "FAIL ind.lang: ir exit $status: $(head -n 1 "$tmp/ir.err")"; fail=$((fail + 1)); }
status=0
build/langc check test/ir/optind.lang > /dev/null || status=$?
[ "$status" -eq 0 ] || { echo "FAIL optind.lang: check exit $status"; fail=$((fail + 1)); }
for want in "someGet 4:5" "noneGet 3:3" "pickGet 1:2" "pickGet 5:0"; do
  call=${want%%:*}
  got=$(build/langc eval test/ir/optind.lang ${call% *} ${call#* } 2>&1) || true
  [ "$got" = "${want#*:}" ] || { echo "FAIL optind.lang $call: want ${want#*:}, got $got"; fail=$((fail + 1)); }
done
status=0
build/langc ir test/ir/optind.lang >/dev/null 2>"$tmp/ir.err" || status=$?
[ "$status" -eq 0 ] || { echo "FAIL optind.lang: ir exit $status: $(head -n 1 "$tmp/ir.err")"; fail=$((fail + 1)); }
# Each ind on a run-time value lowers as its paramorphism (test/ir/para.lang).
status=0
build/langc ir test/ir/para.lang >"$tmp/para.ir" 2>&1 || status=$?
[ "$status" -eq 0 ] && rg -q '^ +repeat ' "$tmp/para.ir" ||
  { echo "FAIL para.lang: want ir exit 0 and a repeat, got exit $status: $(head -n 1 "$tmp/para.ir")"; fail=$((fail + 1)); }

# The Wasm target: each module builds and is valid. Then the differential: on
# the grid of test/grid.awk, node and `langc eval` give the same result for
# each entry (trap == trap). The stderr of eval is not merged into stdout.
wasms=0
cases=0
mismatches=0
for f in examples/*.lang test/ir/spine.lang test/ir/lazy.lang test/ir/proof-trap.lang test/ir/nat-effects.lang test/ir/ind.lang test/ir/optind.lang test/ir/para.lang; do
  w="$tmp/$(basename "$f" .lang).wasm"
  wasms=$((wasms + 1))
  if ! build/langc build "$f" -o "$w" 2>"$tmp/w.err" || ! wasm-validate "$w" 2>>"$tmp/w.err" ||
    ! wasm-objdump -x "$w" >/dev/null 2>>"$tmp/w.err"; then
    echo "FAIL wasm $f: $(head -n 1 "$tmp/w.err")"
    fail=$((fail + 1))
    continue
  fi
  build/langc ir "$f" | awk -f test/grid.awk >"$tmp/cases.txt"
  : >"$tmp/want.txt"
  while read -r call; do
    status=0
    want=$(build/langc eval "$f" $call 2>/dev/null) || status=$?
    [ "$status" -eq 0 ] || want="eval-exit-$status"
    echo "$want" >>"$tmp/want.txt"
  done <"$tmp/cases.txt"
  if ! node test/run-wasm.mjs "$w" - <"$tmp/cases.txt" >"$tmp/got.txt" 2>"$tmp/w.err"; then
    echo "FAIL node $f: $(head -n 1 "$tmp/w.err")"
    fail=$((fail + 1))
    continue
  fi
  cases=$((cases + $(rg -c '.' "$tmp/cases.txt" || echo 0)))
  paste -d '|' "$tmp/cases.txt" "$tmp/want.txt" "$tmp/got.txt" | awk -F '|' '$2 != $3' >"$tmp/bad.txt"
  bad=$(rg -c '.' "$tmp/bad.txt" || echo 0)
  mismatches=$((mismatches + bad))
  [ "$bad" -eq 0 ] || { echo "FAIL differential $f: $bad mismatches, first $(head -n 1 "$tmp/bad.txt")"; fail=$((fail + 1)); }
done
# The TFHE kernel test module (f64 ops and a data section, S5 U2a) is valid.
w="$tmp/tfhe-kernel.wasm"
wasms=$((wasms + 1))
if ! build/checktool --tfhe-wasm "$w" 2>"$tmp/w.err" || ! wasm-validate "$w" 2>>"$tmp/w.err" ||
  ! wasm-objdump -x "$w" >/dev/null 2>>"$tmp/w.err"; then
  echo "FAIL wasm tfhe kernel module: $(head -n 1 "$tmp/w.err")"
  fail=$((fail + 1))
fi
# The TFHE client module (S5 U5c) is valid.
w="$tmp/tfhe-client.wasm"
wasms=$((wasms + 1))
if ! build/checktool --tfhe-client "$w" 2>"$tmp/w.err" || ! wasm-validate "$w" 2>>"$tmp/w.err" ||
  ! wasm-objdump -x "$w" >/dev/null 2>>"$tmp/w.err"; then
  echo "FAIL wasm tfhe client module: $(head -n 1 "$tmp/w.err")"
  fail=$((fail + 1))
fi
# The FHE circuits at N 7 (S5 U4a) are the committed text.
build/langc fhe 7 | cmp -s - test/fhe/circuits-7.txt || { echo "FAIL fhe circuits-7: langc fhe 7 differs"; fail=$((fail + 1)); }
echo "wasm: $wasms modules valid"
echo "differential: $cases cases, $mismatches mismatches"
# A Bool argument larger than 1 traps (langc eval refuses it with EVAL_ARGS).
got=$(node test/run-wasm.mjs "$tmp/entries.wasm" pick 2 4 9 2>&1) || true
[ "$got" = "trap" ] || { echo "FAIL wasm pick 2 4 9: want trap, got $got"; fail=$((fail + 1)); }
# The canonical printer. Each committed .lang file that parses is canonical:
# `langc fmt F` equals F byte for byte, so fmt is idempotent on it. The
# fronttool AST dump of F equals the dump of `fmt F` (the round trip). Each
# test/fmt/X.lang formats to test/fmt/X.canon (X.canon is in the canonical
# list), the two dumps are equal, and `langc check` gives W_NONCANON on
# X.lang and no warning on X.canon.
same_dump() {
  build/fronttool dump "$1" >"$tmp/d1.txt" 2>&1 && build/fronttool dump "$2" >"$tmp/d2.txt" 2>&1 &&
    cmp -s "$tmp/d1.txt" "$tmp/d2.txt"
}
canon=0
for f in domain/domain.lang examples/*.lang examples/graded/*.lang docs/token-baseline/*.lang test/check/*.lang test/ir/*.lang test/json/*.lang test/fmt/*.canon; do
  case "$f" in
    test/json/LEX_*.lang | test/json/PARSE_*.lang | test/json/W_NONCANON.lang | examples/graded/5-refused.lang) continue ;;
  esac
  canon=$((canon + 1))
  status=0
  build/langc fmt "$f" >"$tmp/fmt.out" 2>"$tmp/fmt.err" || status=$?
  if [ "$status" -ne 0 ] || ! cmp -s "$f" "$tmp/fmt.out"; then
    echo "FAIL fmt $f: not canonical, exit $status $(head -n 1 "$tmp/fmt.err")"
    fail=$((fail + 1))
  elif ! same_dump "$f" "$tmp/fmt.out"; then
    echo "FAIL round trip $f: the AST dump changes after fmt"
    fail=$((fail + 1))
  fi
done
pairs=0
for f in test/fmt/*.lang; do
  c="${f%.lang}.canon"
  pairs=$((pairs + 1))
  status=0
  build/langc fmt "$f" >"$tmp/fmt.out" 2>"$tmp/fmt.err" || status=$?
  if [ "$status" -ne 0 ] || ! cmp -s "$c" "$tmp/fmt.out"; then
    echo "FAIL fmt $f: the output is not $c, exit $status $(head -n 1 "$tmp/fmt.err")"
    fail=$((fail + 1))
  fi
  same_dump "$f" "$c" || { echo "FAIL round trip $f: the AST dump differs from $c"; fail=$((fail + 1)); }
  out=$(build/langc check "$f" 2>"$tmp/err") || true
  first=$(head -n 1 "$tmp/err")
  case "$out|$first" in
    "ok|langc: W_NONCANON: "*) ;;
    *) echo "FAIL check $f: want ok and W_NONCANON, got $out|$first"; fail=$((fail + 1)) ;;
  esac
  out=$(build/langc check "$c" 2>"$tmp/err") || true
  if [ "$out" != "ok" ] || [ -s "$tmp/err" ]; then
    echo "FAIL check $c: want ok and no warning, got $out|$(head -n 1 "$tmp/err")"
    fail=$((fail + 1))
  fi
done
echo "fmt: $canon canonical, $pairs non-canonical pairs"

# JSON shape: `langc check --json` on each test/json/*.lang gives the lines of
# test/json/expect.txt exactly (with the exit code and any stderr line).
jsons=0
for f in $(printf '%s\n' test/json/*.lang | LC_ALL=C sort); do
  jsons=$((jsons + 1))
  status=0
  build/langc check --json "$f" >"$tmp/j.out" 2>"$tmp/j.err" || status=$?
  echo "== $(basename "$f") exit $status"
  cat "$tmp/j.out"
  if [ -s "$tmp/j.err" ]; then echo "stderr: $(head -n 1 "$tmp/j.err")"; fi
done >"$tmp/json.txt"
if ! cmp -s test/json/expect.txt "$tmp/json.txt"; then
  echo "FAIL json: the output is not test/json/expect.txt: $(diff test/json/expect.txt "$tmp/json.txt" | rg '^[<>]' | head -n 2 | cut -c1-160 | tr '\n' ' ')"
  fail=$((fail + 1))
fi
# The progress line: typed "k of m" with k < m (a later declaration fails),
# an all-pass file, and laws "k of m" with k < m (a later law fails).
for want in 'progress-part:{"parsed":"3 of 3","typed":"2 of 3","laws":"0 of 0"}' \
  'progress-pass:{"parsed":"2 of 2","typed":"2 of 2","laws":"0 of 0"}' \
  'progress-laws:{"parsed":"3 of 3","typed":"2 of 3","laws":"1 of 2"}'; do
  got=$(build/langc check --json "test/json/${want%%:*}.lang" 2>/dev/null | tail -n 1) || true
  [ "$got" = "${want#*:}" ] || { echo "FAIL progress ${want%%:*}: want ${want#*:}, got $got"; fail=$((fail + 1)); }
done
# The laws count on examples/assets.lang (the natCMon laws) and on
# examples/kappa.lang (the kappa laws) and on examples/escrow.lang (the
# state types): not zero, and all of the laws
# type-check.
for f in assets kappa escrow; do
  laws=$(build/langc check --json "examples/$f.lang" 2>/dev/null | tail -n 1 | rg -o -r '$1' '"laws":"([0-9]+ of [0-9]+)"') || true
  if [ -z "$laws" ] || [ "${laws% of *}" != "${laws#* of }" ] || [ "${laws% of *}" = 0 ]; then
    echo "FAIL progress $f: want laws \"m of m\" with m > 0, got $laws"
    fail=$((fail + 1))
  fi
done

# docs/DIAGNOSTICS.md has one row for each code in src/. Each code has
# test/json/CODE.lang (its first JSON line has that code), or its row gives
# "no fixture:" and a reason; not the two.
rg -o -I -N -r '$1$2$3' '"((?:LEX|PARSE|REFUSE|TYPE|NAME|EVAL|W)_[A-Z_]+)"|"(OOM|IO|IO_SIZE|USAGE|INTERNAL)"|langc: ((?:EVAL|REFUSE|TYPE)_[A-Z_]+):' src |
  LC_ALL=C sort -u >"$tmp/src-codes.txt"
rg -o -N -r '$1' '^\| `([A-Z_]+)` \|' docs/DIAGNOSTICS.md | LC_ALL=C sort -u >"$tmp/doc-codes.txt"
if ! cmp -s "$tmp/src-codes.txt" "$tmp/doc-codes.txt"; then
  echo "FAIL docs/DIAGNOSTICS.md: the code list is not the src/ list: $(diff "$tmp/src-codes.txt" "$tmp/doc-codes.txt" | rg '^[<>]' | tr '\n' ' ')"
  fail=$((fail + 1))
fi
codes=0
fixtures=0
reasons=0
while read -r code; do
  codes=$((codes + 1))
  row=$(rg "^\| \`$code\` \|" docs/DIAGNOSTICS.md) || row=""
  case "$row" in *"no fixture: "*) reason=1 ;; *) reason=0 ;; esac
  if [ -f "test/json/$code.lang" ] && [ "$reason" -eq 0 ]; then
    fixtures=$((fixtures + 1))
    first=$(build/langc check --json "test/json/$code.lang" 2>/dev/null | head -n 1) || true
    case "$first" in
      "{\"code\":\"$code\","*) ;;
      *) echo "FAIL test/json/$code.lang: the first JSON line is not code $code: $(echo "$first" | cut -c1-120)"; fail=$((fail + 1)) ;;
    esac
  elif [ ! -f "test/json/$code.lang" ] && [ "$reason" -eq 1 ]; then
    reasons=$((reasons + 1))
  else
    echo "FAIL $code: want test/json/$code.lang or a \"no fixture:\" reason in docs/DIAGNOSTICS.md, not the two"
    fail=$((fail + 1))
  fi
done <"$tmp/doc-codes.txt"
for f in $(printf '%s\n' test/json/*.lang | rg '^test/json/[A-Z_]+\.lang$'); do
  rg -q -x -F "$(basename "$f" .lang)" "$tmp/doc-codes.txt" || { echo "FAIL $f: the code is not in docs/DIAGNOSTICS.md"; fail=$((fail + 1)); }
done
echo "json: $jsons fixtures; diagnostics: $codes codes, $fixtures with a fixture, $reasons with no fixture"

# Each line of test/eval/words.txt is `NAME [WORDS] => OUTPUT`. `langc eval
# --words test/eval/words.lang NAME WORDS` must exit 0 and print OUTPUT. The
# OUTPUT `trap CODE` is the line `trap` and `langc: CODE: NAME: ...` on stderr
# (Q-S3-8).
wordrows=0
while IFS= read -r line; do
  wantline=${line#* => }
  want=$wantline
  set -- ${line%% => *}
  name=$1
  shift
  status=0
  got=$(build/langc eval --words test/eval/words.lang "$name" "$@" 2>"$tmp/err") || status=$?
  first=$(head -n 1 "$tmp/err")
  want_err=""
  case "$wantline" in
    "trap "*) want=trap; want_err="langc: ${wantline#trap }: $name: " ;;
  esac
  wordrows=$((wordrows + 1))
  case "$status|$got|$first" in
    "0|$want|$want_err"*) ;;
    *) echo "FAIL eval --words $name: want $wantline, got exit $status: $got $first"; fail=$((fail + 1)) ;;
  esac
done <test/eval/words.txt
echo "words: $wordrows checked"

# words_refused STATUS CODE NAME [WORDS]: `langc eval --words
# test/eval/words.lang NAME WORDS` must exit STATUS and print `langc: CODE:
# NAME: ...` on stderr.
words_refused() {
  want_status=$1
  code=$2
  shift 2
  status=0
  build/langc eval --words test/eval/words.lang "$@" 2>"$tmp/err" >/dev/null || status=$?
  case "$status:$(head -n 1 "$tmp/err")" in
    "$want_status:langc: $code: $1: "*) ;;
    *) echo "FAIL eval --words $*: want exit $want_status and $code, got exit $status"; fail=$((fail + 1)) ;;
  esac
}
words_refused 1 EVAL_ENTRY cmCarrier
words_refused 2 EVAL_ARGS wKey 0 x
words_refused 1 EVAL_ENTRY nope

# The stream ABI in Wasm (a smoke; Q-S3-10 (a)): `langc build --words` makes
# each PROGRAM def with a stream form an entry, and `run-wasm.mjs --words`
# prints its output words, or `trap`.
wsw="$tmp/words.wasm"
streamrows=0
if build/langc build --words test/eval/words.lang -o "$wsw" 2>"$tmp/err" && wasm-validate "$wsw" 2>>"$tmp/err"; then
  for row in 'wPair 3 => 1 3 1 4 0' 'wDecide 4 1 1 1 1 => 2' 'wKey 0 5 9 => trap' 'wKey 0 7 => 7' 'wOpt 2 5 => trap' \
    'wSame 1 4 1 5 0 => 1 4 1 5 0' 'wTree 1 0 1 0 0 => 1 0 1 0 0' 'wTree 1 1 0 0 0 => 1 1 0 0 0' \
    'wCommit 1 2 3 4 => 9650742922048484777 10142948782476511620 14957086067052391097 237525277195470535' \
    'wPrf 1 2 3 4 5 6 => 13283709821737622318 14558195068774572559 8093880923303956827 1647322402718720386' \
    'wZero 0 => 11769310338994659453 18255806094016761155 10047369145702573389 2706852425548109427' \
    'wStep 1 11769310338994659453 18255806094016761155 10047369145702573389 2706852425548109427 1 2 3 4 5 6 7 8 8263085806957319909 9980661223678707344 8420013557294270340 6125257380287509464 12410693037381040223 7761101958403399366 2647654072793258962 797271885476876645 => 6389223527476267107 13678029979556637972 17164061114558131921 274492111263904599' \
    'wRoot 0 => 14066419723759741942 13229016871263759769 1266997135903399495 521771725340632474' \
    'wRoot 1 1 2 3 4 0 => 15477861471466060263 16244247719259099513 18050862254240247825 550216951878748972' \
    'wRoot 1 1 0 0 0 1 2 0 0 0 1 3 0 0 0 0 => 14815524925352525031 14616814821183985960 11689918464990631043 1930649543507152205' \
    'wDigest 1 2 3 4 => 1 2 3 4' \
    'wDigest 4891460686036598785 2896914383306846353 13281191951274694749 3486998266802970665 => trap' \
    'wLazy 1 18446744073709551615 0 => 1' \
    'wFrost 13189549630638545623 4181421597044657109 2676166062905680142 1896305677284541103 8263085806957319909 9980661223678707344 8420013557294270340 6125257380287509464 12410693037381040223 7761101958403399366 2647654072793258962 797271885476876645 => 1' \
    'wFrost 13189549630638545623 4181421597044657109 2676166062905680142 1896305677284541103 8263085806957319909 9980661223678707344 8420013557294270340 6125257380287509464 12410693037381040222 7761101958403399366 2647654072793258962 797271885476876645 => 0' \
    'wFrost 13189549630638545622 4181421597044657109 2676166062905680142 1896305677284541103 8263085806957319909 9980661223678707344 8420013557294270340 6125257380287509464 12410693037381040223 7761101958403399366 2647654072793258962 797271885476876645 => 0' \
    'wFrost 18446744073709551615 18446744073709551615 18446744073709551615 9223372036854775807 8263085806957319909 9980661223678707344 8420013557294270340 6125257380287509464 12410693037381040223 7761101958403399366 2647654072793258962 797271885476876645 => 0' \
    'wFrost 1 2 3 => trap' \
    'wFrost 1 0 0 0 1 0 0 0 0 0 0 0 => 0'; do
    set -- ${row%% => *}
    got=$(node test/run-wasm.mjs --words "$wsw" "$@" 2>&1) || true
    streamrows=$((streamrows + 1))
    [ "$got" = "${row#* => }" ] || { echo "FAIL build --words $row: got $got"; fail=$((fail + 1)); }
  done
else
  echo "FAIL build --words test/eval/words.lang: $(head -n 1 "$tmp/err")"; fail=$((fail + 1))
fi
echo "stream: $streamrows checked"

# The entry streams (Q-S3-3 (a), Q-S3-13 (a)): each row of
# test/eval/stream.txt is `FILE NAME [WORDS]`. `langc eval --words` and the
# `build --words` module of FILE must print the same words, or both `trap`.
# Each `abi --words` name of the two files must have a row.
for sf in examples/node.lang examples/client.lang; do
  sw="$tmp/$(basename "$sf" .lang)-words.wasm"
  if build/langc build --words "$sf" -o "$sw" 2>"$tmp/err" && wasm-validate "$sw" 2>>"$tmp/err"; then
    for sn in $(build/langc abi --words "$sf"); do
      awk -v f="$sf" -v n="$sn" '$1 == f && $2 == n { k = 1 } END { exit !k }' test/eval/stream.txt ||
        { echo "FAIL entry streams: no row for $sf $sn"; fail=$((fail + 1)); }
    done
  else
    echo "FAIL build --words $sf: $(head -n 1 "$tmp/err")"; fail=$((fail + 1))
  fi
done
entryrows=0
while read -r sf sn swords; do
  sw="$tmp/$(basename "$sf" .lang)-words.wasm"
  want=$(build/langc eval --words "$sf" "$sn" $swords 2>/dev/null </dev/null) || true
  got=$(node test/run-wasm.mjs --words "$sw" "$sn" $swords 2>&1 </dev/null) || true
  entryrows=$((entryrows + 1))
  [ "$got" = "$want" ] || { echo "FAIL entry stream $sf $sn $swords: eval '$want', wasm '$got'"; fail=$((fail + 1)); }
done < test/eval/stream.txt
echo "entry streams: $entryrows rows"

# The `langc mcp` rows (S9 U4, Q-S9-3): build/mcptool drives build/langc mcp
# over pipes and prints its summary line.
if mcpsum=$(build/mcptool 2>"$tmp/err"); then
  echo "$mcpsum"
else
  echo "FAIL mcptool: $(head -n 1 "$tmp/err")"; fail=$((fail + 1))
fi

# The token baseline (S9 U5, Q-S9-6, Q-S9-7): docs/token-baseline/escrow-task.lang
# gives `ok` with no warning; build/tokcount gives the table of docs/TOKEN-BASELINE.md
# (the rows between the tokcount begin and end marks); and the ratio rounds half up:
# 201 over 200 tokens is 1.005, rounded half up 1.01 (a truncated ratio gives 1.00).
tok_bad=""
if ! tok_check=$(build/langc check docs/token-baseline/escrow-task.lang 2>&1) || [ "$tok_check" != "ok" ]; then
  tok_bad="$tok_bad check: $(printf '%s\n' "$tok_check" | head -n 1);"
fi
tok_doc=$(awk '/^<!-- tokcount end -->$/ { on = 0 } on { print } /^<!-- tokcount begin -->$/ { on = 1 }' docs/TOKEN-BASELINE.md)
if ! tok_out=$(build/tokcount docs/token-baseline/escrow-task.lang -- docs/token-baseline/escrow_task.py docs/token-baseline/escrow_task.rs 2>&1); then
  tok_bad="$tok_bad build/tokcount failed: $(printf '%s\n' "$tok_out" | tail -n 1);"
elif [ -z "$tok_out" ] || [ "$tok_out" != "$tok_doc" ]; then
  tok_bad="$tok_bad build/tokcount and docs/TOKEN-BASELINE.md differ;"
fi
awk 'BEGIN { for (i = 1; i <= 200; i++) printf "%s", (i > 1 ? " a" : "a"); print "" }' >"$tmp/den.txt"
awk 'BEGIN { for (i = 1; i <= 201; i++) printf "%s", (i > 1 ? " a" : "a"); print "" }' >"$tmp/num.txt"
if tok_ratio=$(build/tokcount "$tmp/den.txt" -- "$tmp/num.txt" 2>&1); then
  tok_ratio=$(printf '%s\n' "$tok_ratio" | tail -n 1)
  [ "$tok_ratio" = "ratio of the tokens (total 2 over total 1): 1.01" ] || tok_bad="$tok_bad ratio: $tok_ratio;"
else
  tok_bad="$tok_bad ratio command failed: $(printf '%s\n' "$tok_ratio" | tail -n 1);"
fi
if [ -z "$tok_bad" ]; then
  echo "token baseline: escrow-task ok, counts match, ratio half up"
else
  echo "FAIL token baseline:$tok_bad"; fail=$((fail + 1))
fi

rm -rf "$tmp"

if rg -n -g '!design/DESIGN.md' -g '!design/OFFCHAIN-ESCROWDAO.html' '\x{2013}|\x{2014}' . >/dev/null; then
  echo "FAIL: an em-dash or en-dash is in the kit"
  fail=$((fail + 1))
fi
echo "gate: $fail failures"
[ "$fail" -eq 0 ]
