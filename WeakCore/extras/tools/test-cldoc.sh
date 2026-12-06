#!/bin/bash
# Negative tests for tools/cldoc.py: documents that must FAIL, at the right
# lines, for the right reasons; and positive ones (tools/cldoc-tests/pass/)
# that must check.
#
#   tools/test-cldoc.sh
#
# Each tools/cldoc-tests/*.tex carries its expectations as trailing comments
#
#   % EXPECT 7: 'ret' is a keyword
#
# meaning: cldoc --check exits non-zero and reports `FILE:7: ...` with that
# text.  The reported error lines must be exactly the expected ones (no
# extras).  Put EXPECT lines at the end of the file so they do not shift the
# line numbers they talk about.
#
# Each tools/cldoc-tests/pass/*.tex must check (cldoc --check exits 0); its
# trailing comments
#
#   % EXPECT-TEX: \cltip{(}
#
# each name a text that some generated fragment must contain, and
#
#   % EXPECT-HTML: <span class="tip"
#
# a text that some fragment's HTML (tools/cldoc_html.py; no pandoc) must contain.
#
# Needs the oleans in $WM_BUILD (default ./build) up to Doc.olean.
# $WM_MODULE_PREFIX, if set, is passed on as --module-prefix (a tree whose modules are named NAME.*).
# Exits non-zero if any test does not fail as expected.
set -u
cd "$(dirname "$0")/.."
BUILD="${WM_BUILD:-build}"
LEANARG=()
if [ -n "${WM_LEAN:-}" ]; then LEANARG=(--lean "$WM_LEAN"); fi
if [ -n "${WM_MODULE_PREFIX:-}" ]; then LEANARG+=(--module-prefix "$WM_MODULE_PREFIX"); fi
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT

bad=0
n=0
for f in tools/cldoc-tests/*.tex; do
  n=$((n + 1))
  log=$(python3 tools/cldoc.py --check --build "$BUILD" "${LEANARG[@]}" --out "$OUT" "$f" 2>&1)
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "test-cldoc: $f: expected failure, but it checked"
    bad=$((bad + 1)); continue
  fi
  # Compare expected vs reported error lines (numbers only), then the texts.
  want=$(sed -n 's/^% EXPECT \([0-9]*\):.*/\1/p' "$f" | sort -n | tr '\n' ' ')
  got=$(printf '%s\n' "$log" | sed -n "s|^${f}:\([0-9]*\):.*|\1|p" | sort -n | tr '\n' ' ')
  if [ -z "$want" ]; then
    echo "test-cldoc: $f: no '% EXPECT N: text' lines"
    bad=$((bad + 1)); continue
  fi
  if [ "$want" != "$got" ]; then
    echo "test-cldoc: $f: errors reported at lines [ $got], expected [ $want]"
    printf '%s\n' "$log" | sed 's/^/    /'
    bad=$((bad + 1)); continue
  fi
  while IFS= read -r line; do
    num=${line%%:*}
    msg=${line#*: }
    if ! printf '%s\n' "$log" | grep -F -- "${f}:${num}:" | grep -qF -- "$msg"; then
      echo "test-cldoc: $f:$num: expected a message containing: $msg"
      printf '%s\n' "$log" | sed 's/^/    /'
      bad=$((bad + 1))
    fi
  done < <(sed -n 's/^% EXPECT \([0-9]*: .*\)/\1/p' "$f")
done

# Positive tests: documents that must check, with fragments containing given texts.
for f in tools/cldoc-tests/pass/*.tex; do
  [ -e "$f" ] || continue
  n=$((n + 1))
  if ! log=$(python3 tools/cldoc.py --check --keep --build "$BUILD" "${LEANARG[@]}" --out "$OUT" "$f" 2>&1); then
    echo "test-cldoc: $f: expected to check, but it failed"
    printf '%s\n' "$log" | sed 's/^/    /'
    bad=$((bad + 1)); continue
  fi
  frag="$OUT/$(basename "$f" .tex).cl"
  while IFS= read -r want; do
    if ! cat "$frag"/*.tex 2>/dev/null | grep -qF -- "$want"; then
      echo "test-cldoc: $f: no generated fragment contains: $want"
      bad=$((bad + 1))
    fi
  done < <(sed -n 's/^% EXPECT-TEX: \(.*\)/\1/p' "$f")
  while IFS= read -r want; do
    if ! cat "$frag"/*.html 2>/dev/null | grep -qF -- "$want"; then
      echo "test-cldoc: $f: no fragment's HTML contains: $want"
      bad=$((bad + 1))
    fi
  done < <(sed -n 's/^% EXPECT-HTML: \(.*\)/\1/p' "$f")
done

# The module prefix (--module-prefix; $WM_MODULE_PREFIX above): the generated driver must import the
# prefixed modules.  Only the driver's text is checked: `false` stands for lean, nothing is elaborated.
n=$((n + 1))
python3 tools/cldoc.py --check --build "$BUILD" --lean false --module-prefix Pfx --out "$OUT/pfx" \
  tools/cldoc-tests/pass/u-show.tex >/dev/null 2>&1
cp "$OUT/pfx/u-show.cl/u-show.lean" "$OUT/pfx.lean" 2>/dev/null
if [ "$(grep '^import ' "$OUT/pfx.lean" 2>/dev/null | tr '\n' ' ')" != "import Pfx.Doc import Pfx.DocU " ]; then
  echo "test-cldoc: --module-prefix Pfx: the generated driver does not import Pfx.Doc and Pfx.DocU"
  bad=$((bad + 1))
fi
# A trailing dot is accepted: `Pfx.` gives the same driver as `Pfx`.
python3 tools/cldoc.py --check --build "$BUILD" --lean false --module-prefix Pfx. --out "$OUT/pfx" \
  tools/cldoc-tests/pass/u-show.tex >/dev/null 2>&1
if ! cmp -s "$OUT/pfx.lean" "$OUT/pfx/u-show.cl/u-show.lean"; then
  echo "test-cldoc: --module-prefix Pfx. does not give the same driver as --module-prefix Pfx"
  bad=$((bad + 1))
fi

# And one positive test, end to end: the web page of docs/smoke.tex must show
# the reader's types (Doc's tooltips -> \cltip -> tools/cldoc_html.py -> pandoc).
# Needs pandoc (as tools/cldoc.py --html finds it); skipped without it.
if [ ! -e docs/smoke.tex ]; then
  echo "SKIP: --html end-to-end (docs/smoke.tex is not in this tree)"
elif python3 -c 'import sys; sys.path.insert(0, "tools"); import cldoc_html; sys.exit(not cldoc_html.find_pandoc()[2])'; then
  n=$((n + 1))
  want='data-tip="m : Ptr pub (Word[r, Seq] * Ptr[r] (Int * Int))"'
  if ! python3 tools/cldoc.py --html --build "$BUILD" "${LEANARG[@]}" --out "$OUT" docs/smoke.tex \
         >"$OUT/html.log" 2>&1 ||
     ! grep -qF -- "$want" "$OUT/smoke.html"; then
    echo "test-cldoc: the web page of docs/smoke.tex lacks the tooltip $want"
    sed 's/^/    /' "$OUT/html.log"
    bad=$((bad + 1))
  fi
else
  echo "SKIP: --html end-to-end (no pandoc found)"
fi

if [ "$bad" -ne 0 ]; then
  echo "test-cldoc: $bad problem(s) in $n test(s)"
  exit 1
fi
echo "test-cldoc: $n test(s) OK (the negative ones failed as expected, the pass/ ones checked)"
