#!/usr/bin/env bash
# Build and check the scc manual (Scc/Manual/manual.tex), a checked document:
# every `cl` block is checked by WeakCore's checker through cldoc
# (Scc/Manual/cldoc/cldoc.py, with WeakCore/Doc.lean and WeakCore/DocU.lean).
# A block that no longer checks, or is refused for a different reason than it
# expects, fails the build at its line of manual.tex.
#
# Usage: Scc/Manual/build.sh [--check|--pdf]
#   --check  (default) check every block; write no LaTeX and no PDF
#   --pdf    check, then write .lake/manual/manual.tex and manual.pdf (needs pdflatex)
#
# Environment: LAKE (default `lake`).  Builds WeakCore.DocU first; peak RssAnon
# of the check is about 2.2 GB.  Called by Scc/Test/run.sh.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT" || exit 2
LAKE=${LAKE:-lake}
case "${1:---check}" in
  --check) FLAGS=--check ;;
  --pdf) FLAGS=--pdf ;;
  *) echo "usage: $0 [--check|--pdf]" >&2; exit 2 ;;
esac
OUT="$ROOT/.lake/manual"
mkdir -p "$OUT"
$LAKE build WeakCore.DocU >"$OUT/build.log" 2>&1 || { echo "FAIL: lake build WeakCore.DocU (see $OUT/build.log)"; exit 1; }
LEAN=$($LAKE env which lean) || { echo "FAIL: no lean"; exit 1; }
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} python3 Scc/Manual/cldoc/cldoc.py $FLAGS --module-prefix WeakCore. \
  --build "$ROOT/.lake/build/lib/lean" --lean "$LEAN" --dynlib none --out "$OUT" Scc/Manual/manual.tex
