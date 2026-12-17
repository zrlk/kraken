#!/bin/bash
# Ghost dump (untrusted tool; see tools/ghost/README.md): the statements of one module's constants.
#   ghost_dump.sh module M OUT.tsv       M as built (imports M; oleans on LEAN_PATH or via `lake env`)
#   ghost_dump.sh file REV:PATH OUT.tsv  the file PATH at git revision REV (or a local file), elaborated on its own
#                                        against the current build (a statement's old text checked
#                                        against today's dependencies), its constants only
# LEAN (default `lean`) is run directly when LEAN_PATH is set, else as `lake env lean`.
set -euo pipefail
[ $# = 3 ] || { echo "usage: ghost_dump.sh module M OUT | file REV:PATH OUT" >&2; exit 2; }
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../.." && pwd)
OUT=$(realpath -m "$3"); TMP=$(mktemp -d /tmp/ghost_dump.XXXXXX); trap 'rm -rf "$TMP"' EXIT
F=$TMP/GhostDumpRun.lean
case "$1" in
  module) MODE="module:$2"; { echo "import $2"; } >"$F" ;;
  file) MODE=file
        if [ -f "$2" ]; then cp "$2" "$F"
        else git -C "$ROOT" show "$2" >"$F" || { echo "ghost_dump: no file or revision path $2" >&2; exit 2; }; fi ;;
  *) echo "ghost_dump: mode must be module or file" >&2; exit 2 ;;
esac
sed -e "s#GHOST_MODE#$MODE#" -e "s#GHOST_OUT#$OUT#" "$HERE/GhostDump.lean" >>"$F"
LEAN=${LEAN:-lean}
if [ -n "${LEAN_PATH:-}" ]; then RUN=("$LEAN"); else RUN=(lake env "$LEAN"); fi
set +e; (cd "$TMP" && "${RUN[@]}" "$F") >"$TMP/log" 2>&1; rc=$?; set -e
errs=$(awk '/: error/' "$TMP/log" | wc -l)
awk '/GHOSTDUMP/' "$TMP/log"
if [ ! -s "$OUT" ]; then echo "ghost_dump: no dump written (lean rc $rc):"; head -20 "$TMP/log"; exit 1; fi
# a file mode run may have proof errors against today's dependencies: the statements are still
# elaborated (Lean adds the declaration), but say so
[ "$errs" = 0 ] || { echo "ghost_dump: lean reported $errs errors (rc $rc); first:"; awk '/: error/' "$TMP/log" | head -5; }
echo "ghost_dump: $(wc -l <"$OUT") rows -> $OUT"
