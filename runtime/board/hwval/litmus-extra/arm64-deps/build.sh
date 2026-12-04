#!/bin/sh
# Builds every test of the kit from source: ./build.sh [JOBS]
# Logs: build/<corpus>.log. Tests that fail to build are listed in build/FAILED.txt
# (run_kit.sh skips them and the comparison reports them as not run), with the
# compiler's messages for them in build/FAILED_errors.txt.
cd "$(dirname "$0")" || exit 1
J=${1:-$( (nproc || getconf _NPROCESSORS_ONLN) 2>/dev/null)}
J=${J:-2}
mkdir -p build
: > build/FAILED.txt
: > build/FAILED_errors.txt
start=$(date +%s)
for id in $(cat corpora.txt); do
  printf '%s: ' "$id"
  if make -k -C "src/$id" -j"$J" > "build/$id.log" 2>&1; then echo ok; else echo "errors (see build/$id.log)"; fi
  for c in src/"$id"/*.c; do
    t=$(basename "$c" .c)
    case "$t" in utils|outs|litmus_rand|affinity) continue;; esac
    [ -x "src/$id/$t.exe" ] && continue
    echo "$id/$t" >> build/FAILED.txt
    { echo "== $id/$t"; awk -v t="$t." 'index($0, t) && /error|Error/' "build/$id.log" | head -20; } >> build/FAILED_errors.txt
  done
done
echo "build took $(( $(date +%s) - start )) s; $(wc -l < build/FAILED.txt) tests failed to build (build/FAILED.txt)"
