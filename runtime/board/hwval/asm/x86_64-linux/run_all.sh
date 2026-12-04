#!/bin/sh
# One command for the whole kit: preflight, system report, native record, pack.
# Usage: ./run_all.sh      (no root, no network)
set -e
cd "$(dirname "$0")"
mkdir -p results
if ./preflight.sh > results/preflight.txt 2>&1; then cat results/preflight.txt; else cat results/preflight.txt; echo 'stopping: fix the preflight first'; exit 1; fi
./sysinfo.sh
# one pinned run per CPU part (each distinct MIDR part / hybrid core type)
python3 record.py --all-parts 2>&1 | tee results/record.log
# the breadth runs (about 1000 inputs per form, every part); KIT_BREADTH=0 skips them
if [ "${KIT_BREADTH:-1}" != 0 ] && [ -f breadth.json ]; then
  python3 breadth.py 2>&1 | tee results/breadth.log
fi
kit=$(python3 -c 'import json; print(json.load(open("kit.json"))["kit"])')
host=$(hostname 2>/dev/null || uname -n)
model=$(python3 record.py --model-tag)
out="hwval-asm-$kit-results-$host-$model-$(date -u +%Y%m%dT%H%M%SZ).tar.gz"
tar czf "$out" results
echo
echo "DONE. Bring back this one file: $(pwd)/$out"
echo "(it holds results/results.json and results/cpu<N>/results.json (one per CPU part), results/breadth/,"
echo " results/sysinfo.txt, results/sysinfo/ (machine record), results/preflight.txt, results/record.log)"
