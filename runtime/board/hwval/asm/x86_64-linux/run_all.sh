#!/bin/sh
# One command for the whole kit: preflight, system report, native record, pack.
# Usage: ./run_all.sh      (no root, no network)
set -e
cd "$(dirname "$0")"
mkdir -p results
if ./preflight.sh > results/preflight.txt 2>&1; then cat results/preflight.txt; else cat results/preflight.txt; echo 'stopping: fix the preflight first'; exit 1; fi
./sysinfo.sh
python3 record.py 2>&1 | tee results/record.log
kit=$(python3 -c 'import json; print(json.load(open("kit.json"))["kit"])')
host=$(hostname 2>/dev/null || uname -n)
model=$(python3 record.py --model-tag)
out="hwval-asm-$kit-results-$host-$model-$(date -u +%Y%m%dT%H%M%SZ).tar.gz"
tar czf "$out" results
echo
echo "DONE. Bring back this one file: $(pwd)/$out"
echo "(it holds results/results.json, results/sysinfo.txt, results/preflight.txt, results/record.log)"
