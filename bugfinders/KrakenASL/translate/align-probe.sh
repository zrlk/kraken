#!/bin/sh
# Alignment probe driver (`align-probe.py`): /bin/sh only. Run from the directory holding bin/
# and cases.txt. Writes results.txt: a machine record, then one line per case
# "<case> <exit status> [B <si_code> <si_addr> <fault_address> <intended address> <ESR>]"
# (0 = completed; 7 = SIGBUS, caught and described). Usage: sh align-probe.sh
out=results.txt
ulimit -c 0   # the expected faults would each leave a core file
{
  echo "# host $(hostname) $(uname -r) $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  awk '/^CPU part|^CPU implementer|^CPU variant|^CPU revision/ && !s[$0]++' /proc/cpuinfo | sed 's/^/# /'
  awk '/^Features/ && !s[$0]++' /proc/cpuinfo | sed 's/^/# /'
  while read c; do
    [ -n "$c" ] || continue
    r=$(./bin/"$c" 2>/dev/null)
    echo "$c $? $r"
  done < cases.txt
} > "$out" 2>&1
echo "wrote $out ($(awk '!/^#/' "$out" | wc -l) cases)"
