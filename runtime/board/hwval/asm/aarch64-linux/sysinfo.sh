#!/bin/sh
# Writes results/sysinfo.txt (machine, CPU features, tool versions). No root.
cd "$(dirname "$0")"
mkdir -p results
{
  echo "== date"; date -u
  echo "== uname -a"; uname -a
  echo "== model name / Features / flags (/proc/cpuinfo)"
  awk -F: '/^(model name|flags|Features|CPU implementer|CPU architecture|CPU variant|CPU part|CPU revision|microcode)[ \t]*:/ && !seen[$1]++' /proc/cpuinfo
  if grep -q '^flags' /proc/cpuinfo 2>/dev/null; then
    echo "== BMI1 check: grep -m1 '^flags' /proc/cpuinfo | tr ' ' '\n' | awk '/^(bmi1|bmi2|popcnt|lzcnt|abm|avx|avx2|cx16|split_lock_detect)\$/'"
    grep -m1 '^flags' /proc/cpuinfo | tr ' ' '\n' | awk '/^(bmi1|bmi2|popcnt|lzcnt|abm|avx|avx2|cx16|split_lock_detect)$/'
  fi
  if grep -q '^Features' /proc/cpuinfo 2>/dev/null; then
    echo "== AArch64 atomics features (atomics=LSE, uscat=LSE2, lrcpc/ilrcpc=LDAPR)"
    grep -m1 '^Features' /proc/cpuinfo | tr ' ' '\n' | awk '/^(atomics|uscat|lrcpc|ilrcpc|lse128|asimd|sb|dit)$/'
  fi
  if grep -q '^flags' /proc/cpuinfo 2>/dev/null; then
    echo "== x86 feature record (present/absent)"
    fl=" $(grep -m1 '^flags' /proc/cpuinfo | cut -d: -f2) "
    for f in avx avx2 avx512f bmi1 bmi2 cx16 lzcnt abm popcnt fma adx movbe sse4_2 constant_tsc nonstop_tsc tsc_reliable split_lock_detect; do
      case "$fl" in *" $f "*) echo "$f present";; *) echo "$f absent";; esac
    done
  fi
  echo "== topology (cpu: package core siblings); record.py pins itself to one CPU (single-threaded tests)"
  for d in /sys/devices/system/cpu/cpu[0-9]*; do
    [ -d "$d/topology" ] || continue
    echo "$(basename $d): package $(cat $d/topology/physical_package_id 2>/dev/null) core $(cat $d/topology/core_id 2>/dev/null) siblings $(cat $d/topology/thread_siblings_list 2>/dev/null)"
  done
  echo "== lscpu"; lscpu 2>&1
  echo "== nproc"; nproc 2>&1
  echo "== as --version"; ${AS:-as} --version 2>&1 | head -2
  echo "== ld --version"; ${LD:-ld} --version 2>&1 | head -2
  echo "== gcc --version"; gcc --version 2>&1 | head -1
  echo "== python3 --version"; python3 --version 2>&1
  echo "== /proc/cpuinfo (full)"; cat /proc/cpuinfo
} > results/sysinfo.txt 2>&1
echo "wrote results/sysinfo.txt"
# the machine record shared by all kits (CPUID / MRS ID registers per CPU, microcode,
# vulnerabilities, errata messages, split-lock setting, HWCAPs)
sh ./sysinfo_collect.sh results/sysinfo
