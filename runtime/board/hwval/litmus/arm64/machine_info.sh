#!/bin/sh
# Records the machine: ./machine_info.sh DIR (no root needed).
d=${1:-machine}
mkdir -p "$d"
uname -a > "$d/uname.txt" 2>&1
cat /proc/cpuinfo > "$d/cpuinfo.txt" 2>&1
awk '/^(model name|flags|Features|CPU implementer|CPU architecture|CPU variant|CPU part|CPU revision)[ \t]*:/' /proc/cpuinfo | sort | uniq -c > "$d/cpuinfo_model_flags.txt" 2>&1
(lscpu || echo "lscpu not available") > "$d/lscpu.txt" 2>&1
{ for c in gcc as make; do echo "== $c"; $c --version 2>&1 | head -2; done; echo "== gcc -v"; gcc -v 2>&1; } > "$d/compilers.txt"
{ echo "nproc: $(nproc 2>/dev/null)"; echo "getconf _NPROCESSORS_ONLN: $(getconf _NPROCESSORS_ONLN 2>/dev/null)"
  for f in /sys/devices/system/cpu/online /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor /sys/devices/system/cpu/cpu0/cpufreq/scaling_max_freq /sys/devices/system/cpu/smt/control; do
    [ -r "$f" ] && echo "$f: $(cat "$f")"; done
  for f in /sys/devices/system/cpu/cpu*/regs/identification/midr_el1; do [ -r "$f" ] && echo "$f: $(cat "$f")"; done
  [ -r /etc/os-release ] && cat /etc/os-release
} > "$d/system.txt" 2>&1
(LD_SHOW_AUXV=1 /bin/true) > "$d/auxv.txt" 2>&1
if awk '/^flags/ {f = 1} END {exit !f}' /proc/cpuinfo 2>/dev/null; then
  # x86: the BMI line of the brief, then every flag a kit cares about, present or absent
  { echo "== grep -m1 '^flags' /proc/cpuinfo | tr ' ' '\\n' | awk '/^(bmi1|bmi2|popcnt|lzcnt|abm|avx|avx2|cx16|split_lock_detect)\$/'"
    awk '/^flags/ {print; exit}' /proc/cpuinfo | tr ' ' '\n' | awk '/^(bmi1|bmi2|popcnt|lzcnt|abm|avx|avx2|cx16|split_lock_detect)$/'
    echo "== present/absent"
    fl=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
    for f in sse2 sse4_2 avx avx2 avx512f bmi1 bmi2 lzcnt abm popcnt cx16 movbe constant_tsc nonstop_tsc tsc_reliable rdtscp split_lock_detect ht; do
      case "$fl" in *" $f "*) echo "$f present";; *) echo "$f absent";; esac
    done
  } > "$d/x86_flags.txt" 2>&1
fi
[ -r /sys/devices/system/cpu/smt/active ] && echo "smt active: $(cat /sys/devices/system/cpu/smt/active)" >> "$d/system.txt"
(lscpu -e || true) > "$d/lscpu_e.txt" 2>&1
# the machine record shared by all kits (CPUID / MRS ID registers per CPU, microcode,
# vulnerabilities, errata messages, split-lock setting, HWCAPs): $d/sysinfo/
sh "$(dirname "$0")/sysinfo_collect.sh" "$d/sysinfo" > /dev/null 2>&1 || echo "sysinfo_collect.sh failed (exit $?)" >> "$d/system.txt"
echo "machine record in $d"
