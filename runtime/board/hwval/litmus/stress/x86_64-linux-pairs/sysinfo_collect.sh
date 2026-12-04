#!/bin/sh
# Machine record for the hardware kits: sh sysinfo_collect.sh DIR
# Writes DIR/*.txt and DIR/SUMMARY.txt (what was recorded, what was not
# readable and why). No root, no network; takes a few seconds. Every kit runs it
# (the asm kits from sysinfo.sh, the litmus kits from machine_info.sh) and packs
# DIR into its results tarball. The canonical copy is runtime/board/hwval/sysinfo/collect.sh;
# the kits hold identical copies named sysinfo_collect.sh (selftest.sh checks).
#
# Records: uname -a; /proc/cpuinfo; lscpu and lscpu -e; MIDR_EL1/REVIDR_EL1 per
# CPU (sysfs); microcode revision per CPU; /sys/devices/system/cpu/vulnerabilities;
# the kernel's errata/workaround/mitigation/split-lock messages from dmesg (or
# why dmesg is not readable); the split-lock detection setting; /proc/cmdline;
# x86-64: CPUID leaves 0, 1, 7.0, 7.1, 0x1A, 0x80000001, 0x80000008 on every CPU
# (the cpuid tool if present, else a small static program assembled with as/ld
# or cc); AArch64: HWCAPs (auxv), and MIDR/MPIDR/REVIDR and the ID_AA64 registers
# read with MRS on every CPU (the kernel emulates these reads at EL0).
d=${1:-sysinfo}
mkdir -p "$d" || exit 1
S="$d/SUMMARY.txt"
: > "$S"
note() { echo "$*" >> "$S"; }
rec() { # rec FILE DESCRIPTION COMMAND...: runs COMMAND into DIR/FILE, notes the outcome
  _rf=$1; _rw=$2; shift 2
  if "$@" > "$d/$_rf" 2>&1; then note "ok      $_rf: $_rw"; else note "partial $_rf: $_rw (exit $?; see the file)"; fi
}
note "== machine record ($(date -u +%Y-%m-%dT%H:%M:%SZ), $(uname -m))"
rec uname.txt "uname -a" uname -a
rec cpuinfo.txt "/proc/cpuinfo" cat /proc/cpuinfo
rec cmdline.txt "/proc/cmdline" cat /proc/cmdline
if command -v lscpu > /dev/null 2>&1; then
  rec lscpu.txt "lscpu" lscpu
  rec lscpu_e.txt "lscpu -e" lscpu -e
else note "absent  lscpu.txt, lscpu_e.txt: lscpu not installed"; fi
[ -r /etc/os-release ] && rec os-release.txt "/etc/os-release" cat /etc/os-release

cpus=$(ls -d /sys/devices/system/cpu/cpu[0-9]* 2>/dev/null | sed 's,.*/cpu,,' | sort -n)
ids() {
  for c in $cpus; do
    b=/sys/devices/system/cpu/cpu$c/regs/identification
    printf 'cpu%s midr_el1 %s revidr_el1 %s\n' "$c" "$(cat $b/midr_el1 2>/dev/null || echo unreadable)" \
      "$(cat $b/revidr_el1 2>/dev/null || echo unreadable)"
  done
}
micro() {
  for c in $cpus; do
    printf 'cpu%s %s\n' "$c" "$(cat /sys/devices/system/cpu/cpu$c/microcode/version 2>/dev/null || echo 'no sysfs microcode/version')"
  done
  echo "== /proc/cpuinfo microcode lines (x86)"
  sed -n 's/^microcode[ \t]*:/microcode:/p' /proc/cpuinfo | sort | uniq -c
}
vulns() {
  v=/sys/devices/system/cpu/vulnerabilities
  [ -d $v ] || { echo "no $v"; return 1; }
  for f in $v/*; do printf '%s: %s\n' "$(basename $f)" "$(cat $f 2>&1)"; done
}
case "$(uname -m)" in aarch64|arm64) rec midr_revidr.txt "MIDR_EL1/REVIDR_EL1 per CPU (sysfs)" ids ;; esac
rec microcode.txt "microcode revision per CPU" micro
rec vulnerabilities.txt "/sys/devices/system/cpu/vulnerabilities" vulns

PAT='errat|workaround|mitigat|split.lock|microcode|spectre|meltdown|retbleed|srbds|mds|taa|mmio|gds|rfds|ssbd|bhi|its|tsa|cpu features|alternatives|capabilit|smccc|psci|firmware'
if dmesg > "$d/.dmesg" 2>&1; then
  grep -iE "$PAT" "$d/.dmesg" > "$d/dmesg_errata.txt"
  note "ok      dmesg_errata.txt: dmesg lines matching errata/workaround/mitigation/split lock/microcode/CPU features ($(wc -l < "$d/dmesg_errata.txt") of $(wc -l < "$d/.dmesg") lines)"
else
  { echo "dmesg not readable as this user:"; cat "$d/.dmesg"; echo "(kernel.dmesg_restrict = $(cat /proc/sys/kernel/dmesg_restrict 2>/dev/null || echo '?'))"; } > "$d/dmesg_errata.txt"
  note "UNREAD  dmesg_errata.txt: dmesg not readable (dmesg_restrict); rerun as root if the errata messages are wanted"
fi
rm -f "$d/.dmesg"

splitlock() {
  echo "== kernel command line split_lock_detect option"
  tr ' ' '\n' < /proc/cmdline | grep -i '^split_lock_detect' || echo "(none: the kernel default, 'warn' on CPUs that support it)"
  echo "== /proc/sys/kernel/split_lock_mitigate"; cat /proc/sys/kernel/split_lock_mitigate 2>&1
  echo "== CPU flag split_lock_detect / bus_lock_detect"
  for f in split_lock_detect bus_lock_detect; do
    if grep -m1 '^flags' /proc/cpuinfo | grep -qw $f; then echo "$f present"; else echo "$f absent"; fi
  done
  echo "== dmesg (split lock / bus lock)"
  dmesg 2>/dev/null | grep -iE 'split.lock|bus.lock' || echo "(no lines, or dmesg not readable)"
}
case "$(uname -m)" in x86_64|i?86) rec split_lock.txt "split-lock detection setting" splitlock ;; esac

# --- small static programs: CPUID (x86-64), MRS ID registers (AArch64) ---
tmp=$(mktemp -d 2>/dev/null || echo "$d/.tmp$$"); mkdir -p "$tmp"
build_prog() { # build_prog NAME: $tmp/NAME.S -> $tmp/NAME
  if command -v "${AS:-as}" > /dev/null 2>&1 && command -v "${LD:-ld}" > /dev/null 2>&1 \
     && ${AS:-as} -o "$tmp/$1.o" "$tmp/$1.S" 2> "$tmp/$1.err" && ${LD:-ld} -o "$tmp/$1" "$tmp/$1.o" 2>> "$tmp/$1.err"; then return 0; fi
  for cc in cc gcc clang; do
    command -v $cc > /dev/null 2>&1 && $cc -nostdlib -static -o "$tmp/$1" "$tmp/$1.S" 2>> "$tmp/$1.err" && return 0
  done
  return 1
}
percpu() { # percpu PROG FORMAT-COMMAND: runs PROG on every CPU (taskset if present)
  for c in $cpus; do
    echo "== cpu$c"
    if command -v taskset > /dev/null 2>&1; then taskset -c "$c" "$1" | od -An -tx"$2" -v
    else echo "(taskset absent: not pinned)"; "$1" | od -An -tx"$2" -v; fi
  done
}
case "$(uname -m)" in
x86_64)
  cat > "$tmp/cpuid.S" <<'EOF'
# Writes, for each (leaf, subleaf) of the table, eax ebx ecx edx (4 x 4 bytes).
.data
tab: .long 0,0, 1,0, 7,0, 7,1, 0x1a,0, 0x80000001,0, 0x80000008,0
out: .space 7*16
.text
.globl _start
_start:
    leaq tab(%rip), %rsi
    leaq out(%rip), %rdi
    movl $7, %r8d
1:  movl (%rsi), %eax
    movl 4(%rsi), %ecx
    cpuid
    movl %eax, (%rdi)
    movl %ebx, 4(%rdi)
    movl %ecx, 8(%rdi)
    movl %edx, 12(%rdi)
    addq $8, %rsi
    addq $16, %rdi
    decl %r8d
    jnz 1b
    movl $1, %eax
    movl $1, %edi
    leaq out(%rip), %rsi
    movl $7*16, %edx
    syscall
    movl $60, %eax
    xorl %edi, %edi
    syscall
EOF
  cpuidrec() {
    if command -v cpuid > /dev/null 2>&1; then
      echo "== cpuid -r (the cpuid tool), leaves 1 and 7"; cpuid -r -l 1 2>&1; cpuid -r -l 7 -s 0 2>&1; cpuid -r -l 7 -s 1 2>&1
    fi
    if build_prog cpuid; then
      echo "== per CPU: one row per leaf: eax ebx ecx edx"
      echo "== leaves in order: 0.0 (max leaf, vendor), 1.0 (family/model/stepping, features), 7.0, 7.1 (structured features), 0x1A.0 (hybrid core type: eax[31:24] 0x20 Atom, 0x40 Core), 0x80000001.0, 0x80000008.0"
      percpu "$tmp/cpuid" 4
    else echo "could not build the CPUID program:"; cat "$tmp/cpuid.err"; return 1; fi
  }
  rec cpuid.txt "CPUID leaves 0, 1, 7.0, 7.1, 0x1A, 0x80000001, 0x80000008 per CPU" cpuidrec ;;
aarch64|arm64)
  cat > "$tmp/idregs.S" <<'EOF'
// Writes MIDR, MPIDR, REVIDR, ID_AA64PFR0/1, ZFR0, DFR0, ISAR0/1/2, MMFR0/1/2
// (8 bytes each), read with MRS (generic encodings; the kernel emulates them).
.data
out: .space 13*8
.text
.globl _start
_start:
    adrp x1, out
    add x1, x1, :lo12:out
    mrs x0, S3_0_C0_C0_0
    str x0, [x1, #0]
    mrs x0, S3_0_C0_C0_5
    str x0, [x1, #8]
    mrs x0, S3_0_C0_C0_6
    str x0, [x1, #16]
    mrs x0, S3_0_C0_C4_0
    str x0, [x1, #24]
    mrs x0, S3_0_C0_C4_1
    str x0, [x1, #32]
    mrs x0, S3_0_C0_C4_4
    str x0, [x1, #40]
    mrs x0, S3_0_C0_C5_0
    str x0, [x1, #48]
    mrs x0, S3_0_C0_C6_0
    str x0, [x1, #56]
    mrs x0, S3_0_C0_C6_1
    str x0, [x1, #64]
    mrs x0, S3_0_C0_C6_2
    str x0, [x1, #72]
    mrs x0, S3_0_C0_C7_0
    str x0, [x1, #80]
    mrs x0, S3_0_C0_C7_1
    str x0, [x1, #88]
    mrs x0, S3_0_C0_C7_2
    str x0, [x1, #96]
    mov x0, #1
    mov x2, #13*8
    mov x8, #64
    svc #0
    mov x0, #0
    mov x8, #93
    svc #0
EOF
  idrec() {
    if build_prog idregs; then
      echo "== per CPU, 8 bytes each: MIDR_EL1 MPIDR_EL1 REVIDR_EL1 ID_AA64PFR0 ID_AA64PFR1 ID_AA64ZFR0 ID_AA64DFR0 ID_AA64ISAR0 ID_AA64ISAR1 ID_AA64ISAR2 ID_AA64MMFR0 ID_AA64MMFR1 ID_AA64MMFR2"
      echo "== (the ID_AA64 values are the kernel's sanitised system-wide view; MIDR/REVIDR/MPIDR are the CPU's own. LSE2 = ID_AA64MMFR2.AT [35:32])"
      percpu "$tmp/idregs" 8
    else echo "could not build the MRS program:"; cat "$tmp/idregs.err"; return 1; fi
  }
  rec idregs.txt "MIDR/MPIDR/REVIDR and ID_AA64 registers per CPU (MRS)" idrec ;;
esac
rm -rf "$tmp"

auxv() {
  echo "== LD_SHOW_AUXV=1 /bin/true"; LD_SHOW_AUXV=1 /bin/true 2>&1
  echo "== /proc/self/auxv (od, 8-byte pairs: type value; AT_HWCAP = 16, AT_HWCAP2 = 26, AT_HWCAP3 = 29, AT_HWCAP4 = 30)"
  od -An -td8 -w16 -v /proc/self/auxv 2>&1
  echo "== Features / flags (/proc/cpuinfo, distinct lines)"
  grep -E '^(Features|flags)' /proc/cpuinfo | sort | uniq -c
}
rec hwcaps.txt "HWCAPs: auxv (LD_SHOW_AUXV and /proc/self/auxv) and cpuinfo Features/flags" auxv
note "== done"
echo "machine record in $d ($(grep -c '^ok' "$S") ok, $(grep -vc '^ok\|^==' "$S") other; see $S)"
