# Machine record (sysinfo)

`collect.sh DIR` records the machine a kit ran on, in a few seconds, without
root or network. Every Linux kit runs it and packs DIR into its results
tarball:

| kit | where it runs | in the tarball |
|---|---|---|
| asm/x86_64-linux, asm/aarch64-linux | sysinfo.sh (from run_all.sh) | results/sysinfo/ |
| litmus/*, litmus-extra/* | machine_info.sh (from run_kit.sh) | `<run>/machine/sysinfo/` |
| bm/ (bare metal, no OS) | not applicable: the P0 facts screen records CPUID, MTRR, TSC and ACPI itself (bm/README.md) | - |

The kits hold identical copies named `sysinfo_collect.sh`; `asm/selftest.sh`
checks that they equal this file.

## What it records

| file | content |
|---|---|
| uname.txt, os-release.txt, cmdline.txt | `uname -a`, the distribution, the kernel command line |
| cpuinfo.txt, lscpu.txt, lscpu_e.txt | /proc/cpuinfo, `lscpu`, `lscpu -e` (per-CPU table) |
| midr_revidr.txt (AArch64) | MIDR_EL1 and REVIDR_EL1 of every CPU (sysfs regs/identification) |
| idregs.txt (AArch64) | MIDR, MPIDR, REVIDR and ID_AA64{PFR0,PFR1,ZFR0,DFR0,ISAR0-2,MMFR0-2} read with MRS on every CPU (pinned with taskset); the kernel emulates these reads at EL0 and gives the system-wide sanitised ID values |
| cpuid.txt (x86-64) | CPUID leaves 0, 1, 7.0, 7.1, 0x1A (hybrid core type), 0x80000001, 0x80000008 on every CPU (pinned with taskset), from a small static program; also `cpuid -r` for leaves 1 and 7 if the cpuid tool is installed |
| microcode.txt | microcode revision per CPU (sysfs) and the /proc/cpuinfo microcode lines |
| vulnerabilities.txt | every file of /sys/devices/system/cpu/vulnerabilities |
| dmesg_errata.txt | dmesg lines about errata, workarounds, mitigations, split locks, microcode and CPU features; if dmesg is not readable (kernel.dmesg_restrict), says so |
| split_lock.txt (x86-64) | split_lock_detect on the command line, kernel.split_lock_mitigate, the split_lock_detect/bus_lock_detect CPU flags, the related dmesg lines |
| hwcaps.txt | the auxiliary vector (AT_HWCAP, AT_HWCAP2, ...; LD_SHOW_AUXV and /proc/self/auxv) and the cpuinfo Features/flags lines |
| SUMMARY.txt | one line per file: ok, partial (with the exit status) or UNREAD (with why) |

Needs sh and coreutils; as and ld (or cc) for the CPUID/MRS programs, taskset
to pin them (otherwise they run unpinned and say so).
