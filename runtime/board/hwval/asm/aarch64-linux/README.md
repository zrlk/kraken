# Kraken AArch64 instruction record kit (AArch64 Linux, user mode, FEAT_LSE2)

Kit name aarch64-linux (it was called arm64 first; hwval-asm-arm64.tar.gz is
an alias of hwval-asm-aarch64-linux.tar.gz). A test needing LSE (atomics),
LRCPC (ldapr) or LSE2 (uscat, the unaligned extras) is skipped on a CPU whose
/proc/cpuinfo Features lack it (preflight lists them). record.py pins itself
to one CPU (single-threaded tests) and records the topology.

Runs the Kraken AArch64 instruction tests (Kraken/AArch64/Test/asm, 80 tests:
the 66 existing ones and 14 new acquire/release, LSE and barrier tests) plus 12
native-only FEAT_LSE2 alignment extras natively, and records x0-x30, sp and
NZCV. Nothing is compared here: the results file goes back home, where
tools/hwval/asm/compare.py runs Kraken on the same tests and inputs.

Needs: python3 (3.6 or later), as and ld (GNU binutils, native aarch64). No
root, no network. gcc, make and lscpu are optional. The tests are assembled
with -march=armv8.4-a, which enables LSE (CAS, SWP, LD<op>), LRCPC (LDAPR) and
LSE2; the preflight probe checks that the CPU executes them.

## Commands

    tar xzf hwval-asm-aarch64-linux.tar.gz
    cd hwval-asm-aarch64-linux
    ./run_all.sh

run_all.sh runs, in order:

1. ./preflight.sh: checks the tools; assembles and runs a probe with ldaddal,
   ldapr, casal and ldar. Stops if a tool is missing and prints which; an
   unsupported instruction shows as exit status 132 (SIGILL).
2. ./sysinfo.sh: writes results/sysinfo.txt (uname -a, CPU implementer/part,
   Features, the atomics/uscat/lrcpc/ilrcpc check, lscpu, tool versions, full
   /proc/cpuinfo).
3. python3 record.py: for each test assembles gen/<test>.s (the test inside
   the gate harness's own boilerplate), links it, and runs it once per input
   (initial registers on stdin, as in the gate); writes results/results.json.
   Traps are recorded as data: the extras that cross a 16-byte boundary are
   expected to die with SIGBUS, and the unaligned LDAR/LDAPR/STLR extras may
   too (SCTLR_EL1.nAA).
4. Packs results/ into
   hwval-asm-aarch64-linux-results-<host>-<model>-<UTC time>.tar.gz (model:
   /proc/cpuinfo model name, lscpu Model name, or CPU part).

Expected time: under 1 minute natively (25 s measured under QEMU on x86-64);
allow 5 minutes on a slow board.

## Bring back

The single file hwval-asm-aarch64-linux-results-<host>-<model>-<time>.tar.gz printed at the
end. It contains results/results.json, results/sysinfo.txt,
results/preflight.txt and results/record.log.

## Inputs

Each test runs with 18 register inputs: "gate" (the registers the QEMU gate
draws with its default seed 42), "edge" (boundary values) and s1..s16
(random registers from fixed seeds). All values are in kit.json.

## If the tools have other names

    AS=aarch64-linux-gnu-as LD=aarch64-linux-gnu-ld ./run_all.sh

(-march=armv8.4-a is added by the kit in every case.)
