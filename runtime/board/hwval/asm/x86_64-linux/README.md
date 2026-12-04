# Kraken x86-64 instruction record kit (any x86-64 Linux machine)

Kit name x86_64-linux (it was called n200 first; hwval-asm-n200.tar.gz is an
alias of hwval-asm-x86_64-linux.tar.gz). Machine-independent: it detects the
CPU's features and topology at run time.

Runs the Kraken x86-64 instruction tests (Kraken/X64/Test/asm, 64 tests, plus
one native-only extra) natively and records the final registers (15 GPRs, rsp
ignored), ymm0-15 and RFLAGS. Nothing is compared here: the results file goes
back home, where tools/hwval/asm/compare.py runs Kraken on the same tests and
inputs.

Needs: python3 (3.6 or later), as and ld (GNU binutils). No root, no network.
gcc, make and lscpu are optional (only for the system report).

CPU features. Each test lists the features it needs (kit.json "needs": avx,
fma, adx, bmi1, bmi2, popcnt, cx16). A test whose feature the CPU lacks is
skipped and recorded as skipped (preflight lists them), except tzcnt (bmi1):
without BMI1 the CPU executes tzcnt as bsf, which leaves the destination
unchanged for a zero source; those tests run anyway, because that result is
wanted. Without AVX the gate boilerplate's ymm dump cannot run: the kit then
uses gen_sse/ (the same boilerplate with an xmm dump at the same offsets) and
only the low 128 bits of each vector register are compared. No test needs
AVX2 or AVX-512.

Topology. The tests are single-threaded. record.py pins itself (no root) to
the first logical CPU of the first physical core (KIT_CPU=n to choose); SMT
siblings do not matter. sysinfo.txt records every CPU's package, core and
sibling list, and results.json the CPU used.

## Commands

    tar xzf hwval-asm-x86_64-linux.tar.gz
    cd hwval-asm-x86_64-linux
    ./run_all.sh

run_all.sh runs, in order:

1. ./preflight.sh: checks the tools; lists the CPU features the tests need,
   which are present, and which tests will be skipped; assembles and runs a
   probe (tzcnt of a zero source: 64 with BMI1, unchanged destination if the
   CPU executes it as BSF). It stops here if a tool is missing.
2. ./sysinfo.sh: writes results/sysinfo.txt (uname -a, model name, flags,
   the BMI1/popcnt/lzcnt/avx/avx2/cx16/split_lock_detect check, a
   present/absent list of avx avx2 avx512f bmi1 bmi2 cx16 lzcnt abm popcnt
   fma adx movbe sse4_2 constant_tsc nonstop_tsc tsc_reliable
   split_lock_detect, the CPU topology, lscpu, tool versions, full
   /proc/cpuinfo).
3. python3 record.py: for each of the 1170 entries assembles gen/<entry>.s
   (the test inside the gate harness's own boilerplate), links and runs it,
   and writes results/results.json. A trap or a nonzero exit is recorded as
   data (the ud2 extra is expected to trap with SIGILL).
4. Packs results/ into
   hwval-asm-x86_64-linux-results-<host>-<model>-<UTC time>.tar.gz, where
   model is /proc/cpuinfo's model name with every run of other characters
   than [A-Za-z0-9] turned into '-', cut to 40 characters (Intel-R-N200).

Expected time: under 1 minute on a desktop machine (16 s measured on an x86-64
server); allow 5 minutes on a slow board.

## Bring back

The single file hwval-asm-x86_64-linux-results-<host>-<model>-<time>.tar.gz
printed at the end (one per machine). It contains results/results.json, results/sysinfo.txt,
results/preflight.txt and results/record.log.

## Inputs

Each test runs with 18 inputs: "gate" (exactly the gate's: Linux starts the
process with zeroed registers), "edge" (boundary values) and s1..s16 (random
64-bit registers from fixed seeds). The non-gate inputs are set by a movabsq
prelude that is part of the test text, so Kraken runs the same text. All
values are in kit.json.

## Optional

Nothing in the kit needs root. KIT_CPU=n pins to logical CPU n instead. To rerun part of it: python3 record.py --only test_tzcnt
(writes a partial results file; the full run is what is needed).

## Every CPU part, and the breadth runs

run_all.sh runs record.py once per CPU part, pinned to the part's first CPU:
on AArch64 each distinct MIDR_EL1 implementer/part (a big.LITTLE SoC gives one
run per core type), on an x86-64 hybrid each core type (the kernel's cpu_core
and cpu_atom lists), otherwise one run. results/results.json is the first part,
results/cpu<N>/results.json the others; each records its part and MIDR.
`python3 kit_cpus.py` lists the parts. KIT_PARTS=first restores the single run.

Then breadth.py runs the instruction forms the compiler emits (breadth.json;
the tests are in tests/breadth/ and some gate tests) with 1000 register inputs
each, generated from fixed seeds by breadth_inputs.py, on every part, into
results/breadth/cpu<N>.json. Divide errors, the non-zero %fs base (x86-64) and
SIGBUS/SIGILL are recorded as data. KIT_BREADTH_N=100 shortens it;
KIT_BREADTH=0 skips it. Measured: x86-64 14 forms x 1000 inputs in 53 s per
part on an x86-64 server; AArch64 8 forms in about 0.03 s per input natively
(estimate; 18 s for 100 inputs per form under qemu). Budget: under 30 minutes
per machine with 3 parts.

results/sysinfo/ is the machine record (../../sysinfo/README.md): CPUID or
MIDR/ID registers per CPU, microcode, vulnerabilities, errata messages,
split-lock setting, HWCAPs.
