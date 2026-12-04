# Hardware validation kits

Kits that check Kraken's machine models against real hardware. Each kit builds
from the sources here on the target (gcc, make, sh; the asm kits also need
python3), needs no network and no root, and writes one results tarball to bring
back. Anything the hardware produces that Kraken's model forbids is a finding.

| Machine | Kits to run (in this order) | Bring back |
|---|---|---|
| x86-64 Linux: Intel N200, older Intel, recent AMD | `asm/x86_64-linux/`, `litmus-extra/x86_64-linux/`, `litmus/x86_64-linux/` | the results tarball each kit prints at the end |
| AArch64 Linux (FEAT_LSE2) | `asm/aarch64-linux/`, `litmus-extra/arm64/`, `litmus/arm64/` | the results tarball each kit prints at the end |
| Intel N200 board, bare metal (UEFI, no OS) | `bm/` (P0 board facts; litmus on WB/WT/UC/WC: M1 set or every x86-64 test; device tests; opt-in GPU register tests) | the `kraken/bm-<date>-<time>/` directory the image writes on its own stick, and a photo of the screen digest |

Approximate times on the target: asm under 5 min; litmus-extra quick 1 min,
full 30 min; litmus quick 1-5 min, full 90 min (the full modes calibrate their
run counts to the target; `TARGET_MIN=<minutes>` changes it). Run `./preflight.sh`
first in each kit: it says what is missing and what will be skipped (CPU flags).
Result names carry the host name and the CPU model, so the tarballs from
different machines do not collide.

Every Linux kit also writes a machine record (`sysinfo/`: CPUID or MIDR/ID
registers per CPU, microcode, vulnerabilities, errata messages, split-lock
setting, HWCAPs) into its tarball; the asm kit records every CPU part and adds
1000-input breadth runs (`asm/README.md`).

## litmus/ and litmus-extra/

Weak-memory litmus tests: `litmus/` holds litmus7's C output for Kraken's
corpora and WeakCore's suites (x86-64: 291 tests; AArch64: 1417), `litmus-extra/` a small harness for
the 25 x86 tests litmus7 cannot parse (lock cmpxchg, cmpxchg16b, movdqa), 5
controls and 21 misaligned-access tests on x86-64, and 27 misaligned-access tests
on AArch64 (plain, acquire/release, atomics, exclusives), with Kraken's rule-H
verdict for each (`litmus-extra/README.md`; `run_pairs.sh` runs the rule-H tests
on every ordered pair of cores). `litmus/stress/` adds the barrier tests and the
AArch64 probes on every ordered pair of CPUs, and a harder second pass of the
corpus (`litmus/stress/README.md`). Test threads are pinned to distinct physical
cores (SMT siblings idle; `KIT_SMT=1` uses them); the topology and the CPU flags
are recorded. Comparison at home: `python3 litmus/home/compare.py RESULTS.tar.gz`.
See `litmus/README.md`, `litmus-extra/README.md` and each kit's README.

## asm/

The instruction kits (see `asm/README.md`): the Kraken single-instruction
tests (x86-64: 64 tests + a ud2 extra; AArch64: 80 tests, including the
acquire/release, CAS, SWP, LD<op>, exclusive and barrier forms, + 12 FEAT_LSE2
unaligned extras), each run natively with 18 recorded register inputs.

    cd asm/x86_64-linux   # or asm/aarch64-linux
    ./run_all.sh          # python3, as, ld; no root, no network; under 1 min

Bring back hwval-asm-<kit>-results-<host>-<model>-<UTC time>.tar.gz.
Tests needing a CPU feature the machine lacks (AVX, FMA, ADX, BMI2, CX16;
LSE, LRCPC, LSE2) are skipped and listed; tzcnt runs anyway (as BSF without
BMI1). At home: `python3 asm/compare.py <results> --kraken-bin <bin dir>`.

## bm/

The bare-metal kit (see `bm/README.md`): a UEFI image built with clang and
lld-link, booted from a USB stick, results written to that stick. P0 records
the board's CPU, MTRR, TSC and ACPI facts and checks that the kit's page
tables, PAT and file writes work. bm.efi runs litmus tests on all CPUs with
the test memory mapped WB, WT, UC or WC. Two sets: M1, a small set; or every
x86-64 test of the Linux kits (WB), with a memory-type matrix, movnti on
UC/WC and split accesses. WB results are compared with Kraken's states
(findings); the other types are information. Key `D` runs the device-ordering
tests (I/O APIC, a PCI Interrupt Line byte, HPET) against Kraken's device
litmus tests; key `G`, opt-in behind a warning and only after a full
power-off, runs them on the GPU's GuC scratch registers.

    cd bm && make   # build/esp.img: dd it to a stick, boot it, bring back kraken/bm-*/
    python3 bm/home/bm_compare.py <kraken/bm-* directory>
