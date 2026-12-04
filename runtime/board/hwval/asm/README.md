# Instruction record kits (Kraken's single-instruction semantics vs. hardware)

Two kits, each self-contained source: run the Kraken instruction tests
natively, record the final registers and flags, bring the results file back.
The comparison with Kraken runs at home.

| kit | machine | tests |
|---|---|---|
| x86_64-linux/ (was "n200") | any x86-64 Linux: the N200, an older Intel, a recent AMD | 64 gate tests (Kraken/X64/Test/asm) + ud2 extra, 18 inputs each = 1170 runs |
| aarch64-linux/ (was "arm64") | AArch64 Linux user mode (FEAT_LSE2) | 80 gate tests (Kraken/AArch64/Test/asm incl. 14 acquire/release, LSE, exclusive and barrier tests) + 12 LSE2 unaligned extras = 1644 runs |

On the machine (python3 >= 3.6, as, ld; no root, no network):

    cd runtime/board/hwval/asm/x86_64-linux     # or aarch64-linux
    ./run_all.sh

Under a minute. Bring back the one file it prints:
hwval-asm-<kit>-results-<host>-<model>-<UTC time>.tar.gz. Details, CPU feature
handling (tests needing a missing feature are skipped and listed; tzcnt runs
anyway, as BSF on a CPU without BMI1) and options: the kit's README.md.

At home (needs a Kraken build with krakenrunner_x64 / krakenrunner_aarch64):

    python3 compare.py <results.tar.gz> --kraken-bin <kraken>/.lake/build/bin

It prints (1) FINDINGS: a value the hardware produced that Kraken's model
forbids, (2) traps Kraken does not model (Kraken allows, hardware never
showed), (3) differences only in flags the test declares undefined
(information), (4) traps on both sides, (5) tests skipped on the machine.
Exit status 1 if there is a finding. How the kits were generated: REGEN.md.
