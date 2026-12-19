# Regenerating the extra kit

    cd runtime/board/hwval/litmus-extra/gen
    python3 gen_extra.py                       # needs litmus7 7.58 (to list the tests it refuses)
    python3 gen_extra.py --kraken /path/to/krakenlitmus_x64 --kraken-a64 /path/to/krakenlitmus_aarch64
                                               # also recompute the misaligned tests' Kraken states
                                               # (../../litmus/home/kraken_states_split.json)

`gen_extra.py` asks litmus7 which tests of `../litmus/inputs/corpus/lowering/x64`
it refuses, and writes one C file per test: each thread's instructions verbatim
in one GCC asm block (only `%reg` becomes `%%reg`, and a location `(x)` becomes
its line in the iteration's block), with the register setup and the final
state tables around it. It checks every test's observables against the names
in Kraken's states, copies `harness.h` and the kit scripts of
`../litmus/gen/kit/`, and writes `x86_64-linux/` and `arm64/` (the AArch64
misaligned-access tests of `inputs/misalign-a64/` and the rule-H tests of
`inputs/ruleh-a64/`, built with `-march=armv8.4-a`). Each misaligned test's
rule-H verdict is `RULEH_SPEC` in `gen_extra.py`, written as the `ruleh` record
of `kraken_states_split.json`. With a rule-H Kraken build,
`--kraken-h KRAKENLITMUS_X64 --kraken-h-a64 KRAKENLITMUS_AARCH64 --kraken-h-rev REV`
records its own verdicts (`kraken_h`: states or the fault, per row; AArch64
with and without `-lse2`) in place of "pending H".
Versions of the committed sources: litmus7 7.58, python3 3.13; Kraken states
for the misaligned tests from krakenlitmus_x64 and krakenlitmus_aarch64 at
Kraken f676c1f2.

Dependency-edge tests (`gen/deps_gen.py`; litmus7 7.58, the pinned herd for the states):

    python3 deps_gen.py tests                  # inputs/deps-a64/*.litmus and EDGES.json
    python3 deps_gen.py states --kraken /path/to/krakenlitmus_aarch64 \
        [--kraken-alt LABEL=/path/to/other/krakenlitmus_aarch64] \
        --herd-root /path/to/herd-9574394f --herdpin /path/to/Kraken/Litmus/herdpin.sh
                                               # ../litmus/home/kraken_states_deps.json
    python3 deps_gen.py kit                    # arm64-deps/ (reuses ../litmus/gen/gen_kits.py)

The committed states: krakenlitmus_aarch64 at Kraken 147dae44 (f676c1f2 with the
write-back dependency fix; base and `-lse2`), no `alt`, herd 7.58+1 9574394f (herd's
column is the one recorded at f676c1f2: the same tests and the same pinned herd).
