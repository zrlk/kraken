# Regenerating the extra kit

    cd runtime/board/hwval/litmus-extra/gen
    python3 gen_extra.py                       # needs litmus7 7.58 (to list the tests it refuses)
    python3 gen_extra.py --kraken /path/to/krakenlitmus_x64 --kraken-a64 /path/to/krakenlitmus_aarch64 \
        --kraken-h /path/to/krakenlitmus_x64 --kraken-h-a64 /path/to/krakenlitmus_aarch64 --kraken-h-tree TREE
                                               # also recompute the misaligned tests' Kraken states
                                               # (../../litmus/home/kraken_states_split.json)

The `states` of a rule-H record are its **untorn states**: Kraken's states for the
test at offset 0, which every Kraken (rule H included) runs. A split/ or
misalign-a64/ test names a plain location, so it runs as written; a ruleh-* test
runs as its `offset0_variant` (each offset site, `ADD Xn,X4,#off` or `off(%rsi)`,
with `off` replaced by 0; refused if anything else names `off`; pinned by
`gen/offset0_golden/`, whose `neg/` cases must all be refused). Each record names
its input (`states_input`, `states_input_md5`) and the binary and revision
(`states_binary_md5`, `states_kraken_rev`, `states_kraken_tree`); compare.py,
stress_compare.py, bm_compare.py and the bm kit's gen_bm.py refuse a rule-H record
without them, or whose revision is not meta's `states_from` and Kraken H's. They
also refuse any states file whose recorded revisions (meta's `kraken_rev`,
`inputs_rev`, `states_from`, and every record's) are not the inputs' revision
(`../litmus/inputs/SOURCE.txt`), so a complete file computed at another Kraken is
refused as well. These are the states a torn
value is judged against (on a strict-until-tested row a torn value is a finding).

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
with and without `-lse2`) in place of "pending H". The split/ and misalign-a64/
tests run as their offset-encoded variants, `inputs/derived-h/` (written by the same
run; the rewrite is pinned by `gen/derived_golden/`, an offset-0 NEG and the ruleh-*
twins are checked, see the docstring); each row records `input` and `input_md5`.
The committed Kraken H verdicts: krakenlitmus_x64 (md5 750bb82cd859bbff07cd3f9ef1142312)
and krakenlitmus_aarch64 (md5 eb5ea35f07ec857acd7c069aac2765f4) at Kraken 0cdb45a9
(a rule-H build).
Versions of the committed sources: litmus7 7.58, python3 3.13; Kraken states
for the misaligned tests from krakenlitmus_x64 and krakenlitmus_aarch64 at
Kraken 0cdb45a9.

Dependency-edge tests (`gen/deps_gen.py`; litmus7 7.58, the pinned herd for the states):

    python3 deps_gen.py tests                  # inputs/deps-a64/*.litmus and EDGES.json
    python3 deps_gen.py states --kraken /path/to/krakenlitmus_aarch64 \
        [--kraken-alt LABEL=/path/to/other/krakenlitmus_aarch64] \
        --herd-root /path/to/herd-9574394f --herdpin /path/to/Kraken/Litmus/herdpin.sh
                                               # ../litmus/home/kraken_states_deps.json
    python3 deps_gen.py kit                    # arm64-deps/ (reuses ../litmus/gen/gen_kits.py)

The committed states: krakenlitmus_aarch64 at Kraken 0cdb45a9 (which has the
write-back dependency fix; base and `-lse2`), no `alt`, herd 7.58+1 9574394f.
