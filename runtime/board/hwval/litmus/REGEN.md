# Regenerating the litmus kits

The C sources under `x86_64-linux/src/` and `arm64/src/` are generated; do not
edit them. To regenerate (needs litmus7 of herdtools7 7.58 and python3):

    cd runtime/board/hwval/litmus/gen
    python3 gen_kits.py                    # both kits; or: python3 gen_kits.py x86_64-linux
    cd ../../litmus-extra/gen && python3 gen_extra.py   # the extra kit uses gen/kit/ and inputs/ too

Tool versions of the committed sources: `litmus7 -version` = 7.58 (herdtools7
from opam), python3 3.13. litmus7 runs in `inputs/` with relative paths; each
`src/<corpus>/tests.sh` records its command line.

What the generator does besides running litmus7 (`gen_kits.py`):

- renames litmus7's `run.sh` to `tests.sh` (a file named `run.sh` is in the
  repository's trusted filter) and wraps each test in a watchdog
  (`$KIT_WRAP`) that also reports a crash (`KIT: <test>.exe exit status N`);
- rewrites the asm blocks with a CASP (AArch64) to use the test's own
  registers, since litmus7 7.58 lets the compiler choose CASP's even/odd pair,
  which the assembler rejects (`MANIFEST.json`, `casp_register_fix`);
- rewrites litmus7's `movn Wd,Wm` (its spelling of the register form of AArch64
  `MVN`, which the assembler rejects) as `mvn Wd,Wm` (`weakcore/aarch64/BitOpsValue`);
- lists the tests litmus7 refuses in `REFUSED.txt` (x86: 25 tests of
  `corpus/lowering/x64` that use `cmpxchg`, `cmpxchg16b` or `%xmm`; they run in
  `../litmus-extra/`);
- runs litmus7 on rewritten copies of a few inputs (`INPUT_FIXES`; Kraken's
  inputs and the test paths are unchanged, `MANIFEST.json`, `input_fixes`): the
  location `f` of `corpus/aarch64-pairs/LB+fdata-{stp,stxp}-arr` is renamed
  `fa` (litmus7's type `f_t` would clash with its `utils.h`; no observable names
  it), and the `TreiberPop+casl+*-addr-casal` tests declare `top`, `1:X5` and
  `1:X6` as pointers, so litmus7 prints their values as location names;
- prints an address-valued observable that is no location's start as
  `?unmapped` (litmus7 stops the test with `fatal`), and prints an `__int128`
  location's whole value (litmus7 7.58 keeps 64 bits; `int128_full`);
- copies the kit scripts (`gen/kit/`), the cfg and the README into the kit.

The kit's own probes (`inputs/probe/`, AArch64; `--refresh-inputs` leaves them
alone) take their Kraken states from `gen/probe_states.py`:

    python3 gen/probe_states.py --kraken-a64 <krakenlitmus_aarch64> \
        [--alt-a64 <second build> --alt-label "<what it is>"]

and their .cat states from `home/catcheck/herd_states.py --only probe/` (merged
into `cat_states.json`).

To take the inputs from another Kraken revision:

    python3 gen_kits.py --refresh-inputs /path/to/Kraken/Litmus
    # then edit inputs/SOURCE.txt, regenerate, and regenerate home/kraken_states.json
    # with Kraken's litmus_tests.py at that revision

Inputs revision of the committed sources: Kraken f676c1f2
(`inputs/SOURCE.txt`, `inputs/weakcore/SOURCE.txt`).

`home/kraken_states.json`: Kraken's `litmus_tests.py` run at that revision; the
`weakcore/` entries add Kraken's states for WeakCore's suites (krakenlitmus_* of the
same revision, named in each entry) and a `cat` record: the states of our .cat
model from `home/catcheck/cat_states.json` (`python3 home/catcheck/herd_states.py
--herd <herd7 7.58+1 9574394f>`) and the suite's `expected.txt` claim.
