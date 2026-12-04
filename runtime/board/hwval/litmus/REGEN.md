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
- copies the kit scripts (`gen/kit/`), the cfg and the README into the kit.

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
