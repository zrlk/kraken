# Regenerating the instruction record kits

The kits x86_64-linux/ and aarch64-linux/ are generated, self-contained
source. They were generated from Kraken at f676c1f2 plus 15
new test files not yet in any public Kraken tree (Kraken/AArch64/Test/asm:
test_ldar_stlr, test_cas_xw, test_cas_hb, test_swp, test_ld{add,clr,eor,set,
smax,smin,umax,umin}, test_ldxr_stxr, test_barriers; Kraken/X64/Test/asm:
test_tzcnt_zero). kit.json "generated_from" records the commit, the md5 of the
tests and of the harness, and the uncommitted files.

Generate (python 3.12 or later, because the gate harness needs it):

    python3 gen_kit.py --kraken /path/to/kraken x86_64-linux
    python3 gen_kit.py --kraken /path/to/kraken aarch64-linux

Each run replaces <kit>/ with: tests/ (copies of Kraken/<ISA>/Test/asm and of
extra_x64/ or extra_a64/, the native-only extras), harness/asm_tests.py (the
gate harness, verbatim), harness/boilerplate.py (its boilerplate code,
extracted verbatim; gen_kit checks that it produces the same text as the
harness for every entry), kit.json (inputs, CPU feature needs, md5 of every
generated assembly source) and the scripts from kit_src/.

Tools used here: Python 3.13.18; GNU as 2.47 (x86-64 and aarch64-linux-gnu);
qemu-aarch64 for the local AArch64 check. The target needs only python3 >= 3.6,
as and ld.

Then add the breadth runs (breadth.json, tests/breadth/ from breadth_x64/ or
breadth_a64/; the form list is FORMS in gen_breadth.py):

    python3 gen_breadth.py x86_64-linux
    python3 gen_breadth.py aarch64-linux

Compare at home (needs a Kraken build with krakenrunner_x64/_aarch64):

    python3 compare.py RESULTS.tar.gz --kraken-bin /path/to/kraken/.lake/build/bin

--inject flips one recorded register bit (self-test: it must be reported).
