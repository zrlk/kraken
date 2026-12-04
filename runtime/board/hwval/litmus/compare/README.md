# An independent check of the comparison, with mcompare7

`mcompare_check.py` checks `../home/compare.py` (findings against Kraken) and
`../home/catcheck/catcompare.py` (findings against our .cat models) with
herdtools' own log comparator, `mcompare7` (herdtools7 7.58). It needs
python3 and mcompare7 at home; nothing runs on the target.

    python3 runtime/board/hwval/litmus/compare/mcompare_check.py RESULTS.tar.gz ...
    python3 runtime/board/hwval/litmus/compare/mcompare_check.py --selftest

RESULTS are the results tarballs of the litmus kits (`../arm64/`,
`../x86_64-linux/`, `../../litmus-extra/*`, `../stress/*-second/`). For each
corpus log, the script writes the same tests' predicted states as a herd-style
log (the format herd7 and krakenlitmus print): from Kraken's states files, and
once per .cat model from `cat_states.json`. mcompare7 then compares each
predicted log with the hardware log (`-nohash -int32 false`), by test name and
by the text of each state, with none of compare.py's parsing or normalisation.
Its positive differences (states the hardware shows and the prediction lacks)
are compared, per (test, state), with compare.py's findings in which Kraken
forbids the state, and with catcompare.py's findings per model.

A (test, state) on one side only is a DISAGREEMENT. It carries a known cause
when compare.py documents one, else it is UNEXPLAINED (exit status 1):

- unmapped address: an address that is no location's start, which compare.py
  counts but does not compare;
- low 64 bits only: an `__int128` value of a kit that printed only its low half,
  compared by compare.py modulo 2^64;
- value width: the same value at the observable's width (litmus7 and the
  harness print a 64-bit register as unsigned, Kraken's states as signed);
- not checked by mcompare7: a test whose log has a value beyond 64 bits
  (`__int128`, `%xmm`), which mcompare7 cannot read; the script leaves those
  tests out of mcompare7's input and lists them;
- test name not unique in the log (mcompare7 keys by name), and SIGBUS (a
  rule-H test stopped by an alignment fault leaves no state for mcompare7).

The self-test builds a synthetic results directory from Kraken's states (every
allowed state of `corpus/aarch64-views`, a WeakCore pair test and a TreiberPop
test observed once), with one state Kraken forbids, one only the model forbids
and one unmapped address. Both tools must report the two forbidden states, the
unmapped address must be a labelled disagreement, and, when the Kraken finding
is removed from compare.py's side, the script must report it as UNEXPLAINED.

On the first series' results (an AArch64 machine with Cortex-A520/A720/X4
cores: arm64 and arm64-extra, full and quick; an Intel N200: x86_64-linux and
x86_64-linux-extra, full and quick),
mcompare7 and the two scripts agree on every finding; every disagreement is of
a kind listed above (the three TreiberPop tests' unmapped addresses, the one
`__int128` test of the older kit, value widths, and the ten extra-kit tests
with 128-bit values that mcompare7 cannot read).
