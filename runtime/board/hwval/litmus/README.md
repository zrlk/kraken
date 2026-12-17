# Litmus kits (litmus7)

Kraken's litmus corpora, compiled by litmus7 into C sources here so that a
target machine needs only `sh`, `gcc` and `make`. Run a kit on real hardware,
bring back its results tarball, and compare with Kraken's predictions: any
final state the hardware produces that Kraken forbids is a finding.

| Directory | Machine | Tests |
|---|---|---|
| `x86_64-linux/` | any x86-64 Linux (Intel N200, older Intel, AMD) | 291 |
| `arm64/` | AArch64 Linux user mode with FEAT_LSE2 | 1425 |

Each kit has a README with the commands (`./preflight.sh`, `./build.sh`,
`./run_kit.sh quick`, `./run_kit.sh full`), the expected run time and the file
to bring back.

Other directories:

- `inputs/`: the `.litmus` files the kits were generated from, copied unchanged
  from Kraken at the revision in `inputs/SOURCE.txt` (`inputs/weakcore/`: WeakCore's
  litmus suites with their `expected.txt`, `inputs/weakcore/SOURCE.txt`), and
  `inputs/probe/`: the kit's own AArch64 probes (not from Kraken; DSB ST/LD
  ordering, store buffering across LSE RMWs, and DMB ST with register
  write-back), with Kraken's states from `gen/probe_states.py`.
- `gen/`: the generator (`gen_kits.py`), the litmus7 configurations (`cfg/`),
  the kit scripts (`kit/`) and the kit READMEs (`readme/`). See `REGEN.md`.
- `home/`: for the comparison at home: `compare.py`, Kraken's final states per
  test (`kraken_states.json`, from Kraken's `litmus_tests.py` at the inputs'
  revision, except the entries that name their binary: the probes and
  `corpus/aarch64-views/MP+dmb.st+wb.litmus`, from probe_states.py with the binary
  of that same revision (0cdb45a9); `kraken_states_split.json` for
  `../litmus-extra/`'s split tests).

    python3 home/compare.py RESULTS.tar.gz      # (1) findings, (2) allowed-unseen counts, (3) not run
    python3 home/compare.py --selftest
    python3 home/catcheck/catcompare.py RESULTS.tar.gz   # the same results against our .cat models

`stress/` (see its README): the barrier tests of `inputs/barrier-a64/` and
`inputs/barrier-x86/` (every DMB/DSB option and ISB; MFENCE/LFENCE/SFENCE; in SB, MP, R, S
and 2+2W) run on every ordered CPU pair, with a CAS-counter stress, and a second pass of the
whole corpus with litmus7's indirect memory mode, a larger stride, random affinity and a
memory-interference process; `stress/home/stress_compare.py` compares them.

`compare/mcompare_check.py` cross-checks both scripts with herdtools' mcompare7
(`compare/README.md`).

`home/catcheck/` (see its README) holds the three herd models of WeakCore
(`aarch64-pair.cat`, `aarch64-lse2.cat`, `x86tso-mixed-rmw.cat`), the pinned-herd
states of every kit test under them (`cat_states.json`, from `herd_states.py`),
and `catcompare.py`, which lists the observed states a model forbids and how
Kraken's states compare with each model's.
