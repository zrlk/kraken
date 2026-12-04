# Litmus kits (litmus7)

Kraken's litmus corpora, compiled by litmus7 into C sources here so that a
target machine needs only `sh`, `gcc` and `make`. Run a kit on real hardware,
bring back its results tarball, and compare with Kraken's predictions: any
final state the hardware produces that Kraken forbids is a finding.

| Directory | Machine | Tests |
|---|---|---|
| `x86_64-linux/` | any x86-64 Linux (Intel N200, older Intel, AMD) | 214 |
| `arm64/` | AArch64 Linux user mode with FEAT_LSE2 | 1181 |

Each kit has a README with the commands (`./preflight.sh`, `./build.sh`,
`./run_kit.sh quick`, `./run_kit.sh full`), the expected run time and the file
to bring back.

Other directories:

- `inputs/`: the `.litmus` files the kits were generated from, copied unchanged
  from Kraken at the revision in `inputs/SOURCE.txt`.
- `gen/`: the generator (`gen_kits.py`), the litmus7 configurations (`cfg/`),
  the kit scripts (`kit/`) and the kit READMEs (`readme/`). See `REGEN.md`.
- `home/`: for the comparison at home: `compare.py`, Kraken's final states per
  test (`kraken_states.json`, from Kraken's `litmus_tests.py` at the inputs'
  revision; `kraken_states_split.json` for `../litmus-extra/`'s split tests).

    python3 home/compare.py RESULTS.tar.gz      # (1) findings, (2) allowed-unseen counts, (3) not run
    python3 home/compare.py --selftest
