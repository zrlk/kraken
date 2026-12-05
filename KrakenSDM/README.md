# KrakenSDM

Validation of Kraken's x64 semantics against Intel's machine-readable SDM spec
([intel/SDM](https://github.com/intel/SDM), pinned in `tool/get-sdm.sh`). Optional: Kraken builds
without it.

- `Statement.lean`: what is proved, in one file. Read with `TRUST.md` (what is hand-written rather
  than translated), `GAPS.md` (assumptions standing in for things Kraken does not model) and
  `RATCHET.md` (completeness, and disagreement with hardware).
- `Coverage.lean`: every Kraken x64 instruction and how far it is covered; `Instr.proved` and
  `proved_matches` (`Proofs/Coverage.lean`) state everything that is proved.
- `Axioms.lean`: the build fails if `proved_matches` depends on anything beyond Lean's standard
  axioms.

## Building

From the repository root, on Linux x86-64 with Python 3:

```sh
tool/get-sdm.sh                                  # fetch the spec at the pinned commit
python3 KrakenSDM/translate/generate.py          # generate KrakenSDM/Generated (never committed)
lake build KrakenSDM kraken_sdm_diff             # the proofs and the differential test
```

## Testing

```sh
LEAN_ABORT_ON_PANIC=1 lake exe kraken_sdm_diff 1 2000   # Kraken against the spec model
python3 tool/check-encodings.py 1 500                   # the encoder against as/objdump/ld
python3 KrakenSDM/translate/generate.py --check         # generated files are current
(cd KrakenSDM/translate && python3 -m unittest test_lowering test_translate)
```

CI runs all of these, with these seeds, after the build (`.github/workflows/kraken_sdm.yml`).

## Running on hardware

`tool/hw-diff.py` compares Kraken, the spec model and the processor on generated instructions
(`--sde` runs under Intel SDE, installed by `tool/get-sde.sh`). `tool/hw-probes/` holds probes for
gaps the generator cannot reach (`GAPS.md`, GAP-1 and GAP-7); they need only a C compiler:

```sh
tool/hw-probes/run.sh             # the probes
tool/hw-probes/run.sh --diff      # the probes, then tool/hw-diff.py (needs the build above)
```

Each prints the processor's model name with its results.
