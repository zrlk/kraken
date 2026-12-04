# Extra litmus kit (x86-64 tests litmus7 cannot parse)

| Directory | Machine | Tests |
|---|---|---|
| `x86_64-linux/` | any x86-64 Linux (Intel N200, older Intel, AMD) | 44 |
| `arm64/` | AArch64 Linux user mode | 8 |

The 25 tests of `corpus/lowering/x64` that litmus7 7.58 refuses (`lock
cmpxchg`, `cmpxchg16b`, `movdqa`), 5 controls that the litmus7 kit runs too, and
14 misaligned-access tests (line split, page split, and unaligned within a line;
Kraken makes every access atomic, so a torn value is a finding). `arm64/`: the
same kind of tests for plain unaligned AArch64 accesses (8). A small generated
harness runs them in the litmus7 style; see each kit's README.

- `gen/`: `gen_extra.py` (the generator), `harness.h` (the runtime copied into
  every corpus; x86-64 and AArch64), `README.kit.md` and `README.kit-a64.md`
  (the kits' READMEs). See `REGEN.md`.
- `inputs/split/` (x86) and `inputs/misalign-a64/` (AArch64): the misaligned-
  access tests. The other inputs are `../litmus/inputs/`.
- Comparison at home: `python3 ../litmus/home/compare.py RESULTS.tar.gz`.
