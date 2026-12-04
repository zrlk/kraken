# catcheck: the kits' results against our .cat models

`../compare.py` compares hardware results with Kraken's states only. This
directory adds the same check against the three herd models that WeakCore's
`check-herd.sh` uses (`cats/`, see `cats/SOURCE.txt`):

| Model | Run with | Tests |
|---|---|---|
| `aarch64-pair` | `cats/aarch64-pair.cat`, `-variant mixed`, `-I` Arm ARM M.d | every AArch64 test |
| `aarch64-lse2` | `cats/aarch64-lse2.cat`, `-variant mixed`, `-I` Arm ARM M.d | lse2/ directories, corpus/aarch64-pairs, WeakCore's aarch64-lse2, aarch64-wide, aarch64-pair |
| `x86tso-mixed-rmw` | `cats/x86tso-mixed-rmw.cat`, `-I` herd library | every x86 test |

Files:

- `herd_states.py --herd <herd7>`: runs the pinned herd7 (version
  `7.58+1, Rev: 9574394f...`, the M.d and x86 library digests checked, a fresh
  empty directory per run) on every test of the kits (their `MANIFEST.json`) with
  each applicable model, and writes `cat_states.json`: each model's allowed final
  states per test, or herd's message. An x86 `cmpxchg` test runs as a twin with
  the operands in herd's order, and a test herd cannot run under `-variant mixed`
  runs without it (both recorded), as Kraken's own herd oracles do.
- `cat_states.json`: the committed output (no need for herd at home).
- `catcompare.py RESULTS...`: prints (a) OBSERVED BUT MODEL FORBIDS (test, state,
  count, model: findings against the model), (b) per test, Kraken's states against
  each model's (same, Kraken stricter, model stricter, incomparable), (c) the tests a
  model could not run. `--static` prints (b) and (c) only; `--selftest` runs a
  synthetic log with one forbidden state injected per ISA.

The misaligned-access tests (`split/`, `misalign-a64/`) are checked too, but herd
sees an aligned access there: such findings are marked.
