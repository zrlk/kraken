# Frame G1 kit v2, buildable from source

The kit runs scc's G1 suite, the cas stress, the storm programs and their mutants natively on an AArch64 Linux
machine, per core type, and writes one log. `kit/README.txt` is the sheet for the run itself.

This directory holds everything needed to build the kit without Lean or scc:

| path | content |
|---|---|
| `s/bin/**.s` | scc's AArch64 assembler text for each of the 230 binaries (scc md5 9da60517, sources: Scc/Test at commit 01f48f30) |
| `kit/` | the kit's script, sheet and expectations (`frame_run.sh`, `README.txt`, `expect.tsv`, `expect/`) and the dispatch bench script `bench_run.sh` |
| `bench/bench_fence.c` | dispatch bench, frame part: freestanding AArch64, trusted asm with the instructions scc emits (`dmb sy`, `dmb ish`, `swpal`, `stlr`, `ldar`); built by `build.sh` into `bench/bench_fence` |
| `MANIFEST.sha256` | the sha256 of every file of kit v2 as it was built and tested |
| `MANIFEST.nocomment.sha256` | the same binaries with the linker's `.comment` note removed |
| `build.sh` | assembles and links `s/` with clang and lld and compares the result with the manifests |
| `gen/` | how `s/` was made (`build_from_scc.sh` with scc and the Scc/Test sources; `mkmut2.py` makes the mutants) |

## Build

Needs clang and lld (any recent version; kit v2 was linked with clang/LLD 21.1.8), on x86-64 or AArch64 Linux.
Check: `clang --version && ld.lld --version`. On Debian or Ubuntu: `sudo apt install clang lld`.

```
Scc/Test/frame_kit/build.sh ~/frame_g1_kit_v2
```

The last line says one of:
- `RESULT: IDENTICAL to kit v2`: every file is the tested kit, byte for byte.
- `RESULT: SAME CODE as kit v2 ...`: only the linker's version note differs (another lld version).
- `RESULT: DIFFERENT from kit v2 in n files ...`: the binaries differ in more than that note. The kit still runs and
  its checks still hold; send this output with the log.

Then copy `~/frame_g1_kit_v2` to the frame (if it was built elsewhere) and run `./frame_run.sh` there.

AArch64: the kit is AArch64 only (it tests scc's arm back end on Cortex-A520/A720/X4 cores); the build runs on either ISA.

## Dispatch bench

`./bench_run.sh [--runs N] [--iters N]` on the frame, after `frame_run.sh`. Rows: 0 floor `str;ldr`, 1 (i) `str;dmb sy;ldar`,
2 (ii) `str;dmb ish;ldar`, 3 (iii) `swpal;ldar`, 4 (iv) `stlr;ldar`; 8 pairs per loop trip on one hot line, first CPU of each core
group. The figures are best case (uncontended) and an upper bound on the fence's share of a dispatch. LDAR only, never LDAPR
(the store-to-load ordering argument needs LDAR). Cycles from perf CPU_CYCLES (user only; needs `perf_event_paranoid` <= 2, logged), else `src=ns`; record which. Default `--iters 20000000` (1.6e8 pairs per timed region), so the two perf reads and two clock reads per region are far under 0.1 %. Rows are trusted inline asm reproducing scc's sequences, not scc-compiled. The `sum:` lines give medians, ranges and
the deltas i-ii, iii-ii, iv-ii, ii-floor; the log ends with LOGSHA256.
