# Extra kit: AArch64 Linux, misaligned plain accesses

This directory is `runtime/board/hwval/litmus-extra/arm64/` of the repository.
Get it from a checkout of the branch, or from `hwval-litmus-extra.tar.gz` (a
`git archive` of `runtime/board/hwval/litmus-extra/`). Generated sources: see
`../REGEN.md`. Needs only `sh`, `gcc`, `make` and coreutils; no network, no root.

The Arm ARM makes an unaligned access single-copy atomic only per byte; Kraken
treats every access as one event. These 8 tests check whether plain unaligned
`STR`/`LDR` tear on this machine: a torn value (bytes of two values) is a
finding against Kraken. Unaligned accesses to normal memory are allowed in
Linux user mode, so the tests run without root.

## Commands

    cd runtime/board/hwval/litmus-extra/arm64     # or: tar xzf hwval-litmus-extra.tar.gz && cd litmus-extra/arm64
    ./preflight.sh             # checks the tools and gcc -march=armv8.4-a
    ./build.sh                 # compiles the 8 tests (seconds)
    ./run_kit.sh quick         # under a minute
    ./run_kit.sh full          # about 30 min (calibrated; TARGET_MIN=<minutes> to change)

Bring back the tarball printed at the end:
`results/<host>-<cpu model>-arm64-extra-<mode>-<date>.tar.gz` (logs in litmus7's
format, machine record with `topology.txt`, run_info, calibration).

## Tests (`src/misalign_a64/`, inputs in `../inputs/misalign-a64/`)

| Test | Access | Location |
|---|---|---|
| U8o1+str+ldr, U8o1+2W | 8-byte `STR X`/`LDR X` | byte 1 of a 64-byte-aligned block |
| U8o4+str+ldr, U8o4+2W | 8-byte | byte 4 |
| U8o60+str+ldr, U8o60+2W | 8-byte | byte 60 (straddles two cache lines) |
| U4o2+str+ldr, U4o2+2W | 4-byte `STR W`/`LDR W` | byte 2 |

`+str+ldr`: P0 stores all ones, P1 loads (Kraken: 0 or all ones). `+2W`: two
stores of 0x11.. and 0x22.. (Kraken: one of the two). Kraken's states:
`../../litmus/home/kraken_states_split.json` (krakenlitmus_aarch64 at the
inputs' revision).

## The harness

The same generated harness as `../x86_64-linux/` (`harness.h`, its AArch64
branch): each thread's instructions verbatim in one asm block (the addresses
are in registers, so nothing is rewritten), threads pinned to distinct physical
cores (`-p` from `topology.sh`), and before every iteration a sense-reversing
barrier, then a common deadline on the generic timer (`cntvct_el0`, readable at
EL0 on Linux; about 2 us of ticks from `cntfrq_el0`, `-d` to change), then a
random spin of 0-255 iterations (`-j`) so that both orders occur. Compiled with
`-march=armv8.4-a`. This kit has been cross-compiled (clang, aarch64-linux-gnu),
but never run: its first run is on the target.

## Back home

    python3 runtime/board/hwval/litmus/home/compare.py results-....tar.gz
