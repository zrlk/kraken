# dtime: the load of the DRIVE_TIMING images (untrusted test unit)

A raw unit (`scc --host raw`) for the DRIVE_TIMING images that measure one drive at a preemption, by
part, against DRIVE_POLICY=never, and a driver's wake-up on one CPU while compute threads run.

- **main is the driver.** It spawns the compute threads and then parks in a loop (`waitOne`), running a
  16-add straight-line block after every wake, until every compute thread has set its flag. Its wakes come
  from the compute threads (an unpark after every round) and, in a PARK_TEST_TICKS image, from the tick:
  the timer-sourced wake, or the line-sourced one with DTIME_LINE=1.
- **The compute threads** alternate between two kinds:
  - **warm:** rounds of `warmIn`, a loop over one straight-line block of 64 adds, so most preemptions land
    mid-block;
  - **cold:** rounds of `coldSum`, a non-tail recursion `coldDepth()` deep. Every round walks several MiB
    of stack, more than a 2 MiB second-level cache. Under QEMU the stack report shows 0x800 pages committed.
- Exit status 15 (`qemu_smoke.py --unit-end exit:15`).

## Texts
`dtime.w.in` is the source. `mk.sh` writes three texts from it; only the four constants differ:

| text | threads | rounds | warmIters | coldDepth | use |
|---|---|---|---|---|---|
| `dtime_q` | 4 | 400 | 20000 | 60000 | QEMU rows (about 0x400 preemptions at -smp 4) |
| `dtime_b` | 8 | 40000 | 20000 | 60000 | the board (two threads per CPU on a 4-CPU board) |
| `dtime_s` | 8 | 40000 | 20000 | 32 | the board, shallow: a control for `dtime_b` (the cold recursion's frame chain stays far below the lookup's 4096-frame walk) |

The board run time is an estimate: about 30 s to a few minutes on the board [I, scaled from QEMU]. The
report's `dtime: unit ticks` line measures it.

## Compiler
The scc release r20, commit `92bb5c458dc0`. Its `scc-x64` has sha256
`47ca6be8da8d8c9cb82bd742585ea19d0f8160c8ce10423f3c17c771aeb7ebfb`. Two builds from clean trees with the
same lake input hash (`fb74a7e136637097`) are byte-identical.

```
SCC=<that scc-x64> runtime/efi/units/dtime/mk.sh           # writes dtime_{q,b,s}.w, .s and the linked dtime_{q,b,s}
runtime/efi/units/dtime/mk.sh --check                      # relinks the committed .s and compares; no compiler
SCC=<that scc-x64> runtime/efi/units/dtime/mk.sh --check   # also recompiles and compares the .s
```
Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as for
`Scc/Test/elf/hello1rawx64`.

sha256: `dtime_q` f9b95e489cc1fb8bfaed8eed08611cce8ca6a5b9fd98a5f7a78e34bb6f63d84c,
`dtime_b` 7da97e4d35c567ada845c56992207b2f271e7016d25e96404a018d68e11bb30f,
`dtime_s` 99caaa87784280957926364f46ede7c5407aab5b21f4eb06a2394e5bdb80b60c (the linked file
names its source file, so a rename changes the bytes and not the code).

## Images
Use `RAW_UNIT=runtime/efi/units/dtime/dtime_b` (board) or `…/dtime_q` (QEMU) with `DRIVE_TIMING=1` and a
`DRIVE_POLICY`. Add `SLICE_US=50` for the latency rows, `PARK_TEST_TICKS=3` for the timer-sourced wake,
and also `DTIME_LINE=1` for the line-sourced one. `dtime_s` with the same knobs as `dtime_b` is the
shallow control. The diagnostic knobs (build.sh): `DTIME_SPLIT=1` (the lookups by site, a pc-only control,
the totals by depth), `DTIME_DEPTH=1` (the frame chain's length at sampled decisions; a separate image),
`DTIME_WAKE=1` and `DTIME_DRIVER=1` (with `PARK_TEST_TICKS`: the wake's interrupts and switch test; main
marked a driver). In a split image the summary's "untimed" counts DriveResumeMid's lookups (a mid-block
dispatch's DriveStops, which has no site); an always row has none, and `DTIME_SPLIT_NEG=no_site` (a re-drive's
lookup untimed too) must FAIL there. `DTIME_DRIVER_NEG=no_mark` reports "main driver no" with "marks 1": the
hook ran and skipped the mark.
