# phscale: the load of the PHASE_SCALE images (untrusted test unit)

A raw unit (`scc --host raw`) that keeps N threads runnable while the phase self-test's flipper flips,
for the PHASE_SCALE=1 images (build.sh; stub/phase_scale_x64.cc): the handshake's length, on whose time,
and the longest delay any thread sees, with the run queues full.

- **main** spawns N workers as a binary tree (`spawnTree`, post-order, recursion depth log2 N). Each worker
  gets its two children's ThreadIds (main's where a child is absent) and parks until the go cell is set,
  so the spawns run at full speed.
- main then sets go and unparks the root. Each worker, once it sees go, unparks its two children (so all
  N are runnable after log2 N steps), runs `rounds()` rounds of `warmIn` (a loop over one straight-line
  block of 16 adds), adds 1 to the done cell (cas) and unparks main. main parks until done holds N.
- Exit status 15 (`qemu_smoke.py --unit-out '' --unit-end exit:15`).

## Texts
`phscale.w.in` is the source. `mk.sh` writes five texts from it; only the three constants differ:

| text | threads | rounds | warmIters | QEMU memory |
|---|---|---|---|---|
| `phscale_e2` | 100 | 60 | 20000 | default (256M) |
| `phscale_e4` | 10000 | 6 | 2000 | `--mem 512M` |
| `phscale_3e4` | 30000 | 2 | 2000 | `--mem 1G` |
| `phscale_e4l` | 10000 | 600 | 2000 | `--mem 512M` |
| `phscale_33e3` | 33000 | 2 | 2000 | `--mem 2G` |

**Memory per thread.** Each live thread holds a 4 KiB TCB slot and a first stack of 16 KiB from the stack
pool, about 20 KiB per live thread; 3x10^4 threads take about 600 MiB, hence `--mem 1G`. The pool's window is
sized from memory at boot (stub/stack_x64.h), so memory is what limits the live threads, not a fixed pool:
`phscale_33e3` keeps 33000 threads live, more than a 512 MiB pool of 16 KiB first stacks (32768) holds, at
`--mem 2G`; at `--mem 512M` it must end in an abort (3, the stack, or 5, the threads' slot), not a PANIC or a
hang. 10^5 is expected to need `--mem 3G` (not yet run).

## Compiler
scc at commit `d7a84f33` (the compiler tip of record). Its `scc-x64` has sha256
`1d2b43d5a5f56b0b270b04f20e61a170bfb4216aed4fda416c2c2b545c0b5913`.

```
SCC=<that scc-x64> runtime/efi/units/phscale/mk.sh           # writes phscale_{e2,e4,3e4,e4l,33e3}.w, .s and the linked files
runtime/efi/units/phscale/mk.sh --check                      # relinks the committed .s and compares; no compiler
SCC=<that scc-x64> runtime/efi/units/phscale/mk.sh --check   # also recompiles and compares the .s
```
Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack` (the
pinned link script, md5 40b9cd3c), as for the dtime unit.

sha256: `phscale_e2` 929d1c995869310958bcc943244b143014dac8148765ff5543dfed1f455105fb,
`phscale_e4` eaca857782ae3662d3e53088e15b8355703a7362e55f27d1d812911e21eb6a78,
`phscale_3e4` da632855bca4a8851b0ed755d611c7cfcfa9b6af53e1e4f7d515f3fd55ba039a, `phscale_e4l`
a48daa04b4d7bf40130eeb993beee0565d2e84b4eecb3da7fb712f5b5c94330b, `phscale_33e3`
504fb3310054ea7df0bb7875734f4c31090fe4398d4321dd8e4c0650006eaa85 (the linked file
names its object file, so a rename changes the bytes and not the code).

## Images and rows
`PHASE_HS=1 PHASE_SELFTEST=1 PHASE_SCALE=1 DRIVE_POLICY=always|in-cycle RAW_UNIT=runtime/efi/units/phscale/<text>`
(and `PHASE_QUEUED=eager` with `always` for the eager control), with `PHASE_FLIPS` and `PHASE_FLIP_US` set so that
the flips fall while the workers run. Run with
`qemu_smoke.py x64 --drive|--drive-in-cycle [--phase-eager] --phase --phase-scale --phase-flips F --phase-flip-us U --unit-out '' --unit-end exit:15 --mem M --smp S`.
PASS means every flip completes with no PANIC (the --phase checks) and the "phase scale:" lines are consistent
(every flip timed, each histogram summing to its count). The numbers are printed, never judged.

`phscale_e4l` (a long run on real clocks: about 8 s on a 4-core board, thousands of flips) was compiled with the scc of
commit `c9ad04dbd` (`scc-x64` sha256 `b21df78b825bf201f40f81dee0c9de2c0bdc5111a9b3da604048bd4b7e4fff12`), which compiles
`phscale_e4.w` to the committed `phscale_e4.s` byte for byte. Under TCG it does not finish in a practical time.
