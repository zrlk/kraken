# e11: the E11 bridge's test unit (untrusted test unit)

A raw unit for the E11 bridge rows: a COLOURS=1 image without DOMAINS, where kabi slot 38 is the heal leaf
for every unit (runtime_x64.cc, slot38_bridge_x64.h). The unit makes one heal call through its own slot 38.

- **f24h is a hand edit of the f24 unit.** The compiler does not yet emit slot-38 calls for such units (it
  will once it emits flag-clear v3 tables; then a compiler-built unit replaces this one).
  The base text is the f24 unit's scc output, f24.s (sha256
  `4c5d06f8fa32aa91ea9c6ccab7de7bb72657afe9de6699881a362542cae9c8eb`). It relinks byte for byte to the
  f24 unit that the gate rows f24/gcvf24/kneg/tt3/dt5g0/gcvf24c load (md5 `df39be912d595e2b90010ba58607c3cb`).
- **The edit**, in three places:
  1. In `scc_rt_main`, after `wc_main` returns: one `scc_rt_alloc` (one object of 4 words), its field 0 set
     to the object itself, then one kind-0 heal of that field through `call *scc_kabi_38(%rip)` (slot = base
     − 0, no record, no name).
  2. The text padding: `.zero 65528 - (. - scc_text_start)` instead of the fixed `.zero 64877`, so the
     text still ends at the same offset.
  3. The kabi table: the slot count 24 → 55, with the words for slots 24 to 54 added (all 0; the loader
     fills them).
- In the drill image the unit prints its own `Hello, world` and exits with status 0; without a published
  cycle its heal call ends it with a fault naming slot 38 (the rows below).

## Rows
| image (build.sh) | qemu_smoke.py x64 | wanted |
|---|---|---|
| `COLOURS=1 HEAL_DRILL=1 RAW_UNIT=runtime/efi/units/e11/f24h` | `--colours --heal-drill --heal-drill-counts 1,1,0,1,0` | PASS: the drill's counts are exact (1 call, 1 push, 0 outside, 1 write, 0 lost), at -smp 4 and -smp 1 |
| `COLOURS=1 RAW_UNIT=runtime/efi/units/e11/f24h` | `--colours --unit-end fault:38` | PASS: no cycle is published, so the heal call ends the unit with a fault naming slot 38 |
| `RAW_UNIT=runtime/efi/units/e11/f24h` (default image) | `--unit-end fault:38` | PASS: slot 38 is "not provided" outside COLOURS |

## Build
`runtime/efi/units/e11/mk.sh` assembles and links f24h.s with `as`, then
`ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as for the dtime unit.
`runtime/efi/units/e11/mk.sh --check` relinks and compares with the committed f24h.

sha256: `f24h` 354f829286a77613a8d4ecb33104caa7921be49d916853a1d54b10e6c82ae575,
`f24h.s` 04f5ffd12ffc01580c68a315ab0fef1351a9922bc2ce46479288719a18b0f9e3.
