# lvb: raw test units for LVB_RAW_TEST + PHASE_COLOURS rows (untrusted test inputs)

Raw units (`scc --host raw --gc lvb --lvb-raw-test`, which only a kernel built with LVB_RAW_TEST=1 runs) for the
PHASE_COLOURS colour drill and its GC_VERIFY c4 checks (E2 / B2r-6b P2b). Each `<unit>/raw` is linked into the image with
`RAW_UNIT=runtime/efi/units/lvb/<unit>/raw`.

| unit | source | what it does | exit (`--unit-end`) | md5 of raw |
|---|---|---|---|---|
| lvbloop2k | lvbloop2k/lvbloop2k.w | 2 000 rounds: each allocates an Int cell and a holder, then loads through the previous round's holder (a heal stub), so every round reads an object allocated before the latest flip | exit:0x1e8867 (the sum) | 6b3320a3e4e40fe9d4c4e916484f0cb9 |
| lvbloop | lvbloop/lvbloop.w | the same, 400 000 rounds (no GC_VERIFY: a collection at every allocation is too slow) | exit:0x12a0622d3f | 0c33a41970abbb2b6798ba6afa6a7cf2 |
| cas_ptr | cas_ptr/cas_ptr.w | compare-and-swap on published pointers; 3 heal stubs | exit:7 | e98a955a4d56e24269550274b1c9befa |
| spawni | spawni/spawni.w | spawns threads | exit:42 | e0f7b24ae3cb24590e6cc17d868730fa |
| retain | retain/retain.w | lvbloop's loop plus a chain keep -> g -> e (two pointer cells and an Int cell holding 7), built once in main, never written again and held only in the loop's argument (a root at every safe point); loaded once after the last round. For the S4h (=2 + COLOURS) rows: MARKER_NEG=no_field_recolour leaves the chain's fields, and MARKER_NEG=no_root_recolour the root, on the boot colour | exit:0x12a0622d46 (lvbloop's sum + 7) | 08f05edc5e780887ae6359afc237f5d2 |

cas_ptr.w and spawni.w are the scc test sources these two units were compiled from; recompiled with the scc below
they give the committed raw.s.

## Compiler and link
scc md5 a2fd3366f365c3ec96df93522e24e828. Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld
-z max-page-size=65536 -z noexecstack`, as for `Scc/Test/elf/hello1rawx64`. The linked file names its source file, so each
text keeps the name `raw.s`. `mk.sh --check` relinks every unit (no compiler); with `SCC=` set it also recompiles
every unit's .w and compares the .s.

Only `--check` is read-only: it works in a mktemp directory, which it removes on exit; the rebuild mode rewrites the
committed raw.s/raw and removes its raw.o. Run it with TMPDIR=/tmp so that the temporary directory is outside the work tree.
