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
| big4g | big4g/big4g.w | one object of 178956970 three-word scalar elements (scalar region 4294967280 bytes, just below 4 GiB; 4 GiB of the heap budget, its 16-rounded size), then loads of its first and last element (the last at a byte offset above 2^31, through registers). For the heap-past-4-GiB rows: HEAP_MB above 4096 and QEMU --mem to match (S is about twice HEAP_MB) | exit:0x4b1 | 32e83db8334ab426da83c3603186dfe4 |
| neg4g | neg4g/neg4g.w | the same element type, 178956971 elements (scalar region 4294967304 bytes), the length computed so that the frontend does not refuse it: scc_rt_alloc's refusal of an object region of 4 GiB or more (`--region4g`) | abort:2 | b7a78758df37aad457362d9ae550e29f |
| neg4gt | neg4gt/neg4gt.w | the same with three pointers per element: the trace region takes the 4 GiB or more | abort:2 | 1296cb9b43964715a3c511568097ce34 |
| lvbbig | lvbbig/lvbbig.w | lvbloop's loop with big4g's object allocated first and live across the loop (main loads its last element after the last round) | exit:0x12a0622d3f (lvbloop's sum; the element is zero) | 69b448c0070119389081682a2f80812d |
| lvbbigt | lvbbigt/lvbbigt.w | lvbloop's loop with one pointer-bearing object allocated first and live across it: 268435455 elements of two nullable pointers (trace region 4294967280 bytes, just below 4 GiB, with 268435455 below the 2^28 length cap; 4 GiB of the heap budget, its 16-rounded size), whose first and last elements' fields point at four Int cells (7, 11, 13, 17) held only through it; main loads all four after the last round, so a lost or wrong pointer changes the exit | exit:0x12a0622d6f (lvbloop's sum + 48) | 8564060994f6b31925a1cdbff12d88f6 |

cas_ptr.w and spawni.w are the scc test sources these two units were compiled from; recompiled with the scc below
they give the committed raw.s.

## Compiler and link
scc md5 a2fd3366f365c3ec96df93522e24e828. Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld
-z max-page-size=65536 -z noexecstack`, as for `Scc/Test/elf/hello1rawx64`. The linked file names its source file, so each
text keeps the name `raw.s`. `mk.sh --check` relinks every unit (no compiler); with `SCC=` set it also recompiles
every unit's .w and compares the .s.

Only `--check` is read-only: it works in a mktemp directory, which it removes on exit; the rebuild mode rewrites the
committed raw.s/raw and removes its raw.o. Run it with TMPDIR=/tmp so that the temporary directory is outside the work tree.
