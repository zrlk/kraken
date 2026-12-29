# v3: hand-made maps-v3 test units for the P-C reader (untrusted test inputs)

These units are made by hand (scc-dom now emits maps version 3 with the domain flag set, but these units need
forms no compiler emits). `mkv3.py` rewrites the
`scc_gc_maps:` block of a committed scc `.s` text from v2 to v3, and the result is assembled and linked with
the runtime tree's `Scc/Test/rtl/board/raw.ld`, the same way hello1 and the dom_unit tests are linked. Nothing else
in the text changes.

The v3 block: `.quad 3`, N, R, F (bit 0: a domain unit; other bits are refused); then each entry's 6 v2 words
plus n_pairs and n_handles; then the R root words. scc emits one value per `.quad` line, and mkv3.py keeps
that form.

| unit | source | mkv3 arguments | what it is for |
|---|---|---|---|
| `v3_f0` | Scc/Test/elf/hello1rawx64/hello1.s | `--flags 0` | POS: a non-domain v3 unit (no slot calls) loads; self-check failures 0 |
| `v3_f1` | src/store_only_v2.x64.s (the maps-v2 store_only text, frozen from test/dom_unit) | `--flags 1` | POS: a domain v3 unit (it keeps `.scc_dom`) loads in a DOMAINS image |
| `v3_n1` | hello1.s | `--flags 2` | NEG: an F bit other than bit 0 is refused at load ("maps flags") |
| `v3_n2` | hello1.s | `--flags 0 --entry 0 --pairs 1` | NEG: n_pairs ≠ 0 in a non-domain unit is refused by the F rule (EntryOk checks it before the bound) |
| `v3_n3` | hello1.s | `--flags 0 --entry 0 --handles 1` | NEG: n_handles ≠ 0 is refused |
| `v3_n5` | hello1.s | `--flags 0 --version 4` | NEG: maps version 4 is refused |
| `v3_f0_s26` | hello1.s, `mkcall --block 26` | `--flags 0` | POS: a non-domain v3 unit calling slot 26 in a DOMAINS image gets slot 26's absent fault |
| `v3_f1_s27s26` | src/store_only_v2.x64.s, `mkcall --block 27-26` | `--flags 1` | POS: a domain v3 unit (with `.scc_dom`) calling 27 then 26 in a DOMAINS image runs both routines (exit 2, K10 counts new 1, new-here 1) |
| `v3_n2b` | hello1.s | `--flags 0 --entry 0 --pairs 1 --extra-roots 0,0,0,0,0,0,0,0` | NEG: like v3_n2, plus 8 spare root words, so the bound can't refuse it (if a pair record is at most 8 words) and only the F rule can |
| `v3_n10` | src/store_only_v2.x64.s, `mkcall --block 27-26 --strip-dom` | `--flags 1` | NEG: v3_f1_s27s26 without `.scc_dom` (55 slots, F=1) is refused by the dom-unit check in a DOMAINS image |
| `v3_h0` | runtime/efi/units/e11/f24h.s | `--flags 0` | POS: the E11 bridge's heal unit (55 slots, no `.scc_dom`) as v3 F=0: its slot-38 call reaches the heal leaf in the COLOURS bridge image (drill counts) and in a DOMAINS image (a non-domain unit keeps slot 38) |
| `dtime_q3` | runtime/efi/units/dtime/dtime_q.s | `--flags 0` | POS: a non-domain v3 unit with no barrier (SCCKABI1) that a marking image loads: the heal self-test's mark rows in the marker's test image (COLOURS=1 GC_MARKER_TEST=2 HEAL_SELFTEST=1, `qemu_smoke --colours --heal-test --gc-marker-image --unit-out '' --unit-end exit:0`; HEAL_FAULT 12-14), where the self-test replaces the unit's main; and the NEG of UNIT_LVB_ONLY (build.sh): the same unit in the marker's HEAL_MARK image without the self-test, or in a reclaim image, is refused at load |
| `v3_n4` | hello1.s | `--flags 1 --entry 0 --pairs 1000` | NEG: an entry's pair records run past the root words (bound) |
| `v3_n4b` | hello1.s | `--flags 1 --entry-last --pairs 1 --extra-roots 0,1` | NEG: a pair record whose target word has bit 0 set (not heap-tagged) |
| `v3_n10b` | hello1.s | `--flags 1` | NEG: F bit 0 set with 24 slots and no `.scc_dom` is refused in a DOMAINS image (7a: a domain flag needs `.scc_dom`, whatever the slot count) |
| `v3_n4c` | hello1.s | `--flags 1 --entry-last --pairs 1 --extra-roots 161,0` | NEG: a pair record whose name word names register 40, not a general register |
| `v3_n4d` | hello1.s | `--flags 1 --entry-last --pairs 1 --extra-roots 1,256` | NEG: a pair record whose target word names register 64 (lane 0 of v0): pair registers are general registers only |
| `v3_f1p` | src/store_only_v2.x64.s | `--flags 1 --entry-last --pairs 1 --extra-roots 1,0` | POS: a domain v3 unit with one well-formed pair record (name word 1: register 0, in scope; target word 0: register 0, heap) loads in a DOMAINS image |
| `v3_n4e` | src/store_only_v2.x64.s | `--flags 1 --entry-last --pairs 1 --extra-roots 65,0` | NEG at use: like v3_f1p, but the name word names register 16. The load pass admits it (a general register, 0-31) and the unit runs; the consumer's reader (SccGcEntryPairs) refuses the entry: x64 has 16 general registers (GC_PAIRS_USE_TEST rows) |
| `v3_n4f` | src/store_only_v2.x64.s | `--flags 1 --entry-last --pairs 1 --extra-roots 1,124` | NEG at use: like v3_f1p, but the target word names register 31; as v3_n4e |
| `v2_s27s26` | src/store_only_v2.x64.s, `mkcall --block 27-26` | none (stays maps version 2) | NEG: a version-2 domain unit (with `.scc_dom`) calling 27 then 26 in a DOMAINS image gets the table of a unit that is not a domain unit: it ends at slot 27's fault, `slot 27 is not provided to a unit that is not a domain unit` (run with `--unit-out '' --unit-end fault:27`) |
| `v3_x1` | hello1.s, `mkext --move maps` | `--flags 0` | NEG: the maps in the writable segment, outside the descriptor's read-only segment, refused at load ("its GC maps are not in its GC descriptor's read-only segment") |
| `v3_x2` | hello1.s, `mkext --move succs` | `--flags 0` | NEG: the successor table in the writable segment, refused at load ("its successor table is not in …") |
| `v3_x3` | hello1.s, `mkext --move stackmap` | `--flags 0` | NEG: the stack map in the writable segment, refused at load ("its stack map is not in …") |
| `v3_x4` | hello1.s, `mkext --roots-plus 1048576` | `--flags 0` | NEG: R grown by 2^20, so the root words run past the segment's end while every entry still indexes inside R (EntryWhy's bound passes), refused at load as v3_x1 |
| `v3_x5` | hello1.s, `mkext --ms-ret-out` | `--flags 0` | NEG: the descriptor's ms_ret names scc_gc_rseq, outside the text, refused at load ("its morestack labels are not inside its GC tables' text") |

`mkext.py` runs after mkv3.py for the extent rule's units (v3_x*): it moves one table into `.data` or edits
one header or descriptor word, and changes nothing else.

`mkcall.py` runs before mkv3.py for the units that call domain slots. It sets the `.scc_kabi` count to 55 and
adds routine words 24-54 as `.quad 0`. It replaces scc_rt_main's exit-status load with a call block, and makes
the text padding a computed `.zero`, so the text stays 64 KiB. The new calls' return addresses have no GC map
entry, so these units are not for GC_VERIFY rows. Checked as v2 texts (mkcall alone) on today's reader: the
`--block 26` hello1 in a default image ends with `scc_rt_fault: slot 1a …: slot 26 is not provided by this
kernel`; the `--block 27-26` store_only (maps version 2) in a DOMAINS image used to exit 2 with `domains check: ok`,
and now ends at slot 27's fault, since a version-2 unit gets the table of a unit that is not a domain unit
(`v2_s27s26`).

- `mk.sh` regenerates all of them and prints their sha256s.
- `mk.sh --check` rebuilds them in a scratch directory and compares the `.s` and the binary of each, byte for
  byte, with the committed ones, then checks `SHA256SUMS`. ld records the object's path in the symbol table,
  so mk.sh always names it `<unit>.o` in the output directory.
- The relink of hello1.s reproduces `.text` but not the committed hello1's symbol table, because that object
  had another path. So these units are compared with their own rebuild, not with hello1.
- `--entry-last` (mkv3.py) picks the last entry whose words end at R, so its pair records are exactly the
  `--extra-roots` words. A pair record is 2 root words (name, target), as in the compiler's pair tables.
