# dom: compiled domain units for the DOMAINS marker's frame-pair rows (untrusted test inputs)

Raw units compiled by scc-dom (`--arch x64 --host raw --gc lvb --lvb-raw-test`, which only a kernel built with
LVB_RAW_TEST=1 runs): maps version 3 with the domain flag, the pair records in the maps, and an SCCDOMP2
descriptor. Each `<unit>/raw` is linked into the image with `RAW_UNIT=runtime/efi/units/dom/<unit>/raw`.

| unit | source | what it is for | exit (`--unit-end`) |
|---|---|---|---|
| dl6 | dl6/dl6.w | a long-running domain unit: two child domains, a node built into each per round and stored into a cell, a frame copy kept across CHURN allocations (the marker flips meanwhile) and compared with the cell's pointer by `dom_eq`; A is killed at round KILL, and cA's pointer must read dead from then on (the .w's header) | exit:0 |
| dl5 | dl5/dl5.w | the same loop, whose read-back check is `dom_isnullp` and `dom_isdeadp` (the pointer is live) where dl6 compares with `dom_eq` | exit:0 |
| dl7 | dl7/dl7.w | a domain unit whose one domain pointer is held only in a frame: a node built into a child domain B is stored into no cell and kept in `hold`'s frame across a churn of ordinary garbage that retires the node's block, so the frame pair is the node's only root and the node is the only live object of its group; then the pointer is read back with `dom_isnullp` and `dom_isdeadp` (the .w's header) | exit:0 |
| dl6_c | dl6/raw.s, mkpair.py | dl6 with entry 53 (`.Lwc_step.x6`, the call of wc_churn, kind 1) the only entry with pair records; its record, the frame copy of the B pointer (-222, -254), is unchanged | exit:0 |
| dl6_n5 | dl6/raw.s, mkpair.py | dl6_c with the record's name word 65 (register 16, scoped). The load pass admits it (a register 0-31); a pair-reading walk of the frame refuses it, "a frame's pair records the walk cannot use (gctab_x64.h, SccGcEntryPairs)": x64 has 16 general registers | the walk's refusal |
| dl6_n6 | dl6/raw.s, mkpair.py | dl6_c with the record (13, 0): name in rbx (callee-saved, scoped), target in rax, which a call entry does not read; a pair-reading walk of the frame refuses it, "a pair with one word in a register the walk does not read" | the walk's refusal |

`mkpair.py --entry N --kind K --record I --name W --target W src dst` rewrites record I of entry N in a v3 text
(the record's words are at first_root + n_roots + 2 * n_derived + n_saves, as SccGcEntryPairs reads them), checks
the entry's kind word, and sets every other entry's n_pairs to 0. No root word moves, so the patched units differ
from dl6 only in those maps words.

## Compiler and link
scc-dom md5 dc5b944e02e329dd4043fd940f369495 (it runs scc-dom-x64 fdc5a937ff611bacf62343b7bd6ae5eb from its own
directory). Linking is `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`,
as for units/lvb. The linked file names its source file, so each text keeps the name `raw.s`.

- `mk.sh --check` relinks every unit, remakes the patched units' raw.s from dl6/raw.s, compares them byte for byte
  with the committed files, and checks `SHA256SUMS` (no compiler). With `SCC=` set it also recompiles dl6 and dl5
  and compares the .s.
- Only `--check` is read-only: it works in a mktemp directory, which it removes on exit. The rebuild mode
  (`SCC=` required) rewrites the committed raw.s/raw and removes its raw.o. Run it with TMPDIR=/tmp so that the
  temporary directory is outside the work tree.
