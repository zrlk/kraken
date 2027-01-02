# dom: compiled domain units for the DOMAINS marker's frame-pair rows (untrusted test inputs)

Raw units compiled by scc-dom (`--arch x64 --host raw --gc lvb --lvb-raw-test`, which only a kernel built with
LVB_RAW_TEST=1 runs): maps version 3 with the domain flag, the pair records in the maps, and an SCCDOMP2
descriptor. Each `<unit>/raw` is linked into the image with `RAW_UNIT=runtime/efi/units/dom/<unit>/raw`.

| unit | source | what it is for | exit (`--unit-end`) |
|---|---|---|---|
| dl6 | dl6/dl6.w | a long-running domain unit: two child domains, a node built into each per round and stored into a cell, a frame copy kept across CHURN allocations (the marker flips meanwhile) and compared with the cell's pointer by `dom_eq`; A is killed at round KILL, and cA's pointer must read dead from then on (the .w's header) | exit:0 |
| dl5 | dl5/dl5.w | the same loop, whose read-back check is `dom_isnullp` and `dom_isdeadp` (the pointer is live) where dl6 compares with `dom_eq` | exit:0 |
| dl7 | dl7/dl7.w | a domain unit whose one domain pointer is held only in a frame: a node built into a child domain B is stored into no cell and kept in `hold`'s frame across a churn of ordinary garbage that retires the node's block, so the frame pair is the node's only root and the node is the only live object of its group; then the pointer is read back with `dom_isnullp` and `dom_isdeadp` (the .w's header) | exit:0 |
| dl8 | dl8/dl8.w | a domain pointer whose only copy is in a never-run child's spawn words: main makes child domains D and E, builds a node into E and spawns `kid` into D with the env (i, dn), then drops dn; under GC_DRIVER_TEST=unrun_hold the child stays never run (its trampoline's entry pair names E) while main's churn lets the marker flip; the child then reads the pointer back (the .w's header) | exit:0 |
| dl8d | dl8d/dl8d.w | dl8 with E killed right after the spawn (dom_kill): from there the never-run child's spawn words hold a dead pair, E's only name, while the child is held under GC_DRIVER_TEST=unrun_hold; main exits 0 after its churn (the child, when released, reads the pointer dead) | exit:0 |
| dl10 | dl10/dl10.w | a domain pointer whose only copy is a yielded thread's build_exit results: main makes a child domain D and spawns `kid` into D; kid makes its own child domain E and builds a node into it, so at build_exit's return the result registers {E's name, the node} are E's only name; under GC_DRIVER_TEST=yield_hold kid yields at that return and is held there while main's churn lets the marker flip; kid then reads the pointer back (the .w's header) | exit:0 |
| dl11h | dl11h/dl11h.w | a dead pair held in a frame across generations, under NE_STEP=rh (runtime/efi/stub/ne_step_x64.cc): main spawns one actor into a child domain D and allocates ordinary garbage (Node objects only); the actor builds a node into its own child domain E, stores the pair into its cell X, and at its gates (its calls of dom_isdeadp, where the driver parks it) plays T (load X, kill E, hold the pair, store it into its cell Z) and then a second turn (load Z, hold the copy) | exit:0 |
| dl11c | dl11c/dl11c.w | a dead pair copied from cell to cell, under NE_STEP=rc: as dl11h, the actor playing T (load X, kill E, make its cell W, hold the pair, store it into Z), then a second turn (load Z, store the copy into W), then a third turn (load W, hold it) | exit:0 |
| dl11k | dl11k/dl11k.w | a domain handle copied from cell to cell, under NE_STEP=rk: the actor's cells are `Ptr pub Dom` objects (new[Dom]); X holds its child domain E's only handle, and a cell holding its other child domain F's handle is null (every gate's pair is a node built into F); the actor plays T (load X, overwrite X with F's handle, make its cell W, hold E's handle, store it into Z), then a second turn (load Z, store the copy into W, overwrite Z with F's handle), then a third turn (load W, hold it, build a node into E with it) | exit:0 |
| hmix | hmix/hmix.w | domain handles (`Dom`) in every place a word can live, each across a churn of ordinary garbage (the marker flips meanwhile), then used: in a heap object, held only in a frame, as a frame-held `Dom?`, the lot case (the only handle loaded from a cell, the cell overwritten, the handle kept in the frame and stored back), an alias left unloaded across three churns, a domain killed while its handle is held, and a never-run child's spawn words; the header lists one exit status per sub-test | exit:0 |
| dlos | dlos/dlos.w | a large object under a domain's record: main makes a strict child domain B (64 MiB) and builds one node into it; the build's callee is lr's body (runtime/efi/units/los/lr), so with ACTING = B a 2 MiB buffer of references (class 0 of L, charged to B) holds the only reference to a small cell across 50000 small buffers of garbage (the marker flips meanwhile), and element 0 is read back after them (a stale L reference healed under B's record); a lost cell or a dirty buffer is scc's Int addition overflow abort (code 1) (the .w's header) | exit:0x334 |
| dlos_t | dlos_t/dlos_t.w | dlos with the callee's test against 821, so a kept cell takes the overflow abort: the tooth of dlos's verdict | the overflow abort |
| dl6_c | dl6/raw.s, mkpair.py | dl6 with entry 53 (`.Lwc_step.x6`, the call of wc_churn, kind 1) the only entry with pair records; its record, the frame copy of the B pointer (-222, -254), is unchanged | exit:0 |
| dl6_n5 | dl6/raw.s, mkpair.py | dl6_c with the record's name word 65 (register 16, scoped). The load pass admits it (a register 0-31); a pair-reading walk of the frame refuses it, "a frame's pair records the walk cannot use (gctab_x64.h, SccGcEntryPairs)": x64 has 16 general registers | the walk's refusal |
| dl7_k | dl7/raw.s, mkkill.py | dl7 with a kill of B in hold: at `.Lwc_hold.else4`, before the churn, `movq -8(%rbp), %rdi; call scc_rt_dom_kill` (hold's h, as dl6's roundA kills A), returning at the new `.Lwc_hold.xk`, whose maps are `.Lwc_hold.x4`'s (the one pair record of d, (-126, -158)). d keeps naming B, which a frame pair never has nulled: the frame-pair dead branch of the marker and of the oracle (MarkDomFramePair, SccGcDomFramePairs) | exit:3 |
| dl7_ks | dl7/raw.s, mkkill.py | dl7_k with the pair record's name word -125 (SCOPED) on every entry that carries it: the dead-scoped branch (the target followed under the dead record) | exit:3 |
| dl7l | dl7l/dl7l.w | dl7 with one change in hold: right after the node is built into B, hold allocates one ordinary Node L (`mk(41)`, the next allocation on hold's thread, so in the node's block unless a block boundary falls between them), keeps it only in its frame across the churn, and reads its first word back before any status is decided; the node's group then also holds a live object, so reclaim never lists it | exit:3 after a kill; else dl7's, or 8 if L's word changed |
| dl7_kl | dl7l/raw.s, mkkill.py | dl7_k's kill applied to dl7l at `.Lwc_hold.else5` (dl7l's churn call is `.Lwc_hold.x5`): the frame-pair dead branch with the node's group holding live bytes, so only the audit can see an unmarked node | exit:3 |
| dl7_kls | dl7l/raw.s, mkkill.py | dl7_kl with the pair record's name word -125 (SCOPED), as dl7_ks | exit:3 |
| dl6_n6 | dl6/raw.s, mkpair.py | dl6_c with the record (13, 0): name in rbx (callee-saved, scoped), target in rax, which a call entry does not read; a pair-reading walk of the frame refuses it, "a pair with one word in a register the walk does not read" | the walk's refusal |
| dl7b | dl7b/dl7b.w | dl7 with a large buffer: right after the node is built into B, hold allocates one ordinary Node L (`mk(41)`) and a buffer of 262143 references (2 MiB with its header: class 0 of L, the large-object space, built with LOS=1) whose element 0 is L, keeps the buffer only in its frame across the churn, and reads element 0 and then L's first word back before any status is decided, so the marker scans the buffer's words in every cycle; the base of dl7b_kp | exit:0 |
| dl7b_kp | dl7b/raw.s, mkkill.py | dl7_k's kill applied to dl7b at `.Lwc_hold.else6` (dl7b's churn call is `.Lwc_hold.x6`), then (`--store-pair -32 -40 -64 1`) d's pair, name then target, stored into the buffer's elements 1 and 2: a dead pair in a large object, its 16-byte cell at -32 from the buffer's pointer, which no compiled unit can make (the checker's heap and cell rules). The marker must trace it as a refused pair (marker_dom_x64.cc, `in L` on its end line; qemu_smoke.py --pair-in-l) and never offer it to heal_mark, whose release PANICs on a cell off S | exit:3 |

`mkpair.py --entry N --kind K --record I --name W --target W src dst` rewrites record I of entry N in a v3 text
(the record's words are at first_root + n_roots + 2 * n_derived + n_saves, as SccGcEntryPairs reads them), checks
the entry's kind word, and sets every other entry's n_pairs to 0. No root word moves, so the patched units differ
from dl6 only in those maps words.

`mkkill.py --block B --like X --label K --dom-slot S --pad P [--scope-name OLD NEW] [--store-pair NAME TARGET BUF J]
src dst` inserts
`movq S(%rbp), %rdi; call scc_rt_dom_kill; K:` at the start of block B, and keeps the tables a call point needs
consistent: K's maps entries are copies of X's (a kind 1 and a kind 0) inserted before X's in pt order, their root
words appended; scc_stackmap gains K's entry (a copy of X's); in scc_gc_succs B's one successor X becomes K and the
new block K (successor X) follows B; the `.zero` before `.Lgw0:` loses the P inserted bytes, so scc_text_end does
not move (mk.sh checks the linked symbol). `--scope-name` rewrites every pair record whose name word is OLD.
`--store-pair` also inserts, right after K, the stores of the frame words at NAME(%rbp) and TARGET(%rbp) into
elements J and J + 1 of the buffer whose pointer is at BUF(%rbp) (five 4-byte movq, counted in P; no call, so no
table changes).

## Compiler and link
Every compiled unit is compiled by the scc-dom of compiler 90a123fe ("Scc: lay out a domain handle as one trace
word"), md5 369bdd9c59e7340308fb96329478f3c6 (it runs scc-dom-x64 f43b6b7404b1bef8dc38bc65b38f8abc from its own
directory), which lowers `dom_spawn_<f>` and lays out a `Dom` as one trace word, so a handle in a frame, an object
or spawn words is a root word of the maps. Linking is `as`, then
`ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as for units/lvb. The linked file names its source file, so each text keeps the name `raw.s`.

- `mk.sh --check` relinks every unit, remakes the patched units' raw.s from dl6/raw.s (mkpair.py) and the killing
  units' from dl7/raw.s, dl7l/raw.s or dl7b/raw.s (mkkill.py), checks that a killing unit's scc_text_end is
  dl7's, compares them byte for byte with the committed files, and checks `SHA256SUMS` (no compiler). With `SCC=` set it also
  recompiles every compiled unit and compares the .s.
- Only `--check` is read-only: it works in a mktemp directory, which it removes on exit. The rebuild mode
  (`SCC=` required) rewrites the committed raw.s/raw and removes its raw.o. Run it with TMPDIR=/tmp so that the
  temporary directory is outside the work tree.

## Rows
`rows.sh` (KRAKEN_QEMU_DIR, optional QEMU_WRAP) builds the frame-pair dead-branch rows' images from these units and
runs each with `qemu_smoke.py --dead-branch ROW`: "K1" (dl7_k), "K2" (dl7_ks), "N3" (dl7_k, MARKER_DOM_NEG=fp_skip_dead),
"KL0" (dl7_kl), "KL0s" (dl7_kls), "NL1" (dl7_kl, GC_VERIFY_DOM_NEG=fp_skip_dead) and "NL2" (dl7_kls,
MARKER_DOM_NEG=fp_scoped_as_dead). Each row's WANT is in rows.sh's header; the script exits 0 only when every row
reads MET. Run it at a release candidate: the marker's domain side (marker_dom_x64.cc) and the oracle's
(gcmark_x64.cc) are what the rows check.
