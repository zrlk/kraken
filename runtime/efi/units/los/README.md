# los: large-object test units (untrusted test inputs)

Product raw units (`scc --host raw --gc lvb`, no `--lvb-raw-test`; magic SCCKABV1) for the large-object rows. Each
allocates objects of 2 MiB or more, which scc_rt_alloc routes to L (runtime_x64.cc, HeapCpuLos). lp and lq are for a
plain LOS=1 image (no collector) and the collecting image, and call no heal slot (their texts call only
scc_rt_alloc, abort, exit, grow, morestack and stack_release); lq2 is lq with small garbage, and calls the same
slots. lr, lqr, lqb and lqbc load a reference, so they also call the heal (scc_rt_dom_heal_barrier, their one
heal slot): they are for the collecting image (GC_RECLAIM=1 with the heal's mark mode). Each `<unit>/raw` is linked
into the image with `RAW_UNIT=runtime/efi/units/los/<unit>/raw`.

| unit | source | what it does | exit (`--unit-end`) | md5 of raw |
|---|---|---|---|---|
| lp | lp/lp.w | two large objects: 262143 Ints (2 MiB with the header: one 2 MiB page) and 4194303 Ints (32 MiB: 16 pages), each last element exchanged (5, then 7) and loaded back. For `--los --los-alloc 2` at HEAP_MB 64 | exit:12 (5 + 7 + the old values, 0 in zeroed objects) | 7f26e190aeb8d3ce41d47393535e478d |
| lq | lq/lq.w | 40 rounds, each a 524287-Int object (4 MiB: two pages) dropped on return, its last element exchanged with the round number r and loaded back. For LOS_PARK_TEST=1 (`--los --los-park`) at HEAP_MB 64, where each allocation releases the one before | exit:0x334 (40 + ... + 1 = 820, when every object read zero before its write) | 621971f89bfc9144fa6fdcdf379b6b4a |
| lr | lr/lr.w | one 262143-reference buffer (2 MiB with the header: one 2 MiB page of L) whose element 0 is the only reference to a small published cell holding 820; then 50000 rounds of a 1023-Int buffer (8 KiB) dropped at once (about 400 MiB of S garbage), the buffer live in main's frame throughout; then element 0 is loaded and the cell read. For the collecting image's rows (`--los-collect`) at HEAP_MB 64: S's groups are released and reused while the only path to the cell runs through the large object | exit:0x334 (the cell's 820 + 65536 × the churn buffers' old elements: 0x334 when the cell was kept and each buffer read zero; low 16 bits other than 0x334: the cell lost, whatever the bits above; low 16 bits 0x334 with bits above set: a buffer handed out dirty) | de3d80d91bbe68ba57178735b61fbc27 |
| lq2 | lq2/lq2.w | lq's 40 rounds, each followed by 1250 rounds of a 1023-Int buffer (8 KiB) dropped at once (about 400 MiB of S garbage in all). For the collecting image's product judge (`--los-collect --reclaim-product`) at HEAP_MB 64: S groups and large objects are both released | exit:0x334 (lq's 820 + 65536 × the small buffers' old elements: 0x334 when every object read zero; low 16 bits other than 0x334: a large object handed out dirty; bits above set: a small buffer handed out dirty) | afb0fbde5da4b2992102513eaeaba672 |
| lqr | lqr/lqr.w | lr's 2 MiB reference buffer holding the only reference to a cell of 820, live in main's frame across lq's 40 dropped 4 MiB objects; then element 0 is loaded and the cell read. For the oracle's image (`--gc-verify --los-oracle`) at HEAP_MB 64: a collection sees a live large object and dead ones | exit:0x334 (the cell's 820 + 65536 × (the rounds' sum − 820): 0x334 when the cell was kept and each object read zero; low 16 bits other than 0x334: the cell lost; bits above set: an object handed out dirty) | 571300a9b230dd95d1882a188a90691f |
| lbig | lbig/lbig.w | one 10485759-Int object (80 MiB with the header: 40 pages), more than L's promise at HEAP_MB 64 (P = 32 pages): the large-object path refuses it before any charge. For the abort-cause row (`--los`, LOS=1 HEAP_MB=64). | `abort:2:heap.l_too_big` (placed, a defect: exit 9) | 001fd8b2869133bbf1a9b1ba8fe89fad |
| lqh | lqh/lqh.w | lq2's rounds 40..18 (each 4 MiB object dropped, then 1250 dropped 8 KiB buffers); then rounds 17..3 nested, each object held across the next round, so 15 objects (30 of L's 32 frames at HEAP_MB 64) are live together and die together; then lq's rounds 2 and 1. For the collecting image's park row (`--los-collect`) at HEAP_MB 64: the budget refusal releases the 15 at once, and a take that runs while their frames are still held, dirty or being zeroed waits on L (a timing, not a construction) | exit:0x334 (as lq2's) | 961dea2546fccb0917a94c74f0e5a9ea |
| lqb | lqb/lqb.w | lr's reference buffer of 262143 elements (4 MiB in L with its trace words and header: class 1, element 0 at 2 MiB into its slot) holding the only reference to a published 4 MiB buffer of 524287 Ints (class 1) whose element 0 is 820, live in main's frame across lr's churn (about 400 MiB of S garbage); then element 0 is loaded and the large object's element 0 read. The unit's only large objects are these two, both of class 1, and it takes no L slot after them. For the collecting image with LOS_NEG=rescan_skips_l at HEAP_MB 64: the lost push of the reference buffer leaves the large object unmarked, and its release is observable | exit:0x334 (the large object's 820 + 65536 × the churn buffers' old elements: 0x334 when the large object was kept and each buffer read zero; low 16 bits other than 0x334: the large object lost; bits above set: a buffer handed out dirty) | df94fb61ac5c53d545bc0c5eab6cbff6 |
| lqbc | lqbc/lqbc.w | lqb's control: the same 4 MiB Int buffer (820 at element 0), the same reference buffer of 262143 elements with lqb's header, and the same churn; but element 0 of the reference buffer holds a published one-Int buffer (820) instead of the 4 MiB one, which nothing holds once its element 0 is read before the churn, and the small buffer is also read through its own reference after the churn, so main's frame keeps it live. With LOS_NEG=rescan_skips_l at HEAP_MB 64 the 4 MiB buffer is released legitimately, and a lost push of the reference buffer leaves no object reachable only through an unscanned word | exit:0x334 (the small buffer's 820 through the reference buffer + (its 820 through its own reference − 820) + (the 4 MiB buffer's 820 − 820) + 65536 × the churn buffers' old elements: 0x334 when the small buffer was kept and each buffer read zero) | 6d4af81affe0e1e54eb040a34b297299 |

## Compiler and link
scc md5 72389db457cbb18b605f9dc617ca61aa (scc-x64 md5 e5966a81c74e5ef9b720286d7da1538f). Linking is `as`, then
`ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as units/lvb's. `mk.sh --check`
relinks every unit (no compiler); with `SCC=` set it also recompiles each .w and compares the texts. lq2 and lqr
were compiled by the scc of compiler tree 7521055f (scc md5 2258d3fa103621bacc3ef53fdc91afa4, scc-x64 md5
7cf47728aa54a5e485d51c80eede1125); `SCC=` that scc `mk.sh --check` gives `same` for all five units, so either
compiler reproduces every raw.s here. lbig was compiled by scc 72389db4 with scc-x64
895d6b92483c12a188e7670dafce3fe1 beside it (scc is a driver; the scc-x64 beside it decides the text), which also
reproduces the other five. lqh was compiled by scc 72389db4 with scc-x64 27e30b7a6f283e2d47cc2c7494961032 beside it
(built at c69a47540); scc-x64 895d6b92 also reproduces lqh's raw.s.
lqb was compiled by scc md5 72389db457cbb18b605f9dc617ca61aa with scc-x64 md5
895d6b92483c12a188e7670dafce3fe1 beside it, and so was lqbc.

| file | md5 |
|---|---|
| lp/lp.w | 37226bc9f96cfeaeaf26f7c09766d30f |
| lp/raw.s | 41df977ef58be1156472a83542782012 |
| lq/lq.w | ebc5e01fd96ab34244e00618f9f38a82 |
| lq/raw.s | 46a8ac9dd3189c3803cf5471109d73f0 |
| lr/lr.w | 2353c8677688be7b1de2efcfce673443 |
| lr/raw.s | 939a5b0f54da0990f0afe113bc253ba9 |
| lq2/lq2.w | f0d8dc9f9593d9537d7fc24f974f6f12 |
| lq2/raw.s | cb4aba7ef62515b190240dbfb7ac7b63 |
| lqr/lqr.w | a67ff7d5cbd670c64f5b608a61aa52b2 |
| lqr/raw.s | 22aef2e7efd3b6b76c2d7d75792fdd09 |
| lbig/lbig.w | cf52f58376e8dc7355ef1461ed0dbe46 |
| lbig/raw.s | d214e215674144399385e29901997af0 |
| lqh/lqh.w | 4c557315fcb4826c1d637cee8bcb5eaf |
| lqh/raw.s | de128dbe517b60ae03d298f7d15bc59a |
| lqb/lqb.w | 5750e317ff1cdbddc31084cd37dae060 |
| lqb/raw.s | 1e052fe0de86eea64733d95073ffdb7a |
| lqbc/lqbc.w | 29673537bc57d1cf28ae69f9ddb4c622 |
| lqbc/raw.s | d6d6014872c1a1e611dfa721a32444e2 |
