# frag: raw test units for S's free groups under medium objects (untrusted test inputs)

Raw units that allocate
medium objects (above kRunThreshold, so each takes a run of whole consecutive groups of S) between small-object
churn, for images built with FRAG_TRACE=1 (build.sh), whose `frag:` lines report S's largest free stretch against
all its free groups. Each `<unit>/raw` is linked into the image with `RAW_UNIT=runtime/efi/units/frag/<unit>/raw`.
fragmix, fraggrow, lfmix and lfone are product units (`scc --host raw --gc lvb`, magic SCCKABV1), which every kernel
runs, a releasing one included; fragctl is a test unit (`--lvb-raw-test`), which only a kernel built with LVB_RAW_TEST=1
runs (mk.sh's PRODUCT list).

Every unit allocates `newBuf[Int] n` buffers with n = 32768 g - 128: the heap budget an object takes is its
16-rounded size, 8 (n + 1) bytes rounded up to 262144 g - 1008, a run of exactly g groups (256 KiB each at BLOCK_KB
256). A long-lived buffer is held by its step's frame: the step loads its last element after the next step returns.
No unit reaches its step bound (100000): each ends at the heap abort (`--unit-end abort:2`), by the budget or by S.
Except lfmix and lfone, which exit 0 after 100 steps (`--unit-end exit:0`): reaching the exit means every scheduled
buffer was placed.

| unit | source | what it does | md5 of raw |
|---|---|---|---|
| fragmix | fragmix/fragmix.w | step i: a short-lived buffer of 1 + (i rem 3) groups, 2000 small cells that die at once, a long-lived buffer of 1 + (i rem 5) groups | 35c7e1005cd29633e36d8e6b2c08352f |
| fraggrow | fraggrow/fraggrow.w | step i at level q = min(7, i / 12): a short-lived buffer of q + 1 groups, 2000 small cells, a long-lived buffer of q + 1 groups (a growing buffer whose old copy is dropped) | ead58cd38790aa987c601a9810a62b89 |
| fragctl | fragctl/fragctl.w | fragmix's shape with every buffer one group, so every hole fits every later buffer | 04c53c1eb56430a49337e830fb553616 |
| lfmix | lfmix/lfmix.w | large objects at occupancy, 100 steps then exit 0: short-lived buffers of 2 MiB to 1 GiB (1 GiB twice in each 10 steps to step 54, while the pins are about half the budget; up to 512 MiB after), large and small interleaved; long-lived pins of 2-14 MiB (208 groups a step) to step 54, five 44 MiB pins a step in 55-56, one 2 MiB pin a step after; for HEAP_MB 4095 | 509c7a78b738b165e45d2578b1a4413a |
| lfone | lfone/lfone.w | lfmix's schedule with single-size pins: four 13 MiB pins a step to step 54, four 55 MiB pins a step in 55-56, one 2 MiB pin a step after; for HEAP_MB 4095 | 5dc47c43303d0daa48dbc68c2758809b |

## Compiler and link
fragctl: scc md5 a2fd3366f365c3ec96df93522e24e828 (scc-x64 md5 87236034a7994de775a51f3329cc9b6c); the product units:
scc md5 b2aa6f36be87fbfcdb95a1f24affe0f8 (scc-x64 md5 d379c7ee032b7955f6937ea4384397c4). Linking is `as`, then
`ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as for the lvb units
(runtime/efi/units/lvb/mk.sh). The linked file names its source file, so each text keeps the name `raw.s`. This
directory's mk.sh is lvb's for these units: `mk.sh --check` relinks every unit, with `SCC=` set it also recompiles each
named unit, and without `--check` it rewrites them (run it with TMPDIR=/tmp).
