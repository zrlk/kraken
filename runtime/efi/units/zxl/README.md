# zxl: the raw product unit for the zeroer cross-domain self-test (untrusted test input)

The unit that runs as the light domain L in an image built with ZERO_XDOM_TEST=1 (build.sh). It is a product unit
(`scc --host raw --gc lvb`, magic SCCKABV1), so the allocation path it drives is the product's. It is linked into the
image with `RAW_UNIT=runtime/efi/units/zxl/zxl/raw`, which build.sh sets by default under ZERO_XDOM_TEST.

main makes a shared buffer of 9 cells (`newBuf[Int] 9`), publishes it, and spawns 3 workers, each given the buffer and
its index. The buffer is the spawn's argument, so the kernel test harness (zero_xdom_selftest_x64.cc) reads the
buffer's address at the spawn. Thread i (main is 0, the workers 1 to 3) runs 1500 steps; each step parks, then
allocates one 2045-cell buffer (a 16 KiB object), fills it, and stores i's count of steps done into cell i (store
release). After its last step thread i stores 1 into cell 4 + i. main then waits for cells 5 to 8: the workers' done
flags, then cell 8, which only the harness sets, after it prints its line. main then exits 0 (`--unit-end exit:0`).
The harness unparks each parked thread to pace it and reads the cells for each thread's allocation count.

| unit | source | what it does | md5 of raw |
|---|---|---|---|
| zxl | zxl/zxl.w | main and 3 workers, 1500 park-then-allocate steps each (above) | 0530b629fb2a65685334ec362458239e |

## Compiler and link
scc md5 b2aa6f36be87fbfcdb95a1f24affe0f8 (scc-x64 md5 d379c7ee032b7955f6937ea4384397c4). Linking is `as`, then
`ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`, as for the lvb units
(runtime/efi/units/lvb/mk.sh). The linked file names its source file, so the text keeps the name `raw.s`. This
directory's mk.sh is frag's for this unit: `mk.sh --check` relinks the unit, with `SCC=` set it also recompiles it,
and without `--check` it rewrites it (run it with TMPDIR=/tmp).
