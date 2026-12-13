#!/usr/bin/env bash
# Builds the Kraken EFI images (PE32+ EFI applications) with clang + lld-link,
# directly, without gnu-efi's ELF->PE glue (third_party/gnu-efi has only the
# BSD-licensed headers inc/; see third_party/gnu-efi/VENDOR.md). The x64
# halt loop is NASM source (stub/entry.asm), assembled with nasm -f win64, as
# are the runtime's assembler routines (stub/runtime.asm).
# The x64 AP startup code (stub/ap_entry.asm) is a flat binary for address
# 0x8000 (nasm -f bin: ORG needs it), which stub_x64.cc embeds with .incbin
# as ApBootstrap..ApBootstrapEnd. The x64 image also embeds one raw unit,
# the one RAW_UNIT names (required for x64; no default), as
# RawUnit..RawUnitEnd.
#
# Usage: runtime/efi/build.sh [x64|a64|all|compdb]   (default all)
# Output: .lake/efi/<isa>/stub.efi, and .lake/efi/<isa>/esp.img: a raw FAT16
#         image with /EFI/BOOT/BOOT{X64,AA64}.EFI (runtime/efi/mkesp.py) to
#         attach to QEMU or write to a USB stick. Both depend only on the
#         sources and settings: two builds of the same tree give the same
#         bytes, in any directory (nasm --reproducible, lld-link /Brepro,
#         clang -ffile-prefix-map, mkfs.fat --invariant).
# ATOMIC16_SELFTEST=1 (both ISAs) builds the 16-byte atomicity self-test
#         images, into .lake/efi/<isa>-atomic16/: before exiting boot
#         services the stub runs stub/atomic16_selftest.h on every CPU
#         (one writer, the others readers, one aligned 16-byte store or load
#         each), prints its line and halts, for qemu_smoke.py --atomic16 to
#         check. ATOMIC16_SELFTEST=cas (<isa>-atomic16cas/): two writers
#         with 16-byte compare-and-swap; =split (<isa>-atomic16split/): the
#         negative control, stores split in two 8-byte halves, which must
#         report torn loads.
# FB_SELFTEST=1 builds the framebuffer self-test images, into
#         .lake/efi/<isa>-fbtest/ (<isa>-debug-fbtest/ with DEBUG=1):
#         KRAKEN_FB_SELFTEST, which makes the stub draw a test pattern once
#         the framebuffer is mapped write-combining (DrawSelfTestPattern,
#         stub/debug.cc), for runtime/efi/qemu_fbtest.py to check.
# DEVMEM_SELFTEST=1 (x64 only) builds the device-memory self-test image, into
#         .lake/efi/x64-devmem/: KRAKEN_DEVMEM_SELFTEST, which makes the stub
#         drive the virtio-net function through device memory it creates
#         and maps with kernel routines 14-16, before the unit runs
#         (stub/devmem_selftest_x64.h), for qemu_smoke.py --devmem to check.
# TSC=1 (x64 only) builds the cycle probes' report into .lake/efi/x64-tsc/
#         (stub/tsc_x64.h): at the unit's exit the stub prints the records of
#         a unit compiled with `scc-be-x64 --be-tsc F` (Scc/Be/Tsc.lean). A
#         timing build; the unit is the one RAW_UNIT names.
# DEVMEM_TIMING=1 (x64 only) builds the lend routines' timing image, into
#         .lake/efi/x64-timing/ (with LEND_MODE=vouched, -timing-vouched):
#         KRAKEN_DEVMEM_TIMING, which makes the stub time the lend routines
#         on the function it hands out (stub/devmem_selftest_x64.h,
#         DevMemTimingScreen), show one screen of results and halt; the
#         unit does not run. For the board: RAW_UNIT_START=rtl8168. The pool
#         defaults to 80 MiB here (the capacity row makes 8192 buffers).
# IRQ_SELFTEST=1 (x64 only) builds the interrupt self-test image, into
#         .lake/efi/x64-irqtest/: KRAKEN_IRQ_SELFTEST, which makes the stub
#         send itself interrupts before the unit runs (stub_x64.cc,
#         IrqSelfTest), for qemu_smoke.py --irq-test to check.
#         IRQ_SELFTEST=2, into .lake/efi/x64-irqpf/, ends that self-test
#         with a page fault in an interrupt handler, for qemu_smoke.py
#         --irq-test-pf.
# DB_SELFTEST=1 (x64 only) builds the debug-trap timing image, into
#         .lake/efi/x64-dbtest/: KRAKEN_DB_SELFTEST, which makes the stub
#         time an instruction breakpoint (DR0/DR7, taken as #DB) by part,
#         with the costs it is compared with, on the boot CPU before the
#         unit runs, show one screen of results and halt; the unit does not
#         run (stub/db_selftest_x64.h). For the board; under QEMU only its
#         checks mean anything (qemu_smoke.py --db-test).
#         DB_SELFTEST_ROUNDS=N (1 to 99999999, default 1000000) rounds per
#         row. The cold rows read the unit's GC tables, so the unit must
#         be one the stub loads, as every RAW_UNIT must (below), for
#         instance RAW_UNIT=.lake/board-rtl/rtl_a after
#         `make -C Scc/Test/rtl unit UNIT=rtl_a`.
# GROW_REPORT=1 (x64; default 0) prints a line per stack move from
#         scc_rt_grow itself ("stack grow: ..."), as it used to; by default
#         the move's statistics go to the thread's stack summary (StackReport)
#         at the unit's end, since the routine may not spend milliseconds on
#         the serial console. Same image directory.
# DMAR_AWAIT_TEST=1 (x64 only) builds the IOMMU-timeout test image, into
#         .lake/efi/x64-awaittest/: KRAKEN_DMAR_AWAIT_TEST, which makes every
#         remapping-unit wait (dmar_x64.cc, Await) see a unit that never
#         completes, so the stub prints the elapsed TSC time and halts after
#         about 1 s at its first wait. Never in a default or board build.
# TRAP_IST1=1 (x64 only; a negative control) builds the image with the CPU
#         exceptions on IST 1, as before IST 5, into .lake/efi/x64-trapist1/
#         (the suffix comes last: with IRQ_SELFTEST=2, x64-irqpf-trapist1/):
#         an exception inside an interrupt handler then restarts over the
#         handler's frames, which TrapStub's handler line shows
#         (qemu_smoke.py --trap-ist1). Never in a default or board build.
# IR_SELFTEST=1 (x64 only) builds the interrupt remapping self-test image,
#         into .lake/efi/x64-irremap/: KRAKEN_IR_SELFTEST, which makes the
#         stub forge interrupts from a QEMU edu device before the unit runs
#         (stub/ir_selftest_x64.h), for qemu_smoke.py --ir-test to check.
#         IR_SELFTEST=2, only with RAW_UNIT_START=rtl8168, into
#         .lake/efi/x64-irforge/, makes another function under the same
#         unit (a second RTL8168, or QEMU's edu) forge the handed-out
#         RTL8168's message and a compatibility-format one before the unit
#         runs, then shows a summary screen (stub/ir_forge_x64.h);
#         rtl_irq_test.sh's forge case checks it under QEMU.
# DMAR_ALL_UNITS=1 (x64 only) builds into .lake/efi/x64-allunits/ (the
#         suffix follows the others): KRAKEN_DMAR_ALL_UNITS, which makes the
#         stub take over every remapping unit, not just the one covering the
#         handed-out function: each blocks DMA from every function but the
#         ones a reserved memory (RMRR) structure names, which get identity
#         maps of that memory, and its protected memory regions are turned
#         off (stub/dmar_x64.h). By default those identity maps are
#         read-only, except on a unit that serves display functions only,
#         where they are writable unless a page is memory the stub may hand
#         out; with DMAR_RMRR_WRITABLE=1 they are all writable.
# DMAR_RMRR_PROBE=1 (with DMAR_ALL_UNITS=1 and DMAR_RMRR_WRITABLE=0, a
#         diagnostic) adds -rmrrprobe: on each unit taken over with a
#         read-only identity map, once translation is on, a line is drawn,
#         the unit's fault records are read and printed (lines the screen
#         may not show while the maps are read-only), the maps are made
#         writable and invalidated, and then a summary of what was read is
#         printed (KRAKEN_DMAR_RMRR_PROBE, stub/dmar_x64.cc).
# DMAR_PROBE_RESET=1 (with DMAR_RMRR_PROBE=1) adds -reset: 20 s after
#         every unit is set up the stub resets the machine (06h to I/O
#         CF9h, host reset), so that a reboot shows the CPU ran on even if
#         the screen did not (KRAKEN_DMAR_PROBE_RESET).
# DMAR_FORCE_REGISTER_INVAL=1 (x64 only; a test build, never for a board)
#         adds -reginval: the stub does not turn on a unit's invalidation
#         queue even if it has one (ECAP.QI 1), so that the register-based
#         invalidation path (VT-d 6.5.1) runs under QEMU, whose units all
#         have one. Interrupt remapping is then refused (it needs the
#         queue), so it does not go with IR_SELFTEST, and the board target
#         (Scc/Test/rtl/Makefile) refuses it (KRAKEN_DMAR_FORCE_REGISTER_INVAL).
# LINE_SELFTEST=1..4 (x64 only) builds a line self-test image, into
#         .lake/efi/x64-line<N>/: KRAKEN_LINE_SELFTEST, which runs the
#         line self-test (stub/line_selftest_x64.h) as the unit's thread
#         instead of the raw unit, for qemu_smoke.py --line-test N to check.
# UNPARK_SELFTEST=1 or 2 (x64 only, a test build) adds -unpark<N>: before
#         the unit's thread runs, the stub unparks it through slot 4's entry
#         and the C routine with its ThreadId in each of the 8 colours (each
#         must set the permit), checks which addresses the slot test takes,
#         then unparks a heap address (1) or an address inside the slot (2),
#         which must end the unit with a fault frame for slot 4
#         (KRAKEN_UNPARK_SELFTEST, runtime_x64.cc), for qemu_smoke.py
#         --unpark-test N.
# PAGE_SELFTEST=1 (x64 only, a test build) adds -pagetest: before the
#         unit's thread runs, the BSP runs the page allocator's self-test
#         (allocate, free, reallocate, refusals; KRAKEN_PAGE_SELFTEST,
#         stub/page_alloc_x64.h), for qemu_smoke.py --page-test; with
#         2 or more APs it ends with a multi-CPU step (the APs race to free
#         the same pages, then churn). PAGE_SELFTEST=2 (-pagetest2) is that
#         step's negative control: the bitmap changed by the old plain
#         test-then-write (qemu_smoke.py --page-test 2 expects it to fail).
#         The step also maps pages from every AP at once into page tables
#         none has made yet; PAGE_SELFTEST=3 (-pagetest3) is its negative
#         control: the page-table lock (x64_mmu.cc) excludes nothing
#         (qemu_smoke.py --page-test 3 expects the mapping check to fail).
# STACK_NEG=no_zero (x64 only, a test build) adds -nozero: a stack range
#         handed out again is not zeroed (KRAKEN_STACK_NO_ZERO=1), the stack
#         pool self-test's negative control: its canary must survive, the
#         boot goes on, and qemu_smoke.py --stack-neg expects the line
#         "stack pool self-test: reused range zeroed NO, failures 1".
# THREAD_SELFTEST=1 to 6 (x64 only, a test build) adds -threadtest<N>
#         (1: -threadtest). 1: after the
#         unit's thread's slot is handed out, the BSP hands out 10 000 more
#         slots and checks their layout (TCB at the slot's prefix, header
#         at tcb - 8, disjoint, in order), the high-water mark and unpark on
#         them, and that their pages come from the page allocator
#         (KRAKEN_THREAD_SELFTEST, runtime_x64.h); then the unit runs, for
#         qemu_smoke.py --thread-test. 2: the thread self-test runs as
#         the unit's main thread instead of the raw unit (which is loaded
#         all the same): it spawns two threads through the routines, which
#         park and resume in the other order, keeping r12 and MXCSR
#         (stub/thread_selftest_x64.cc), for qemu_smoke.py --thread-test 2.
#         3 (with PARK_TEST_TICKS=K): main and a compute thread that never
#         parks; the timer handler's unparks must reach main through the
#         wake list and the compute thread's yields at its routines'
#         returns, for qemu_smoke.py --thread-test 3. 4: the stacks'
#         self-test (a call at a tier-2 thread's stack limit, the commits,
#         1000 spawn/exit cycles returning every stack), for qemu_smoke.py
#         --thread-test 4. 5: preemption's self-test (a spinner and a
#         parked thread both progress; 2, 4 and 8 CPU-bound threads share
#         the CPU within a band; ymm, general registers and MXCSR survive
#         preemption while another thread dirties them; save areas all
#         back), for qemu_smoke.py --thread-test 5. 6: the EEVDF run
#         queue's self-test (shares at weights 1:2:4; no burst after a
#         sleep; a driver's wake-to-run beside 8 CPU-bound threads; delayed
#         leaves drained; no clamp), for qemu_smoke.py --thread-test 6.
#         The queue's host-side unit test is runtime/efi/test/sched_eevdf_test.sh.
# THREAD_COMPUTE=1 (x64 only, a test build) adds -compute: the kernel makes
#         a compute thread that loops on routine calls forever, runnable
#         beside the raw unit (KRAKEN_THREAD_COMPUTE), so that a driver
#         unit's interrupts must reach its thread through the wake list.
# THREAD_NEG=skip_r12 (x64 only; with THREAD_SELFTEST=2) adds -negr12: the
#         switch back into a thread blocked in park does not restore r12
#         (KRAKEN_THREAD_NEG=1), the self-test's negative control, which
#         must fail. THREAD_NEG=no_commit (with THREAD_SELFTEST=4) adds
#         -nocommit: scc_rt_grow lowers a tier-2 thread's stack limit
#         without committing the pages (KRAKEN_THREAD_NEG=2), so the
#         thread's first store below them must end the unit with a trap
#         line (qemu_smoke.py --thread-test 4 --thread-neg), not hang.
#         THREAD_NEG=no_preempt (with THREAD_SELFTEST=5) adds -nopreempt:
#         the preemption check never preempts (KRAKEN_THREAD_NEG=3), so the
#         self-test's spinner keeps the CPU and the run must not pass
#         (qemu_smoke.py --thread-test 5 --thread-neg expects no pass line).
#         THREAD_NEG=lag_kept (with THREAD_SELFTEST=6) adds -lagkept: a
#         thread joins the run queue with the virtual time it left with
#         (KRAKEN_THREAD_NEG=4, KRAKEN_RQ_MUTANT=2: Strategy 1 with no clamp),
#         so the self-test's sleeper takes the CPU after its sleep and the
#         run must not pass (qemu_smoke.py --thread-test 6 --thread-neg).
#         THREAD_NEG=no_charge (with THREAD_SELFTEST=6) adds -nocharge: the
#         running thread is never charged (KRAKEN_THREAD_NEG=5,
#         KRAKEN_RQ_MUTANT=7): a worker keeps the earliest deadline, main
#         starves and the boot is stuck in (a), so the run must not pass
#         (--thread-test 6 --thread-neg no_charge).
# TIMER_SELFTEST=1 (x64 only, a test build) adds -timertest: the deadline
#         queue's self-test (stub/timer_selftest_x64.cc) runs as
#         the unit's main thread instead of the raw unit (which is loaded all
#         the same): past, ordered, equal, removed, re-inserted, 1000
#         scattered and far (6 s) deadlines, and SccKabiLeaf24 in a thread and
#         in the timer interrupt, for qemu_smoke.py --timer-test. Not with
#         THREAD_SELFTEST >= 2 or LINE_SELFTEST (each replaces main too), nor
#         with a tick build (PARK_TEST_TICKS).
#         TIMER_SELFTEST=2 adds -timertest2: the timer line's self-test (needs
#         TIMER_LINE_US): runs while bound, none once unbound, the queue empty
#         again (qemu_smoke.py --timer-test 2). TIMER_SELFTEST=3 adds
#         -timertest3: bounded parks (needs PARK_BOUND_US): sleepers nobody
#         unparks return when the bound expires and park again, and a permit
#         set by a handler at the bound is taken once (--timer-test 3).
# TIMER_LINE_US=P (x64; default 0, off) makes a timer line at boot (stub
#         line_x64.h, "The timer line"): a line with no device whose handler
#         runs every P microseconds while it is bound, through the deadline
#         queue. It is handed to the unit as the last (slot, line) pair of a
#         version 4 or 5 start block, so ANY P != 0 CHANGES THE START LAYOUT:
#         L grows by one and n_words by two (version 5 with no device line:
#         L 0 -> 1, 0x3a -> 0x3c words). The recommended value of the open
#         question of how much time a unit gets is 1000.
# LINE_SLOTS=N (x64; default 5) is the number of lines the runtime can make
#         (kLines): the device lines and the timer line.
# PARK_BOUND_US=W (x64; default 0, off) bounds every park: a thread parked
#         for W microseconds with no permit returns from park anyway (a
#         spurious return; thread_x64.h, "Bounded parks"). It wakes every
#         parked thread every W, so it is for the lost-interrupt negative
#         test, never for the idle check.
# TIMER_LAPIC=1 (x64) adds -lapic: the timer uses the LAPIC one-shot even
#         where the CPU has TSC-deadline mode (KRAKEN_TIMER_LAPIC), the
#         board's control for the slices' and the tick's timer.
# PARK_TEST_TICKS=K (x64; default 0, off) makes the BSP's timer interrupt
#         unpark the unit's main thread every K ticks, for a unit that parks
#         (scc_rt_park); with RAW_UNIT, the image's output path stays the
#         same.
# DEBUG=1 builds the debug images instead, into .lake/efi/<isa>-debug/: -O0,
#         DWARF kept in the PE (lld-link /debug:dwarf; gdb reads it, a PDB
#         would not do), and KRAKEN_DEBUG, which makes the stub wait for a
#         debugger (stub.cc, runtime/efi/gdb/kraken.py).
# RAW_UNIT=FILE (required for x64 and all; no default) embeds FILE in the
#         x64 image: an x86-64 executable of `scc --host raw`, linked by
#         Scc/Test/elf/raw.ld (or its copy Scc/Test/rtl/board/raw.ld), for
#         instance .lake/board-rtl/rtl_a after
#         `make -C Scc/Test/rtl unit UNIT=rtl_a`. build.sh refuses an unset
#         RAW_UNIT, and a unit the stub's loader would refuse at boot
#         (runtime/efi/rawunit_check.py: the loader's checks that depend on
#         the file alone: ELF and segment shape, the routine table's magic
#         and slot count, whole 64 KiB granules, the GC table descriptor's
#         version), with the loader's reason. The image's output path stays
#         the same.
# RAW_UNIT_START=none|virtio-net|rtl8168 says what that unit takes as its
#         start argument (stub/start.h): none (the default; hello1), the
#         carved virtio-net package, which the stub fills in from the
#         virtio-net function it found, or (x64 only) the carved RTL8168
#         package, filled in from a Realtek 10ec:8168 function; without the
#         function it does not start the unit. fnpkg (x64 only) hands it a
#         window package instead (stub/start.h, SccFnPkg, start version 5:
#         the package, the line count and lines; no rate word) for the same
#         Realtek function (RTL_CHIP, RTL_FUNCTION): every memory BAR as
#         uncached windows outside the MSI-X table and PBA, and its
#         configuration space read-only. The RTL_* and RAW_UNIT_LINES options
#         below that say "only with RAW_UNIT_START=rtl8168" take fnpkg too.
# RTL_FUNCTION=BB:DD.F (hex bus, device and function numbers, as 02:00.0)
#         names the 10ec:8168 function that RAW_UNIT_START=rtl8168 and the
#         board IOMMU check (BOARD_IOMMU_CHECK=1) take; a function that is
#         not the one asked for there is refused. The default (empty) is the
#         first 10ec:8168 (BOARD_IOMMU_DEVICE) found. Only with one of the
#         two.
# RTL_CHIP=8168|8125 (x64; default 8168) says which Realtek chip
#         RAW_UNIT_START=rtl8168 takes: 10ec:8168, or 10ec:8125 (RTL8125)
#         with the package's blocks placed for it (stub/start.h; its unit
#         is Scc/Test/rtl's rtl_p8125). 8125 builds into
#         .lake/efi/x64[...]-rtl8125/. Only with RAW_UNIT_START=rtl8168.
# RTL_IRQ=msi|msix (x64; default msi) says how the RTL8168 that
#         RAW_UNIT_START=rtl8168 hands out signals its interrupts: one MSI
#         message, or MSI-X table entry 0 (its table's BAR must lie outside
#         the unit's windows). msix only with RAW_UNIT_START=rtl8168.
# LEND_MODE=enforced|vouched (x64; default enforced): the lend mode of
#         the function handed to the unit (stub/devmem_x64.h, LendMode).
#         vouched builds into .lake/efi/x64[-devmem]-vouched/.
# RAW_UNIT_LINES=1 (x64; default 0) makes the RTL8168's interrupt a line
#         (stub/line_x64.h) and hands the unit a version 4 start block: the
#         package, then 1, then the line's slot and line word. Only with
#         RAW_UNIT_START=rtl8168; until units say so themselves.
# GC_DUMP=1 makes the x64 image print a safe-point dump (stub/gctab_x64.h,
#         SccDumpSafePoint) each time the unit calls scc_rt_alloc or
#         scc_rt_print, and one synthetic dump at the unit's entry; the
#         default (0) prints none (qemu_smoke.py --gc-dump checks it).
# RAW_UNIT_RELOAD_TEST=1 (x64) makes the stub load the raw unit a second
#         time after the first, which the loader must refuse: there is one
#         unit window (stub/windows_x64.h); qemu_smoke.py --reload-test
#         checks the refusal. The default (0) loads it once.
# GC_VERIFY=1 makes the x64 image mark and verify at each call of
#         scc_rt_alloc and scc_rt_print (stub/gcmark_x64.h): it walks the
#         thread's roots from the unit's GC tables, marks what they reach,
#         and checks the marks against a conservative scan of the stack;
#         lines start "gcverify: ". GC_VERIFY=2 and 3 are its negative
#         controls: the walk leaves out the innermost frame's map entry (2),
#         or ignores the save words of maps version 2 (3). GC_VERIFY=4 also
#         walks the roots in pieces of 1 to 7 frames and checks that the
#         pieces give the same roots as the whole walk; 5 is its negative
#         control (each piece forgets where registers were saved). The default
#         (0) builds neither, and the image is the same as without the flag.
#         Not with GC_DUMP=1 (qemu_smoke.py --gc-verify checks it).
#         GC_VERIFY_EVERY=N (default 1) collects at every Nth call only.
#         It also collects at each call of scc_rt_grow (from morestack,
#         walking from the grow stub's call). GC_VERIFY_BP="off ..." (hex
#         or decimal text offsets of the unit, with GC_VERIFY) also plants a
#         one-shot breakpoint at each and collects there for the thread
#         running at that pc (stub/gcmark_x64.h).
# DEVMEM_POOL_MB=N (1 to 1024, default 4) sets the size of the x64 image's
#         device-memory pool (stub/devmem_x64.h), reserved at boot, from
#         which units create the memory they hand to devices.
# HEAP_MB=N (1 to 4095, default 64) sets the x64 image's heap budget
#         (stub/runtime_x64.h, the heap counter): what scc_rt_alloc and
#         device-memory creation may take together. It is the kernel's
#         alone: scc has no option for the heap size, a raw unit carries
#         none, and nothing pairs the two (scc's Layout.heapBytes,
#         Scc/Config.lean, is fixed at 64 MiB and sizes only the Linux
#         host's arena). Below 4096 because locative offsets are 32-bit.
# BOARD_IOMMU_CHECK=1 builds the x64 image for the board IOMMU check
#         (stub/board_check_x64.h): instead of handing out a virtio-net
#         function and running the unit, it sets up the IOMMU for the
#         function BOARD_IOMMU_DEVICE (vendor:device in hex, default
#         10ec:8168, the board's Realtek NIC), shows one summary screen and
#         halts (qemu_smoke.py --board-check checks it). With it,
#         BOARD_READOUTS=1 (the default) first shows a screen of read-only
#         read-outs (the function's and the display engine's registers as
#         the firmware left them), kept up for BOARD_COUNTDOWN_S seconds
#         (default 60) with a countdown; BOARD_READOUTS=0 leaves it out.
#         BOARD_DMA_TEST=1 (the default) adds, after the IOMMU summary and
#         its countdown, a DMA test: the xHCI controller, given a context
#         entry that maps nothing, is made to read memory, and the unit
#         must record a fault from it; BOARD_DMA_TEST=0 leaves it out.
# TSC_CHECK_TEST=1 (x64; default 0) builds the x64 image with the counter
#         check's test mode (stub_x64.cc, CheckTsc): it does not require the
#         invariant TSC flag, which QEMU's TCG does not offer; the cross-CPU
#         check still runs, and the boot line says "invariant test". A test
#         image: the rate it hands out promises nothing. The output path
#         stays the same.
# TSC_CHECK_SKEW=N (x64; a signed number, default 0) makes each AP add N
#         to the counter value it reports to the cross-CPU check, to show
#         that the check fails. Test images only.
# The stub is freestanding C++ (stub/stub.cc, ISA-independent, and
# stub/stub_x64.cc or stub/stub_a64.cc, sharing stub/stub.h): no
# exceptions, no RTTI, no C++ runtime library linked. The targets are the -windows-gnu (MinGW) ones:
# the same PE/COFF output and calling convention as -windows (MSVC), but
# Itanium C++ name mangling, which gdb demangles (it cannot read MSVC's).
# Font: .lake/efi/font/{offsets,bits}.bin, the tables generate_font.cc (built
#         for the host with $HOSTCXX, default clang++) makes from the gunzipped
#         stub/unifont_all-17.0.05.hex.gz; shared by all images, regenerated
#         only when the font or generate_font.cc changes.
#
# compile_commands: every run first writes .lake/efi/compile_commands.json, which
#         VS Code's C/C++ extension reads (.vscode/settings.json): with the same
#         flags and -D paths, it does not trip the "build with
#         runtime/efi/build.sh" #errors. It covers both ISAs and the host font
#         tool. `compdb` writes only that file, and needs only clang++ and python3.
#
# Not part of the Lean build, the merge gates or Scc/Test: a manual path.
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
GNUEFI=$ROOT/third_party/gnu-efi
OUT=$ROOT/.lake/efi
CLANG=${CLANG:-clang++}
LLDLINK=${LLDLINK:-lld-link}
NASM=${NASM:-nasm}
HOSTCXX=${HOSTCXX:-clang++}
DEBUG=${DEBUG:-0}
FB_SELFTEST=${FB_SELFTEST:-0}
ATOMIC16_SELFTEST=${ATOMIC16_SELFTEST:-0}
case "$ATOMIC16_SELFTEST" in 0|1|cas|split) ;; *) echo "ATOMIC16_SELFTEST: 0, 1, cas or split, not $ATOMIC16_SELFTEST" >&2; exit 2 ;; esac
FONT=$ROOT/runtime/efi/stub/unifont_all-17.0.05.hex.gz
BUILD_WHAT=${1:-all}  # x64, a64, all or compdb
# RAW_UNIT: required for an x64 image; a64 and compdb do not embed it.
RAW_UNIT=${RAW_UNIT:-}
case "${1:-all}" in
  x64|all)
    if [ -z "$RAW_UNIT" ]; then
      echo "RAW_UNIT: unset; name the raw unit to embed, as" \
        "RAW_UNIT=\$PWD/.lake/board-rtl/rtl_a (make -C Scc/Test/rtl unit UNIT=rtl_a)" >&2
      exit 2
    fi
    # .incbin takes the path as written; make it absolute and check it here.
    if [ ! -f "$RAW_UNIT" ]; then echo "RAW_UNIT: no such file: $RAW_UNIT" >&2; exit 2; fi
    RAW_UNIT=$(cd "$(dirname "$RAW_UNIT")" && pwd)/$(basename "$RAW_UNIT")
    # The loader's checks on the file (stub_x64.cc, LoadRawUnit): refuse here
    # what the image would refuse at boot.
    if ! why=$(python3 "$ROOT/runtime/efi/rawunit_check.py" "$RAW_UNIT"); then
      echo "RAW_UNIT ($RAW_UNIT): $why" >&2
      exit 2
    fi
    ;;
  *) RAW_UNIT=${RAW_UNIT:-unset} ;;  # compdb's x64 entries name it only
esac
RAW_UNIT_START=${RAW_UNIT_START:-none}
GC_DUMP=${GC_DUMP:-0}
RAW_UNIT_RELOAD_TEST=${RAW_UNIT_RELOAD_TEST:-0}
case "$RAW_UNIT_RELOAD_TEST" in 0|1) ;; *) echo "RAW_UNIT_RELOAD_TEST: 0 or 1, not $RAW_UNIT_RELOAD_TEST" >&2; exit 2 ;; esac
case "$GC_DUMP" in 0|1) ;; *) echo "GC_DUMP: 0 or 1, not $GC_DUMP" >&2; exit 2 ;; esac
GC_VERIFY=${GC_VERIFY:-0}
case "$GC_VERIFY" in 0|1|2|3|4|5) ;; *) echo "GC_VERIFY: 0 to 5, not $GC_VERIFY" >&2; exit 2 ;; esac
GC_VERIFY_EVERY=${GC_VERIFY_EVERY:-1}
if ! [[ "$GC_VERIFY_EVERY" =~ ^[1-9][0-9]{0,5}$ ]]; then
  echo "GC_VERIFY_EVERY: 1 to 999999, not $GC_VERIFY_EVERY" >&2; exit 2
fi
GC_VERIFY_BP=${GC_VERIFY_BP:-}
for o in $GC_VERIFY_BP; do
  [[ "$o" =~ ^(0x[0-9a-fA-F]{1,8}|[0-9]{1,9})$ ]] || { echo "GC_VERIFY_BP: text offsets, not $o" >&2; exit 2; }
done
if [ -n "$GC_VERIFY_BP" ] && [ "$GC_VERIFY" = 0 ]; then
  echo "GC_VERIFY_BP needs GC_VERIFY" >&2; exit 2
fi
if [ "$GC_VERIFY" != 0 ] && [ "$GC_DUMP" != 0 ]; then
  echo "GC_VERIFY and GC_DUMP both take the alloc and print slots: set one" >&2; exit 2
fi
BOARD_IOMMU_CHECK=${BOARD_IOMMU_CHECK:-0}
case "$BOARD_IOMMU_CHECK" in 0|1) ;; *) echo "BOARD_IOMMU_CHECK: 0 or 1, not $BOARD_IOMMU_CHECK" >&2; exit 2 ;; esac
BOARD_IOMMU_DEVICE=${BOARD_IOMMU_DEVICE:-10ec:8168}
BOARD_READOUTS=${BOARD_READOUTS:-1}
case "$BOARD_READOUTS" in 0|1) ;; *) echo "BOARD_READOUTS: 0 or 1, not $BOARD_READOUTS" >&2; exit 2 ;; esac
BOARD_DMA_TEST=${BOARD_DMA_TEST:-1}
DEVMEM_TIMING=${DEVMEM_TIMING:-0}
TSC=${TSC:-0}
case "$TSC" in 0|1) ;; *) echo "TSC: 0 or 1, not $TSC" >&2; exit 2 ;; esac
case "$DEVMEM_TIMING" in 0|1) ;; *) echo "DEVMEM_TIMING: 0 or 1, not $DEVMEM_TIMING" >&2; exit 2 ;; esac
if [ "$DEVMEM_TIMING" = 1 ]; then
  DEVMEM_POOL_MB=${DEVMEM_POOL_MB:-80}
else
  DEVMEM_POOL_MB=${DEVMEM_POOL_MB:-4}
fi
HEAP_MB=${HEAP_MB:-64}
case "$HEAP_MB" in
  [1-9]|[1-9][0-9]|[1-9][0-9][0-9]|[1-3][0-9][0-9][0-9]|40[0-8][0-9]|409[0-5]) ;;
  *) echo "HEAP_MB: 1 to 4095, not $HEAP_MB" >&2; exit 2 ;;
esac
DEVMEM_SELFTEST=${DEVMEM_SELFTEST:-0}
case "$DEVMEM_SELFTEST" in 0|1) ;; *) echo "DEVMEM_SELFTEST: 0 or 1, not $DEVMEM_SELFTEST" >&2; exit 2 ;; esac
IRQ_SELFTEST=${IRQ_SELFTEST:-0}
DMAR_AWAIT_TEST=${DMAR_AWAIT_TEST:-0}
GROW_REPORT=${GROW_REPORT:-0}
case "$GROW_REPORT" in 0|1) ;; *) echo "GROW_REPORT: 0 or 1, not $GROW_REPORT" >&2; exit 2 ;; esac
case "$DMAR_AWAIT_TEST" in 0|1) ;; *) echo "DMAR_AWAIT_TEST: 0 or 1, not $DMAR_AWAIT_TEST" >&2; exit 2 ;; esac
TRAP_IST1=${TRAP_IST1:-0}
case "$TRAP_IST1" in 0|1) ;; *) echo "TRAP_IST1: 0 or 1, not $TRAP_IST1" >&2; exit 2 ;; esac
DB_SELFTEST=${DB_SELFTEST:-0}
case "$DB_SELFTEST" in 0|1) ;; *) echo "DB_SELFTEST: 0 or 1, not $DB_SELFTEST" >&2; exit 2 ;; esac
DB_SELFTEST_ROUNDS=${DB_SELFTEST_ROUNDS:-1000000}
if ! [[ "$DB_SELFTEST_ROUNDS" =~ ^[1-9][0-9]{0,7}$ ]]; then
  echo "DB_SELFTEST_ROUNDS: 1 to 99999999, not $DB_SELFTEST_ROUNDS" >&2; exit 2
fi
IR_SELFTEST=${IR_SELFTEST:-0}
case "$IR_SELFTEST" in
  0|1|2) ;; *) echo "IR_SELFTEST: 0, 1 or 2, not $IR_SELFTEST" >&2; exit 2 ;;
esac
DMAR_ALL_UNITS=${DMAR_ALL_UNITS:-0}
case "$DMAR_ALL_UNITS" in
  0|1) ;; *) echo "DMAR_ALL_UNITS: 0 or 1, not $DMAR_ALL_UNITS" >&2; exit 2 ;;
esac
DMAR_RMRR_WRITABLE=${DMAR_RMRR_WRITABLE:-0}
case "$DMAR_RMRR_WRITABLE" in
  0|1) ;; *) echo "DMAR_RMRR_WRITABLE: 0 or 1, not $DMAR_RMRR_WRITABLE" >&2; exit 2 ;;
esac
DMAR_RMRR_PROBE=${DMAR_RMRR_PROBE:-0}
case "$DMAR_RMRR_PROBE$DMAR_ALL_UNITS$DMAR_RMRR_WRITABLE" in
  0??|110) ;;
  *) echo "DMAR_RMRR_PROBE: 0, or 1 with DMAR_ALL_UNITS=1 DMAR_RMRR_WRITABLE=0" >&2; exit 2 ;;
esac
DMAR_FORCE_REGISTER_INVAL=${DMAR_FORCE_REGISTER_INVAL:-0}
case "$DMAR_FORCE_REGISTER_INVAL$IR_SELFTEST" in
  0?|10) ;;
  *) echo "DMAR_FORCE_REGISTER_INVAL: 0, or 1 without IR_SELFTEST (a test build)" >&2; exit 2 ;;
esac
DMAR_PROBE_RESET=${DMAR_PROBE_RESET:-0}
case "$DMAR_PROBE_RESET$DMAR_RMRR_PROBE" in
  0?|11) ;;
  *) echo "DMAR_PROBE_RESET: 0, or 1 with DMAR_RMRR_PROBE=1" >&2; exit 2 ;;
esac
LINE_SELFTEST=${LINE_SELFTEST:-0}
if ! [[ "$LINE_SELFTEST" =~ ^[0-4]$ ]]; then
  echo "LINE_SELFTEST: 0 to 4, not $LINE_SELFTEST" >&2; exit 2
fi
UNPARK_SELFTEST=${UNPARK_SELFTEST:-0}
case "$UNPARK_SELFTEST" in 0|1|2) ;; *) echo "UNPARK_SELFTEST: 0, 1 or 2, not $UNPARK_SELFTEST" >&2; exit 2 ;; esac
STACK_NEG=${STACK_NEG:-none}
case "$STACK_NEG" in none|no_zero) ;; *) echo "STACK_NEG: none or no_zero, not $STACK_NEG" >&2; exit 2 ;; esac
PAGE_SELFTEST=${PAGE_SELFTEST:-0}
case "$PAGE_SELFTEST" in 0|1|2|3) ;; *) echo "PAGE_SELFTEST: 0, 1, 2 or 3, not $PAGE_SELFTEST" >&2; exit 2 ;; esac
THREAD_SELFTEST=${THREAD_SELFTEST:-0}
case "$THREAD_SELFTEST" in 0|1|2|3|4|5|6) ;; *) echo "THREAD_SELFTEST: 0 to 6, not $THREAD_SELFTEST" >&2; exit 2 ;; esac
if [ "$THREAD_SELFTEST" = 3 ] && [ "${PARK_TEST_TICKS:-0}" = 0 ]; then
  echo "THREAD_SELFTEST=3 needs PARK_TEST_TICKS (the tick that wakes main)" >&2; exit 2
fi
THREAD_COMPUTE=${THREAD_COMPUTE:-0}
case "$THREAD_COMPUTE" in 0|1) ;; *) echo "THREAD_COMPUTE: 0 or 1, not $THREAD_COMPUTE" >&2; exit 2 ;; esac
THREAD_NEG=${THREAD_NEG:-none}
case "$THREAD_NEG" in
  none) THREAD_NEG_N=0 ;;
  skip_r12) THREAD_NEG_N=1 ;;
  no_commit) THREAD_NEG_N=2 ;;
  no_preempt) THREAD_NEG_N=3 ;;
  lag_kept) THREAD_NEG_N=4 ;;
  no_charge) THREAD_NEG_N=5 ;;
  *) echo "THREAD_NEG: none, skip_r12, no_commit, no_preempt, lag_kept or no_charge, not $THREAD_NEG" >&2; exit 2 ;;
esac
if [ "$THREAD_NEG_N" = 1 ] && [ "$THREAD_SELFTEST" != 2 ]; then
  echo "THREAD_NEG=skip_r12 goes with THREAD_SELFTEST=2" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 2 ] && [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=no_commit goes with THREAD_SELFTEST=4" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 3 ] && [ "$THREAD_SELFTEST" != 5 ]; then
  echo "THREAD_NEG=no_preempt goes with THREAD_SELFTEST=5" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 4 ] || [ "$THREAD_NEG_N" = 5 ]; } && [ "$THREAD_SELFTEST" != 6 ]; then
  echo "THREAD_NEG=lag_kept and no_charge go with THREAD_SELFTEST=6" >&2; exit 2
fi
TIMER_SELFTEST=${TIMER_SELFTEST:-0}
case "$TIMER_SELFTEST" in 0|1|2|3) ;; *) echo "TIMER_SELFTEST: 0 to 3, not $TIMER_SELFTEST" >&2; exit 2 ;; esac
if [ "$TIMER_SELFTEST" != 0 ] && { [ "$THREAD_SELFTEST" -ge 2 ] || [ "$LINE_SELFTEST" != 0 ] ||
    [ "${PARK_TEST_TICKS:-0}" != 0 ]; }; then
  echo "TIMER_SELFTEST goes without THREAD_SELFTEST >= 2, LINE_SELFTEST and PARK_TEST_TICKS" >&2; exit 2
fi
TIMER_LINE_US=${TIMER_LINE_US:-0}
PARK_BOUND_US=${PARK_BOUND_US:-0}
LINE_SLOTS=${LINE_SLOTS:-5}
for v in TIMER_LINE_US PARK_BOUND_US LINE_SLOTS; do
  case "${!v}" in ''|*[!0-9]*) echo "$v: a decimal number, not ${!v}" >&2; exit 2 ;; esac
done
if [ "$((10#$LINE_SLOTS))" -lt 1 ]; then echo "LINE_SLOTS: at least 1" >&2; exit 2; fi
if [ "$TIMER_SELFTEST" = 2 ] && [ "$((10#$TIMER_LINE_US))" = 0 ]; then
  echo "TIMER_SELFTEST=2 needs TIMER_LINE_US" >&2; exit 2
fi
if [ "$TIMER_SELFTEST" = 3 ] && [ "$((10#$PARK_BOUND_US))" = 0 ]; then
  echo "TIMER_SELFTEST=3 needs PARK_BOUND_US" >&2; exit 2
fi
TIMER_LAPIC=${TIMER_LAPIC:-0}
if [ "$TIMER_LAPIC" != 0 ] && [ "$TIMER_LAPIC" != 1 ]; then
  echo "TIMER_LAPIC: 0 or 1, not $TIMER_LAPIC" >&2; exit 2
fi
PARK_TEST_TICKS=${PARK_TEST_TICKS:-0}
if ! [[ "$PARK_TEST_TICKS" =~ ^[0-9]{1,6}$ ]]; then
  echo "PARK_TEST_TICKS: 0 to 999999, not $PARK_TEST_TICKS" >&2; exit 2
fi
case "$IRQ_SELFTEST" in 0|1|2) ;; *) echo "IRQ_SELFTEST: 0, 1 or 2, not $IRQ_SELFTEST" >&2; exit 2 ;; esac
case "$DEVMEM_POOL_MB" in
  [1-9]|[1-9][0-9]|[1-9][0-9][0-9]|10[01][0-9]|102[0-4]) ;;
  *) echo "DEVMEM_POOL_MB: 1 to 1024, not $DEVMEM_POOL_MB" >&2; exit 2 ;;
esac
case "$BOARD_DMA_TEST" in 0|1) ;; *) echo "BOARD_DMA_TEST: 0 or 1, not $BOARD_DMA_TEST" >&2; exit 2 ;; esac
BOARD_COUNTDOWN_S=${BOARD_COUNTDOWN_S:-60}
if ! [[ "$BOARD_COUNTDOWN_S" =~ ^[0-9]{1,2}$ ]]; then
  echo "BOARD_COUNTDOWN_S: 0 to 99 seconds, not $BOARD_COUNTDOWN_S" >&2; exit 2
fi
if ! [[ "$BOARD_IOMMU_DEVICE" =~ ^[0-9a-fA-F]{4}:[0-9a-fA-F]{4}$ ]]; then
  echo "BOARD_IOMMU_DEVICE: vendor:device in hex (as 10ec:8168), not $BOARD_IOMMU_DEVICE" >&2; exit 2
fi
TSC_CHECK_TEST=${TSC_CHECK_TEST:-0}
case "$TSC_CHECK_TEST" in 0|1) ;; *) echo "TSC_CHECK_TEST: 0 or 1, not $TSC_CHECK_TEST" >&2; exit 2 ;; esac
TSC_CHECK_SKEW=${TSC_CHECK_SKEW:-0}
if ! [[ "$TSC_CHECK_SKEW" =~ ^-?[0-9]{1,18}$ ]]; then
  echo "TSC_CHECK_SKEW: a signed decimal number, not $TSC_CHECK_SKEW" >&2; exit 2
fi
case "$RAW_UNIT_START" in
  none) RAW_UNIT_START_KIND=0 ;;
  virtio-net) RAW_UNIT_START_KIND=1 ;;
  rtl8168) RAW_UNIT_START_KIND=2 ;;
  fnpkg) RAW_UNIT_START_KIND=3 ;;
  *) echo "RAW_UNIT_START: none, virtio-net, rtl8168 or fnpkg, not $RAW_UNIT_START" >&2; exit 2 ;;
esac
# The starts that take the Realtek function (FindRtl8168, FindFnPkgFunction).
RTL_START=0
case "$RAW_UNIT_START" in rtl8168|fnpkg) RTL_START=1 ;; esac
RTL_CHIP=${RTL_CHIP:-8168}
case "$RTL_CHIP" in
  8168|8125) ;;
  *) echo "RTL_CHIP: 8168 or 8125, not $RTL_CHIP" >&2; exit 2 ;;
esac
if [ "$RTL_CHIP" = 8125 ] && [ "$RTL_START" != 1 ]; then
  echo "RTL_CHIP=8125: only with RAW_UNIT_START=rtl8168 or fnpkg" >&2
  exit 2
fi
RTL_IRQ=${RTL_IRQ:-msi}
case "$RTL_IRQ" in
  msi) RTL_MSIX=0 ;;
  msix) RTL_MSIX=1 ;;
  *) echo "RTL_IRQ: msi or msix, not $RTL_IRQ" >&2; exit 2 ;;
esac
if [ "$RTL_MSIX" = 1 ] && [ "$RTL_START" != 1 ]; then
  echo "RTL_IRQ=msix: only with RAW_UNIT_START=rtl8168 or fnpkg" >&2
  exit 2
fi
LEND_MODE=${LEND_MODE:-enforced}
case "$LEND_MODE" in
  enforced) LEND_MODE_KIND=0 ;;
  vouched) LEND_MODE_KIND=1 ;;
  *) echo "LEND_MODE: enforced or vouched, not $LEND_MODE" >&2; exit 2 ;;
esac
RAW_UNIT_LINES=${RAW_UNIT_LINES:-0}
case "$RAW_UNIT_LINES" in
  0|1) ;;
  *) echo "RAW_UNIT_LINES: 0 or 1, not $RAW_UNIT_LINES" >&2; exit 2 ;;
esac
if [ "$RAW_UNIT_LINES" = 1 ] && [ "$RTL_START" != 1 ]; then
  echo "RAW_UNIT_LINES=1: only with RAW_UNIT_START=rtl8168 or fnpkg" >&2
  exit 2
fi
RTL_FUNCTION=${RTL_FUNCTION:-}
RTL_FUNCTION_FLAGS=(-DKRAKEN_RTL_FUNCTION=0 -DKRAKEN_RTL_FUNCTION_BUS=0
                    -DKRAKEN_RTL_FUNCTION_DEV=0 -DKRAKEN_RTL_FUNCTION_FN=0)
if [ -n "$RTL_FUNCTION" ]; then
  if ! [[ "$RTL_FUNCTION" =~ ^([0-9a-fA-F]{2}):([01][0-9a-fA-F])\.([0-7])$ ]]; then
    echo "RTL_FUNCTION: bus:device.function in hex (as 02:00.0; device at most 1f), not $RTL_FUNCTION" >&2
    exit 2
  fi
  if [ "$RTL_START" != 1 ] && [ "$BOARD_IOMMU_CHECK" != 1 ]; then
    echo "RTL_FUNCTION: only with RAW_UNIT_START=rtl8168, fnpkg or BOARD_IOMMU_CHECK=1" >&2
    exit 2
  fi
  RTL_FUNCTION_FLAGS=(-DKRAKEN_RTL_FUNCTION=1 "-DKRAKEN_RTL_FUNCTION_BUS=0x${BASH_REMATCH[1]}"
                      "-DKRAKEN_RTL_FUNCTION_DEV=0x${BASH_REMATCH[2]}"
                      "-DKRAKEN_RTL_FUNCTION_FN=${BASH_REMATCH[3]}")
fi

CFLAGS_COMMON=(
  -std=c++20 -O2 -Wall -Wextra -Werror
  # The checkout's path out of __FILE__ (PANIC's messages) and the debug info:
  # source names relative to the tree, so that a build in another directory
  # gives the same bytes.
  "-ffile-prefix-map=$ROOT/="
  # Helpers that only one ISA uses are not errors on the other.
  -Wno-unused-function
  -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-use-cxa-atexit
  -ffreestanding -fshort-wchar -fno-stack-protector -fno-stack-check
  -fno-builtin -nostdlib -nostdinc
  -isystem "$("$CLANG" -print-resource-dir)/include"
  -I "$GNUEFI/inc"
  # stub.cc embeds the font tables (build_font) with .incbin.
  "-DKRAKEN_FONT_OFFSETS=\"$OUT/font/offsets.bin\""
  "-DKRAKEN_FONT_BITS=\"$OUT/font/bits.bin\""
)

FONT_TOOL_SRC=$ROOT/runtime/efi/generate_font.cc
FONT_TOOL_CMD=("$HOSTCXX" -std=c++20 -O2 -Wall -Wextra -Werror
               -o "$OUT/font/generate_font" "$FONT_TOOL_SRC")

build_font() {
  local d=$OUT/font gen=$OUT/font/generate_font
  # The font is not checked in (stub/.gitignore); stub/font.note names the
  # file and its sha256.
  if [ ! -f "$FONT" ]; then
    echo "build.sh: missing $FONT; download the file named in" \
         "runtime/efi/stub/font.note and put it there" >&2
    exit 1
  fi
  if ! (cd "$(dirname "$FONT")" && sha256sum --quiet -c font.note); then
    echo "build.sh: $FONT does not match the sha256 in runtime/efi/stub/font.note" >&2
    exit 1
  fi
  mkdir -p "$d"
  if [ ! -x "$gen" ] || [ "$FONT_TOOL_SRC" -nt "$gen" ]; then
    "${FONT_TOOL_CMD[@]}"
  fi
  if [ ! -f "$d/offsets.bin" ] || [ ! -f "$d/bits.bin" ] || [ "$FONT" -nt "$d/bits.bin" ] ||
     [ "$gen" -nt "$d/bits.bin" ]; then
    gunzip -c "$FONT" | "$gen" "$d/offsets.bin" "$d/bits.bin"
  fi
}

# Sets the caller's target, arch, boot, d, cflags and srcs for ISA $1.
isa_config() {
  case "$1" in
    x64) target=x86_64-w64-windows-gnu; arch=x86_64; boot=BOOTX64.EFI
         cflags=(-mno-red-zone -mgeneral-regs-only -I "$SCC_ABI_DIR") ;;
    a64) target=aarch64-w64-windows-gnu; arch=aarch64; boot=BOOTAA64.EFI
         cflags=(-mgeneral-regs-only) ;;
    *) echo "unknown isa $1 (x64, a64, all, compdb)" >&2; exit 2 ;;
  esac
  d=$OUT/$1
  if [ "$DEBUG" = 1 ]; then
    # -gdwarf: a windows target defaults to CodeView. Later -O0 overrides -O2.
    d=$OUT/$1-debug
    cflags+=(-O0 -gdwarf -DKRAKEN_DEBUG)
  fi
  if [ "$FB_SELFTEST" = 1 ]; then
    d=$d-fbtest
    cflags+=(-DKRAKEN_FB_SELFTEST)
  fi
  # stub.cc and debug.cc are ISA-independent; stub_<isa>.cc holds the rest,
  # with x64_mmu.cc, runtime_x64.cc and pci_x64.cc on x64.
  srcs=(stub debug "stub_$1")
  case "$ATOMIC16_SELFTEST" in
    0) cflags+=(-DKRAKEN_ATOMIC16_SELFTEST=0) ;;
    1) d=$d-atomic16; cflags+=(-DKRAKEN_ATOMIC16_SELFTEST=1 -DKRAKEN_ATOMIC16_MODE=0) ;;
    cas) d=$d-atomic16cas; cflags+=(-DKRAKEN_ATOMIC16_SELFTEST=1 -DKRAKEN_ATOMIC16_MODE=1) ;;
    split) d=$d-atomic16split; cflags+=(-DKRAKEN_ATOMIC16_SELFTEST=1 -DKRAKEN_ATOMIC16_MODE=2) ;;
  esac
  [ "$ATOMIC16_SELFTEST" = 0 ] || srcs+=(atomic16_selftest)
  if [ "$1" = x64 ]; then
    srcs+=(x64_mmu runtime_x64 thread_x64 sched_eevdf stack_x64 pci_x64 dmar_x64 devmem_x64 board_check_x64 gctab_x64 gcroots_x64 irq_x64 line_x64 page_alloc_x64)
    if [ "$GC_VERIFY" != 0 ]; then
      srcs+=(gcmark_x64)
    fi
    if [ "$DEVMEM_SELFTEST" = 1 ] && [ "$DEVMEM_TIMING" = 1 ]; then
      echo "DEVMEM_SELFTEST=1 and DEVMEM_TIMING=1: one or the other" >&2
      exit 2
    fi
    if [ "$DEVMEM_SELFTEST" = 1 ]; then
      d=$d-devmem
      srcs+=(devmem_selftest_x64)
    elif [ "$DEVMEM_TIMING" = 1 ]; then
      d=$d-timing
      srcs+=(devmem_selftest_x64)
    fi
    if [ "$LEND_MODE" = vouched ]; then
      d=$d-vouched
    fi
    cflags+=("-DKRAKEN_DEVMEM_SELFTEST=$DEVMEM_SELFTEST" "-DKRAKEN_DEVMEM_TIMING=$DEVMEM_TIMING")
    # The two TSC hooks (stub_x64.cc, runtime_x64.cc) are KRAKEN_TSC_HOOK(...)
    # on lines that exist without them: empty without TSC=1, so the objects'
    # code and their __LINE__ strings are those of a runtime without the hooks.
    if [ "$TSC" = 1 ]; then
      d=$d-tsc
      srcs+=(tsc_x64)
      cflags+=(-include "$ROOT/runtime/efi/stub/tsc_x64.h" "-DKRAKEN_TSC_HOOK(x)=x")
    else
      cflags+=("-DKRAKEN_TSC_HOOK(x)=")
    fi
    if [ "$IRQ_SELFTEST" = 1 ]; then
      d=$d-irqtest
    elif [ "$IRQ_SELFTEST" = 2 ]; then
      d=$d-irqpf
    fi
    cflags+=("-DKRAKEN_IRQ_SELFTEST=$IRQ_SELFTEST")
    if [ "$IR_SELFTEST" = 1 ]; then
      d=$d-irremap
      srcs+=(ir_selftest_x64)
    elif [ "$IR_SELFTEST" = 2 ]; then
      if [ "$RAW_UNIT_START" != rtl8168 ]; then
        echo "IR_SELFTEST=2: only with RAW_UNIT_START=rtl8168" >&2
        exit 2
      fi
      d=$d-irforge
      srcs+=(ir_forge_x64)
    fi
    cflags+=("-DKRAKEN_IR_SELFTEST=$IR_SELFTEST")
    if [ "$DMAR_AWAIT_TEST" = 1 ]; then
      d=$d-awaittest
    fi
    cflags+=("-DKRAKEN_DMAR_AWAIT_TEST=$DMAR_AWAIT_TEST" "-DKRAKEN_GROW_REPORT=$GROW_REPORT")
    if [ "$DMAR_ALL_UNITS" = 1 ]; then
      d=$d-allunits
    fi
    if [ "$DMAR_RMRR_WRITABLE" = 1 ]; then
      d=$d-rmrrw
    fi
    if [ "$DMAR_RMRR_PROBE" = 1 ]; then
      d=$d-rmrrprobe
    fi
    if [ "$DMAR_PROBE_RESET" = 1 ]; then
      d=$d-reset
    fi
    if [ "$DMAR_FORCE_REGISTER_INVAL" = 1 ]; then
      d=$d-reginval
    fi
    cflags+=("-DKRAKEN_DMAR_FORCE_REGISTER_INVAL=$DMAR_FORCE_REGISTER_INVAL")
    cflags+=("-DKRAKEN_DMAR_RMRR_PROBE=$DMAR_RMRR_PROBE")
    cflags+=("-DKRAKEN_DMAR_PROBE_RESET=$DMAR_PROBE_RESET")
    cflags+=("-DKRAKEN_DMAR_ALL_UNITS=$DMAR_ALL_UNITS")
    cflags+=("-DKRAKEN_DMAR_RMRR_WRITABLE=$DMAR_RMRR_WRITABLE")
    if [ "$LINE_SELFTEST" != 0 ]; then
      d=$d-line$LINE_SELFTEST
      srcs+=(line_selftest_x64)
    fi
    cflags+=("-DKRAKEN_LINE_SELFTEST=$LINE_SELFTEST")
    if [ "$DB_SELFTEST" = 1 ]; then
      d=$d-dbtest
      srcs+=(db_selftest_x64)
      cflags+=("-DKRAKEN_DB_SELFTEST_ROUNDS=$((10#$DB_SELFTEST_ROUNDS))")
    fi
    cflags+=("-DKRAKEN_DB_SELFTEST=$DB_SELFTEST")
    if [ "$RTL_CHIP" = 8125 ]; then
      d=$d-rtl8125
    fi
    if [ "$UNPARK_SELFTEST" != 0 ]; then
      d=$d-unpark$UNPARK_SELFTEST
    fi
    cflags+=("-DKRAKEN_UNPARK_SELFTEST=$UNPARK_SELFTEST")
    if [ "$PAGE_SELFTEST" = 1 ]; then
      d=$d-pagetest
    elif [ "$PAGE_SELFTEST" = 2 ]; then
      d=$d-pagetest2
    elif [ "$PAGE_SELFTEST" = 3 ]; then
      d=$d-pagetest3
    fi
    cflags+=("-DKRAKEN_PAGE_SELFTEST=$PAGE_SELFTEST")
    if [ "$STACK_NEG" = no_zero ]; then
      d=$d-nozero
      cflags+=(-DKRAKEN_STACK_NO_ZERO=1)
    fi
    if [ "$THREAD_SELFTEST" = 1 ]; then
      d=$d-threadtest
    elif [ "$THREAD_SELFTEST" -ge 2 ]; then
      d=$d-threadtest$THREAD_SELFTEST
    fi
    if [ "$THREAD_COMPUTE" = 1 ]; then
      d=$d-compute
    fi
    if [ "$THREAD_SELFTEST" -ge 2 ] || [ "$THREAD_COMPUTE" = 1 ]; then
      srcs+=(thread_selftest_x64)
    fi
    if [ "$THREAD_NEG_N" = 1 ]; then
      d=$d-negr12
    elif [ "$THREAD_NEG_N" = 2 ]; then
      d=$d-nocommit
    elif [ "$THREAD_NEG_N" = 3 ]; then
      d=$d-nopreempt
    elif [ "$THREAD_NEG_N" = 4 ]; then
      d=$d-lagkept
      cflags+=("-DKRAKEN_RQ_MUTANT=2")
    elif [ "$THREAD_NEG_N" = 5 ]; then
      d=$d-nocharge
      cflags+=("-DKRAKEN_RQ_MUTANT=7")
    fi
    if [ "$TIMER_SELFTEST" != 0 ]; then
      d=$d-timertest${TIMER_SELFTEST#1}
      srcs+=(timer_selftest_x64)
    fi
    cflags+=("-DKRAKEN_TIMER_SELFTEST=$TIMER_SELFTEST")
    cflags+=("-DKRAKEN_TIMER_LINE_US=$((10#$TIMER_LINE_US))" "-DKRAKEN_PARK_BOUND_US=$((10#$PARK_BOUND_US))")
    cflags+=("-DKRAKEN_LINE_SLOTS=$((10#$LINE_SLOTS))")
    if [ "$TIMER_LAPIC" = 1 ]; then
      d=$d-lapic
    fi
    if [ "$((10#$TIMER_LINE_US))" != 0 ]; then
      d=$d-tline
    fi
    if [ "$((10#$PARK_BOUND_US))" != 0 ]; then
      d=$d-pbound
    fi
    # Last, after every other suffix (qemu_smoke.py, image_dir).
    if [ "$TRAP_IST1" = 1 ]; then
      d=$d-trapist1
    fi
    cflags+=("-DKRAKEN_TRAP_IST1=$TRAP_IST1")
    cflags+=("-DKRAKEN_TIMER_LAPIC=$TIMER_LAPIC")
    cflags+=("-DKRAKEN_THREAD_SELFTEST=$THREAD_SELFTEST")
    cflags+=("-DKRAKEN_THREAD_NEG=$THREAD_NEG_N")
    cflags+=("-DKRAKEN_THREAD_COMPUTE=$THREAD_COMPUTE")
    cflags+=("-DKRAKEN_PARK_TEST_TICKS=$((10#$PARK_TEST_TICKS))")
    cflags+=("-DKRAKEN_AP_ENTRY=\"$d/ap_entry.bin\"")
    # stub_x64.cc embeds the raw unit (RawUnit).
    cflags+=("-DKRAKEN_RAW_UNIT=\"$RAW_UNIT\"")
    cflags+=("-DKRAKEN_RAW_UNIT_START=$RAW_UNIT_START_KIND" "${RTL_FUNCTION_FLAGS[@]}")
    cflags+=("-DKRAKEN_RTL_MSIX=$RTL_MSIX" "-DKRAKEN_RAW_UNIT_LINES=$RAW_UNIT_LINES")
    cflags+=("-DKRAKEN_RTL_CHIP=0x$RTL_CHIP")
    cflags+=("-DKRAKEN_LEND_MODE=$LEND_MODE_KIND")
    cflags+=("-DKRAKEN_GC_DUMP=$GC_DUMP")
    cflags+=("-DKRAKEN_RAW_UNIT_RELOAD_TEST=$RAW_UNIT_RELOAD_TEST")
    cflags+=("-DKRAKEN_GC_VERIFY=$GC_VERIFY")
    cflags+=("-DKRAKEN_GC_VERIFY_EVERY=$GC_VERIFY_EVERY")
    if [ -n "$GC_VERIFY_BP" ]; then
      cflags+=("-DKRAKEN_GC_BP_SITES=$(echo $GC_VERIFY_BP | tr ' ' ',')")
    fi
    cflags+=("-DKRAKEN_DEVMEM_POOL_MB=$DEVMEM_POOL_MB")
    cflags+=("-DKRAKEN_HEAP_MB=$HEAP_MB")
    cflags+=("-DKRAKEN_BOARD_IOMMU_CHECK=$BOARD_IOMMU_CHECK")
    cflags+=("-DKRAKEN_BOARD_IOMMU_VENDOR=0x${BOARD_IOMMU_DEVICE%%:*}")
    cflags+=("-DKRAKEN_BOARD_IOMMU_DEVICE=0x${BOARD_IOMMU_DEVICE##*:}")
    cflags+=("-DKRAKEN_BOARD_READOUTS=$BOARD_READOUTS")
    cflags+=("-DKRAKEN_BOARD_COUNTDOWN_S=$BOARD_COUNTDOWN_S")
    cflags+=("-DKRAKEN_BOARD_DMA_TEST=$BOARD_DMA_TEST")
    cflags+=("-DKRAKEN_TSC_CHECK_TEST=$TSC_CHECK_TEST")
    cflags+=("-DKRAKEN_TSC_CHECK_SKEW=${TSC_CHECK_SKEW}LL")
  fi
  # The image's identity (stub/image_id.h): one line printed before the
  # unit's terminal frame, in PANIC and at the diagnostic halts, so that a
  # screenshot of a run's last screen names the image: the runtime commit and
  # whether runtime/ or Scc/Test/rtl had uncommitted tracked changes, the raw
  # unit's sha256 prefix (x64), and a hash of the build environment (every
  # compiler flag above, paths replaced, and the compiler's version line).
  # Prefixes are 8 hex digits, the board sheet's `sha256sum | cut -c1-8`
  # form. Here, not in build_isa, so that write_compdb's commands carry them.
  # The commit: git's, or with no .git (a `git archive` tree, a tarball)
  # KRAKEN_IMAGE_REV, 8 lowercase hex digits, from whoever made the tree; with
  # neither the build is refused. A tree without .git cannot know it is dirty.
  IMG_DIRTY=0
  if IMG_REV=$(git -C "$ROOT" rev-parse --short=8 HEAD 2>/dev/null); then
    if [ -n "${KRAKEN_IMAGE_REV:-}" ] && [ "$KRAKEN_IMAGE_REV" != "$IMG_REV" ]; then
      echo "KRAKEN_IMAGE_REV=$KRAKEN_IMAGE_REV, but this tree is at $IMG_REV" >&2; exit 2
    fi
    if [ -n "$(git -C "$ROOT" status --porcelain --untracked-files=no -- runtime Scc/Test/rtl 2>/dev/null)" ]; then
      IMG_DIRTY=1
    fi
  else
    IMG_REV=${KRAKEN_IMAGE_REV:-}
    case "$IMG_REV" in
      [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
      *) if [ "$BUILD_WHAT" = compdb ]; then IMG_REV=00000000  # no image: only the editor's database
         else echo "no .git: set KRAKEN_IMAGE_REV to the tree's commit (8 hex digits), not '$IMG_REV'" >&2; exit 2; fi ;;
    esac
  fi
  IMG_UNIT=none
  # compdb and a64-only builds have RAW_UNIT=unset: x64 entries then say none.
  if [ "$1" = x64 ] && [ -f "$RAW_UNIT" ]; then IMG_UNIT=$(sha256sum "$RAW_UNIT" | cut -c1-8); fi
  # The paths are sed patterns (regexes): a '.' in them also matches any
  # character, which is harmless here; a path containing '|' would break it.
  IMG_ENV=$({ printf '%s\n' "${cflags[@]}" |
                sed -e "s|$RAW_UNIT|<unit>|g" -e "s|$OUT|<out>|g" -e "s|$ROOT|<root>|g"
              "$CLANG" --version | head -1; } | sha256sum | cut -c1-8)
  # IMAGE_ID_COMPARE=1: rev 00000000 and not dirty in the image (the echoed
  # line keeps the real ones), so that two commits' images can be compared
  # byte for byte (runtime/efi/image_compare.sh); unit and env stay real.
  if [ "${IMAGE_ID_COMPARE:-0}" = 1 ]; then
    cflags+=("-DKRAKEN_IMAGE_REV=\"00000000\"" "-DKRAKEN_IMAGE_DIRTY=0")
  else
    cflags+=("-DKRAKEN_IMAGE_REV=\"$IMG_REV\"" "-DKRAKEN_IMAGE_DIRTY=$IMG_DIRTY")
  fi
  cflags+=("-DKRAKEN_IMAGE_UNIT=\"$IMG_UNIT\"" "-DKRAKEN_IMAGE_ENV=\"$IMG_ENV\"")
}

# Sets the caller's cmd to the compile command of stub/$1.cc, from isa_config's
# results.
compile_cmd() {
  cmd=("$CLANG" --target=$target "${CFLAGS_COMMON[@]}" -I "$GNUEFI/inc/$arch"
       "${cflags[@]}" -c "$ROOT/runtime/efi/stub/$1.cc" -o "$d/$1.obj")
}

compdb_entry() {  # FILE COMMAND...
  python3 -c 'import json, sys; print(json.dumps({"directory": sys.argv[1], "file": sys.argv[2], "arguments": sys.argv[3:]}))' \
    "$ROOT" "$@"
}

# The release images' flags, whatever $DEBUG says. The ISA-independent files
# appear once, with x64's flags; a64 adds only its own file.
write_compdb() {
  local DEBUG=0 FB_SELFTEST=0 isa src target arch boot d cflags srcs cmd
  mkdir -p "$OUT"
  {
    for isa in x64 a64; do
      isa_config "$isa"
      for src in "${srcs[@]}"; do
        if [ "$isa" = a64 ] && [ "$src" != stub_a64 ]; then continue; fi
        compile_cmd "$src"
        compdb_entry "$ROOT/runtime/efi/stub/$src.cc" "${cmd[@]}"
      done
    done
    compdb_entry "$FONT_TOOL_SRC" "${FONT_TOOL_CMD[@]}"
  } | python3 -c 'import json, sys; print(json.dumps([json.loads(l) for l in sys.stdin], indent=1))' \
    >"$OUT/compile_commands.json"
}

build_isa() {
  local isa=$1 target arch boot d cflags srcs cmd src objs=() ldflags=()
  isa_config "$isa"
  if [ "$DEBUG" = 1 ]; then ldflags=(/debug:dwarf); fi
  # x64: 16 KiB section alignment, so that the firmware loads the image, and
  # with it RawUnit (stub_x64.cc), on a 16 KiB boundary.
  if [ "$isa" = x64 ]; then ldflags+=(/align:16384); fi
  mkdir -p "$d"
  if [ "$IMG_DIRTY" = 1 ]; then IMG_PLUS=+dirty; else IMG_PLUS=; fi
  echo "image: rt $IMG_REV$IMG_PLUS unit $IMG_UNIT env $IMG_ENV"
  if [ "$isa" = x64 ]; then
    "$NASM" --reproducible -f win64 -o "$d/entry.obj" "$ROOT/runtime/efi/stub/entry.asm"
    objs+=("$d/entry.obj")
    "$NASM" --reproducible -f win64 -o "$d/runtime.obj" "$ROOT/runtime/efi/stub/runtime.asm"
    objs+=("$d/runtime.obj")
    if [ "$LINE_SELFTEST" != 0 ]; then
      "$NASM" --reproducible -f win64 -o "$d/line_selftest.obj" "$ROOT/runtime/efi/stub/line_selftest.asm"
      objs+=("$d/line_selftest.obj")
    fi
    if [ "$DB_SELFTEST" = 1 ]; then
      "$NASM" --reproducible -f win64 -o "$d/db_selftest.obj" "$ROOT/runtime/efi/stub/db_selftest.asm"
      objs+=("$d/db_selftest.obj")
    fi
    "$NASM" --reproducible -f bin -o "$d/ap_entry.bin" "$ROOT/runtime/efi/stub/ap_entry.asm"
  fi
  for src in "${srcs[@]}"; do
    compile_cmd "$src"
    "${cmd[@]}"
    objs+=("$d/$src.obj")
  done
  # /base: lld-link links 64-bit images at 0x140000000 (5 GB) by default, and
  # EDK2-based firmware loads an image at its link address when that memory
  # is free: above 4 GB on a machine with more than 5 GB of RAM. Linked at
  # 256 MB, the firmware tries there first; with its relocations kept
  # (/dynamicbase), it can still load the image elsewhere, which
  # CheckLoadedBelow4G (stub_x64.cc) catches if that is above 4 GB.
  # /Brepro: the PE header's timestamp is a hash of the image, not the time
  # of the link (nasm --reproducible above does the same for its objects), so
  # that the same sources give the same stub.efi and esp.img (mkesp.py).
  "$LLDLINK" /nologo /subsystem:efi_application /entry:efi_main /nodefaultlib \
    /Brepro /dynamicbase /base:0x10000000 ${ldflags[@]+"${ldflags[@]}"} /out:"$d/stub.efi" "${objs[@]}"
  python3 "$ROOT/runtime/efi/mkesp.py" "$d/esp.img" "$boot" "$d/stub.efi"
  echo "built $d/stub.efi ($(wc -c <"$d/stub.efi" | tr -d ' ') bytes; sha256 $(sha256sum "$d/stub.efi" | cut -c1-16))"
}

if [ "$DEVMEM_SELFTEST" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "DEVMEM_SELFTEST=1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DEVMEM_TIMING" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "DEVMEM_TIMING=1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$TRAP_IST1" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "TRAP_IST1=$TRAP_IST1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DMAR_AWAIT_TEST" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "DMAR_AWAIT_TEST=$DMAR_AWAIT_TEST: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DB_SELFTEST" = 1 ]; then
  if [ "${1:-all}" != x64 ]; then
    echo "DB_SELFTEST=1: x64 only (build.sh x64)" >&2
    exit 2
  fi
  # A debugger may own the debug registers; the other self-tests take the
  # boot CPU or the unit's place too.
  if [ "$DEBUG" = 1 ] || [ "$IRQ_SELFTEST" != 0 ] || [ "$LINE_SELFTEST" != 0 ] ||
     [ "$DEVMEM_SELFTEST" = 1 ] || [ "$DEVMEM_TIMING" = 1 ] || [ "$BOARD_IOMMU_CHECK" = 1 ] ||
     [ "$DMAR_AWAIT_TEST" = 1 ] || [ "$IR_SELFTEST" != 0 ]; then
    echo "DB_SELFTEST=1: not with DEBUG, IRQ_SELFTEST, LINE_SELFTEST, DEVMEM_SELFTEST, DEVMEM_TIMING, BOARD_IOMMU_CHECK, DMAR_AWAIT_TEST or IR_SELFTEST" >&2
    exit 2
  fi
  # Its cold rows read the loaded unit's GC tables: RAW_UNIT was checked
  # above (rawunit_check.py, granules and descriptor included).
fi
if [ "$IR_SELFTEST" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "IR_SELFTEST=$IR_SELFTEST: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DMAR_FORCE_REGISTER_INVAL" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "DMAR_FORCE_REGISTER_INVAL=1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DMAR_ALL_UNITS$DMAR_RMRR_WRITABLE" != 00 ] && [ "${1:-all}" != x64 ]; then
  echo "DMAR_ALL_UNITS/DMAR_RMRR_WRITABLE: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$IRQ_SELFTEST" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "IRQ_SELFTEST=$IRQ_SELFTEST: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$RTL_START" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "RAW_UNIT_START=$RAW_UNIT_START: x64 only (build.sh x64)" >&2
  exit 2
fi
# scc's raw-unit interface for the x64 runtime (scc_abi.h: TCB layout,
# headroom, growSlack, slot count): the values checked in as
# runtime/efi/scc_abi.txt, compared with scc's sources when they can be read
# (SCC_SRC, an scc checkout; SCC_REV, a commit; or runtime/efi/scc_rev), so a
# clone or archive without that scc still builds (runtime/efi/scc_abi.py).
# SCC_ABI_STRICT=1 refuses to build without reading scc's sources.
SCC_ABI_DIR=$OUT/scc_abi
if ! python3 "$ROOT/runtime/efi/scc_abi.py" header "$SCC_ABI_DIR/scc_abi.h"; then
  echo "build.sh: cannot read scc's raw-unit interface (above)" >&2
  exit 2
fi
write_compdb
if [ "${1:-}" = compdb ]; then exit 0; fi
build_font
case "${1:-all}" in
  all) build_isa x64; build_isa a64 ;;
  *) build_isa "$1" ;;
esac
