#!/usr/bin/env bash
# Builds the Kraken EFI images (PE32+ EFI applications) with clang + lld-link,
# directly, without gnu-efi's ELF->PE glue (third_party/gnu-efi has only the
# BSD-licensed headers inc/; see third_party/gnu-efi/VENDOR.md). The x64
# halt loop is NASM source (stub/entry.asm), assembled with nasm -f win64, as
# are the runtime's assembler routines (stub/runtime.asm, stub/alloc_fast_x64.asm).
# The x64 AP startup code (stub/ap_entry.asm) is a flat binary for address
# 0x8000 (nasm -f bin: ORG needs it), which stub_x64.cc embeds with .incbin
# as ApBootstrap..ApBootstrapEnd. The x64 image also embeds one raw unit,
# by default runtime/efi/units/lvb/hello/raw (the collection diagnostic, a
# product unit), as RawUnit..RawUnitEnd.
#
# With no collector-class knob (GC_RECLAIM, GC_RECLAIM_TEST, GC_MARKER,
# GC_MARKER_TEST, COLOURS, PHASE_HS, DRIVE_POLICY, DOMAINS) the image is the
# collecting product image (below, "The default image"); a recipe that names
# one is a test recipe. NOCOLLECT_TEST=1 names the image that collects nothing.
#
# Usage: runtime/efi/build.sh [x64|a64|all|compdb]   (default all)
# Output: .lake/efi/<isa><suffixes>/stub.efi and esp.img (the suffixes name the
#         knobs; the default x64 image's directory is
#         x64-dom-drive-colours-phase-marker-rclp): a raw FAT16 image
#         with /EFI/BOOT/BOOT{X64,AA64}.EFI (runtime/efi/mkesp.py) to
#         attach to QEMU or write to a USB stick. Both depend only on the
#         sources and settings: two builds of the same tree give the same
#         bytes, in any directory (nasm --reproducible, lld-link /Brepro,
#         clang -ffile-prefix-map, mkfs.fat --invariant).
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
#         row. Needs a RAW_UNIT in granule form (the cold rows read its GC
#         tables; the default hello1 is not), as RAW_UNIT=.lake/board-rtl/rtl_a
#         after `make -C Scc/Test/rtl unit UNIT=rtl_a`; build.sh refuses
#         another.
# GROW_REPORT=1 (x64; default 0) prints a line per stack move from
#         scc_rt_grow itself ("stack grow: ..."), as earlier builds did; by default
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
# MTRR_REFUSE=1 (x64; the default) builds the RAM type check (mtrr_ram_x64.cc
#         CheckRamTypes: every CPU's MTRR type of the RAM the stub hands out
#         is WB or WT, skipped under a hypervisor; on the BSP every leaf over
#         it is identity WB by the PAT) as a refusal (PANIC), no suffix;
#         MTRR_REFUSE=0 (x64 only; -mtrrreport, after TRAP_IST1's suffix)
#         only reports: a CPU that would refuse prints one line ending
#         "would refuse (report only)" and the boot goes on (a new board's
#         first boots, then the default); at the unit's end (HaltUnit)
#         one line sums every CPU's check: "mtrr ram check: at the end: cpus
#         N/M, mtrr checked C, refusals R". MTRR_NEG=force|uc_ram|pat_ram (x64 only; negative
#         controls; suffix -mtrrforce/-mtrrucram/-mtrrpatram, before
#         -mtrrreport): force evaluates the MTRRs under a hypervisor too (QEMU:
#         the BSP's pass, an AP's, left at zero, would refuse "MTRRs
#         disabled"); uc_ram is force plus one UC range over the first
#         in-scope map range at or above 1 MiB in the BSP's and each AP's copy
#         of its ranges (no MSR write); pat_ram reads PAT entry 0 as not WB, so the BSP's PAT
#         check would refuse the first in-scope range (qemu_smoke.py
#         --mtrr-neg, --mtrr-report). MTRR_NEG never in a default or board build.
# PANIC_LINE0=1 (x64; a build-only test image, suffix -panicl0, before -secgc): every PANIC names line 0 of
#         its file (stub/debug.h KRAKEN_PANIC_LINE), so that two trees whose code is the same but
#         whose lines moved build byte-identical images (the line-neutral equivalence build). Never
#         booted for a verdict, never in a default, board or production (GC_MARKER) build.
# SECTION_GC=1 (x64; a build-only test image, suffix -secgc, after -panicl0): every function and
#         global in its own section (-ffunction-sections -fdata-sections) and the link drops the
#         unreferenced ones (/opt:ref, /opt:noicf), so that a commit deleting only code nothing
#         calls builds, with PANIC_LINE0=1, the image of its parent. Never booted for a verdict,
#         never in a default, board or production (GC_MARKER) build.
# IR_SELFTEST=1 (x64 only) builds the interrupt remapping self-test image,
#         into .lake/efi/x64-irremap/: KRAKEN_IR_SELFTEST, which makes the
#         stub forge interrupts from a QEMU edu device before the unit runs
#         (stub/ir_selftest_x64.h), for qemu_smoke.py --ir-test to check.
#         DMAR_NEG=ir_other|other_unit (with IR_SELFTEST=1 or 3; a negative
#         control, -dmarneg-<name>): the stub sees the unit as one of several
#         with interrupt remapping off (ir_other) or as not set up
#         (other_unit), and must refuse: qemu_smoke.py --dmar-neg <name>.
#         DMAR_NEG=no_eim (any image; -dmarneg-no_eim): the stub reads the
#         unit's ECAP.EIM as 0, so an x2APIC hand-over must refuse
#         interrupt remapping.
#         IR_TO_AP=1 (with IR_SELFTEST=1; -irap): the self-test also aims
#         one edu interrupt at the last CPU started (stub/ir_selftest_x64.h);
#         it then re-targets that entry to the BSP and
#         back. IR_TO_AP_NEG=keep_dst (-irapneg): the negative control, the
#         re-target keeps the old destination, must FAIL.
#         IR_LINE_MOVE=1 (with IR_TO_AP=1; -irlmove): then a line on edu's
#         entry moved from the last CPU to CPU 1 by a bind there, with edu's
#         interrupt pending on the last CPU in the move-out
#         (stub/ir_selftest_x64.h).
#         IR_LINE_MOVE_NEG=free_before_drain (-irlmoveneg): the old vector
#         freed before the drain, must FAIL (a stray interrupt).
#         IR_LINE_TORN=1 (with IR_LINE_MOVE=1; -irltorn): then the unit's
#         main thread binds the line with edu's entries cleared in the
#         move-out: refused as torn, the unit ends with slot 11h's fault.
#         IR_LINE_TORN=keep_vector (-irltorn-irltornneg): the torn path keeps
#         the binder's vector, must FAIL the torn row.
#         IR_TABLE_TEST=1 (with IR_SELFTEST=1, not with IR_TO_AP; -irtable):
#         the self-test also runs the remapping table's rows
#         (stub/ir_selftest_x64.h): 300 entries taken and returned, the
#         table filled to one refusal, and an entry returned and taken
#         again by another function, for qemu_smoke.py --ir-table-test.
#         IR_TABLE_TEST=2 (-irtbig): the same rows with 300 more entries
#         asked for at boot (dmar_x64.h, kIrTableBigNeed), so the table is
#         512 entries (IRTA.S 8) and full fills 512 less those present.
#         IR_TABLE_NEG=no_reuse|halt|no_sid (with IR_TABLE_TEST=1;
#         -irtableneg-<name>): the negative controls, each must FAIL:
#         returned entries never taken again, a full table stops the stub,
#         the source-id checks dropped.
#         IR_SELFTEST=3, only with DMAR_ALL_UNITS=1, into
#         .lake/efi/x64-irblock-allunits/: the same self-test with no
#         function handed out, edu under a blocking unit (no context
#         entry, its own remapping entry), for qemu_smoke.py
#         --ir-test-blocking to check.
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
# DMAR_FW_QI_TEST=1 or 2 (x64 only; a test build, never for a board) adds
#         -fwqi<N>: before the stub quiesces a unit it turns the unit's
#         invalidation queue on as a firmware would and leaves one
#         invalidation wait in it, so that the drain of a queue the firmware
#         left on (VT-d 6.5.2: empty, and a wait completed last) runs under
#         QEMU, whose firmware leaves the queue off. 2, the negative control,
#         turns it off again the old way first, so the drain never runs and
#         qemu_smoke.py --fw-qi-test 2 must FAIL (KRAKEN_DMAR_FW_QI_TEST).
#         1 and 2 put the queue in a boot-services data page, as a firmware
#         would; 3 in a page the stub allocated, which the drain must refuse
#         to write (one line, then the queue off without a last wait); 4, the
#         negative control of 3, without that check, so --fw-qi-test 4 FAILs.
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
# The unpark/spawn checks that certified code can never trip (the
#         no-hedge rule): slot 4's slot test (smp_ord_x64.asm
#         SccKabiEntry4), thread_init's fresh-TCB test, spawn's
#         initialised-TCB and stack-top test and alloc_tcb's k and fit
#         tests (thread_x64.cc) are compiled only in the images of the
#         self-tests that try them, UNPARK_SELFTEST and HEDGE_SELFTEST
#         (KRAKEN_UNIT_CHECKS, runtime_x64.h kUnitChecks).
# HEDGE_SELFTEST=1 to 4 (x64 only; a test build) adds
#         -hedgetest<N>: in place of the raw unit, a main thread that calls
#         the routines' slot entries as a raw fixture could: alloc_tcb with
#         k = 2 (1) or a header too big for the slot (2), each of which must
#         end the unit with slot 1's fault; thread_init twice on one TCB (3),
#         whose second call must end it with slot 12's fault; spawn of a heap
#         address, with a wrong stack top, and twice (4), each of which must
#         return -1, then exit 0 (stub/hedge_selftest_x64.cc), for
#         qemu_smoke.py --hedge-test N.
# ALLOC_SELFTEST=1 (x64 only, without DOMAINS or GC_VERIFY; a test build)
#         adds -alloctest: at boot, before the unit runs, the allocation
#         fast path (alloc_fast_x64.asm, SccRtAllocFast) against the C++ SccRtAlloc
#         on the same objects, and its fallbacks with nothing bumped, the
#         slab's limit (the heap budget) among them
#         (stub/alloc_selftest_x64.cc), for qemu_smoke.py --alloc-test.
# DOM_PUB_SELFTEST=1 (x64 only; the DOMAINS marker image: GC_MARKER=1, DOMAINS=1, COLOURS=1; not with
#         DOM_SELFTEST, DOM_RECLAIM, GC_RECLAIM_TEST or GC_VERIFY) adds -dompubtest: the domain publication self-test
#         (stub/dom_pub_selftest_x64.cc) in place of the unit's main thread, for qemu_smoke.py --dom-pub-test.
#         DOM_PUB_NEG=no_reset|reset_after_inexact|late_alloc|exact_always|no_round_b|t2_short|seg_short|
#         no_undo|retest_no_traced (a test build, with DOM_PUB_SELFTEST=1) adds -dompubneg-<name>: each must FAIL
#         its row (stub/debug.h, the DOM_PUB_NEG arms); skip_e2 must make the inexact row read VOID instead.
#         LINE_REC_TEST=1 (with DOM_PUB_SELFTEST=1) adds -linerectest: after the publication rows, the line slots'
#         record word rows ("line rec test: ..."; stub/dom_pub_selftest_x64.cc), on one test line made there.
#         LINE_HEAL_TEST=1 (with LINE_REC_TEST=1 and GC_CLOSURE_CHECK=1) adds -lineheal: in place of those rows, a line
#         handler's heal ("line heal test: ..."): the binder's record (D-h1), a dead one under LINE_REC_NEG=no_sweep
#         (D-h2), a swept one (D-h3), a record word naming no record, the word 0, and two slots outside the bound.
#         LINE_HEAL_CHAIN_NEG=1 (with LINE_HEAL_TEST=1, a test build) adds -lhchainneg: one setup chain link is made
#         unmasked and stored late, from a termination round's handler, so the closure check must PANIC (cause F)
#         (qemu_smoke.py --line-heal-chain-neg).
# DOM_RETURN_TEST=1 (x64 only; the DOMAINS marker image: GC_MARKER=1, DOMAINS=1, COLOURS=1; not with
#         DOM_SELFTEST, DOM_RECLAIM, GC_RECLAIM_TEST, GC_VERIFY or DOM_PUB_SELFTEST) adds -domrettest: the carve return
#         self-test (stub/dom_return_selftest_x64.cc) in place of the unit's main thread, for qemu_smoke.py
#         --dom-ret-test. DOM_RETURN_NEG=return_early|no_reserved_check|inexact_return|alloc_open_ignored|never_return
#         (a test build, with DOM_RETURN_TEST=1) adds -domretneg-<name>: each must FAIL its rows (stub/domain_x64.cc
#         and stub/marker_dom_x64.cc, at the carve return). never_return returns nothing (a leak).
# DOM_FREE=1 (x64 only; the DOMAINS marker image: GC_MARKER=1, DOMAINS=1, COLOURS=1, with the SMP rounds,
#         PHASE_HS=1; not with DOM_RECLAIM) adds -domfree after -domretneg: the record free in the carve return's
#         walk (stub/domain_x64.h, DOM_FREE), whose walk then runs on every generation whose heal set lost no
#         name, EXACT or not. DOM_FREE_NEG=overflow_ignored|no_epoch_check|free_reached (a test build, with
#         DOM_FREE=1) adds -domfreeneg-<name>: the lost-name test (stub/marker_dom_x64.cc, MarkDomReachTag), the
#         epoch test (DomFreeEpochOk) or, with DOM_FREE_VETO=1 only, the walk's reach test (a reached record listed
#         for the veto's scan) dropped. DOM_FREE_TEST=1 (with DOM_FREE=1; not with DOM_SELFTEST, GC_RECLAIM_TEST,
#         GC_VERIFY or DOM_PUB_SELFTEST) adds -domfreetest: the record free self-test
#         (stub/dom_free_selftest_x64.cc) in place of the unit's main thread, for qemu_smoke.py --dom-free-test.
#         DOM_FREE_VETO=1 (with DOM_FREE=1; a test build, refused with a BOARD_* knob as the marker's other test
#         knobs are)
#         adds -domfreeveto: each walk's frees wait for a stop-the-world conservative scan for any word naming them
#         (stub/dom_free_veto_x64.cc); a hit is a PANIC.
# ALLOC_PLACE_COUNT=1 (x64 only, with PHASE_HS=1; a report build) adds -apc:
#         every object counted where it is placed (SccRtAllocFast's hit,
#         alloc_fast_x64.asm, and SccRtAlloc): the objects, the bytes charged for
#         them (the block cursor's move; for a run its charge, not the run's
#         extent) and their source units, printed by PhaseReport as
#         `alloc place: objects N, bytes placed B, units U`, for
#         qemu_smoke.py --alloc-place-count. Objects that scc's --inline-alloc
#         places in the unit's own code are not counted.
# LINE_STOP_TEST=1 or 2 (x64 only, a test build; with RAW_UNIT_LINES=1) adds
#         -linestop<N>: when the unit exits, CPU 1 (an AP;
#         a test thread on it) takes the function line's bind lock as a rebind does,
#         holds it for half a second, swaps in a closure of its own and
#         releases it. The end's stop (LineUnbind) must wait for the release,
#         so the closure after both is {0, 0}: "line stop test: closure after
#         the stop and CPU 1's swap: 0, 0: ok". 2, a negative control, stops
#         the line with a bare swap that does not take the lock: CPU 1's
#         later swap survives and the line says BAD. For kmsi_test.sh
#         (linestop, neg-linestop_bare).
# END_HOLD_TEST=1 or 2 (x64 only, a test build) adds -endhold<N>: when the
#         unit exits, the stub takes the IOMMU's lock in the unit's thread
#         and sends this CPU a vector whose handler aborts (code 1), so the
#         unit ends at interrupt time with its own CPU holding the lock
#         (KRAKEN_END_HOLD_TEST, devmem_x64.cc DevMemEndHoldTest). 1: the
#         end's stop says "IRTEs not cleared (IOMMU lock held here)" for each
#         handed-out function; 2, a negative control, leaves out that check,
#         so the end waits for the lock forever. For qemu_smoke.py
#         --end-hold-test N (with --nic, for a handed-out function).
#         3: when the unit exits, CPU 1 (an AP; a test thread on it) takes
#         the lock and holds it across the unit's end; the end must wait for
#         it, say so ("end hold test: the end found the IOMMU's lock held by
#         CPU 1 and took it after its release: ok") and take the IOMMU step;
#         4, a negative control, takes any hold for the end's own CPU's, so
#         its stop says "IRTEs not cleared (IOMMU lock held here)" and the
#         run fails. 3 and 4 need 2 CPUs or more (CPU 1
#         runs its side on a test thread homed there, TestThreadOn).
# COLOURS=1 (x64 only; default 0) adds -colours: reference colours from
#         birth (KRAKEN_COLOURS, stub/runtime_x64.h): every thread starts
#         with the initial bad mask (windows_x64.h, kInitialBadMask), a new
#         heap object and every ThreadId carry the good colour, the full slot
#         entries strip the colour of the arguments their slot lists as heap
#         references and fault on a coloured device address, and the kernel's
#         heap readers strip before they compare. Without it
#         every image is the same as before.
#         With COLOURS=1, its test builds (each suffix after -colours):
#         COLOUR_NEG=alloc0 (-colourneg1; with GC_VERIFY) leaves slot 0's
#         result uncoloured: GC_VERIFY's colour1 check must count it bad.
#         COLOUR_NEG=handle (-colourneg2; with GC_VERIFY and DOMAINS) hands
#         colour1, once each, the root domain's handle bare and with two colour
#         bits: a handle must carry exactly one, so colour1 must count both bad.
#         COLOUR_NEG=alloc_bad (-colourneg3; no GC_VERIFY needed) ORs colour 2,
#         a bad colour, into scc_rt_alloc's result: a compiled unit's
#         loaded-value barrier (scc --gc lvb --host raw) must take its heal
#         stub, and slot 38 faults with no cycle published.
#         With GC_VERIFY, the phase checks (stub/colours_x64.cc) run too:
#         every dispatch's thread has the phase's colour, every collection
#         counts live threads against it, and every idle wait's fs base is
#         unchanged. BD5_NEG=stale (-bd5neg1; with GC_VERIFY) gives one
#         thread a third colour, so dispatch must PANIC; IDLE_NEG=fs
#         (-idleneg1; with GC_VERIFY) moves fs once while idle, so the idle
#         check must PANIC. PHASE_THREAD_NEG (-phtneg-NAME; with GC_VERIFY,
#         the marker and PHASE_HS=1, not with PHASE_COLOURS or a BOARD_
#         image), each must fail the phase line: running_mask (the collecting
#         thread carries another generation's mask during the second count:
#         that line's bad is 1) and old_rule (the mask is judged for every
#         dispatched thread, the lagging ones too).
#         KABI_COLOUR_SELFTEST=1, 2 or 3 (-kcolourtest<N>) runs the entry
#         self-test (stub/colour_selftest_x64.cc) as the unit's main thread
#         (3 unmaps through slot 16 with a coloured reference: with
#         RAW_UNIT_START=virtio-net, whose function is its device);
#         KABI_COLOUR_NEG=2, 12, 13 or 16 (-kcolourneg<N>, with it; 16 with
#         KABI_COLOUR_SELFTEST=3) keeps that slot's colour at its entry. IRM_NEG=gcmark_scan (-irmneg1; with
#         GC_VERIFY) leaves the colour on in GC_VERIFY's conservative scan,
#         whose base test must PANIC (KRAKEN_IRM_CHECK).
#         TID_TEST=1 (-tidt; with PHASE_HS=1) prints "tid test: generation G
#         good C" at each scc_rt_alloc_tcb (stub/thread_x64.cc), for
#         qemu_smoke.py --tid-test. TID_NEG=unwritten (-tidneg1; a test build)
#         leaves the id word (SccTcb::tid, what `current` reads) unwritten:
#         ThreadMaskSet sets the bad mask only, so `current` reads 0 while
#         main's rdi and alloc_tcb's result are still the ThreadId.
#         Every COLOURS=1 image without DOMAINS also has slot 38's heal leaf
#         (stub/heal_x64.cc, its non-DOMAINS branch), reached only by
#         HEAL_SELFTEST=1 (-healtest; HEAL_FAULT and HEAL_NEG below).
# LVB_RAW_TEST=1 (x64 only, a test build; default 0) adds -lvbrawtest: the kernel also accepts a
#         raw unit whose routine table carries the test magic "SCCKABT1" (scc --gc lvb --host raw
#         --lvb-raw-test, a test unit; stub/runtime_x64.h, KRAKEN_LVB_RAW_TEST). Every other kernel
#         refuses such a unit as one with no routine table. Every kernel accepts a product unit's
#         "SCCKABV1" (scc --gc lvb --host raw; runtime_x64.h at the end).
# FRAME_SELFTEST=1 (x64 only, a test build) adds -frametest: the 2 MiB
#         frame allocator's self-test (frame_alloc_x64.h, KRAKEN_FRAME_SELFTEST:
#         alloc/free, refusals, a multi-CPU race, the reserve edge, coverage
#         and one owner per byte), for qemu_smoke.py --frame-test.
#         FRAME_SELFTEST=2 (-frametest2) is its negative control (plain
#         test-then-write with a widened window; --frame-test 2 expects the
#         race checks to fail). FRAME_SELFTEST=3 (-frametest3): the refusals
#         step's second take finds no free frame; the self-test must say "frame
#         self-test: no free frame" and fail, with no PANIC (--frame-test 3).
# HEAP_SELFTEST=1 (x64 only, a test build) adds -heaptest: the binman heap's
#         self-test (heap_selftest_x64.cc: a hash of S's page-table entries at setup,
#         after WakeupAPs and at the unit's end; the region table; the map
#         checks), for qemu_smoke.py --heap-test. HEAP_NEG=heap_remap
#         (-heapneg-heap_remap) remaps S's first page after setup: it must FAIL.
#         HEAP_NEG=budget_no_backout (-heapneg-budget_no_backout): the heap
#         budget's refill (heap_budget_x64.cc) neither tests the room nor backs
#         out: the self-test's storm must FAIL exactly its never-late line.
#         HEAP_BUDGET_ROUNDS=0 (-hbr0): no optimistic rounds, every refill
#         is served from the budget's queue and asks for exactly need
#         (counted contended): the queue's row.
#         HEAP_NEG=budget_no_fifo (-heapneg-budget_no_fifo): an optimistic
#         refill goes ahead of a non-empty queue: the storm must FAIL exactly
#         its no-overtake line. HEAP_NEG=budget_odd_queue (with
#         HEAP_BUDGET_ROUNDS=0): a refill queues with its sequence word odd:
#         the queue's PANIC must end the run.
#         HEAP_BUDGET_MIX=1 (-hbmix; a test build): the odd CPUs queue at
#         once while the even CPUs keep their optimistic rounds behind the
#         queue; the budget line adds "mixed: raced N" (heap_budget_x64.h).
#         HEAP_RUN_STORM=1 (-hrs): the storm also makes every 8th object a
#         run of two or three groups (run claims that meet a held group roll
#         back, heap_x64.cc Release): the run-storm row (with BLOCK_KB=512).
#         HEAP_RELEASE_WAIT=1 (-hrw, with HEAP_RUN_STORM=1): a wait between
#         the rollback's tail and its first byte (heap_x64.cc ReleaseWait):
#         the run storm must still pass.
#         HEAP_MAXRUN=1 (-hmr): no stress or storm; every CPU makes one
#         object, then the placement row (heap_selftest_x64.cc MaxRunRow):
#         the packed blocks, the one free stretch, a run of the budget's
#         whole room at S's high end (qemu_smoke --heap-maxrun).
#         HEAP_MAXRUN=2 (-hmf): the fill row instead: runs of a group each
#         until the budget refuses one, not S (qemu_smoke --heap-fill).
#         HEAP_NEG=release_head_first (-heapneg-release_head_first, with
#         HEAP_RUN_STORM=1 and BLOCK_KB > 256): a rollback frees a group's
#         first byte before its tail, with the same wait between: the run
#         storm must PANIC "heap: a group's later region was not in its first
#         region's state".
#         HEAP_RELEASE_SELFTEST=1 (-hrel; HEAP_SELFTEST=1 alone, no GC_VERIFY,
#         DOMAINS, COLOURS, GC_MARKER_TEST, GC_DUMP or LVB_RAW_TEST: no
#         heap reader beside a release): the known-dead release rows instead of the stress and
#         storm (heap_selftest_x64.cc ReleaseRow; qemu_smoke --heap-release):
#         fills whose objects are never kept, their groups given back by
#         HeapReclaimGroup and credited, then filled again. HEAP_NEG=
#         credit_twice (with it): a second credit of one group must PANIC.
#         (The reclaim's tail-first order is the rollback's Release, which
#         the run storm's release_head_first NEG covers.)
#         HEAP_DIRTY_CHECK=1 (-hdz; with HEAP_RELEASE_SELFTEST=1, HEAP_NEG none
#         or a dirty-path one): every object of the fills checked zero in every word and
#         written whole, the dirty-path counters and their sums (qemu_smoke
#         --heap-dirty-check). Dirty-path NEGs (with it; each must fail the
#         whole-object zero check): HEAP_NEG=skip_zero_block, skip_zero_run,
#         zero_first_page, dirty_as_zeroed.
#         HEAP_TAKE_WAIT=1 (-htw) and HEAP_SAME_HINT=1 (-hsh) (with
#         HEAP_SELFTEST=1, no HEAP_RELEASE_SELFTEST or HEAP_MAXRUN): a wait
#         between Take's read and its CAS, every CPU's search from group 0;
#         the self-test then needs Take's CAS lost at least once (-htw).
#         HEAP_NEG=take_store_not_cas (with both): Take's CAS a plain store;
#         two CPUs take one group (a PANIC or a failed stress line).
#         HEAP_NEG=cpu_oob / cpu_other (with HEAP_SELFTEST=1 alone;
#         cpu_other at smp >= 2): a block call naming CPU kMaxCpus / the
#         next CPU must PANIC.
#         HEAP_RACE=1 (-hrace; HEAP_SELFTEST=1 alone, smp >= 3): the release
#         race row instead of the stress and the storm (heap_selftest_x64.cc
#         RaceRow; qemu_smoke --heap-race): a group released behind a block's
#         and a run's search, with S's only other free group taken in the
#         search; each search must find it by running again (heap_x64.cc,
#         gRel.begun and gRel.ended). HEAP_NEG=release_count_after_cas (with
#         it): Release counts itself only after its first byte is free and
#         the search has returned; both arms must fail their placed line.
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
# R37_NEG=forged_owner (x64, with DOMAINS=1 and DEVMEM_SELFTEST=1; a test
#         build) adds -r37neg: the lend self-test forges a buffer's owner index
#         to 255 and lends it through the full routine; the boot must end in
#         the PANIC "lend record: owner index past the device table".
# DOMAINS_K6=1 (x64, with DOMAINS=1; DOMAINS K6a) adds -k6: device owner,
#         grantor, generation and state (devmem_x64.h, KRAKEN_DOMAINS_K6),
#         the owner == HOME compare in the device routines and their leaves,
#         the generation compare in take_back, and DevMemTeardown/DevMemReturn
#         (no caller but the self-test yet). Without it every object is unchanged.
#         With DEVMEM_SELFTEST=1 the K6 self-test runs after DomainInit.
# DOMAINS_OPASS=1 (x64, with DOMAINS_K6=1) adds -opass: the pass states of a
#         lendable buffer (devmem_x64.h: Passed, Held and the returned bit in
#         a widened state field, the pass record below the cells), refused by
#         every lend and map path, and routine-table slots 39-48 (count 49;
#         a 39-slot domain unit is accepted too and filled only to its
#         count): the pass routines in 39-46, a kill's sweep of the buffers
#         its subtree held or was passed, and the return's lapses; and the
#         lend-mode split: ln_new and take_back (19, 22) for enforced devices
#         and buffers, ln_new_v and take_back_v (47, 48) for vouched ones,
#         each refusing the other mode with a unit fault (slot 22 is
#         take_back's full entry, the take_back leaf is 48's). A unit built
#         for a vouched device's slots 19 and 22 needs moving to 47 and 48
#         before it runs on such an image. Without it no object changes. With
#         DEVMEM_SELFTEST=1 the K6 self-test checks both tables, the
#         refusals, the routines, the kills and the return (qemu_smoke.py
#         --k6 -k6-opass).
# DOM_RECLAIM=1 (with DOMAINS_OPASS=1) adds -reclaim after -opass: the record
#         free of collection as a mechanism (domain_x64.h, DomRecordReclaim:
#         DEAD and unlinked records only, every word zeroed, a PANIC
#         if a pass or a device still names the record). No production code
#         calls it. With DEVMEM_SELFTEST=1 the K6 self-test reclaims the
#         killed holder of its kill test (qemu_smoke.py --k6 -k6-opass-reclaim).
# DOM_RECLAIM_END=alive|dying|early|linked|given|device|charged|charged_t2|charged_res (a test build, with
#         DOM_RECLAIM=1 and DEVMEM_SELFTEST=1) adds -reclaimend-<name>: the reclaim test
#         ends with one reclaim that must PANIC (an ALIVE record, a DYING one,
#         an unlinked DEAD one before any cycle began, a DEAD one still on its
#         creator's list, an unlinked DEAD one a give-link still targets, one
#         a device's owner word names, one a stack charge word still names: a pool
#         range's, or with charged_t2 the reclaiming thread's TCB tier-2 word);
#         "devmem k6: END record reclaim returned: FAIL" if it returns.
#         charged_res is not such an end: a free tier-2 reservation's word made to name the
#         holder (with its bytes charged) before the holder's reclaim, which frees it first
#         (StackFreeRec), so the reclaim rows run as without it; with STACKB_NEG=no_free_drain
#         that reclaim must PANIC ("a stack charge word still names the record").
# PASS_SWEEP_RACE=1 (a test build, with DOMAINS_OPASS=1 and DEVMEM_SELFTEST=1;
#         needs 2 CPUs or more) adds -sweeprace: the K6 self-test's kill
#         sweep loses its swap on one buffer twice, through the pass probes:
#         to an owner's unpass and a second pass_n on another CPU (rounds
#         1-3), or to calls of the killed consumer already running (rounds
#         4 and 5); "devmem k6: sweep race N: ...: ok" for N = 1 to 5
#         (qemu_smoke.py --k6 -k6-opass-sweeprace).
# PASS_SKIP_AUDIT=1 (a test build, with DOMAINS_OPASS=1) adds -skipaudit:
#         the kill's sweep and DevMemPassNames walk a device's buffers even
#         where the entries and the orphan count let them skip it, and PANIC
#         on a pass state into the subtree (or naming the record) that the
#         skip would have passed over while no credit of it is held; an
#         exit whose credit misses its entry PANICs at an orphan count of 0.
#         (The design refuses it without INLINE_PASS, which does not exist
#         yet; until then it audits the call path.)
# K6_NEG=no_bump|no_leaf_gen|no_owner_check|owner_first|bme_on|keep_vouched|
#         atc_allow (a test build, with DOMAINS_K6=1 and DEVMEM_SELFTEST=1) adds
#         -k6neg-<name>: the negative controls of the K6 self-test (the return
#         does not bump; the take_back leaf skips the generation; no owner
#         compare; the return publishes the owner first; teardown leaves bus
#         mastering on; the return keeps the vouched mappings, t3 with
#         D2_SELFTEST=1; the admission check refuses nothing; teardown skips the
#         IRTE clear, or the MSI-X mask, both with D2_SELFTEST=1), each of which the
#         self-test (or its K6_END step, or the TORN assert) must catch.
#         With D2_SELFTEST=1 the K6 self-test also runs t1 and t3 on the
#         second function B (DMA after teardown and after the return).
#         K6b: kill step 2 tears down the killed subtree's devices and the
#         kill returns them after DEAD (domain_x64.h, "K6b"); the self-test's
#         t7/t8/t10 kill C2 with an overlapping kill of its parent. Negatives:
#         stale_target (the return's target chosen at teardown: t7 must FAIL)
#         and tt_nonzero (a context entry written with TT = 01b: the boot must
#         PANIC "translation type != 00b (F1)"). K6b c2: no_park (a doomed
#         caller at the owner gate is not parked: the DOM_SELFTEST=3 pk1 victim
#         ends the unit at the TORN gate) and forced_tearer (with
#         DEVMEM_SELFTEST=0: a tearer forced at boot, the kill's return must
#         PANIC "K6: a production device return before (f)"). K6b c2c:
#         forced_holder (with DEBUG_ASSERT=1: A's line bind lock left held
#         before t7's kill: its LineUnbind must PANIC "the bind lock held
#         for 1 s").
# K6_PROD_RETURN=0|1 (with DOMAINS_K6=1; default 0) adds -k6prodret with 1:
#         a production (non-self-test) device return is allowed. 0 until the
#         fault narrowing (f) lands (the kill path's device rule): the kill's
#         return PANICs if it ever finds a device to return.
# LEAF_RACE_TEST=0|1 (x64; a test build, with DOMAINS_K6=1, DOMAINS_OPASS=1,
#         DEVMEM_SELFTEST=1, LEND_MODE=vouched, K6_PROD_RETURN=1, DOM_SELFTEST=0 and
#         UNIT_PERMS=1; default 0) adds -leafrace with 1: DOMAINS I-TB C3's LEAF_RACE_TEST, the
#         (f) entry gate (DOMAINS.md (f) item 4). Leaf 48 gets a hold between its
#         generation test and its store (devmem_x64.h, KRAKEN_LEAF_RACE_HOOK), and
#         stub/leafrace_selftest_x64.cc runs in place of the unit's main thread:
#         case P (a unit thread, kernel_code 0, HOME the owner, held in leaf 48
#         on CPU 1 while the main thread kills its domain) must pass with kill
#         step 3's wait at least the 50 ms hold; case N (a self-test thread whose
#         HOME is not the owner, held while the device is returned and lent
#         again) must show the race ("q is Lent" overwritten). Needs 4 CPUs.
# K6_END=stale_leaf|stale_full|wrap_stale|foreign_owner (a test build, with
#         DOMAINS_K6=1 and DEVMEM_SELFTEST=1) adds -k6end-<name>: after the K6
#         self-test, one step whose expected outcome ends the boot in a unit
#         fault (a stale token through the take_back leaf or full entry, a
#         0xFFFF token after the wrap, a lend by a HOME that is not the
#         device's owner; K6b line_foreign: a rebind of the device's line by
#         a HOME that is not its owner, slot 17; K6b c2 torn_alive: a call on
#         a TORN device by its owner's HOME while that HOME is ALIVE, which
#         stays the TORN unit fault, never a park; K6b c2c commit_ln and
#         commit_create: the owner changes between the gate and the commit
#         of ln_try (slot 18) or create (slot 14), which must end the unit
#         "at the commit"; quarantine: a device marked not answering is
#         torn down and returned, a grant of it is refused, and ln_try on it
#         by its owner's HOME ends the unit "quarantined" (slot 18); with
#         DOMAINS_OPASS=1, lend_passed, lend_returned,
#         tb_held, qd_tb22, qd_ln19 and qd_tbv_enf: lend's leaf on a Passed
#         buffer (vouched), lend's full entry on a handed-back one
#         (enforced), take_back on a Held one (enforced), slot 22 on a
#         vouched lent buffer, slot 19 for a vouched device and slot 48 on
#         an enforced lent buffer); "k6: END ... returned: FAIL"
#         if it does not.
# STAT_NEG=1 (x64 only, a test build) adds -statneg: the page and frame
#         count readers sum CPU 0's per-CPU block only (KRAKEN_STAT_NEG=1),
#         the negative control of the per-CPU counts: with PAGE_SELFTEST=1 or
#         FRAME_SELFTEST=1 on 2 CPUs or more the multi-CPU steps must FAIL.
# CARVE_NEG=1 (x64 only, a test build) adds -carveneg: the boot carve
#         (stub_x64.cc, BootCarvePages) takes no frame, so the bump serves
#         every per-CPU request; the boot line "carve: … requests the bump
#         served N (no frame: the bump instead)" must say so (N > 0).
# FRAME_PERM_NEG=1 (x64 only, a test build) adds -permneg: after the boot carve's
#         line, a stray free of its first frame (taken by FrameAllocPermanent),
#         which must be refused: the line "carve: a free of a carve frame: refused".
#         FRAME_PERM_NEG=2 adds -permneg2: after the same line, a stray free of the
#         frame under every 2 MiB page of S (the heap, heap_x64.cc), each of which
#         must be refused: the line "heap: a free of every S frame: refused N of N".
#         FRAME_PERM_NEG=3 adds -permneg3: the same probe, with frames held back
#         right before the heap's setup so that S takes two pages from the bump
#         and the rest from frames (then given back); both counts must be above 0.
# HEAP_TIME=1 (x64 only, a test build) adds -heaptime: the TSC around the heap's
#         setup (S's pages taken, zeroed and mapped), printed after it as
#         "heapz: S <MiB> MiB zeroed and mapped in <us> us (...) PASS|FAIL" and
#         "KRAKEN HEAPZ SUMMARY: ..." (the same fields), held 2 s; PASS: no bump
#         page, nothing refused, a calibrated TSC. qemu_smoke --heap-time.
# DEBUG_ASSERT=1 (x64 only, a test build; default 0) adds -dbgassert: the
#         kernel assertions that carry their own machinery (deadlines,
#         counters, floors) are compiled in (KRAKEN_DEBUG_ASSERT=1); in
#         production they are plain spins or waits. LineUnbind: the bind lock
#         held for 1 s (and 2^24 failed attempts) PANICs.
# STACK_NEG=no_zero (x64 only, a test build) adds -nozero: a stack range
#         handed out again is not zeroed (KRAKEN_STACK_NO_ZERO=1), the stack
#         pool self-test's negative control: its canary must survive, the
#         boot goes on, and qemu_smoke.py --stack-neg expects the line
#         "stack pool self-test: reused range zeroed NO, failures 1".
# STACK_NEG=no_mem (x64 only, a test build) adds -nomem: every stack pool take
#         fails (KRAKEN_STACK_NO_MEM=1), as when no frame is left; the self-test
#         must say "no memory for the test ranges" and the boot must stop at
#         its PANIC, with no write through a range it did not get (qemu_smoke.py
#         --stack-neg-nomem).
# STACK_NEG=table_refuse (x64 only, a test build) adds -tablerefuse: every
#         page of the stack pool's per-granule tables past each table's first
#         is refused (KRAKEN_STACK_TABLE_REFUSE=1, stack_x64.cc), so a unit that
#         keeps more than 4096 first stacks live must end with abort 3, never a
#         PANIC (qemu_smoke.py --table-refuse --unit-end abort:3). Not with
#         DOMAINS=1, whose charge-word tables reach their second page sooner.
# STACK_NEG=window_one (x64 only, a test build) adds -windowone: the stack
#         window is one PML4 entry whatever the pool's size
#         (KRAKEN_STACK_WINDOW_ONE=1), so its line reads entries 1,
#         reservations 1fff, and a unit holding more tier-2 stacks than that
#         must end with abort 3, cause stack.window_full, never a PANIC.
# STACK_NEG=bump_tables (x64 only, a test build) adds -bumptables: the stack
#         window's page tables come from the boot bump, as before the page
#         allocator served them, refused at the bump's kernel floor
#         (KRAKEN_STACK_BUMP_TABLES=1, x64_mmu.cc); the rest of the unit-window
#         tables stay on the page allocator. A unit holding more live tier-2
#         stacks than the bump's tables allow must end with abort 3.
# STACK_NEG=res_table_refuse (x64 only, a test build) adds -restablerefuse:
#         the reservation ring's pages past its first 1024 entries are refused
#         (KRAKEN_STACK_RES_TABLE_REFUSE=1), so the take that would make the
#         1025th reservation is refused: abort 3, cause stack.res_table,
#         made 400. Not with DOMAINS=1.
# STACK_NEG=no_cas (with THREAD_SELFTEST=4) adds -nocas: a class-0 range's
#         release claims it by a plain test and store, and two releases of
#         one range wait for each other between them (KRAKEN_STACK_CACHE_NEG=1,
#         stack_x64.cc), so the self-test's double-release check must FAIL
#         (qemu_smoke.py --thread-test 4 --stack-cache-neg no_cas).
# STACK_NEG=no_zero_cached (x64 only, a test build) adds -nozerocached: a
#         class-0 range handed out again from a CPU's cache is not zeroed
#         (KRAKEN_STACK_CACHE_NEG=2); the pool's self-test must find its canary,
#         say "reused range zeroed NO, failures 1" (THREAD_SELFTEST=4: its two
#         other checks yes) and boot on (qemu_smoke.py --stack-cache-neg).
# STACK_LOCK_TEST=1|2 (x64 only, a test build) adds -slt1|-slt2: the stack
#         pool lock's tests (stub/stack_x64.cc, end). 1: at boot after the
#         pool's self-test, per class the reused range's zeroing and 64
#         take/release pairs on one CPU with no lock entry, and a class-1
#         double release refused; with TLB_SELFTEST=2 also the probe's "T4" (a
#         merge after a take's hint) and "T5" (a trim after it: one re-hint).
#         2: the twin, the unit's main thread (not with TLB_SELFTEST or
#         THREAD_SELFTEST >= 2): per class 1-3, 4096 takes and releases on
#         different CPUs, then 4096 takes on CPU 1 released on CPU 2, with
#         the lock entries they took
#         (qemu_smoke.py --stack-lock-test 1|2). Not with DOMAINS=1. STACK_LOCK_NEG=uncached
#         (-slneg-uncached; classes 1-3 take the lock each time) or no_rehint
#         (-slneg-no_rehint; with 1: a take never re-hints) goes with it.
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
#         self-test (the margin at a tier-2 thread's stack limit, grow's commits,
#         2000 spawn/exit cycles returning every stack), for qemu_smoke.py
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
# PHASE_HS=1 (x64 only, a test build; with DRIVE_POLICY=always, COLOURS=0
#         and DOMAINS=0) adds -phase: the phase handshake's first slice
#         (stub/phase_x64.h, KRAKEN_PHASE_HS): a generation word, each CPU's
#         acknowledgement of it and each thread's (the ckpt word), and the
#         flip at dispatch (the CPU acknowledges first, then the thread).
#         PhaseFlip() publishes the next generation and runs the round
#         (CpuRound) in which every CPU acknowledges it and arms its running
#         unit thread, then waits (bounded) until each armed thread is
#         resolved at its switch-out: checkpointed at a safe point (a drive's
#         stop, a yield, a park), or counted mid-block or exited; then the
#         generation is complete. The checkpoint is the word alone (colourless,
#         no root walk); default off, a test build.
#         PHASE_SELFTEST=1 adds -phasetest: a kernel thread beside the unit flips
#         PHASE_FLIPS times (default 64; -phfN otherwise) PHASE_FLIP_US apart
#         (default 1000; -phusN otherwise) and the unit's end prints "phase:"
#         lines, for qemu_smoke.py --phase.
#         PHASE_FLIPPER_CPU=N (1-15, with PHASE_SELFTEST=1; adds -phfcpuN; a test
#         build): a test thread on CPU N queues the flipper there (SmpTestJobsStart),
#         so a unit thread on the boot CPU takes each round by IPI. The report adds
#         "phase: flipper on CPU N, flips made on CPUs mask M, the unit's end on CPU
#         K", for qemu_smoke.py --phase-flipper-cpu N. --smp must exceed N.
#         PhaseFlip's wait has no clock bound: a CPU armed or pending may take
#         k = 8 slices of progress per thread queued at the round, plus joins,
#         plus E-2's 50 (stub/phase_x64.cc, PhaseProgressOver); the report adds
#         a "phase: progress bound" line. The handshake's test arms that are gone (in-cycle,
#         PHASE_QUEUED=eager, PHASE_SCALE, PHASE_SPIN_TEST, PHASE_C3A_TEST, PHASE_ROUND_DELAY_US,
#         PHASE_RESIDUE_FIRST and PHASE_RF_*, PHASE_NEG) are refused by name.
#         PHASE_COLOURS=1 (with PHASE_SELFTEST=1, DRIVE_POLICY=always,
#         COLOURS=1 and HEAL_DRILL=1; no DOMAINS; adds -phcol and stub/phase_colour_x64.cc):
#         the colour drill. Each flip first gives the phase word the new
#         generation's colour (PhasePublish, the heal cycle HEAL_DRILL opened stays
#         open), a thread's bad mask follows its generation at its dispatch, and
#         kernel mutator threads take slot 38 on every load their mask calls bad;
#         each CPU's objects come from its own block (a group of S), and the
#         cycle's heap range is S's mapped part, so it covers every CPU's. "phase colours:" lines, for qemu_smoke.py
#         --phase-colours. PHASE_COLOURS_NEG (adds -phcolneg-NAME), each must fail:
#         colour_end (the first flip ends the heal cycle: a heal faults),
#         no_mask_flip (the dispatch leaves the mask: a PANIC), narrow_range (the
#         cycle covers S's first group only: a heal on another CPU's object faults), skip_running (with GC_VERIFY: nothing is armed, so a collection finds the running unit thread behind its CPU: "gcverify: c4 FAIL"), ack_late (with GC_VERIFY: one dispatch is taken back two flips behind: "phase colours: c4: a dispatch more than one flip behind the phase"), mask_gen (with GC_VERIFY: one dispatch gets its next generation's mask: "phase colours: c4: a thread's colour is not its generation's").
#         HEAL_NEG=fs_colour goes with it too (adds -healneg2): the leaf's colour
#         from the thread's mask, so a mutator's check PANICs.
# THREAD_NEG=skip_r12 (x64 only; with THREAD_SELFTEST=2) adds -negr12: the
#         switch back into a thread blocked in park does not restore r12
#         (KRAKEN_THREAD_NEG=1), the self-test's negative control, which
#         must fail. THREAD_NEG=no_commit (with THREAD_SELFTEST=4) adds
#         -nocommit: scc_rt_grow lowers a tier-2 thread's stack limit
#         without committing the pages (KRAKEN_THREAD_NEG=2), so the
#         thread's first store below them must end the unit with a trap
#         line (qemu_smoke.py --thread-test 4 --thread-neg), not hang.
#         THREAD_NEG=leak_stack and lose_range (with THREAD_SELFTEST=4) add
#         -leakstack / -loserange: one exiting thread's stack is never
#         released (KRAKEN_THREAD_NEG=11), or one released pool range never
#         reaches its free list (12), so the self-test's stack check must
#         FAIL (qemu_smoke.py --thread-test 4 --thread-neg leak_stack|lose_range).
#         THREAD_NEG=lose_res (with THREAD_SELFTEST=4) adds -loseres: one
#         reservation is never given back (KRAKEN_THREAD_NEG=13), and the
#         same check must FAIL (--thread-neg lose_res).
#         THREAD_NEG=no_end_wait (with THREAD_SELFTEST=4) adds -noendwait: the
#         self-test takes its end sample without waiting for every exit to
#         give its stack back, and the last thread holds its stack until then
#         (KRAKEN_THREAD_NEG=14); the same check must FAIL (--thread-neg no_end_wait).
#         THREAD_NEG=slow_exit (with THREAD_SELFTEST=4) adds -slowexit: the last
#         thread gives its stack back only after that wait has yielded 100 times
#         (KRAKEN_THREAD_NEG=15); every check must pass (--thread-neg slow_exit).
#         THREAD_NEG=keep_no_zero, keep_unmap or keep_miscount (with
#         THREAD_SELFTEST=4) adds -keepnozero, -keepunmap or
#         -keepmiscount (KRAKEN_THREAD_NEG=16, 17, 18): held stack pages taken
#         without zeroing, a released reservation unmapped, a release counted
#         one page short; the kept-reservation check, and only it, must FAIL.
#         THREAD_NEG=cap_no_check, cap_fail_keep and cap_count_tier1 (21-23)
#         are gone with the held-stack cap and refused by name.
#         THREAD_NEG=reserve_cap (with THREAD_SELFTEST=4) adds -reservecap:
#         scc_rt_thread_reserve takes the `threads` abort past 1023 spawns, as
#         before bare metal's cap was lifted (KRAKEN_THREAD_NEG=24); the 2000
#         spawns must end the unit with abort 5 (--thread-neg reserve_cap).
#         THREAD_NEG=bump_floor (with THREAD_SELFTEST=4) adds -bumpfloor: the
#         slot window's requests may take 4 table pages in all from their first
#         on (UnitTablesTake, x64_mmu.cc; KRAKEN_THREAD_NEG=25), so the 2000
#         spawns run the slot window's tables into the refusal and must end the
#         unit with abort 5, never a PANIC (--thread-neg bump_floor).
#         THREAD_NEG=bump_floor_stack (with THREAD_SELFTEST=4) adds
#         -bumpfloorstack: from the second tier-2 commit on, a stack window
#         request that needs a table page is refused (KRAKEN_THREAD_NEG=26), so
#         the kept-reservation check's commits in fresh reservations are refused
#         their page tables: that check, and only it, must FAIL, never a PANIC
#         (--thread-neg bump_floor_stack).
#         THREAD_NEG=no_preempt (with THREAD_SELFTEST=5) adds -nopreempt:
#         the preemption check never preempts (KRAKEN_THREAD_NEG=3), so the
#         self-test's spinner keeps the CPU and the run must not pass
#         (qemu_smoke.py --thread-test 5 --thread-neg expects no pass line).
#         THREAD_NEG=charge_4x / charge_2x (with THREAD_SELFTEST=5) add
#         -charge4x / -charge2x: the run queue charges one worker of check
#         (2) four / two times its service (KRAKEN_RQ_MUTANT=9 / 10), so
#         check (2) must fail.
#         THREAD_NEG=alloc_blk_skip (with ALARM_SELFTEST=1) adds -allocblkskip:
#         Resume stores 0 in place of the CPU's AllocBlock in SccTcb::alloc_blk
#         (KRAKEN_THREAD_NEG=29), so the alarm self-test's n1 check must FAIL.
#         THREAD_NEG=spawn_no_slice (with THREAD_SELFTEST=5) adds
#         -spawnnoslice: KernelSpawn arms no slice (KRAKEN_THREAD_NEG=27), so
#         check (0), and only it, must fail (--thread-neg spawn_no_slice).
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
#         TIMER_TEST_SLACK=S (2 to 100; default 0, with TIMER_SELFTEST=3)
#         adds -tslackS: its two upper bounds on a park's length become S
#         bounds (0: the shortest park within 1.25 bounds, a re-park on a
#         left permit within half of one), for hosts whose stalls stretch
#         a park as measured (QEMU under TCG, loaded); the lower bounds and
#         the counts are unchanged (--timer-test 3 --timer-slack S).
#         PARK_TEST_NEG=w_doubled|block_with_permit (with TIMER_SELFTEST=3)
#         adds -ptnegwd / -ptnegbp: its negative controls, each of which
#         must fail at any host load: the test's bound twice the runtime's
#         (every park reads early), or park blocking although the self-test's
#         main thread holds its permit (the left re-park's block count is
#         not 0) (--timer-test 3 --park-test-neg NAME).
# ALARM_SELFTEST=1 (x64 only, a test build) adds -alarmtest: the per-thread
#         alarm's self-test (TIMER K1/K2, stub/alarm_selftest_x64.cc) runs
#         as the unit's main thread instead of the raw unit: never early,
#         replace, the elapsed count, re-arm at expiry, exit (and with
#         DOMAINS a kill) while armed, idle, who may arm, home_core; and
#         each AP too. For qemu_smoke.py --alarm-test. Not with
#         another test that replaces main (THREAD_SELFTEST >= 2,
#         LINE_SELFTEST, TIMER_SELFTEST, DOM_SELFTEST 3-6), nor with
#         PARK_TEST_TICKS or PARK_BOUND_US (a bound would end its parks).
#         It sets KRAKEN_ALARM_SLOTS, which provides slots 49-54 (else
#         absent: runtime_x64.cc).
#         ALARM_NEG=early_by_1|rearm_round_up|no_reap_unlink|any_thread|any_domain|pin_ignored
#         (-alarmneg1..6, KRAKEN_ALARM_NEG): one tick short, the elapsed
#         time rounded up, no unlink at exit/reap, the may-arm test dropped,
#         the timer-domain test dropped (any_domain needs DOMAINS), spawn
#         placement ignoring the spawn pin (pin_ignored);
#         each must FAIL its check (--alarm-test --alarm-neg NAME).
#         ALARM_TEST_CAP=1 (-alarmcap, KRAKEN_ALARM_TEST_CAP) lowers rearm's
#         cap on one return from 2^32 us to 1000 us, for the saturation
#         check k10 (--alarm-test --alarm-cap) and the timer library's
#         (sat) (--timer-test 4 --alarm-cap); only with ALARM_SELFTEST=1 or
#         TIMER_SELFTEST=4.
# TIMER_LINE_US=P (x64; default 0, off) makes a timer line at boot (stub
#         line_x64.h, "The timer line"): a line with no device whose handler
#         runs every P microseconds while it is bound, through the deadline
#         queue. It is handed to the unit as the last (slot, line) pair of a
#         version 4 or 5 start block, so ANY P != 0 CHANGES THE START LAYOUT:
#         L grows by one and n_words by two (version 5 with no device line:
#         L 0 -> 1, 0x3a -> 0x3c words). The recommended value of the open
#         question of how much time a unit gets is 1000.
# LINE_SLOTS is removed: the lines are sized at boot (stub/line_x64.h,
#         LineSlotsSize), from the devices the boot sets up, the timer line
#         and the image's test lines. The build refuses the knob.
# PARK_BOUND_US=W (x64; default 0, off) bounds every park: a thread parked
#         for W microseconds with no permit returns from park anyway (a
#         spurious return; thread_x64.h, "Bounded parks"). It wakes every
#         parked thread every W, so it is for the lost-interrupt negative
#         test, never for the idle check.
# TIMER_LAPIC=1 (x64) adds -lapic: the timer uses the LAPIC one-shot even
#         where the CPU has TSC-deadline mode (KRAKEN_TIMER_LAPIC), the
#         board's control for the slices' and the tick's timer.
# CPU_CAP=N (x64; 1 to 256; default unset) adds -cpucapN: at most N CPUs
#         are brought up, the boot CPU included (stub/x64.h KRAKEN_CPU_LIMIT;
#         SetupApLapics skips the rest of the MADT as it skips a CPU beyond
#         kMaxCpus, printing "cpu: above CPU_CAP; skipped: <apic id>"), the
#         image's own CPU count (qemu_smoke.py --cpu-cap N). Unset: no flag,
#         the image as before. CPU_CAP_NEG=ignore (with CPU_CAP; -cpucapneg;
#         a test build): the cap is not applied, so a --cpu-cap row must FAIL.
# HELD_STACK_CAP is removed and refused by name: with DOMAINS=1 a tier-2
#         stack page stays charged to the domain that paid for it until its
#         frame is freed (stack_x64.h, StackDrainRec), so no fixed maximum
#         stands beside the domain budgets.
# Every x64 image is SMP: the APs join the scheduler (smp_x64.cc): the wake and call IPIs (vectors 0x30, 0x31),
#         CpuCall and CpuRound, and the boot waits for every AP to join
#         before the first thread ("smp: N CPUs in the scheduler").
#         SMP_SELFTEST=1 adds -smptest: their self-test, on the BSP before
#         the first thread ("smp selftest: ..."). SMP_NEG=no_ipi (-smpnoipi;
#         with SMP_SELFTEST=1): no IPI is sent, so the self-test must report
#         failures; SMP_NEG=masked_call (-smpmasked): an AP's handler calls
#         CpuCall, which must PANIC; SMP_NEG=locked_round (-smplocked): a
#         round with a counted spin lock held, which must PANIC;
#         SMP_NEG=switch_locked (-smpswitchlocked; with THREAD_COMPUTE=1):
#         the compute thread counts a spin lock as held and then yields at
#         a routine's return, which must PANIC; SMP_NEG=no_answer
#         (-smpnoanswer): the call's answer (CallAnswerNext, smp_ord_x64.asm)
#         never sets done, so the self-test's first call must PANIC "no
#         answer". CpuRound is compiled only
#         with SMP_SELFTEST=1 or UNIT_STOP_TEST (thread_x64.h,
#         KRAKEN_SMP_ROUNDS); SMP_ROUNDS_NEG=prod_caller (-smproundsneg;
#         neither of those): a production caller of CpuRound, whose build
#         must fail. SMP_PARK_RACE=1 (-smpparkrace;
#         2 CPUs or more): a test main thread in place of the unit's parks
#         twice while CPU 1 unparks it and drains its own wake list inside
#         park (thread_x64.cc, at its end); "smp park race N: ...: ok" when t
#         keeps one owner. UNIT_STOP_TEST=1|2|3|4|5 (-ustoptest<N>; 4 CPUs): the
#         unit-end stop's test (smp_x64.cc, "UNIT_STOP_TEST"; 3 to 5 a trap),
#         "unit stop test N: ...: ok"; UNIT_STOP_NEG=no_round|ack_in_routine
#         (with 1), no_serve|no_skip|no_release|no_stop_test (with 2),
#         trap_no_round (with 3) or trap_no_claim|trap_no_record (with 4), each a
#         negative control that must FAIL (-stopnoround, ...). SMP_BOUND_MS=N (default 1000): the bound
#         on a call's or a round's wait, past which it PANICs (same
#         directory). THREAD_SELFTEST=7 (-threadtest7; 4 CPUs
#         or more): spawn placement's self-test (stub/thread_selftest_x64.cc),
#         for qemu_smoke.py --thread-test 7. SPAWN_NEG=idle_noclaim
#         (-spawnnoclaim), glive_plain (-spawnliveplain), home_skip
#         (-spawnhomeskip), hand_as_wake (-spawnhandwake) or take_order
#         (-spawntakeorder), with it: its negative controls (thread_x64.cc,
#         smp_ord_x64.asm), each of which must fail it. SPAWN_STORM=1
#         (-t7storm; with THREAD_SELFTEST=7, 2 CPUs or more): its storm mode
#         in place of the rounds (stub/thread_selftest_x64.cc), for
#         qemu_smoke.py --thread-test 7 --spawn-storm; SPAWN_NEG=drop_wake
#         (-spawndropwake; with SPAWN_STORM=1): one remote wake dropped
#         (thread_x64.cc, ThreadUnparkRemote), which must fail it.
#         SPAWN_LAT=1 (-t7lat; with THREAD_SELFTEST=7, SPAWN_STORM=0 and
#         SPAWN_NEG=none): the spawn-latency row in place of the rounds
#         (stub/thread_selftest_x64.cc), for qemu_smoke.py --thread-test 7
#         --spawn-lat 1; SPAWN_LAT=slot_spin (-t7latspin): its control, a
#         fixed spin at every AllocSlot (runtime_x64.cc).
#         SLOT_EXHAUST=1 (-t7slotx; with THREAD_SELFTEST=7, SPAWN_STORM=0
#         and SPAWN_LAT=0): the slot caches' exhaustion phase in place of
#         the rounds (stub/thread_selftest_x64.cc), for qemu_smoke.py
#         --thread-test 7 --slot-exhaust; SLOT_NEG=no_steal (-slotnosteal;
#         with SLOT_EXHAUST=1): a refusal takes no slot from another CPU's
#         cache, which must fail it; SLOT_NEG=no_state_test (-slotnostate;
#         with THREAD_SELFTEST=1): the slot test (ord_x64.asm, IsSlotTcb)
#         skips the state test, which must fail the slot self-test's probe.
#         LINE_PLACE_TEST=1 (-lplace; with LINE_SELFTEST=1, 2
#         CPUs or more): after the line self-test, a test thread on CPU 1
#         and the main thread move the line between their CPUs (lines follow
#         their binder, stub/line_x64.h) and race their rebinds; "line place:
#         ...: ok" for each check (stub/line_selftest_x64.cc, at its end).
#         LINE_PLACE_TEST=no_moving (-lplaceneg): the negative control, a
#         move that does not mark the line moving, must FAIL the race's
#         closure count.
#         LINE_CAP_TEST=1 (-lcap; with LINE_SELFTEST=1, 2 CPUs or more):
#         after the line self-test, the line cap rows many, leak and
#         resetup (stub/line_cap_selftest_x64.h), "line cap: ...: ok".
#         LINE_CAP_NEG=one_cpu|no_free|no_key (-lcapneg-<name>; with
#         LINE_CAP_TEST=1): the negative controls, each must FAIL its row.
# DRIVE_POLICY=always (x64 only; default unset: no drive code at all,
#         the objects as before it) builds the drive (thread_x64.cc,
#         "The drive"; KRAKEN_DRIVE_POLICY 2), into -drive: a preemption in
#         unit code runs the thread on to its next safe points (DR0/DR1
#         execute breakpoints) and preempts it at the #DB there. `never` and
#         `in-cycle` are gone and refused by name. DRIVE_REDRIVE_US=P (default 20; 1 to 100000) is the
#         re-drive period. THREAD_NEG=drive_no_end (with DRIVE_POLICY=always)
#         adds -noend: a full routine's entry does not end a live drive (it
#         only asks for the yield at its return), so that switch out must
#         end it (counted as a "switch end"; the drive's negative control).
#         THREAD_NEG=drive_ct_noguard (with DRIVE_POLICY=always) adds
#         -ctnoguard: the call-target stop (thread_x64.cc) is armed without
#         its safe-point guard, so a stop at a trampoline or at morestack's
#         start must PANIC in DriveStop (the guard's negative control).
#         THREAD_NEG=drive_lookup_refused (with DRIVE_POLICY=always) adds
#         -lkrefused: DriveStops takes every lookup as refused, so the first
#         drive start must stop the system with "drive: lookup refused: rip
#         R, code 2 (hex)" and PANIC "drive: the tables refused a unit
#         thread's pc" (the refusal's negative control; alone, refused
#         with SCHED_DRIVE or DRIVE_CT_GUARD_TEST).
#         DRIVE_CT_GUARD_TEST=1 (with DRIVE_POLICY=always; -ctguard, after the
#         negative controls' suffix; a test image): at the unit's end the
#         call-target test runs at every call's return address in the unit
#         and prints, per callee, whether it would be armed and whether
#         DriveStop's check admits its entry.
#         DRIVE_CYCLE_US is gone with the in-cycle policy and refused by name.
#         A unit thread is only ever switched out at a listed safe point
#         (SccTcb::drive_flags bit 0, at_safe_point); a preemption anywhere
#         else, or a save the tables do not list, PANICs. THREAD_NEG=drive_no_mid
#         and THREAD_NEG=drive_sp_lie are removed with the mid-block dispatch
#         and refused by name.
#         DRIVE_STEP, DRIVE_STEP_MAX and DRIVE_STEP_PROBE (the drive's TF
#         single-step) are removed and refused by name, as is
#         THREAD_NEG=drive_tf_leak.
# SCHED_DRIVE=1 (implies DRIVE_POLICY=always, refused
#         with another policy; -sched, last of the drive's suffixes): the
#         drive's debug mode. A unit thread is driven from block to block for
#         its whole run: every dispatch and every full routine's return arms
#         the next stops, the timer never preempts it, and a slice is 1 to
#         SCHED_DRIVE_BLOCKS stops (default 8, 1 to 1000000) drawn from
#         SCHED_DRIVE_SEED (default 1, 1 to 4294967295); a 100 ms watchdog on
#         the deadline queue stops the system when a live drive makes no
#         progress in unit code (a mark found at an interrupt end in kernel
#         code is cleared and counted, "kernel skips").
#         THREAD_NEG=drive_no_redrive (-noredrive; with SCHED_DRIVE)
#         turns the re-drive off, so a unit thread spinning in a callee must
#         trip the watchdog (KRAKEN_THREAD_NEG=10). SCHED_DRIVE also counts
#         the #DB's causes, checks a spawned child's entry as a safe point,
#         and counts ms_ret stops and RF.
# SCHED_WD_KSPIN=1|2 (with SCHED_DRIVE=1; -wdkspin|-wdkspin2, after -sched): a test image
#         whose first unit page request with a drive live (2: the first after 8 spawns) spins 250 ms in
#         kernel code with interrupts on (page_alloc_x64.h), so watchdog marks
#         land in kernel code and must be skipped, not stop the system.
# DRIVE_TIMING=1 (x64; a test build; with DRIVE_POLICY, not with
#         SCHED_DRIVE; -dtime, after the drive's suffixes) adds the drive's
#         TSC probes (stub/drive_timing_x64.cc; one drive at a preemption, by part): the
#         interrupt's entry, the lookup, the stops armed, the stop and the
#         switch in, per CPU, as histograms; "dtime: ..." lines follow the
#         drive's at the unit's end (qemu_smoke.py --drive-timing).
# DTIME_LINE=1 (x64; with DRIVE_TIMING=1 and PARK_TEST_TICKS; not with
#         LINE_SELFTEST; -dline, after -dtime): the wake-to-run row's line source
#         (thread_x64.h, drive_timing_x64.cc): the tick sends a test line on the
#         boot CPU a self-IPI, and the line's handler (line_selftest.asm, the
#         unit's convention) unparks main; "dtime: line kicks ..." follows the
#         wake line (qemu_smoke.py --dtime-line). DTIME_LINE_NEG=no_mark (with
#         DTIME_LINE=1; -dlineneg1): the handler's unpark skips the wake mark, so
#         a row with --dtime-min-wakes must FAIL.
# DTIME_NICWAKE=1 (x64; with DRIVE_TIMING=1, RAW_UNIT_START=rtl8168 and
#         RAW_UNIT_LINES=1; not with DTIME_LINE, PARK_TEST_TICKS or LINE_SELFTEST;
#         -dnic, after -dline's place): the wake-to-run row's NIC source
#         (drive_timing_x64.cc DtNicDispatch): the unit's line (its first rebind
#         with a handler; the binder is the driver) bracketed at each dispatch, and
#         the driver's wake marked when that dispatch's handler unparked it on its
#         home; "dtime: nic dispatches ..." follows the wake line (qemu_smoke.py
#         --dtime-nicwake). DTIME_NICWAKE_NEG=no_mark (with DTIME_NICWAKE=1;
#         -dnicneg1): the dispatches are classed but no wake is marked, so a row
#         with --dtime-min-wakes must FAIL.
# DTIME_SPLIT=1 (x64; with DRIVE_TIMING=1; -dsplit, after -dline): a diagnostic
#         image (its totals are not of record: the control below lengthens each
#         decision): every lookup on the drive's path timed by its site, the
#         pc-only lookup at each decision as a control, the drive and immediate
#         totals by stack depth (64 KiB), run-to-stop by re-drive; eleven more
#         "dtime: ..." lines and "KRAKEN DTIME SPLIT SUMMARY: ..."
#         (qemu_smoke.py --dtime-split). A lookup with no site is counted as
#         untimed, and an always row must have none. DTIME_SPLIT_NEG=no_site (with DTIME_SPLIT=1;
#         -dsplitneg1) counts a re-drive's lookup as untimed too, so an always
#         row must FAIL (qemu_smoke.py --dtime-split-neg).
# DTIME_DEPTH=1 (x64; with DRIVE_TIMING=1, not with DTIME_SPLIT; -ddepth, after
#         -dsplit's place): a diagnostic image whose times are not used: on one
#         decision in 16 the thread's frame chain is walked from its rbp, frames
#         and stack bytes kept as histograms ("dtime: depth frames: ...",
#         "dtime: depth bytes: ...", "dtime: depth walks ...") and
#         "KRAKEN DTIME DEPTH SUMMARY: ..." (qemu_smoke.py --dtime-depth).
# DTIME_REDRIVE=1 (x64; with DRIVE_TIMING=1; -dredrive, after -ddepth): a
#         diagnostic image (stub/dtime_redrive_x64.cc): the kind of
#         each drive's first stop and of every re-drive's (a call's return
#         address, ms_ret, another block entry), the function of a re-drive's
#         pc (coldSum/warmIn/work/other, from RAW_UNIT's symbols by nm and
#         readelf; "fn none" without them), chain lengths, per CPU the threads
#         seen and its drives with APERF/MPERF, and the SMI counter
#         ("dtime: redrive ...", "dtime: chain lengths ...", "dtime: cpu N ...",
#         "dtime: freq ..."; qemu_smoke.py --dtime-redrive). Links
#         db_selftest.asm for its #GP-caught MSR read.
#         DTIME_REDRIVE_NEG=no_kind (-dredriveneg1) counts every stop as a
#         block entry, so the check must FAIL (qemu_smoke.py --dtime-redrive-neg).
#         DTIME_PLACE=1 (with DTIME_REDRIVE=1; -dplace): the unit's
#         spawns placed by spawn order (dtime's odd spawns, the cold threads,
#         on CPU 1; the warm ones over CPUs 2 and 3), with 4 CPUs or more;
#         "dtime: place ..." (qemu_smoke.py --dtime-place).
# DTIME_CAUSE=1 (x64; with DRIVE_TIMING=1, not with DTIME_WAKE; -dcause, after
#         -dredrive's suffixes): each drive classed by what made the preemption
#         check switch (queue, forced by the phase round's arm, other), per CPU,
#         with the drive and re-drive-save totals per cause ("dtime: drive total
#         <cause>: ...", "dtime: cause cpu N: ...", "dtime: cause: ...";
#         qemu_smoke.py --dtime-cause). DTIME_CAUSE_NEG=no_forced (-dcauseneg1)
#         counts every drive as queue, so a row with --dtime-cause-min-forced
#         must FAIL (qemu_smoke.py --dtime-cause-neg).
# DTIME_WAKE=1 (x64; with DRIVE_TIMING=1 and PARK_TEST_TICKS; -dwake, after
#         -ddepth): per measured wake, the interrupts from the waking one to
#         main's run ("dtime: wake interrupts: ...") and "dtime: wake switch at
#         once ..." (the queue's switch test at the waking interrupt's end;
#         main's queue parameters). DTIME_DRIVER=1 (implies DTIME_WAKE;
#         -ddriver instead of -dwake) also marks main a driver at its first
#         switch in (thread_x64.cc ThreadMarkDriverTcb, as ThreadMarkDriver);
#         DTIME_DRIVER_NEG=no_mark (-ddriverneg1) leaves it unmarked, so the
#         report says "main driver no" (qemu_smoke.py --dtime-driver[-neg]);
#         its "marks 1" counts the hook's run, whose mark was skipped.
# SHARE_NEG=double (x64; with DRIVE_TIMING=1; -dshareneg1, after -dwake's
#         suffixes): DRIVE_TIMING always prints the drive share split ("dtime:
#         share cpu N: ...", "dtime: share check ...", "dtime: share counts
#         ..."; qemu_smoke.py dtime_share_check); double adds each ending
#         interrupt into the re-drive irqs twice, so the share check must FAIL
#         (qemu_smoke.py --dtime-share-neg double). SHARE_NEG=no_mid and
#         SHARE_NEG=mid_stale are removed with the mid-block dispatch and
#         refused by name.
# SLICE_US=N (x64; a measurement build; default 1000; one of 50, 100, 200, 250,
#         500, 1000; -slice<N> unless 1000) sets the slice and an ordinary
#         thread's request (thread_x64.cc kSliceUs; the lag bound is 50
#         slices), so that a drive-timing row reaches 10^6 preemptions in
#         minutes. The self-tests' bounds assume 1000: refused with
#         THREAD_SELFTEST, TIMER_SELFTEST or ALARM_SELFTEST.
# PARK_TEST_TICKS=K (x64; default 0, off) makes the BSP's timer interrupt
#         unpark the unit's main thread every K ticks, for a unit that parks
#         (scc_rt_park); with RAW_UNIT, the image's output path stays the
#         same.
# DEBUG=1 builds the debug images instead, into .lake/efi/<isa>-debug/: -O0,
#         DWARF kept in the PE (lld-link /debug:dwarf; gdb reads it, a PDB
#         would not do), and KRAKEN_DEBUG, which makes the stub wait for a
#         debugger (stub.cc, runtime/efi/gdb/kraken.py).
# RAW_UNIT=FILE embeds FILE in the x64 image instead of hello1: an x86-64
#         executable of `scc --host raw`, linked like hello1
#         (Scc/Test/rtl/board/raw.ld). The image's output path stays the same.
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
#         fnpkg2 (x64 only) hands out TWO window packages,
#         RTL_FUNCTION's and RTL_FUNCTION2's, each in its own DMA domain with
#         its own interrupt entry and line, in a start block of version 6
#         (start.h; PROVISIONAL: no compiler reads it yet, so a unit stops at
#         its start-type check). Builds into .lake/efi/x64[...]-d2/.
# RTL_FUNCTION2=BB:DD.F (fnpkg2 only, required): the second function; it
#         must differ from RTL_FUNCTION.
# DEVMEM_SPLIT_A=N (with fnpkg2 or D2_SELFTEST=1; default 0 = half): the
#         device-memory pool's first N × 2 MiB are the first function's to
#         create from, the rest the second's (DevMemSplitPool).
# D2_SELFTEST=1 (x64; with DEVMEM_SELFTEST=1): the devmem self-test also
#         hands out a SECOND virtio-net function in its own domain and checks
#         DMA isolation between the two (devmem_selftest_x64.cc).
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
# FNPKG_FUNCTION=BB:DD.F (x64; K-MSI; with RAW_UNIT_START=fnpkg and RTL_IRQ=msi,
#         not with RTL_FUNCTION) picks the window package's function by its
#         address alone, whatever its IDs (stub/pci_x64.h,
#         FindFnPkgFunctionAt), and names its MSI line "fn MSI": a
#         test-image address knob (-fn). Production selection comes from the
#         hand-out description, not from this knob.
# LINE_STORM_LIMIT=N (x64; K-MSI; default 0: not built) bounds the deliveries
#         on the window function's line to N per window (stub/line_x64.h,
#         line_storm_x64.cc; -storm). Needs FNPKG_FUNCTION and
#         RAW_UNIT_LINES=1. LINE_STORM=report (the default) prints the first
#         window over the limit; enforce (-enf) masks the line.
#         LINE_STORM_US=W: the window in microseconds (default TIMER_LINE_US
#         if set, else 1000).
# KMSI_SELFTEST=1 (x64; -kmsitest; with FNPKG_FUNCTION, LINE_STORM=enforce and
#         DOMAINS_K6=1) runs the K-MSI self-test at boot in place of the unit
#         (stub/kmsi_selftest_x64.cc). KMSI_END=rearm_race|bind_race|
#         torn_rearm (-kmsiend-<name>) adds its one case that ends in a unit
#         fault.
# KMSI_NEG=<name> (x64; -kmsineg-<name>): a K-MSI negative control, which the
#         case named must fail: no_msi_off and no_step2b (teardown's MSI off,
#         steps 2a/2b/3b; DOMAINS_K6=1), no_mask, maskbit_only, allow_raise,
#         count_wake, no_strip, rearm_no_torn and keep_closure (the storm bound
#         and rebind; LINE_STORM_LIMIT), vendor_walk (the Realtek walk;
#         FNPKG_FUNCTION).
# GC_DUMP=1 makes the x64 image print a safe-point dump (stub/gctab_x64.h,
#         SccDumpSafePoint) each time the unit calls scc_rt_alloc or
#         scc_rt_print, and one synthetic dump at the unit's entry; the
#         default (0) prints none (qemu_smoke.py --gc-dump checks it).
# RAW_UNIT_RELOAD_TEST=1 (x64) makes the stub load the raw unit a second
#         time after the first, which the loader must refuse: there is one
#         unit window (stub/windows_x64.h); qemu_smoke.py --reload-test
#         checks the refusal. The default (0) loads it once.
# RAW_UNIT_MISALIGN=1 or 2 (x64; a test knob, directory suffix -rumis1/2)
#         puts RawUnit 4 KiB (1) or 2 KiB (2) past a 16 KiB boundary in the
#         image, as firmware that places the image only page aligned can
#         leave it: 1 must boot and run the unit; 2 must be refused by
#         InitPlatform (stub_x64.cc, CheckRawUnitAligned). The default (0)
#         leaves RawUnit 16 KiB aligned in the image.
# RAW_UNIT_MS_PATCH=1 to 9 (x64; a test knob, directory suffix -msneg<N>)
#         embeds a copy of RAW_UNIT with one patch (ms_patch.py, which says
#         what each N patches) that morestack's load-time rules
#         (stub/gctab_x64.cc, MorestackRefusal) must refuse: SccGcSelfCheck
#         prints "gc tables: self-check FAILED: morestack is not the template
#         (<rule>)" and the unit does not run (qemu_smoke.py --ms-neg N).
#         The unit must have stack growth (hello1 has). The default (0)
#         embeds RAW_UNIT as it is.
# UNIT_TRAP_PATCH=ud2|pf|rsp|fs|icebp|tf|thr (x64; a test knob, directory suffix -utrap<KIND>) embeds a copy of
#         RAW_UNIT (runtime/efi/units/lvb/hello/raw; runtime/efi/units/lvb/spawn4/raw for thr, whose workers trap first)
#         whose main, after its line, raises a CPU exception in unit code (unit_trap_patch.py says what each KIND runs):
#         the unit ends through UnitTrap (runtime_x64.cc), a kind-6 frame and the end reports (qemu_smoke.py --unit-end
#         utrap:V). The default embeds RAW_UNIT.
# UNIT_TRAP_NEG=no_route|fs_tcb (x64; a test knob, directory suffix -utrapneg1/-utrapneg2): no_route compiles
#         out TrapStub's and DriveStop's unit-trap routes (a unit trap then halts as a kernel trap does); fs_tcb reads
#         the trap line's context through %fs:0 (the FS test must then fail).
# UNIT_TRAP_LATE=1 (x64; with UNIT_STOP_TEST=4; a test knob, directory suffix -utraplate): CPU 2's late trap is
#         the unit's first ud2, jumped to from the test's thread, so a unit-rip trap after another CPU's claim must take
#         the loser's path (qemu_smoke.py --unit-stop-test 4 --unit-trap-late), not UnitTrap.
# UNIT_TRAP_LINE=1 (x64; with LINE_SELFTEST=1; a test knob, directory suffix -utrapline): the line self-test's
#         first bind names the unit's first ud2 as the handler, so the handler's own instruction ends the unit through
#         UnitTrap with context `line handler` (qemu_smoke.py --line-test 1 --unit-trap-line).
# UNIT_TRAP_STK=1 (x64; with THREAD_SELFTEST=4, no THREAD_NEG; a test knob, directory suffix -utrapstk): the
#         tier-2 probe thread's first act is a `push rbp` in the unit's text with rsp 8 bytes above its reservation's
#         guard page, so the unit's store faults there (qemu_smoke.py --thread-test 4 --unit-trap-stk).
# MSTEST=1 or 2 (x64; a test build, directory suffix -mstest<N>) makes the
#         reader run morestack test (c), the walk of the frame chain, after
#         (a) and (b) at every SccNextSafePointsForThread and
#         SccGcInMorestack, and PANIC "morestack test (c) found a frame" if
#         it finds one; StackReport prints "mstest: walks N, found 0,
#         deepest D". 2 adds n1 to the boot self-check: a synthetic frame
#         record holding a body return address, which the walk finds and the
#         cross-check must PANIC on (qemu_smoke.py --ms-test N). Not with
#         IMGB_BOARD=1. The default (0) compiles no test (c).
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
#         running at that pc (stub/gcmark_x64.h). A thread of the kernel's
#         own code (a self-test's) calling those slots is not walked (one
#         NOTE line). GC_VERIFY_KNEG=unit_pc (with GC_VERIFY) is a negative
#         control: the first collection for a unit thread gets a pc in the
#         kernel's image, and its walk must be refused. GC_VERIFY_APFIRST=1
#         (with GC_VERIFY; a test build, needs --smp 2 or more) has a kernel
#         thread on CPU 1 call scc_rt_alloc before the unit starts, so the
#         first collection is a kernel caller's on an AP (stub/gcmark_x64.cc).
#         GC_VERIFY_ALLCPU=1 (with GC_VERIFY, not with GC_VERIFY_APFIRST; a
#         test build, its chains need --smp 2 or more) has a kernel thread on
#         every AP allocate a chain of 64 objects before the unit starts; the
#         unit's first collection marks the chains' heads as test roots, which
#         must be recorded bases (every CPU's allocations are recorded); 2 is
#         its negative control, which records the BSP's allocations only.
# DEVMEM_POOL_MB=N (1 to 1024, default 4) sets the size of the x64 image's
#         device-memory pool (stub/devmem_x64.h), reserved at boot, from
#         which units create the memory they hand to devices.
# HEAP_MB=N (1 to 4194303, default 64, scc's default heapBytes) sets the x64
#         image's heap budget (stub/runtime_x64.h): what scc_rt_alloc's objects may take, each its
#         16-rounded size, with no counter (S's groups are the budget, stub/heap_x64.h); below 2^22 MiB so that
#         S and L (twice S) fit the lower bump's 2^44 (x64_mmu.cc; the boot refuses a heap that does not).
#         One object's scalar and trace regions stay below 4 GiB each (SccRtAlloc). Device memory has its
#         own, DEVMEM_POOL_MB. Give the unit's heapBytes (scc's --layout) in MiB.
# BLOCK_KB=N (256, 512, 1024 or 2048; default 256) sets the size of each
#         CPU's allocation block (stub/heap_x64.h, kBlockBytes): a group of
#         N/256 regions of S. Refused unless HEAP_MB holds one block for each
#         of the 256 CPUs the MADT walk can bring up (HEAP_MB * 1024 >=
#         256 * BLOCK_KB; the boot checks the same at the real count).
#         A BLOCK_KB other than 256 adds -bkN to the image directory
#         (qemu_smoke.py --block-kb N), and is refused outside HEAP_SELFTEST=1
#         images: a group of several regions is test-only until its protocol
#         is modelled.
# LOS=1 (x64; default 0) builds the large-object space (stub/heap_x64.h,
#         HeapLosAlloc and the rest) into the image (-los): L's slot tables
#         and frame stacks become a side-map slot (stub/sidemap_x64.h), its
#         page directories a bump term, and its zeroer a kernel thread on the
#         boot CPU (stub/los_zero_x64.cc). Setup takes HEAP_MB of frames for
#         L (zeroed; a PANIC if they do not fit --mem). HEAP_MB is then at
#         most 32768 (L's classes are regions of at least 4 x HEAP_MB each,
#         inside the lower bump). Refused with a
#         collector or domain image (GC_VERIFY, GC_MARKER_TEST, GC_RECLAIM_TEST,
#         the heal's mark mode, DOMAINS): nothing there reads L yet. LOS=0:
#         no flag and no source added, so no object changes.
#         LOS_SELFTEST=1 (with LOS=1; -lostest): L's self-test is the unit's
#         main thread (stub/los_selftest_x64.cc; qemu_smoke.py --los-test);
#         not with HEAP_SELFTEST or another self-test that replaces the main
#         thread. LOS_NEG=NAME (with LOS_SELFTEST=1; -losneg-NAME): one step
#         broken for it to catch (stub/heap_x64.h): reuse_before_tag,
#         free_at_unmap, skip_zero, release_twice, ready_twice, no_zeroer
#         (the zeroer never spawned) or rearm_first (stub/los_zero_x64.cc: a
#         short taker's tag is armed only into an empty word, so the re-arm
#         drill's second tag is dropped and the tag thread's check before its
#         park PANICs). With LOS=1 and no self-test, the large-
#         object path's own: no_wake (with LOS_PARK_TEST=1: the zeroer refills
#         L and raises the wait's epoch but never wakes a parked large-object
#         allocation, so the watchdog PANICs), words_late (with
#         LOS_PARK_TEST=1: the release retires the slot before its charge
#         words, never clears them and waits for the reap, so the next take
#         of that slot finds them set and PANICs), held_leak (with
#         LOS_PARK_TEST=1: the release credits its charge but never retires
#         the slot, so L's frames stay mapped and a take finds L short with
#         nothing on its way: the PANIC), count_first (with LOS_PARK_TEST=1:
#         a raise reads the waiter count before it raises the epoch, the
#         window held 1 ms, so a waiter linked inside it is passed over and
#         the watchdog PANICs) and, with DOMAINS, park_charged
#         (the domain charge kept across that wait) and dom_los_dropped (the
#         large objects' charge words left out of the marker's and the
#         reclaim's walks). In the collecting image (GC_RECLAIM=1, not with
#         LOS_PARK_TEST): reclaim_skips_l (the reclaim lists no dead large
#         object), backstop_skips_l (the first push of an L object goes to
#         the mark queue's backstop as if no chunk were left, and the backstop's
#         repair takes L's bits without pushing their objects), l_backstop (the
#         same forced push, with the repair whole: judged as an honest run)
#         and, with DOMAINS, l_no_rec (the heal's DOMAINS L push logs no record). In the
#         oracle's image (GC_RECLAIM_TEST=1): l_list_marked (the first marked
#         large object is listed as dead too; the oracle's veto must PANIC).
#         LOS_PARK_TEST=1 (with LOS=1, not LOS_SELFTEST; -losparktest; a test
#         build; qemu_smoke.py --los-park): the large-object wait's test form.
#         Each large allocation first releases the previous one (the only
#         supply of released frames without a collector: sound only for a
#         unit whose one allocating thread drops each large object before its
#         next, runtime/efi/units/los/lq), the zeroer waits 50 ms before each pass, and
#         every raise of L's wait epoch ends with the watchdog: "los wait: a
#         parked allocation not woken" if a waiter listed with an epoch below
#         a finished raise's is still listed.
# R30_NEG=NAME (-r30neg-NAME; an image with rounds: SMP_SELFTEST=1,
#         UNIT_STOP_TEST or PHASE_HS=1): one step of the round before a heap
#         refusal broken (stub/heap_budget_x64.h HeapBudgetRound, runtime_x64.cc
#         SccRtAlloc): heap_no_round (no round: a refusal while an idle CPU
#         holds an allowance), round_any_refusal (a round before a domain
#         refusal too), retry_place_only (with DOMAINS=1 DOM_ALLOC_AUDIT=1: the
#         retry after the round skips the domain charge, so the audit must end
#         the run).
# BOARD_GFX_READOUT=1 builds the x64 image for the GFX read-out
#         (stub/gfx_readout_x64.h), in its own directory (-gfxro): instead
#         of setting up any PCI function, it reads 00:02.0's display, GT
#         and remapping-unit state as the firmware left it, with loads only,
#         shows it on three pages held GFXRO_HOLD_S seconds each (default
#         30), GFXRO_CYCLES times (default 2), then one last read of the
#         plane (the plane compare) and halts. Not with BOARD_IOMMU_CHECK, DB_SELFTEST,
#         IR_SELFTEST or a unit start. BOARD_GFX_READOUT=2 builds the
#         forcewake-page read-out instead (stub/gfx_fwpage_core.h; directory
#         -gfxfw): one GT forcewake request and its release, the GT-domain
#         registers read in between, one page held the same way.
#         BOARD_GFX_READOUT=3 (-gfxfw3) adds two pages: more GT registers
#         read in that window, and every GGTT entry read after the release.
# BOARD_GFX_FLIP=1 (x64, only with DMAR_ALL_UNITS=1, not with
#         BOARD_GFX_READOUT, BOARD_IOMMU_CHECK, DB_SELFTEST, IR_SELFTEST or
#         a unit start) builds the page-flip test image
#         (stub/gfx_flip_x64.h) in its own directory (-gfxflip): with no
#         function handed out, the remapping unit of 00:02.0 blocks every
#         address but the reserved memory; the image first shows whether
#         the CPU aperture is confined by it (a GGTT entry to a page the
#         unit does not map), then flips the plane between the firmware's
#         framebuffer and a buffer of its own from the flip-done interrupt
#         (MSI through interrupt remapping), counts vblank interrupts, and
#         restores the plane. GB2_TEST=0 (default) is that image;
#         GB2_TEST=1 leaves out the test mapping of the positive partner
#         page (the partner must fail); GB2_TEST=2 maps the negative page
#         as well (the aperture must read as NOT confined, and the run
#         stops there). GB2_TEST=4 is the peer-to-peer probe: after the
#         aperture test, a GGTT entry points at each sibling register page
#         (BOARD_P2P_TARGETS), read and one store at +04h through the
#         aperture; each must leave a read and a write remapping fault from
#         00:02.0, read back other data and leave the target unchanged;
#         then the run stops. The targets come from
#         BOARD_P2P_TARGETS (comma-separated BAR addresses in hex, from the
#         board facts, at most 8; required with GB2_TEST=4 or 6). GB2_TEST=5 is a
#         negative control: the target is a RAM page the unit maps (the
#         probe must REFUSE); GB2_TEST=6 probes BOARD_P2P_TARGETS like 4,
#         for a target with nothing behind it (must REFUSE as absent).
# BOARD_GFX_GUC=1 (only with BOARD_GFX_FLIP=1, GB2_TEST=0 and without
#         BOARD_GFX_CURSOR) builds the GuC test image instead
#         (stub/gfx_guc_x64.inc, directory -gfxflip-guc): after the
#         aperture test it loads the GuC firmware into free stolen memory,
#         brings up its command transport and SLPC, has the copy engine
#         draw into the flip image's buffer through one GuC-submitted
#         context, flips to it and back, and clears every GGTT entry it
#         set. TEST IMAGE ONLY: the product path to a GuC blob is IMG-B;
#         this build-time embed is for the GB-5/GB-6 test images and is
#         refused in every other configuration. Three knobs are required
#         with it, with no default:
#         BOARD_GFX_GUC_FILE, the blob (Intel's tgl_guc_70.bin, or its
#         .zst, which is decompressed with zstd -dc), a path outside this
#         repository (refused inside it, symlinks resolved), never written
#         into the source, an object or the image; BOARD_GFX_GUC_BYTES, its
#         decompressed size in decimal; BOARD_GFX_GUC_SHA256, the sha256 of
#         the decompressed bytes (64 hex digits). The build stops unless
#         both match; it links the bytes unmodified, zero-padded to a
#         multiple of 8 past the end only, from a copy in the image's own
#         output directory, and the image checks the hash over the first
#         BYTES bytes again before any GT write. GB5_TEST=0 (default) is
#         that image; 1 makes one blit fault (a PPGTT entry left out);
#         2 leaves out the SFENCE after the WC copies; 3 flips one bit of
#         the pin in the source, so the image must refuse the blob before
#         any GT write; 4 asks for more pages than the aperture has, so the
#         image must stop with no free stolen memory before any GT write.
#         GB5_CT_DROP=1 or 2 (test, any GuC image; suffix -ctdrop<n>) forces
#         the one retry of CT's first SELF_CFG message: 1 drops its reply
#         (the GuC took the key), 2 leaves out its first send (the GuC never
#         saw it); the line "gb5: CT: SELF_CFG retry 1" and CT up are wanted
#         (its "first reply" is then the forced 0, not the GuC's reply).
# BOARD_GFX_RCS=1 (only with BOARD_GFX_GUC=1 and GB5_TEST=0) builds the
#         GB-6 test image (stub/gfx_rcs_x64.inc, directory suffix -rcs): after
#         GB-5's copy engine run, one render engine context through the GuC
#         draws a render copy and a flat cube frame into the buffer,
#         with the context and engine workarounds of its table. TEST IMAGE
#         ONLY, as BOARD_GFX_GUC=1. The pixel shaders are assembled from
#         stub/gfx_kernels/*.eus by gfx_kernels/gb6_kernels.py (python3) into
#         the output directory; the build stops unless each kernel's sha256
#         is its pin in gfx_kernels/kernels.sha256, and the image checks it
#         again before any GT write. GB6_TEST=0 (default) is that image;
#         1 leaves out every workaround (the U15 variant); 2 draws the cube
#         with cull NONE; 3 flips one bit of a kernel pin, so the image must
#         refuse before any GT write; 4 leaves the render copy out (the cube only);
#         5 clears 3DSTATE_PS_BLEND's Has Writeable RT, so no pixel shader runs
#         (the form that ran on the board on 12-19; the control); 6 leaves
#         3DSTATE_SBE's Attribute 0 Active Component Format disabled, so the
#         shaders read zero attributes (the form that ran after it; the control).
# BOARD_GFX_WIN=1 (only with BOARD_GFX_GUC=1, GB5_TEST=0 and without
#         BOARD_GFX_RCS) builds the GB-7c window test image
#         (stub/gfx_win_x64.inc, directory suffix -win): after GB-5's copy
#         engine run, three overlapping windows composed each frame by the
#         copy engine through the GuC into the buffer not shown, flipped
#         to at vblank: a drag, a raise and an in-place scroll, with probe
#         pixels checked at each hold. TEST IMAGE ONLY, as BOARD_GFX_GUC=1.
#         GB7_TEST=0 (default) is that image; 1 composes the windows in the
#         wrong order (the probes must fail); 2 scrolls by a fast copy whose
#         source and destination overlap (the model must refuse it); 3
#         draws every frame after the first into the buffer on the screen
#         (gfxdev --scanout-write must flag it); 4
#         sends a SCHED_CONTEXT after the disable (the model must flag it).
#         GB7_SHORT=1 (QEMU rows, directory suffix -short) runs the same
#         script in fewer, larger steps. BOARD_GFX_WIN=2 (suffix -win-con)
#         adds a console window on top: text rendered by the CPU from the
#         font into a surface in the GuC window and copied in by the copy
#         engine, a static ping line, and scripted key presses (HID usage
#         codes, as the pointer mailbox delivers them) typed into the prompt
#         line; each line is printed and the probes cover the console.
#         GB7_TEST=5 (console only) ignores the shift key; 6 renders each
#         changed line one row low (the probes must fail).
#         GB7_KEYS=1 (only with BOARD_GFX_WIN=2 and BOARD_HID_MBOX=1, so
#         beside the xHCI unit; suffix -keys): the console's keys come from
#         the HID mailbox instead of the script. GfxGucRun returns after
#         step 3 and a kernel thread (the console thread, the one key
#         reader) types, holds, tears down and parks; the unit's exit waits
#         for it (GfxConsoleWait).
#         BOARD_GFX_WIN=3 (only with BOARD_GFX_RCS=1; suffix -win-cube) is
#         the WIN=2 scene plus a fifth window whose client, surface K, the
#         render engine draws each frame: a cube the CPU rotates (integer
#         sine table, no FPU), spun and then turned by a scripted drag, one
#         render context kept across the frames (GB-6's state, render target
#         K), K copied in and cleared by the copy engine. Each cube frame
#         prints its visible faces and their centroids (host replay:
#         cube_expect.py); probes check K's corners and each visible face's
#         centroid. GB6's single-shot run comes first, unchanged.
#         GB7_TEST=7 sets Front Winding CCW (back faces drawn: the cube
#         probes must fail); 8 rotates the other way (the printed lines
#         differ from the replay, the probes pass).
#         GB7T_RCS_ONESHOT=1 (WIN=3 only, suffix -oneshot) submits each
#         cube frame as GB-6 does: register, enable, breadcrumb, disable,
#         deregister (the fallback that tells a kept-context failure apart).
#         GB7_STATS=1 (only with BOARD_GFX_WIN=2 or 3; suffix -stats; M-e,
#         stub/gfx_stats_x64.inc) adds a stats window on top: runtime
#         counters through existing accessors (frames, page cache, stack
#         trims, BSP preemptions, yields, heap sizes) and the display's own,
#         rendered by the CPU into a surface after T at most once a second,
#         copied in by the copy engine; each changed line is printed and the
#         probes cover every cell. GB7_TEST=9 (only with GB7_STATS=1) renders
#         each line one update stale (the probes must fail).
#         GB7_HOLIDAY=1 (only with BOARD_GFX_WIN=3 and GB7_TEST 0 to 6;
#         suffix -holiday; SYS2_HOLIDAY) draws a Christmas tree in the cube
#         window instead of the cube (cones, two spheres, a star; lit by the
#         CPU, drawn back to front object by object) and gives that window
#         an italic caption, "Happy holidays", from the font's Mathematical
#         Italic letters.
# BOARD_GFX_CURSOR=1 (only with BOARD_GFX_FLIP=1 and GB2_TEST=0) builds the
#         cursor test image instead (stub/gfx_cursor_x64.inc, directory
#         -gfxflip-cursor): after the aperture test, plane 1 gives up the top
#         of the display buffer and a 64x64 cursor moves through it, then
#         both are restored. BOARD_GFX_CURSOR_WM is required with it: four
#         0x-hex values, plane 1's level 0 watermark, plane 1's buffer
#         (start 0), the cursor's level 0 watermark, the cursor's buffer
#         (after plane 1's); from the run sheet, for the panel's mode.
#         GB3_TEST=0 (default) is that image; GB3_TEST=1 leaves out plane
#         1's buffer change (the cursor overlaps it); GB3_TEST=2 takes two
#         blocks off the cursor's watermark; GB3_TEST=3 leaves out the
#         restore (the summary must say NO). BOARD_GFX_CURSOR_SRC (only with
#         BOARD_GFX_CURSOR=1) picks what moves the cursor: 0 (default) the
#         square path above; 1 the pointer mailbox (needs BOARD_HID_MBOX=1;
#         the only unit start a BOARD_GFX_FLIP image takes: the hook leaves
#         the handler moving the cursor while the unit runs, with no
#         restore, until power-off); 2 a scripted pointer feeder in the
#         image (no USB): the cursor follows the reports, clamped to the
#         mode, image 1 while button 0 is down; the path steps C1-C3 are
#         left out (directory suffix -src1/-src2). GB3_TEST=4 (only with
#         SRC 1 or 2) leaves out the clamp, so the position leaves the mode.
#         GB3_TEST=5 takes the cursor images' stolen pages by the old rule
#         (every page a present GGTT entry points at is in use): with
#         GB_FORCE_DSM=1 and a GGTT that maps all of stolen memory (gfxdev
#         --ggtt-fill linear, as the board's firmware), the image must stop
#         with "no free stolen memory for the cursor images".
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
OUT=${KRAKEN_EFI_OUT:-$ROOT/.lake/efi}  # KRAKEN_EFI_OUT: another output root (a test's own)
CLANG=${CLANG:-clang++}
LLDLINK=${LLDLINK:-lld-link}
NASM=${NASM:-nasm}
HOSTCXX=${HOSTCXX:-clang++}
DEBUG=${DEBUG:-0}
FB_SELFTEST=${FB_SELFTEST:-0}
FONT=$ROOT/runtime/efi/stub/unifont_all-17.0.05.hex.gz
# ZERO_XDOM_TEST (below): the light domain is the raw unit zxl, so it is RAW_UNIT's default there.
if [ "${ZERO_XDOM_TEST:-0}" != 0 ]; then RAW_UNIT=${RAW_UNIT:-$ROOT/runtime/efi/units/zxl/zxl/raw}; fi
# Two named test recipes, each a test build only (refused with any BOARD_* knob, below), never both:
#   NOCOLLECT_TEST=1: the image with no collector: no marker, no reclaim, no colours, no DOMAINS, the drive
#     policy unset (the rows that judge a collector-off image, e.g. a unit with the old magic under
#     UNIT_REFUSE_TEST, or a measurement without the collector's work).
#   NODOMAINS_TEST=1: the collecting image without DOMAINS (marker, reclaim, colours, PHASE_HS, the drive
#     policy always; slot 0 SccRtAllocFast): the rows that judge the collector apart from domain admission.
# Each sets its knobs; a knob also given explicitly must have the recipe's value, else exit 2.
NOCOLLECT_TEST=${NOCOLLECT_TEST:-0}
NODOMAINS_TEST=${NODOMAINS_TEST:-0}
case "$NOCOLLECT_TEST:$NODOMAINS_TEST" in 0:0|1:0|0:1) ;; 1:1) echo "NOCOLLECT_TEST and NODOMAINS_TEST: one recipe, not both" >&2; exit 2 ;;
  *) echo "NOCOLLECT_TEST and NODOMAINS_TEST: 0 or 1, not $NOCOLLECT_TEST and $NODOMAINS_TEST" >&2; exit 2 ;; esac
test_recipe() {  # NAME KNOB=VALUE...: set each knob, refusing an explicit other value
  local name=$1 kv k v; shift
  for kv in "$@"; do
    k=${kv%%=*}; v=${kv#*=}
    if [ -n "${!k+x}" ] && [ "${!k}" != "$v" ]; then
      echo "$name=1 sets $k to ${v:-empty (no policy)}; it was given as $k=${!k}" >&2; exit 2
    fi
    export "$k=$v"
  done
}
if [ "$NOCOLLECT_TEST" = 1 ]; then
  test_recipe NOCOLLECT_TEST GC_RECLAIM=0 GC_MARKER=0 GC_MARKER_TEST=0 COLOURS=0 PHASE_HS=0 DRIVE_POLICY= DOMAINS=0
fi
if [ "$NODOMAINS_TEST" = 1 ]; then
  test_recipe NODOMAINS_TEST GC_RECLAIM=1 GC_MARKER_TEST=2 COLOURS=1 PHASE_HS=1 DRIVE_POLICY=always DOMAINS=0
fi
# The default image: when no collector-class knob is given (GC_RECLAIM,
# GC_RECLAIM_TEST, GC_MARKER, GC_MARKER_TEST, COLOURS, PHASE_HS, DRIVE_POLICY, DOMAINS; a test recipe above sets
# them), build.sh builds the collecting product image: the marker with DOMAINS (GC_MARKER=1), the release
# (GC_RECLAIM=1), colours at birth, the phase flip (PHASE_HS=1) and the drive policy always. A recipe that names
# any of them is a test recipe and keeps that knob list's meaning, the others off as before. A BOARD_* knob does
# not change the class: a board image collects like any other (the collecting image's test knobs refuse any
# BOARD_* knob, below). A unit with a device start (RAW_UNIT_START other than none) is no exception either: the
# collecting image runs only units with the barrier (the unit's magic, below), so a device program is compiled
# with `--gc lvb`, and a test unit compiled with `--gc none` names NOCOLLECT_TEST=1.
if [ -z "${GC_RECLAIM+x}${GC_RECLAIM_TEST+x}${GC_MARKER+x}${GC_MARKER_TEST+x}${COLOURS+x}${PHASE_HS+x}${DRIVE_POLICY+x}${DOMAINS+x}" ]; then
  export GC_MARKER=1 GC_RECLAIM=1 COLOURS=1 PHASE_HS=1 DRIVE_POLICY=always DOMAINS=1
fi
RAW_UNIT=${RAW_UNIT:-$ROOT/runtime/efi/units/lvb/hello/raw}
# .incbin takes the path as written; make it absolute and check it here.
if [ ! -f "$RAW_UNIT" ]; then echo "RAW_UNIT: no such file: $RAW_UNIT" >&2; exit 2; fi
RAW_UNIT=$(cd "$(dirname "$RAW_UNIT")" && pwd)/$(basename "$RAW_UNIT")
RAW_UNIT_START=${RAW_UNIT_START:-none}
GC_DUMP=${GC_DUMP:-0}
RAW_UNIT_RELOAD_TEST=${RAW_UNIT_RELOAD_TEST:-0}
RAW_UNIT_MISALIGN=${RAW_UNIT_MISALIGN:-0}
case "$RAW_UNIT_MISALIGN" in 0|1|2) ;; *) echo "RAW_UNIT_MISALIGN: 0, 1 or 2, not $RAW_UNIT_MISALIGN" >&2; exit 2 ;; esac
RAW_UNIT_MS_PATCH=${RAW_UNIT_MS_PATCH:-0}
case "$RAW_UNIT_MS_PATCH" in 0|1|2|3|4|5|6|7|8|9) ;; *) echo "RAW_UNIT_MS_PATCH: 0 to 9, not $RAW_UNIT_MS_PATCH" >&2; exit 2 ;; esac
MSTEST=${MSTEST:-0}
case "$MSTEST" in 0|1|2) ;; *) echo "MSTEST: 0, 1 or 2, not $MSTEST" >&2; exit 2 ;; esac
UNIT_TRAP_PATCH=${UNIT_TRAP_PATCH:-none}
case "$UNIT_TRAP_PATCH" in none|ud2|pf|rsp|fs|icebp|tf|thr) ;; *) echo "UNIT_TRAP_PATCH: none, ud2, pf, rsp, fs, icebp, tf or thr, not $UNIT_TRAP_PATCH" >&2; exit 2 ;; esac
UNIT_TRAP_NEG=${UNIT_TRAP_NEG:-none}
case "$UNIT_TRAP_NEG" in none|no_route|fs_tcb) ;; *) echo "UNIT_TRAP_NEG: none, no_route or fs_tcb, not $UNIT_TRAP_NEG" >&2; exit 2 ;; esac
UNIT_TRAP_LATE=${UNIT_TRAP_LATE:-0}
case "$UNIT_TRAP_LATE:${UNIT_STOP_TEST:-0}" in 0:*|1:4) ;; *) echo "UNIT_TRAP_LATE: 0, or 1 with UNIT_STOP_TEST=4, not $UNIT_TRAP_LATE" >&2; exit 2 ;; esac
UNIT_TRAP_STK=${UNIT_TRAP_STK:-0}
case "$UNIT_TRAP_STK:${THREAD_SELFTEST:-0}:${THREAD_NEG:-none}" in 0:*|1:4:none) ;; *) echo "UNIT_TRAP_STK: 0, or 1 with THREAD_SELFTEST=4 and no THREAD_NEG, not $UNIT_TRAP_STK" >&2; exit 2 ;; esac
UNIT_TRAP_LINE=${UNIT_TRAP_LINE:-0}
case "$UNIT_TRAP_LINE:${LINE_SELFTEST:-0}" in 0:*|1:1) ;; *) echo "UNIT_TRAP_LINE: 0, or 1 with LINE_SELFTEST=1, not $UNIT_TRAP_LINE" >&2; exit 2 ;; esac
if [ "$UNIT_TRAP_PATCH" != none ]; then
  [ "$UNIT_TRAP_PATCH" = thr ] && [ "$RAW_UNIT" = "$ROOT/runtime/efi/units/lvb/hello/raw" ] && RAW_UNIT=$ROOT/runtime/efi/units/lvb/spawn4/raw
  mkdir -p "$OUT/utrappatch"
  python3 "$ROOT/runtime/efi/unit_trap_patch.py" "$UNIT_TRAP_PATCH" "$RAW_UNIT" "$OUT/utrappatch/unit_$UNIT_TRAP_PATCH"
  RAW_UNIT=$OUT/utrappatch/unit_$UNIT_TRAP_PATCH
fi
if [ "$RAW_UNIT_MS_PATCH" != 0 ]; then
  mkdir -p "$OUT/mspatch"
  python3 "$ROOT/runtime/efi/ms_patch.py" "$RAW_UNIT_MS_PATCH" "$RAW_UNIT" "$OUT/mspatch/unit$RAW_UNIT_MS_PATCH"
  RAW_UNIT=$OUT/mspatch/unit$RAW_UNIT_MS_PATCH
fi
case "$RAW_UNIT_RELOAD_TEST" in 0|1) ;; *) echo "RAW_UNIT_RELOAD_TEST: 0 or 1, not $RAW_UNIT_RELOAD_TEST" >&2; exit 2 ;; esac
case "$GC_DUMP" in 0|1) ;; *) echo "GC_DUMP: 0 or 1, not $GC_DUMP" >&2; exit 2 ;; esac
GC_VERIFY=${GC_VERIFY:-0}
# Unit page permissions (x64): UNIT_PERMS=1 (the default) maps the raw unit's pages by their
#         PT_LOAD flags, no page writable and executable (stub/x64_mmu.h,
#         unit_perms_x64.cc); UNIT_PERMS=0 maps them all writable and
#         executable, as earlier builds did, into .lake/efi/x64-nouperms/ (for
#         comparisons only), except that under either value a read-only,
#         non-executable segment's pages are read-only at the unit window and
#         read-only and execute-disable at their identity address, and the
#         text's pages are read-only and execute-disable at their identity
#         address (the GC tables' check, gctab_x64.cc, which so refuses a
#         writable and executable segment under UNIT_PERMS=0 too).
#         UNIT_PERM_SELFTEST=1|2|3|4|5|6|7|8 with UNIT_PERMS=1:
#         the boot CPU stores to the unit's read-only data, calls into it,
#         stores to its text, stores to and then calls into its writable
#         data (a unit whose writable segment is more than one page),
#         stores to the read-only data through its identity mapping (5) or
#         calls into it there (6, on a CPU with NX), or stores to the text's
#         first page through its identity mapping (7) or calls into it there
#         (8, on a CPU with NX), and must page-fault (-upermtest1..8);
#         UNIT_PERMS_NEG=text_rw (-upneg1: the text stays writable, the boot
#         check must PANIC) or no_ap_nxe (-upneg2: the APs leave EFER.NXE
#         clear, their check must PANIC; on a CPU with NX).
UNIT_PERMS=${UNIT_PERMS:-1}
case "$UNIT_PERMS" in 0|1) ;; *) echo "UNIT_PERMS: 0 or 1, not $UNIT_PERMS" >&2; exit 2 ;; esac
UNIT_PERM_SELFTEST=${UNIT_PERM_SELFTEST:-0}
case "$UNIT_PERM_SELFTEST" in 0|1|2|3|4|5|6|7|8) ;; *) echo "UNIT_PERM_SELFTEST: 0 to 8, not $UNIT_PERM_SELFTEST" >&2; exit 2 ;; esac
UNIT_PERMS_NEG=${UNIT_PERMS_NEG:-none}
case "$UNIT_PERMS_NEG" in
  none) UNIT_PERMS_NEG_N=0 ;; text_rw) UNIT_PERMS_NEG_N=1 ;; no_ap_nxe) UNIT_PERMS_NEG_N=2 ;;
  *) echo "UNIT_PERMS_NEG: none, text_rw or no_ap_nxe, not $UNIT_PERMS_NEG" >&2; exit 2 ;;
esac
if { [ "$UNIT_PERM_SELFTEST" != 0 ] || [ "$UNIT_PERMS_NEG_N" != 0 ]; } && [ "$UNIT_PERMS" != 1 ]; then
  echo "UNIT_PERM_SELFTEST and UNIT_PERMS_NEG need UNIT_PERMS=1" >&2; exit 2
fi
# IMG-B (x64): IMGB=1 (-imgb) captures the files of \EFI\KRAKEN before
#         ExitBootServices, hashing each once, seals them read-only at
#         hand-off, and serves one only to ImgbBlob(NAME, H, n) with all three
#         matching (stub/imgb_x64.h, imgb_x64.cc). The ESP gets the files
#         tools/imgb/mkimgb.py checks and ships (tools/imgb/imgb.tsv, test
#         rows). IMGB_MAX_FILES (16) and IMGB_MAX_BYTES (8388608) bound the
#         capture (-imgbfN, -imgbbN when not the default).
#         IMGB_SELFTEST=1 (-imgbtest): the SHA-256 self-test before the
#         capture, and the self-test's rows on the boot CPU and one AP
#         (stub/imgb_selftest_x64.cc; runtime/efi/imgb_test.sh).
#         IMGB_NEG (-imgbneg-NAME), its negative controls: short (Read asks
#         one byte less), selftest (a self-test vector corrupted), nofs (no
#         file system found), noseal (no seal), nordonly (pages left
#         writable), memtype (the files in boot-services pages), apcheck
#         (the last AP's page-table root taken as another), postseal (one
#         byte of the first file changed before the seal makes it read-only:
#         the post-seal re-hash refuses the seal), and with
#         IMGB_SELFTEST=1 write1-4 (a store to a captured page or the index,
#         through its own address or a colour alias: a page fault).
#         IMGB_BOARD=1 (-imgbboard): a board image, which ships the
#         manifest's board rows (mkimgb.py --board: an empty pin is refused)
#         and no test row; without it the image ships the test rows and no
#         board row. IMGB_USER="VAR=PATH ...": the external files the rows
#         name as user:VAR (the GuC blob; never inside the repository).
#         IMGB_ESP_ARGS=FILE (with IMGB_SELFTEST=1 only): more mkesp.py
#         arguments, one per line, after the shipped files. Without IMGB=1
#         no flag and no source is added, so no object changes.
IMGB=${IMGB:-0}
case "$IMGB" in 0|1) ;; *) echo "IMGB: 0 or 1, not $IMGB" >&2; exit 2 ;; esac
IMGB_SELFTEST=${IMGB_SELFTEST:-0}
case "$IMGB_SELFTEST" in 0|1) ;; *) echo "IMGB_SELFTEST: 0 or 1, not $IMGB_SELFTEST" >&2; exit 2 ;; esac
IMGB_NEG=${IMGB_NEG:-none}
case "$IMGB_NEG" in
  none) IMGB_NEG_N=0 ;; short) IMGB_NEG_N=1 ;; selftest) IMGB_NEG_N=2 ;; nofs) IMGB_NEG_N=3 ;;
  noseal) IMGB_NEG_N=4 ;; nordonly) IMGB_NEG_N=5 ;; memtype) IMGB_NEG_N=6 ;;
  write1) IMGB_NEG_N=7 ;; write2) IMGB_NEG_N=8 ;; write3) IMGB_NEG_N=9 ;; write4) IMGB_NEG_N=10 ;;
  apcheck) IMGB_NEG_N=11 ;; postseal) IMGB_NEG_N=12 ;;
  *) echo "IMGB_NEG: none, short, selftest, nofs, noseal, nordonly, memtype, apcheck, postseal or write1-4, not $IMGB_NEG" >&2; exit 2 ;;
esac
IMGB_MAX_FILES=${IMGB_MAX_FILES:-16}
IMGB_MAX_BYTES=${IMGB_MAX_BYTES:-8388608}
case "$IMGB_MAX_FILES" in ''|*[!0-9]*|0) echo "IMGB_MAX_FILES: a positive number, not $IMGB_MAX_FILES" >&2; exit 2 ;; esac
case "$IMGB_MAX_BYTES" in ''|*[!0-9]*|0) echo "IMGB_MAX_BYTES: a positive number, not $IMGB_MAX_BYTES" >&2; exit 2 ;; esac
IMGB_ESP_ARGS=${IMGB_ESP_ARGS:-}
IMGB_BOARD=${IMGB_BOARD:-0}
case "$IMGB_BOARD" in 0|1) ;; *) echo "IMGB_BOARD: 0 or 1, not $IMGB_BOARD" >&2; exit 2 ;; esac
IMGB_USER=${IMGB_USER:-}
if [ "$IMGB" != 1 ] && { [ "$IMGB_SELFTEST" != 0 ] || [ "$IMGB_NEG_N" != 0 ] || [ -n "$IMGB_ESP_ARGS" ] ||
                         [ "$IMGB_BOARD" != 0 ] || [ -n "$IMGB_USER" ] ||
                         [ "$IMGB_MAX_FILES" != 16 ] || [ "$IMGB_MAX_BYTES" != 8388608 ]; }; then
  echo "IMGB_SELFTEST, IMGB_NEG, IMGB_ESP_ARGS, IMGB_BOARD, IMGB_USER and IMGB_MAX_* need IMGB=1" >&2; exit 2
fi
if [ -n "$IMGB_ESP_ARGS" ] && [ "$IMGB_SELFTEST" != 1 ]; then
  echo "IMGB_ESP_ARGS: test images only (IMGB_SELFTEST=1)" >&2; exit 2
fi
if [ "$IMGB_BOARD" = 1 ] && { [ "$IMGB_SELFTEST" != 0 ] || [ "$IMGB_NEG_N" != 0 ]; }; then
  echo "IMGB_BOARD=1: a board image, without IMGB_SELFTEST or IMGB_NEG" >&2; exit 2
fi
if [ "$IMGB_BOARD" = 1 ] && { [ "$MSTEST" != 0 ] || [ "$RAW_UNIT_MS_PATCH" != 0 ]; }; then
  echo "IMGB_BOARD=1: a board image, without MSTEST or RAW_UNIT_MS_PATCH (test builds)" >&2; exit 2
fi
if [ "$IMGB_NEG_N" -ge 7 ] && [ "$IMGB_NEG_N" -le 10 ] && [ "$IMGB_SELFTEST" != 1 ]; then
  echo "IMGB_NEG=write1-4 needs IMGB_SELFTEST=1" >&2; exit 2
fi
# IOAPIC_TEST=1|no_ret (x64; a test build, in the default image's
#         directory): MaskIoApics writes every entry once more through
#         IoApicWrite and checks the select and the mask after each, and
#         prints "ioapic: write test: ... ok"; no_ret also assembles
#         IoApicWrite without its ret, so the line must say FAILED.
IOAPIC_TEST=${IOAPIC_TEST:-0}
case "$IOAPIC_TEST" in 0|1|no_ret) ;; *) echo "IOAPIC_TEST: 0, 1 or no_ret, not $IOAPIC_TEST" >&2; exit 2 ;; esac
# WINDOW_NEG=1 (x64; a test build, in the default image's directory):
#         MirrorLowerHalf reads the slot window's firmware PML4 entry as
#         nonzero, so the boot must stop at its "runtime windows" line.
WINDOW_NEG=${WINDOW_NEG:-0}
case "$WINDOW_NEG" in 0|1) ;; *) echo "WINDOW_NEG: 0 or 1, not $WINDOW_NEG" >&2; exit 2 ;; esac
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
GC_VERIFY_KNEG=${GC_VERIFY_KNEG:-none}
case "$GC_VERIFY_KNEG" in none) GC_VERIFY_KNEG_N=0 ;; unit_pc) GC_VERIFY_KNEG_N=1 ;; *) echo "GC_VERIFY_KNEG: none or unit_pc, not $GC_VERIFY_KNEG" >&2; exit 2 ;; esac
if [ "$GC_VERIFY_KNEG_N" != 0 ] && [ "$GC_VERIFY" = 0 ]; then
  echo "GC_VERIFY_KNEG needs GC_VERIFY" >&2; exit 2
fi
GC_VERIFY_APFIRST=${GC_VERIFY_APFIRST:-0}
case "$GC_VERIFY_APFIRST" in 0|1) ;; *) echo "GC_VERIFY_APFIRST: 0 or 1, not $GC_VERIFY_APFIRST" >&2; exit 2 ;; esac
if [ "$GC_VERIFY_APFIRST" = 1 ] && [ "$GC_VERIFY" = 0 ]; then
  echo "GC_VERIFY_APFIRST needs GC_VERIFY" >&2; exit 2
fi
GC_VERIFY_ALLCPU=${GC_VERIFY_ALLCPU:-0}
case "$GC_VERIFY_ALLCPU" in 0|1|2) ;; *) echo "GC_VERIFY_ALLCPU: 0, 1 or 2, not $GC_VERIFY_ALLCPU" >&2; exit 2 ;; esac
if [ "$GC_VERIFY_ALLCPU" != 0 ] && { [ "$GC_VERIFY" = 0 ] || [ "$GC_VERIFY_APFIRST" = 1 ]; }; then
  echo "GC_VERIFY_ALLCPU needs GC_VERIFY, and not GC_VERIFY_APFIRST" >&2; exit 2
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
BOARD_INV_TIME=${BOARD_INV_TIME:-0}
BOARD_GFX_READOUT=${BOARD_GFX_READOUT:-0}
case "$BOARD_GFX_READOUT" in 0|1|2|3) ;; *) echo "BOARD_GFX_READOUT: 0 to 3, not $BOARD_GFX_READOUT" >&2; exit 2 ;; esac
GFXRO_HOLD_S=${GFXRO_HOLD_S:-30}
case "$GFXRO_HOLD_S" in [1-9]|[1-9][0-9]) ;; *) echo "GFXRO_HOLD_S: 1 to 99, not $GFXRO_HOLD_S" >&2; exit 2 ;; esac
GFXRO_CYCLES=${GFXRO_CYCLES:-2}
case "$GFXRO_CYCLES" in [1-9]) ;; *) echo "GFXRO_CYCLES: 1 to 9, not $GFXRO_CYCLES" >&2; exit 2 ;; esac
if [ "$BOARD_GFX_READOUT" != 0 ]; then
  if [ "$BOARD_IOMMU_CHECK" = 1 ] || [ "${DB_SELFTEST:-0}" != 0 ] || [ "${IR_SELFTEST:-0}" != 0 ] ||
     [ "${RAW_UNIT_START:-none}" != none ]; then
    echo "BOARD_GFX_READOUT=$BOARD_GFX_READOUT: not with BOARD_IOMMU_CHECK, DB_SELFTEST, IR_SELFTEST or RAW_UNIT_START" >&2
    exit 2
  fi
fi
BOARD_GFX_FLIP=${BOARD_GFX_FLIP:-0}
case "$BOARD_GFX_FLIP" in 0|1) ;; *) echo "BOARD_GFX_FLIP: 0 or 1, not $BOARD_GFX_FLIP" >&2; exit 2 ;; esac
GB2_TEST=${GB2_TEST:-0}
case "$GB2_TEST" in 0|1|2|4|5|6) ;; *) echo "GB2_TEST: 0, 1, 2, 4, 5 or 6, not $GB2_TEST" >&2; exit 2 ;; esac
BOARD_P2P_TARGETS=${BOARD_P2P_TARGETS:-}
if [ "$GB2_TEST" = 4 ] || [ "$GB2_TEST" = 6 ]; then
  if [ -z "$BOARD_P2P_TARGETS" ]; then
    echo "GB2_TEST=$GB2_TEST: needs BOARD_P2P_TARGETS (comma-separated sibling BAR addresses in hex, from the board facts)" >&2; exit 2
  fi
  # Each element: 0x and hex digits, page-aligned (a decimal or unaligned
  # value would make the probe read an address the sheet never meant).
  if ! printf '%s\n' "$BOARD_P2P_TARGETS" | awk -F, '{ for (i = 1; i <= NF; i++) if ($i !~ /^0[xX][0-9a-fA-F]*000$/) exit 1 }'; then
    echo "BOARD_P2P_TARGETS: page-aligned 0x-hex addresses separated by commas, not $BOARD_P2P_TARGETS" >&2; exit 2
  fi
  if ! printf '%s\n' "$BOARD_P2P_TARGETS" | awk -F, 'NF > 8 { exit 1 }'; then
    echo "BOARD_P2P_TARGETS: at most 8 addresses (the probe's summary holds 8), not $BOARD_P2P_TARGETS" >&2; exit 2
  fi
fi
# GB_FORCE_DSM=1 (QEMU rows only, never a board image): the page-flip and
# cursor images take the stolen-memory path although no reserved region
# covers the stolen memory (QEMU's DMAR has none), with test mappings.
GB_FORCE_DSM=${GB_FORCE_DSM:-0}
case "$GB_FORCE_DSM" in 0|1) ;; *) echo "GB_FORCE_DSM: 0 or 1, not $GB_FORCE_DSM" >&2; exit 2 ;; esac
if [ "$GB_FORCE_DSM" = 1 ] && [ "$BOARD_GFX_FLIP" != 1 ]; then
  echo "GB_FORCE_DSM=1: only with BOARD_GFX_FLIP=1" >&2; exit 2
fi
BOARD_GFX_GUC=${BOARD_GFX_GUC:-0}
case "$BOARD_GFX_GUC" in 0|1) ;; *) echo "BOARD_GFX_GUC: 0 or 1, not $BOARD_GFX_GUC" >&2; exit 2 ;; esac
GB5_TEST=${GB5_TEST:-0}
case "$GB5_TEST" in 0|1|2|3|4) ;; *) echo "GB5_TEST: 0, 1, 2, 3 or 4, not $GB5_TEST" >&2; exit 2 ;; esac
GB5_CT_DROP=${GB5_CT_DROP:-0}
case "$GB5_CT_DROP" in 0|1|2) ;; *) echo "GB5_CT_DROP: 0, 1 or 2, not $GB5_CT_DROP" >&2; exit 2 ;; esac
if [ "$GB5_CT_DROP" != 0 ] && [ "$BOARD_GFX_GUC" != 1 ]; then
  echo "GB5_CT_DROP=$GB5_CT_DROP: only with BOARD_GFX_GUC=1" >&2; exit 2
fi
BOARD_GFX_GUC_FILE=${BOARD_GFX_GUC_FILE:-}
BOARD_GFX_GUC_BYTES=${BOARD_GFX_GUC_BYTES:-}
BOARD_GFX_GUC_SHA256=${BOARD_GFX_GUC_SHA256:-}
if [ "$BOARD_GFX_GUC" = 1 ]; then
  # The fence: the embed exists only in the GuC test image's configuration.
  if [ "$BOARD_GFX_FLIP" != 1 ] || [ "$GB2_TEST" != 0 ] || [ "${BOARD_GFX_CURSOR:-0}" != 0 ]; then
    echo "BOARD_GFX_GUC=1: only with BOARD_GFX_FLIP=1 and GB2_TEST=0, not with BOARD_GFX_CURSOR (a test image; the product path is IMG-B)" >&2; exit 2
  fi
  if [ -z "$BOARD_GFX_GUC_FILE" ]; then
    echo "BOARD_GFX_GUC=1: needs BOARD_GFX_GUC_FILE (the GuC blob or its .zst, a path outside the repository; no default)" >&2; exit 2
  fi
  if [ ! -f "$BOARD_GFX_GUC_FILE" ] || [ ! -r "$BOARD_GFX_GUC_FILE" ]; then
    echo "BOARD_GFX_GUC_FILE: not a readable regular file" >&2; exit 2
  fi
  # Inside the repository, either as named (.. folded, symlinks kept: a link
  # in the repository) or after resolving every symlink (a link outside
  # pointing in): refused (the blob is never committed). The trailing /
  # keeps a sibling directory legal.
  guc_real=$(readlink -f -- "$BOARD_GFX_GUC_FILE")
  guc_named=$(realpath -s -- "$BOARD_GFX_GUC_FILE")
  guc_root=$(cd "$ROOT" && pwd -P)
  guc_root_l=$(cd "$ROOT" && pwd -L)
  for guc_p in "$guc_real" "$guc_named"; do
    case "$guc_p/" in "$guc_root"/*|"$guc_root_l"/*)
      echo "BOARD_GFX_GUC_FILE: inside the repository; the blob must stay outside it" >&2; exit 2 ;;
    esac
  done
  if [ -z "$BOARD_GFX_GUC_BYTES" ]; then
    echo "BOARD_GFX_GUC=1: needs BOARD_GFX_GUC_BYTES (the decompressed blob's size in decimal; no default)" >&2; exit 2
  fi
  if ! printf '%s\n' "$BOARD_GFX_GUC_BYTES" | awk '{ exit !($0 ~ /^[1-9][0-9]*$/ && length($0) <= 7 && $0 + 0 >= 8 && $0 + 0 <= 2097152) }'; then
    echo "BOARD_GFX_GUC_BYTES: decimal 8 to 2097152 without leading zeros, not $BOARD_GFX_GUC_BYTES" >&2; exit 2
  fi
  if [ -z "$BOARD_GFX_GUC_SHA256" ]; then
    echo "BOARD_GFX_GUC=1: needs BOARD_GFX_GUC_SHA256 (the decompressed blob's sha256, 64 hex digits; no default)" >&2; exit 2
  fi
  if ! printf '%s\n' "$BOARD_GFX_GUC_SHA256" | awk '{ exit !(length($0) == 64 && $0 !~ /[^0-9a-fA-F]/) }'; then
    echo "BOARD_GFX_GUC_SHA256: 64 hex digits, not $BOARD_GFX_GUC_SHA256" >&2; exit 2
  fi
  BOARD_GFX_GUC_SHA256=$(printf '%s' "$BOARD_GFX_GUC_SHA256" | tr A-F a-f)
  # The bytes: decompressed (a .zst) or as they are, measured without a copy;
  # a zstd failure (a truncated or corrupt .zst) stops the build.
  guc_cat() {
    case "$BOARD_GFX_GUC_FILE" in *.zst) zstd -q -dc -- "$BOARD_GFX_GUC_FILE" ;; *) cat -- "$BOARD_GFX_GUC_FILE" ;; esac
  }
  if ! guc_n=$(guc_cat | wc -c) || ! guc_h=$(guc_cat | sha256sum); then
    echo "BOARD_GFX_GUC_FILE: could not be read or decompressed (zstd -dc failed)" >&2; exit 2
  fi
  guc_n=$(printf '%s' "$guc_n" | tr -d ' ')
  guc_h=${guc_h%% *}
  if [ "$guc_n" != "$BOARD_GFX_GUC_BYTES" ]; then
    echo "BOARD_GFX_GUC_BYTES: the file has $guc_n bytes, not $BOARD_GFX_GUC_BYTES" >&2; exit 2
  fi
  if [ "$guc_h" != "$BOARD_GFX_GUC_SHA256" ]; then
    echo "BOARD_GFX_GUC_SHA256: the file's sha256 is $guc_h, not $BOARD_GFX_GUC_SHA256" >&2; exit 2
  fi
fi
if [ "$GB5_TEST" != 0 ] && [ "$BOARD_GFX_GUC" != 1 ]; then
  echo "GB5_TEST=$GB5_TEST: only with BOARD_GFX_GUC=1" >&2; exit 2
fi
BOARD_GFX_RCS=${BOARD_GFX_RCS:-0}
case "$BOARD_GFX_RCS" in 0|1) ;; *) echo "BOARD_GFX_RCS: 0 or 1, not $BOARD_GFX_RCS" >&2; exit 2 ;; esac
GB6_TEST=${GB6_TEST:-0}
case "$GB6_TEST" in 0|1|2|3|4|5|6) ;; *) echo "GB6_TEST: 0 to 6, not $GB6_TEST" >&2; exit 2 ;; esac
if [ "$BOARD_GFX_RCS" = 1 ] && { [ "$BOARD_GFX_GUC" != 1 ] || [ "$GB5_TEST" != 0 ]; }; then
  echo "BOARD_GFX_RCS=1: only with BOARD_GFX_GUC=1 and GB5_TEST=0 (a test image; the product path is IMG-B)" >&2; exit 2
fi
BOARD_GFX_WIN=${BOARD_GFX_WIN:-0}
case "$BOARD_GFX_WIN" in 0|1|2|3) ;; *) echo "BOARD_GFX_WIN: 0 to 3, not $BOARD_GFX_WIN" >&2; exit 2 ;; esac
GB7_TEST=${GB7_TEST:-0}
case "$GB7_TEST" in 0|1|2|3|4|5|6|7|8|9) ;; *) echo "GB7_TEST: 0 to 9, not $GB7_TEST" >&2; exit 2 ;; esac
if { [ "$BOARD_GFX_WIN" = 1 ] || [ "$BOARD_GFX_WIN" = 2 ]; } && { [ "$BOARD_GFX_GUC" != 1 ] || [ "$GB5_TEST" != 0 ] || [ "$BOARD_GFX_RCS" = 1 ]; }; then
  echo "BOARD_GFX_WIN=$BOARD_GFX_WIN: only with BOARD_GFX_GUC=1 and GB5_TEST=0, not with BOARD_GFX_RCS (a test image; the product path is a driver unit)" >&2; exit 2
fi
if [ "$BOARD_GFX_WIN" = 3 ] && { [ "$BOARD_GFX_RCS" != 1 ] || [ "$GB6_TEST" != 0 ]; }; then
  echo "BOARD_GFX_WIN=3: only with BOARD_GFX_RCS=1 and GB6_TEST=0 (the cube window draws with GB-6's render context)" >&2; exit 2
fi
if { [ "$GB7_TEST" = 7 ] || [ "$GB7_TEST" = 8 ]; } && [ "$BOARD_GFX_WIN" != 3 ]; then
  echo "GB7_TEST=$GB7_TEST: only with BOARD_GFX_WIN=3 (the cube window)" >&2; exit 2
fi
GB7T_RCS_ONESHOT=${GB7T_RCS_ONESHOT:-0}
case "$GB7T_RCS_ONESHOT" in 0|1) ;; *) echo "GB7T_RCS_ONESHOT: 0 or 1, not $GB7T_RCS_ONESHOT" >&2; exit 2 ;; esac
if [ "$GB7T_RCS_ONESHOT" = 1 ] && [ "$BOARD_GFX_WIN" != 3 ]; then
  echo "GB7T_RCS_ONESHOT=1: only with BOARD_GFX_WIN=3" >&2; exit 2
fi
GB7_SHORT=${GB7_SHORT:-0}
case "$GB7_SHORT" in 0|1) ;; *) echo "GB7_SHORT: 0 or 1, not $GB7_SHORT" >&2; exit 2 ;; esac
if [ "$GB7_SHORT" != 0 ] && [ "$BOARD_GFX_WIN" = 0 ]; then
  echo "GB7_SHORT=$GB7_SHORT: only with BOARD_GFX_WIN=1, 2 or 3" >&2; exit 2
fi
if [ "$GB7_TEST" != 0 ] && [ "$BOARD_GFX_WIN" = 0 ]; then
  echo "GB7_TEST=$GB7_TEST: only with BOARD_GFX_WIN=1, 2 or 3" >&2; exit 2
fi
if { [ "$GB7_TEST" = 5 ] || [ "$GB7_TEST" = 6 ]; } && [ "$BOARD_GFX_WIN" != 2 ]; then
  echo "GB7_TEST=$GB7_TEST: only with BOARD_GFX_WIN=2 (the console)" >&2; exit 2
fi
GB7_KEYS=${GB7_KEYS:-0}
case "$GB7_KEYS" in 0|1) ;; *) echo "GB7_KEYS: 0 or 1, not $GB7_KEYS" >&2; exit 2 ;; esac
if [ "$GB7_KEYS" = 1 ] && { [ "$BOARD_GFX_WIN" != 2 ] || [ "${BOARD_HID_MBOX:-0}" != 1 ]; }; then
  echo "GB7_KEYS=1: only with BOARD_GFX_WIN=2 and BOARD_HID_MBOX=1 (the console's keys from the HID mailbox)" >&2; exit 2
fi
GB7_STATS=${GB7_STATS:-0}
case "$GB7_STATS" in 0|1) ;; *) echo "GB7_STATS: 0 or 1, not $GB7_STATS" >&2; exit 2 ;; esac
if [ "$GB7_STATS" = 1 ] && [ "$BOARD_GFX_WIN" != 2 ] && [ "$BOARD_GFX_WIN" != 3 ]; then
  echo "GB7_STATS=1: only with BOARD_GFX_WIN=2 or 3 (the stats window uses the console's font)" >&2; exit 2
fi
if [ "$GB7_TEST" = 9 ] && [ "$GB7_STATS" != 1 ]; then
  echo "GB7_TEST=9: only with GB7_STATS=1 (the stats window)" >&2; exit 2
fi
GB7_HOLIDAY=${GB7_HOLIDAY:-0}
case "$GB7_HOLIDAY" in 0|1) ;; *) echo "GB7_HOLIDAY: 0 or 1, not $GB7_HOLIDAY" >&2; exit 2 ;; esac
if [ "$GB7_HOLIDAY" = 1 ] && { [ "$BOARD_GFX_WIN" != 3 ] || [ "$GB7_TEST" = 7 ] || [ "$GB7_TEST" = 8 ]; }; then
  echo "GB7_HOLIDAY=1: only with BOARD_GFX_WIN=3 (the tree is drawn in the cube window) and not with the cube's GB7_TEST 7 or 8" >&2; exit 2
fi
if [ "$GB6_TEST" != 0 ] && [ "$BOARD_GFX_RCS" != 1 ]; then
  echo "GB6_TEST=$GB6_TEST: only with BOARD_GFX_RCS=1" >&2; exit 2
fi
for guc_knob in BOARD_GFX_GUC_FILE BOARD_GFX_GUC_BYTES BOARD_GFX_GUC_SHA256; do
  if [ -n "${!guc_knob}" ] && [ "$BOARD_GFX_GUC" != 1 ]; then
    echo "$guc_knob: only with BOARD_GFX_GUC=1" >&2; exit 2
  fi
done
BOARD_GFX_CURSOR=${BOARD_GFX_CURSOR:-0}
case "$BOARD_GFX_CURSOR" in 0|1) ;; *) echo "BOARD_GFX_CURSOR: 0 or 1, not $BOARD_GFX_CURSOR" >&2; exit 2 ;; esac
GB3_TEST=${GB3_TEST:-0}
case "$GB3_TEST" in 0|1|2|3|4|5) ;; *) echo "GB3_TEST: 0 to 5, not $GB3_TEST" >&2; exit 2 ;; esac
BOARD_GFX_CURSOR_WM=${BOARD_GFX_CURSOR_WM:-}
if [ "$BOARD_GFX_CURSOR" = 1 ]; then
  if [ "$BOARD_GFX_FLIP" != 1 ] || [ "$GB2_TEST" != 0 ]; then
    echo "BOARD_GFX_CURSOR=1: only with BOARD_GFX_FLIP=1 and GB2_TEST=0" >&2; exit 2
  fi
  if [ -z "$BOARD_GFX_CURSOR_WM" ]; then
    echo "BOARD_GFX_CURSOR=1: needs BOARD_GFX_CURSOR_WM (plane 1 level 0 watermark, plane 1 buffer, cursor level 0 watermark, cursor buffer: four 0x-hex values from the run sheet)" >&2; exit 2
  fi
  # Watermark: enable 31, lines 21:14, blocks 10:0; buffer: end 26:16, start
  # 10:0, bits 31:27 and 15:11 zero.
  why=$(printf '%s\n' "$BOARD_GFX_CURSOR_WM" | awk -F, '
    function h(s,  k, n, c) { n = 0; for (k = 3; k <= length(s); k++) { c = index("0123456789abcdef", tolower(substr(s, k, 1))) - 1; n = n * 16 + c }; return n }
    NF != 4 { print "four values, not " NF; exit }
    { for (i = 1; i <= 4; i++) if (!($i ~ /^0[xX][0-9a-fA-F]+$/ && length($i) <= 10)) { print "value " i " is not 0x-hex of at most 8 digits: " $i; exit }
      for (i = 1; i <= 4; i++) v[i] = h($i)
      for (i = 1; i <= 3; i += 2) { if (v[i] < 2147483648) { print "watermark " i " lacks the enable bit 31"; exit }
                                    if (v[i] % 2048 == 0) { print "watermark " i " has no blocks"; exit } }
      for (i = 2; i <= 4; i += 2) { e = int(v[i] / 65536); s = v[i] % 65536
                                    if (int(e / 2048) != 0 || int(s / 2048) != 0) { print "buffer " i " has bits set in 31:27 or 15:11"; exit }
                                    if (s > e) { print "buffer " i " starts after its end"; exit }
                                    st[i] = s; en[i] = e }
      if (st[2] != 0) { print "plane 1 buffer must start at block 0"; exit }
      if (st[4] <= en[2]) { print "cursor buffer must start after plane 1 buffer (overlap)"; exit }
      if (v[1] % 2048 >= en[2] - st[2] + 1) { print "plane 1 watermark blocks not below its allocation"; exit }
      if (v[3] % 2048 >= en[4] - st[4] + 1) { print "cursor watermark blocks not below its allocation"; exit } }')
  if [ -n "$why" ]; then echo "BOARD_GFX_CURSOR_WM: $why ($BOARD_GFX_CURSOR_WM)" >&2; exit 2; fi
fi
BOARD_GFX_CURSOR_SRC=${BOARD_GFX_CURSOR_SRC:-0}
case "$BOARD_GFX_CURSOR_SRC" in 0|1|2) ;; *) echo "BOARD_GFX_CURSOR_SRC: 0, 1 or 2, not $BOARD_GFX_CURSOR_SRC" >&2; exit 2 ;; esac
if [ "$BOARD_GFX_CURSOR_SRC" = 1 ] && { [ "${BOARD_HID_MBOX:-0}" != 1 ] || [ ! -f "$(dirname "$0")/stub/hid_mbox_x64.h" ]; }; then
  echo "BOARD_GFX_CURSOR_SRC=1: needs BOARD_HID_MBOX=1 (the pointer mailbox)" >&2; exit 2
fi
if [ "$BOARD_GFX_CURSOR_SRC" != 0 ] && [ "$BOARD_GFX_CURSOR" != 1 ]; then
  echo "BOARD_GFX_CURSOR_SRC=$BOARD_GFX_CURSOR_SRC: only with BOARD_GFX_CURSOR=1" >&2; exit 2
fi
if [ "$GB3_TEST" = 4 ] && [ "$BOARD_GFX_CURSOR_SRC" = 0 ]; then
  echo "GB3_TEST=4: only with BOARD_GFX_CURSOR_SRC=1 or 2" >&2; exit 2
fi
if [ "$GB3_TEST" != 0 ] && [ "$BOARD_GFX_CURSOR" != 1 ]; then
  echo "GB3_TEST=$GB3_TEST: only with BOARD_GFX_CURSOR=1" >&2; exit 2
fi
if [ -n "$BOARD_GFX_CURSOR_WM" ] && [ "$BOARD_GFX_CURSOR" != 1 ]; then
  echo "BOARD_GFX_CURSOR_WM: only with BOARD_GFX_CURSOR=1" >&2; exit 2
fi
if [ "$GB2_TEST" != 0 ] && [ "$BOARD_GFX_FLIP" != 1 ]; then
  echo "GB2_TEST=$GB2_TEST: only with BOARD_GFX_FLIP=1" >&2; exit 2
fi
if [ "$BOARD_GFX_FLIP" = 1 ]; then
  if [ "${DMAR_ALL_UNITS:-0}" != 1 ] || [ "$BOARD_GFX_READOUT" != 0 ] || [ "$BOARD_IOMMU_CHECK" = 1 ] ||
     [ "${DB_SELFTEST:-0}" != 0 ] || [ "${IR_SELFTEST:-0}" != 0 ] ||
     { [ "${RAW_UNIT_START:-none}" != none ] && ! { { [ "${BOARD_GFX_CURSOR_SRC:-0}" = 1 ] || [ "${GB7_KEYS:-0}" = 1 ]; } && [ "${BOARD_HID_MBOX:-0}" = 1 ]; }; }; then
    echo "BOARD_GFX_FLIP=1: only with DMAR_ALL_UNITS=1; not with BOARD_GFX_READOUT, BOARD_IOMMU_CHECK, DB_SELFTEST, IR_SELFTEST or RAW_UNIT_START (a unit start only with BOARD_GFX_CURSOR_SRC=1 or GB7_KEYS=1, and BOARD_HID_MBOX=1)" >&2
    exit 2
  fi
fi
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
if ! [[ "$HEAP_MB" =~ ^[1-9][0-9]{0,6}$ ]] || [ "$HEAP_MB" -gt 4194303 ]; then
  echo "HEAP_MB: 1 to 4194303, not $HEAP_MB" >&2; exit 2
fi
# (No leading zero: the C side takes HEAP_MB as a decimal literal, KRAKEN_HEAP_MB.)
LOS=${LOS:-0}
case "$LOS" in 0|1) ;; *) echo "LOS: 0 or 1, not $LOS" >&2; exit 2 ;; esac
if [ "$LOS" = 1 ] && [ "$HEAP_MB" -gt 32768 ]; then
  echo "HEAP_MB: 1 to 32768 with LOS=1, not $HEAP_MB" >&2; exit 2
fi
LOS_SELFTEST=${LOS_SELFTEST:-0}
LOS_NEG=${LOS_NEG:-none}
LOS_PARK_TEST=${LOS_PARK_TEST:-0}
case "$LOS:$LOS_SELFTEST:$LOS_PARK_TEST" in
  ?:?:0|1:0:1) ;;
  *) echo "LOS_PARK_TEST: 0, or 1 with LOS=1 and LOS_SELFTEST=0" >&2; exit 2 ;;
esac
if [ "$LOS_NEG" = no_wake ] && [ "$LOS_PARK_TEST" != 1 ]; then
  echo "LOS_NEG=no_wake needs LOS_PARK_TEST=1 (its watchdog ends the row; without it a parked allocation hangs)" >&2; exit 2
fi
if [ "$LOS_NEG" = words_late ] && [ "$LOS_PARK_TEST" != 1 ]; then
  echo "LOS_NEG=words_late needs LOS_PARK_TEST=1 (its release is the park test's, before the next take)" >&2; exit 2
fi
for n in held_leak count_first; do
  if [ "$LOS_NEG" = "$n" ] && [ "$LOS_PARK_TEST" != 1 ]; then
    echo "LOS_NEG=$n needs LOS_PARK_TEST=1 (its release and its watchdog are the park test's)" >&2; exit 2
  fi
done
if [ "$LOS_NEG" = undo_free ]; then echo "LOS_NEG=undo_free: removed with the partial-map undo" >&2; exit 2; fi
if [ "$LOS_NEG" = no_raise ]; then echo "LOS_NEG=no_raise: removed with the large take's raise" >&2; exit 2; fi

case "$LOS:$LOS_SELFTEST:$LOS_NEG" in
  ?:0:none|1:1:none|1:1:reuse_before_tag|1:1:free_at_unmap|1:1:skip_zero|1:1:release_twice|1:1:ready_twice|1:1:no_zeroer) ;;
  1:1:rearm_first) ;;
  1:0:no_wake|1:0:words_late|1:0:held_leak|1:0:count_first|1:0:park_charged|1:0:dom_los_dropped) ;;
  1:0:reclaim_skips_l|1:0:backstop_skips_l|1:0:l_backstop|1:0:l_no_rec|1:0:l_list_marked) ;;
  ?:?:rescan_skips_l|?:?:l_push_lost)
    echo "LOS_NEG=$LOS_NEG: removed with the single mark queue's Rescan (backstop_skips_l and l_backstop are its successors)" >&2; exit 2 ;;
  *) echo "LOS_SELFTEST: 0, or 1 with LOS=1; LOS_NEG (with LOS_SELFTEST=1): reuse_before_tag, free_at_unmap, skip_zero, release_twice, ready_twice, no_zeroer or rearm_first; (with LOS=1, LOS_SELFTEST=0): no_wake, words_late, held_leak, count_first, park_charged, dom_los_dropped, reclaim_skips_l, backstop_skips_l, l_backstop, l_no_rec or l_list_marked" >&2; exit 2 ;;
esac
BLOCK_KB=${BLOCK_KB:-256}
case "$BLOCK_KB" in 256|512|1024|2048) ;; *) echo "BLOCK_KB: 256, 512, 1024 or 2048, not $BLOCK_KB" >&2; exit 2 ;; esac
DEVMEM_SELFTEST=${DEVMEM_SELFTEST:-0}
case "$DEVMEM_SELFTEST" in 0|1) ;; *) echo "DEVMEM_SELFTEST: 0 or 1, not $DEVMEM_SELFTEST" >&2; exit 2 ;; esac
IRQ_SELFTEST=${IRQ_SELFTEST:-0}
DMAR_AWAIT_TEST=${DMAR_AWAIT_TEST:-0}
GROW_REPORT=${GROW_REPORT:-0}
case "$GROW_REPORT" in 0|1) ;; *) echo "GROW_REPORT: 0 or 1, not $GROW_REPORT" >&2; exit 2 ;; esac
case "$DMAR_AWAIT_TEST" in 0|1) ;; *) echo "DMAR_AWAIT_TEST: 0 or 1, not $DMAR_AWAIT_TEST" >&2; exit 2 ;; esac
TRAP_IST1=${TRAP_IST1:-0}
case "$TRAP_IST1" in 0|1) ;; *) echo "TRAP_IST1: 0 or 1, not $TRAP_IST1" >&2; exit 2 ;; esac
MTRR_REFUSE=${MTRR_REFUSE:-1}
case "$MTRR_REFUSE" in 0|1) ;; *) echo "MTRR_REFUSE: 0 or 1, not $MTRR_REFUSE" >&2; exit 2 ;; esac
PANIC_LINE0=${PANIC_LINE0:-0}
case "$PANIC_LINE0" in 0|1) ;; *) echo "PANIC_LINE0: 0 or 1, not $PANIC_LINE0" >&2; exit 2 ;; esac
if [ "$PANIC_LINE0" = 1 ] && [ "${GC_MARKER:-0}" != 0 ]; then echo "PANIC_LINE0=1: not with GC_MARKER (a test build)" >&2; exit 2; fi
SECTION_GC=${SECTION_GC:-0}
case "$SECTION_GC" in 0|1) ;; *) echo "SECTION_GC: 0 or 1, not $SECTION_GC" >&2; exit 2 ;; esac
if [ "$SECTION_GC" = 1 ] && [ "${GC_MARKER:-0}" != 0 ]; then echo "SECTION_GC=1: not with GC_MARKER (a test build)" >&2; exit 2; fi
MTRR_NEG=${MTRR_NEG:-none}
case "$MTRR_NEG" in
  none) MTRR_NEG_N=0 ;;
  force) MTRR_NEG_N=1 ;;
  uc_ram) MTRR_NEG_N=2 ;;
  pat_ram) MTRR_NEG_N=3 ;;
  *) echo "MTRR_NEG: none, force, uc_ram or pat_ram, not $MTRR_NEG" >&2; exit 2 ;;
esac
DB_SELFTEST=${DB_SELFTEST:-0}
case "$DB_SELFTEST" in 0|1) ;; *) echo "DB_SELFTEST: 0 or 1, not $DB_SELFTEST" >&2; exit 2 ;; esac
DB_SELFTEST_ROUNDS=${DB_SELFTEST_ROUNDS:-1000000}
if ! [[ "$DB_SELFTEST_ROUNDS" =~ ^[1-9][0-9]{0,7}$ ]]; then
  echo "DB_SELFTEST_ROUNDS: 1 to 99999999, not $DB_SELFTEST_ROUNDS" >&2; exit 2
fi
IR_SELFTEST=${IR_SELFTEST:-0}
case "$IR_SELFTEST" in
  0|1|2|3) ;; *) echo "IR_SELFTEST: 0, 1, 2 or 3, not $IR_SELFTEST" >&2; exit 2 ;;
esac
DMAR_NEG=${DMAR_NEG:-none}
case "$DMAR_NEG$IR_SELFTEST" in
  none?|ir_other[13]|other_unit[13]|no_eim?) ;;
  *) echo "DMAR_NEG: none, no_eim, or ir_other or other_unit with IR_SELFTEST=1 or 3" >&2; exit 2 ;;
esac
DMAR_ALL_UNITS=${DMAR_ALL_UNITS:-0}
case "$DMAR_ALL_UNITS" in
  0|1) ;; *) echo "DMAR_ALL_UNITS: 0 or 1, not $DMAR_ALL_UNITS" >&2; exit 2 ;;
esac
if [ "$IR_SELFTEST" = 3 ] && [ "$DMAR_ALL_UNITS" != 1 ]; then
  echo "IR_SELFTEST=3: only with DMAR_ALL_UNITS=1 (the unit must block)" >&2; exit 2
fi
IR_TABLE_TEST=${IR_TABLE_TEST:-0}
case "$IR_TABLE_TEST" in
  0|1|2) ;; *) echo "IR_TABLE_TEST: 0, 1 or 2, not $IR_TABLE_TEST" >&2; exit 2 ;;
esac
if [ "$IR_TABLE_TEST" != 0 ] && { [ "$IR_SELFTEST" != 1 ] || [ "${IR_TO_AP:-0}" = 1 ]; }; then
  echo "IR_TABLE_TEST: only with IR_SELFTEST=1, and not with IR_TO_AP=1 (its entry 2 is fixed)" >&2; exit 2
fi
IR_LINE_MOVE=${IR_LINE_MOVE:-0}
case "$IR_LINE_MOVE" in 0|1) ;; *) echo "IR_LINE_MOVE: 0 or 1, not $IR_LINE_MOVE" >&2; exit 2 ;; esac
if [ "$IR_LINE_MOVE" = 1 ] && { [ "$IR_SELFTEST" != 1 ] || [ "${IR_TO_AP:-0}" != 1 ]; }; then
  echo "IR_LINE_MOVE=1: only with IR_SELFTEST=1 and IR_TO_AP=1" >&2; exit 2
fi
IR_LINE_MOVE_NEG=${IR_LINE_MOVE_NEG:-none}
case "$IR_LINE_MOVE_NEG$IR_LINE_MOVE" in none?|free_before_drain1) ;;
  *) echo "IR_LINE_MOVE_NEG: none, or free_before_drain with IR_LINE_MOVE=1" >&2; exit 2 ;; esac
IR_LINE_TORN=${IR_LINE_TORN:-0}
case "$IR_LINE_TORN$IR_LINE_MOVE$IR_LINE_MOVE_NEG" in 0??*|11none|keep_vector1none) ;;
  *) echo "IR_LINE_TORN: 0, or 1 or keep_vector with IR_LINE_MOVE=1 and no IR_LINE_MOVE_NEG" >&2; exit 2 ;; esac
IR_TABLE_NEG=${IR_TABLE_NEG:-none}
case "$IR_TABLE_NEG$IR_TABLE_TEST" in
  none?|no_reuse1|halt1|no_sid1) ;;
  *) echo "IR_TABLE_NEG: none, or no_reuse, halt or no_sid with IR_TABLE_TEST=1" >&2; exit 2 ;;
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
DMAR_FW_QI_TEST=${DMAR_FW_QI_TEST:-0}
case "$DMAR_FW_QI_TEST$DMAR_FORCE_REGISTER_INVAL" in
  00|10|20|30|40|01) ;;
  *) echo "DMAR_FW_QI_TEST: 0 to 4, not with DMAR_FORCE_REGISTER_INVAL=1 (a test build)" >&2; exit 2 ;;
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
HEDGE_SELFTEST=${HEDGE_SELFTEST:-0}
case "$HEDGE_SELFTEST" in 0|1|2|3|4) ;; *) echo "HEDGE_SELFTEST: 0 to 4, not $HEDGE_SELFTEST" >&2; exit 2 ;; esac
ALLOC_SELFTEST=${ALLOC_SELFTEST:-0}
case "$ALLOC_SELFTEST" in 0|1) ;; *) echo "ALLOC_SELFTEST: 0 or 1, not $ALLOC_SELFTEST" >&2; exit 2 ;; esac
ALLOC_PLACE_COUNT=${ALLOC_PLACE_COUNT:-0}
case "$ALLOC_PLACE_COUNT" in 0|1) ;; *) echo "ALLOC_PLACE_COUNT: 0 or 1, not $ALLOC_PLACE_COUNT" >&2; exit 2 ;; esac
DOM_PUB_SELFTEST=${DOM_PUB_SELFTEST:-0}
case "$DOM_PUB_SELFTEST" in 0|1) ;; *) echo "DOM_PUB_SELFTEST: 0 or 1, not $DOM_PUB_SELFTEST" >&2; exit 2 ;; esac
DOM_PUB_NEG=${DOM_PUB_NEG:-none}
case "$DOM_PUB_NEG" in none) DOM_PUB_NEG_N=0 ;; no_reset) DOM_PUB_NEG_N=1 ;; reset_after_inexact) DOM_PUB_NEG_N=2 ;; late_alloc) DOM_PUB_NEG_N=3 ;;
  exact_always) DOM_PUB_NEG_N=4 ;; no_round_b) DOM_PUB_NEG_N=5 ;; t2_short) DOM_PUB_NEG_N=6 ;; seg_short) DOM_PUB_NEG_N=7 ;; no_undo) DOM_PUB_NEG_N=8 ;;
  retest_no_traced) DOM_PUB_NEG_N=9 ;; skip_e2) DOM_PUB_NEG_N=10 ;;
  *) echo "DOM_PUB_NEG: none, no_reset, reset_after_inexact, late_alloc, exact_always, no_round_b, t2_short, seg_short, no_undo, retest_no_traced or skip_e2, not $DOM_PUB_NEG" >&2; exit 2 ;; esac
if [ "$DOM_PUB_SELFTEST" = 1 ]; then
  { [ "${DOMAINS:-0}" = 1 ] && [ "${COLOURS:-0}" = 1 ] && [ "${GC_MARKER:-0}" = 1 ]; } || { echo "DOM_PUB_SELFTEST=1: only in the DOMAINS marker image (GC_MARKER=1, DOMAINS=1, COLOURS=1)" >&2; exit 2; }
  [ "${DOM_SELFTEST:-0}" = 0 ] || { echo "DOM_PUB_SELFTEST=1: not with DOM_SELFTEST (the marker is the only cycle driver)" >&2; exit 2; }
  [ "${DOM_RECLAIM:-0}" = 0 ] || { echo "DOM_PUB_SELFTEST=1: not with DOM_RECLAIM (its rows read killed records after the reap)" >&2; exit 2; }
  [ "${GC_RECLAIM_TEST:-0}" = 0 ] || { echo "DOM_PUB_SELFTEST=1: not with GC_RECLAIM_TEST (the unit is replaced, so no group is released)" >&2; exit 2; }
  [ "${GC_VERIFY:-0}" = 0 ] || { echo "DOM_PUB_SELFTEST=1: not with GC_VERIFY (the unit is replaced, so no collection runs at its allocations)" >&2; exit 2; }
fi
[ "$DOM_PUB_NEG_N" = 0 ] || [ "$DOM_PUB_SELFTEST" = 1 ] || { echo "DOM_PUB_NEG: only with DOM_PUB_SELFTEST=1" >&2; exit 2; }
LINE_REC_TEST=${LINE_REC_TEST:-0}
case "$LINE_REC_TEST" in 0|1) ;; *) echo "LINE_REC_TEST: 0 or 1, not $LINE_REC_TEST" >&2; exit 2 ;; esac
[ "$LINE_REC_TEST" = 0 ] || [ "$DOM_PUB_SELFTEST" = 1 ] || { echo "LINE_REC_TEST=1: only with DOM_PUB_SELFTEST=1" >&2; exit 2; }
LINE_HEAL_TEST=${LINE_HEAL_TEST:-0}
case "$LINE_HEAL_TEST" in 0|1) ;; *) echo "LINE_HEAL_TEST: 0 or 1, not $LINE_HEAL_TEST" >&2; exit 2 ;; esac
[ "$LINE_HEAL_TEST" = 0 ] || [ "$LINE_REC_TEST" = 1 ] || { echo "LINE_HEAL_TEST=1: only with LINE_REC_TEST=1" >&2; exit 2; }
# STACKB_TEST=1 (with DOM_PUB_SELFTEST=1; -stackbtest): after the publication rows, the tier-2 charge words' rows
#   (stub/dom_pub_selftest_x64.cc, StackbRows; stack_x64.h, StackDrainRec): "stackb test: <row>: ok|FAILED" and a
#   done line with a count of their own. STACKB_NEG (a test build, with STACKB_TEST=1; -stackbnegN): no_free_drain
#   (1) a record's free drains nothing (StackFreeRec), so the free row must FAIL; no_drain (2) a refused stack
#   charge drains nothing (StackDrainRec), so the drain row must FAIL.
# STACKB_TEST=2 (SBM; -stackbtest2): Form B's move rows in place of the rows above (X-churn, X-req, X-trial, X-zero,
#   Conservation at smp 4; X-big, X-recl, X-drain at smp 2 with the laggard: one image, two boots). STACKB_TEST=3
#   (SBS; -stackbtest3): X-stop alone (the mover is the only unit-like thread, so not the drainer's stop row). Their
#   NEGs (test builds, -stackbnegN): move_claimed (3), move_ring_only (4), drained_nowait (5), no_move (6) and
#   trial_brakes (7) with STACKB_TEST=2; move_nostop (8) with STACKB_TEST=3. no_free_drain and no_drain are SB's (1).
# STACKB_HOLD=1 (a test build, with STACKB_TEST=2; -sbhold): X-drain's laggard masks interrupts on CPU 1 before the
#   drain and until the take's flush wait (stub/dom_pub_selftest_x64.cc, SbLaggard), so CPU 1 has not flushed for
#   the drain's tag at the take: "stackb test info: xdrain: held CPU 1 unflushed for the drain's tag: yes|no".
#   With STACKB_NEG=drained_nowait the take's use must then PANIC.
STACKB_TEST=${STACKB_TEST:-0}
case "$STACKB_TEST" in 0|1|2|3) ;; *) echo "STACKB_TEST: 0, 1, 2 or 3, not $STACKB_TEST" >&2; exit 2 ;; esac
[ "$STACKB_TEST" = 0 ] || [ "$DOM_PUB_SELFTEST" = 1 ] || { echo "STACKB_TEST=$STACKB_TEST: only with DOM_PUB_SELFTEST=1" >&2; exit 2; }
STACKB_NEG=${STACKB_NEG:-none}
case "$STACKB_NEG" in none) STACKB_NEG_N=0 ;; no_free_drain) STACKB_NEG_N=1 ;; no_drain) STACKB_NEG_N=2 ;;
  move_claimed) STACKB_NEG_N=3 ;; move_ring_only) STACKB_NEG_N=4 ;; drained_nowait) STACKB_NEG_N=5 ;;
  no_move) STACKB_NEG_N=6 ;; trial_brakes) STACKB_NEG_N=7 ;; move_nostop) STACKB_NEG_N=8 ;; ring_scan) STACKB_NEG_N=9 ;;
  *) echo "STACKB_NEG: none, no_free_drain, no_drain, move_claimed, move_ring_only, drained_nowait, no_move, trial_brakes, move_nostop or ring_scan, not $STACKB_NEG" >&2; exit 2 ;; esac
STACKB_HOLD=${STACKB_HOLD:-0}
case "$STACKB_HOLD" in 0|1) ;; *) echo "STACKB_HOLD: 0 or 1, not $STACKB_HOLD" >&2; exit 2 ;; esac
[ "$STACKB_HOLD" = 0 ] || [ "$STACKB_TEST" = 2 ] || { echo "STACKB_HOLD=1: only with STACKB_TEST=2" >&2; exit 2; }
case "$STACKB_NEG_N" in
  0) ;;
  1|2) [ "$STACKB_TEST" = 1 ] || { [ "$STACKB_NEG" = no_free_drain ] && [ "$STACKB_TEST" = 0 ] && [ "${DOM_RECLAIM_END:-none}" = charged_res ]; } ||
         { echo "STACKB_NEG=$STACKB_NEG: only with STACKB_TEST=1 (no_free_drain also with DOM_RECLAIM_END=charged_res)" >&2; exit 2; } ;;
  8) [ "$STACKB_TEST" = 3 ] || { echo "STACKB_NEG=move_nostop: only with STACKB_TEST=3" >&2; exit 2; } ;;
  9) [ "$STACKB_TEST" = 1 ] || { echo "STACKB_NEG=ring_scan: only with STACKB_TEST=1" >&2; exit 2; } ;;
  *) [ "$STACKB_TEST" = 2 ] || { echo "STACKB_NEG=$STACKB_NEG: only with STACKB_TEST=2" >&2; exit 2; } ;;
esac
LINE_HEAL_CHAIN_NEG=${LINE_HEAL_CHAIN_NEG:-0}
case "$LINE_HEAL_CHAIN_NEG" in 0|1) ;; *) echo "LINE_HEAL_CHAIN_NEG: 0 or 1, not $LINE_HEAL_CHAIN_NEG" >&2; exit 2 ;; esac
[ "$LINE_HEAL_CHAIN_NEG" = 0 ] || [ "$LINE_HEAL_TEST" = 1 ] || { echo "LINE_HEAL_CHAIN_NEG=1: only with LINE_HEAL_TEST=1" >&2; exit 2; }
DOM_RETURN_TEST=${DOM_RETURN_TEST:-0}
case "$DOM_RETURN_TEST" in 0|1) ;; *) echo "DOM_RETURN_TEST: 0 or 1, not $DOM_RETURN_TEST" >&2; exit 2 ;; esac
DOM_RETURN_NEG=${DOM_RETURN_NEG:-none}
case "$DOM_RETURN_NEG" in none) DOM_RETURN_NEG_N=0 ;; return_early) DOM_RETURN_NEG_N=1 ;; no_reserved_check) DOM_RETURN_NEG_N=2 ;;
  inexact_return) DOM_RETURN_NEG_N=3 ;; alloc_open_ignored) DOM_RETURN_NEG_N=4 ;; never_return) DOM_RETURN_NEG_N=5 ;;
  *) echo "DOM_RETURN_NEG: none, return_early, no_reserved_check, inexact_return, alloc_open_ignored or never_return, not $DOM_RETURN_NEG" >&2; exit 2 ;; esac
if [ "$DOM_RETURN_TEST" = 1 ]; then
  { [ "${DOMAINS:-0}" = 1 ] && [ "${COLOURS:-0}" = 1 ] && [ "${GC_MARKER:-0}" = 1 ]; } || { echo "DOM_RETURN_TEST=1: only in the DOMAINS marker image (GC_MARKER=1, DOMAINS=1, COLOURS=1)" >&2; exit 2; }
  [ "${DOM_SELFTEST:-0}" = 0 ] || { echo "DOM_RETURN_TEST=1: not with DOM_SELFTEST (the marker is the only cycle driver)" >&2; exit 2; }
  [ "${DOM_RECLAIM:-0}" = 0 ] || { echo "DOM_RETURN_TEST=1: not with DOM_RECLAIM (its reap frees the records the walk reads)" >&2; exit 2; }
  [ "${GC_RECLAIM_TEST:-0}" = 0 ] || { echo "DOM_RETURN_TEST=1: not with GC_RECLAIM_TEST (the unit is replaced, so no group is released)" >&2; exit 2; }
  [ "${GC_VERIFY:-0}" = 0 ] || { echo "DOM_RETURN_TEST=1: not with GC_VERIFY (the unit is replaced, so no collection runs at its allocations)" >&2; exit 2; }
  [ "$DOM_PUB_SELFTEST" = 0 ] || { echo "DOM_RETURN_TEST=1: not with DOM_PUB_SELFTEST (each replaces the unit's main thread)" >&2; exit 2; }
fi
[ "$DOM_RETURN_NEG_N" = 0 ] || [ "$DOM_RETURN_TEST" = 1 ] || { echo "DOM_RETURN_NEG: only with DOM_RETURN_TEST=1" >&2; exit 2; }
DOM_FREE=${DOM_FREE:-0}
case "$DOM_FREE" in 0|1) ;; *) echo "DOM_FREE: 0 or 1, not $DOM_FREE" >&2; exit 2 ;; esac
DOM_FREE_NEG=${DOM_FREE_NEG:-none}
case "$DOM_FREE_NEG" in none) DOM_FREE_NEG_N=0 ;; overflow_ignored) DOM_FREE_NEG_N=1 ;; no_epoch_check) DOM_FREE_NEG_N=2 ;;
  free_reached) DOM_FREE_NEG_N=3 ;;
  *) echo "DOM_FREE_NEG: none, overflow_ignored, no_epoch_check or free_reached, not $DOM_FREE_NEG" >&2; exit 2 ;; esac
if [ "$DOM_FREE" = 1 ]; then
  { [ "${DOMAINS:-0}" = 1 ] && [ "${COLOURS:-0}" = 1 ] && [ "${GC_MARKER:-0}" = 1 ]; } || { echo "DOM_FREE=1: only in the DOMAINS marker image (GC_MARKER=1, DOMAINS=1, COLOURS=1)" >&2; exit 2; }
  [ "${PHASE_HS:-0}" = 1 ] || { echo "DOM_FREE=1: needs PHASE_HS=1 (the SMP rounds: a freed record's epoch margin rests on each epoch's allowance round)" >&2; exit 2; }
  [ "${DOM_RECLAIM:-0}" = 0 ] || { echo "DOM_FREE=1: not with DOM_RECLAIM (one record free per image)" >&2; exit 2; }
  [ "$DOM_RETURN_TEST" = 0 ] || { echo "DOM_FREE=1: not with DOM_RETURN_TEST (its inexact row reads the walk that waits for EXACT)" >&2; exit 2; }
fi
[ "$DOM_FREE_NEG_N" = 0 ] || [ "$DOM_FREE" = 1 ] || { echo "DOM_FREE_NEG: only with DOM_FREE=1" >&2; exit 2; }
DOM_FREE_VETO=${DOM_FREE_VETO:-0}
case "$DOM_FREE_VETO" in 0|1) ;; *) echo "DOM_FREE_VETO: 0 or 1, not $DOM_FREE_VETO" >&2; exit 2 ;; esac
[ "$DOM_FREE_VETO" = 0 ] || [ "$DOM_FREE" = 1 ] || { echo "DOM_FREE_VETO=1: only with DOM_FREE=1" >&2; exit 2; }
if [ "$DOM_FREE_NEG" = free_reached ] && [ "$DOM_FREE_VETO" != 1 ]; then
  echo "DOM_FREE_NEG=free_reached: only with DOM_FREE_VETO=1 (the veto is what it tests)" >&2; exit 2
fi
DOM_FREE_TEST=${DOM_FREE_TEST:-0}
case "$DOM_FREE_TEST" in 0|1) ;; *) echo "DOM_FREE_TEST: 0 or 1, not $DOM_FREE_TEST" >&2; exit 2 ;; esac
if [ "$DOM_FREE_TEST" = 1 ]; then
  [ "$DOM_FREE" = 1 ] || { echo "DOM_FREE_TEST=1: only with DOM_FREE=1" >&2; exit 2; }
  [ "${DOM_SELFTEST:-0}" = 0 ] || { echo "DOM_FREE_TEST=1: not with DOM_SELFTEST (the marker is the only cycle driver)" >&2; exit 2; }
  [ "${GC_RECLAIM_TEST:-0}" = 0 ] || { echo "DOM_FREE_TEST=1: not with GC_RECLAIM_TEST (the unit is replaced, so no group is released)" >&2; exit 2; }
  [ "${GC_VERIFY:-0}" = 0 ] || { echo "DOM_FREE_TEST=1: not with GC_VERIFY (the unit is replaced, so no collection runs at its allocations)" >&2; exit 2; }
  [ "$DOM_PUB_SELFTEST" = 0 ] || { echo "DOM_FREE_TEST=1: not with DOM_PUB_SELFTEST (each replaces the unit's main thread)" >&2; exit 2; }
fi
LINE_STOP_TEST=${LINE_STOP_TEST:-0}
case "$LINE_STOP_TEST" in 0|1|2) ;; *) echo "LINE_STOP_TEST: 0, 1 or 2, not $LINE_STOP_TEST" >&2; exit 2 ;; esac
# The line env heal's test builds (x64; stub/line_x64.h, heal_x64.h, entry.asm LineXchgClosure; the heal's mark mode,
# the marker with COLOURS=1, and LINE_ENV_SELFTEST=1, never a product recipe):
#   LINE_XCHG_DRILL=N (1-3, -lxdN): the exchange loses its first N attempts to its own recolour; 3 must PANIC
#     "line: closure exchange lost 3 times".
#   LINE_HEAL_DRILL=N (-lhdN): 1, HealLineEnv's CAS loses to the same write first; 2, the mark assertion only
#     (the env marked in the current set, pushes +1); 3, the push skipped (the assertion must fail).
#   LINE_ENV_NEG=no_walk_recolour|no_heal_entry (-lenvnegN): the walk's recolour or SwapHeld's HealLineEnv left
#     out; the env selftest's census must PANIC.
#   LINE_ENV_SELFTEST=1 (-lenvtest): the env selftest (line_env_selftest_x64.cc).
#   LINE_ENV_L=1 (-lenvl; with LINE_HEAL_DRILL=2 or 3 and LOS=1): the mark check's env is a 2 MiB object, so the
#     line env heal's push meets L.
LINE_XCHG_DRILL=${LINE_XCHG_DRILL:-0}
case "$LINE_XCHG_DRILL" in 0|1|2|3) ;; *) echo "LINE_XCHG_DRILL: 0-3, not $LINE_XCHG_DRILL" >&2; exit 2 ;; esac
LINE_HEAL_DRILL=${LINE_HEAL_DRILL:-0}
case "$LINE_HEAL_DRILL" in 0|1|2|3) ;; *) echo "LINE_HEAL_DRILL: 0-3, not $LINE_HEAL_DRILL" >&2; exit 2 ;; esac
LINE_ENV_NEG=${LINE_ENV_NEG:-none}
case "$LINE_ENV_NEG" in none) LINE_ENV_NEG_N=0 ;; no_walk_recolour) LINE_ENV_NEG_N=1 ;; no_heal_entry) LINE_ENV_NEG_N=2 ;;
  *) echo "LINE_ENV_NEG: none, no_walk_recolour or no_heal_entry, not $LINE_ENV_NEG" >&2; exit 2 ;; esac
LINE_ENV_SELFTEST=${LINE_ENV_SELFTEST:-0}
LINE_ENV_L=${LINE_ENV_L:-0}
case "$LINE_ENV_L" in 0|1) ;; *) echo "LINE_ENV_L: 0 or 1, not $LINE_ENV_L" >&2; exit 2 ;; esac
case "$LINE_ENV_SELFTEST" in 0|1) ;; *) echo "LINE_ENV_SELFTEST: 0 or 1, not $LINE_ENV_SELFTEST" >&2; exit 2 ;; esac
END_HOLD_TEST=${END_HOLD_TEST:-0}
case "$END_HOLD_TEST" in 0|1|2|3|4) ;; *) echo "END_HOLD_TEST: 0 to 4, not $END_HOLD_TEST" >&2; exit 2 ;; esac
COLOURS=${COLOURS:-0}
case "$COLOURS" in 0|1) ;; *) echo "COLOURS: 0 or 1, not $COLOURS" >&2; exit 2 ;; esac
LVB_RAW_TEST=${LVB_RAW_TEST:-0}
case "$LVB_RAW_TEST" in 0|1) ;; *) echo "LVB_RAW_TEST: 0 or 1, not $LVB_RAW_TEST" >&2; exit 2 ;; esac
if [ "$LVB_RAW_TEST" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "LVB_RAW_TEST=1: x64 only (build.sh x64)" >&2; exit 2
fi
COLOUR_NEG=${COLOUR_NEG:-none}
case "$COLOUR_NEG" in none) COLOUR_NEG_N=0 ;; alloc0) COLOUR_NEG_N=1 ;; handle) COLOUR_NEG_N=2 ;; alloc_bad) COLOUR_NEG_N=3 ;; *) echo "COLOUR_NEG: none, alloc0, handle or alloc_bad, not $COLOUR_NEG" >&2; exit 2 ;; esac
KABI_COLOUR_SELFTEST=${KABI_COLOUR_SELFTEST:-0}
case "$KABI_COLOUR_SELFTEST" in
  0|1|2|3) ;;
  *) echo "KABI_COLOUR_SELFTEST: 0, 1, 2 or 3, not $KABI_COLOUR_SELFTEST" >&2; exit 2 ;;
esac
KABI_COLOUR_NEG=${KABI_COLOUR_NEG:-0}
case "$KABI_COLOUR_NEG" in
  0|2|12|13|16) ;;
  *) echo "KABI_COLOUR_NEG: 0, 2, 12, 13 or 16, not $KABI_COLOUR_NEG" >&2; exit 2 ;;
esac
TID_TEST=${TID_TEST:-0}
case "$TID_TEST" in 0|1) ;; *) echo "TID_TEST: 0 or 1, not $TID_TEST" >&2; exit 2 ;; esac
TID_NEG=${TID_NEG:-none}
case "$TID_NEG" in none) TID_NEG_N=0 ;; unwritten) TID_NEG_N=1 ;; *) echo "TID_NEG: none or unwritten, not $TID_NEG" >&2; exit 2 ;; esac
if { [ "$TID_TEST" = 1 ] || [ "$TID_NEG_N" != 0 ]; } && [ "$COLOURS" != 1 ]; then
  echo "TID_TEST and TID_NEG need COLOURS=1 (without it every good colour is 0)" >&2; exit 2
fi
if [ "$TID_TEST" = 1 ] && [ "${PHASE_HS:-0}" != 1 ]; then
  echo "TID_TEST=1 needs PHASE_HS=1 (it prints the phase's generation)" >&2; exit 2
fi
BD5_NEG=${BD5_NEG:-none}
case "$BD5_NEG" in none) BD5_NEG_N=0 ;; stale) BD5_NEG_N=1 ;; *) echo "BD5_NEG: none or stale, not $BD5_NEG" >&2; exit 2 ;; esac
IDLE_NEG=${IDLE_NEG:-none}
case "$IDLE_NEG" in none) IDLE_NEG_N=0 ;; fs) IDLE_NEG_N=1 ;; *) echo "IDLE_NEG: none or fs, not $IDLE_NEG" >&2; exit 2 ;; esac
if { [ "$BD5_NEG_N" != 0 ] || [ "$IDLE_NEG_N" != 0 ]; } && { [ "${COLOURS:-0}" != 1 ] || [ "${GC_VERIFY:-0}" = 0 ]; }; then
  echo "BD5_NEG and IDLE_NEG need COLOURS=1 and GC_VERIFY" >&2; exit 2
fi
PHASE_THREAD_NEG=${PHASE_THREAD_NEG:-none}
case "$PHASE_THREAD_NEG" in
  none) PHASE_THREAD_NEG_N=0 ;; running_mask) PHASE_THREAD_NEG_N=1 ;; old_rule) PHASE_THREAD_NEG_N=2 ;;
  *) echo "PHASE_THREAD_NEG: none, running_mask or old_rule, not $PHASE_THREAD_NEG" >&2; exit 2 ;;
esac
if [ "$PHASE_THREAD_NEG_N" != 0 ]; then
  if [ "${COLOURS:-0}" != 1 ] || [ "${GC_VERIFY:-0}" = 0 ] || { [ "${GC_MARKER_TEST:-0}" != 2 ] && [ "${GC_MARKER:-0}" != 1 ]; } || [ "${PHASE_HS:-0}" != 1 ] ||
     [ "${PHASE_COLOURS:-0}" != 0 ]; then
    echo "PHASE_THREAD_NEG needs COLOURS=1, GC_VERIFY, the marker (GC_MARKER=1 or GC_MARKER_TEST=2) and PHASE_HS=1 (the heal's thread rule), without PHASE_COLOURS" >&2; exit 2
  fi
  if [ "$BOARD_IOMMU_CHECK" != 0 ] || [ "$BOARD_GFX_READOUT" != 0 ] || [ "$BOARD_GFX_FLIP" != 0 ] ||
     [ "$BOARD_GFX_GUC" != 0 ] || [ "$BOARD_GFX_RCS" != 0 ]; then
    echo "PHASE_THREAD_NEG is a QEMU test knob: not with a BOARD_ image" >&2; exit 2
  fi
fi
IRM_NEG=${IRM_NEG:-none}
case "$IRM_NEG" in none) IRM_NEG_N=0 ;; gcmark_scan) IRM_NEG_N=1 ;; *) echo "IRM_NEG: none or gcmark_scan, not $IRM_NEG" >&2; exit 2 ;; esac
if [ "$COLOURS" != 1 ] && { [ "$COLOUR_NEG_N" != 0 ] || [ "$KABI_COLOUR_SELFTEST" != 0 ] || [ "$IRM_NEG_N" != 0 ]; }; then
  echo "COLOUR_NEG, KABI_COLOUR_SELFTEST and IRM_NEG need COLOURS=1" >&2; exit 2
fi
if [ "$KABI_COLOUR_NEG" != 0 ] && [ "$KABI_COLOUR_SELFTEST" = 0 ]; then
  echo "KABI_COLOUR_NEG needs KABI_COLOUR_SELFTEST" >&2; exit 2
fi
if { [ "$KABI_COLOUR_NEG" = 16 ] && [ "$KABI_COLOUR_SELFTEST" != 3 ]; } ||
   { [ "$KABI_COLOUR_SELFTEST" = 3 ] && [ "$KABI_COLOUR_NEG" != 0 ] && [ "$KABI_COLOUR_NEG" != 16 ]; }; then
  echo "KABI_COLOUR_NEG=16 goes with KABI_COLOUR_SELFTEST=3, and only it" >&2; exit 2
fi
if { [ "$COLOUR_NEG_N" = 1 ] || [ "$COLOUR_NEG_N" = 2 ] || [ "$IRM_NEG_N" != 0 ]; } && [ "${GC_VERIFY:-0}" = 0 ]; then
  echo "COLOUR_NEG=alloc0 or handle, and IRM_NEG, need GC_VERIFY" >&2; exit 2
fi
if [ "$COLOURS" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "COLOURS=1: x64 only (build.sh x64)" >&2; exit 2
fi
STACK_NEG=${STACK_NEG:-none}
DEBUG_ASSERT=${DEBUG_ASSERT:-0}
case "$DEBUG_ASSERT" in 0|1) ;; *) echo "DEBUG_ASSERT: 0 or 1, not $DEBUG_ASSERT" >&2; exit 2 ;; esac
R37_NEG=${R37_NEG:-none}
case "$R37_NEG" in none|forged_owner) ;; *) echo "R37_NEG: none or forged_owner, not $R37_NEG" >&2; exit 2 ;; esac
case "$STACK_NEG" in none|no_zero|no_mem|table_refuse|no_cas|no_zero_cached|window_one|res_table_refuse|bump_tables) ;; *) echo "STACK_NEG: none, no_zero, no_mem, table_refuse, no_cas, no_zero_cached, window_one, res_table_refuse or bump_tables, not $STACK_NEG" >&2; exit 2 ;; esac
if [ "$STACK_NEG" = res_table_refuse ] && [ "${DOMAINS:-0}" != 0 ]; then
  echo "STACK_NEG=res_table_refuse: not with DOMAINS (the ring is then not the only reservation table)" >&2; exit 2
fi
if [ "$STACK_NEG" = no_cas ] && [ "${THREAD_SELFTEST:-0}" != 4 ]; then
  echo "STACK_NEG=no_cas goes with THREAD_SELFTEST=4 (its double-release check)" >&2; exit 2
fi
if [ "$STACK_NEG" = table_refuse ] && [ "${DOMAINS:-0}" != 0 ]; then
  echo "STACK_NEG=table_refuse: not with DOMAINS (its rows count gLive's pages alone)" >&2; exit 2
fi
PAGE_SELFTEST=${PAGE_SELFTEST:-0}
STAT_NEG=${STAT_NEG:-0}
CARVE_NEG=${CARVE_NEG:-0}
case "$CARVE_NEG" in 0|1) ;; *) echo "CARVE_NEG: 0 or 1, not $CARVE_NEG" >&2; exit 2 ;; esac
FRAME_PERM_NEG=${FRAME_PERM_NEG:-0}
HEAP_TIME=${HEAP_TIME:-0}
case "$HEAP_TIME" in 0|1) ;; *) echo "HEAP_TIME: 0 or 1, not $HEAP_TIME" >&2; exit 2 ;; esac
case "$FRAME_PERM_NEG" in 0|1|2|3) ;; *) echo "FRAME_PERM_NEG: 0, 1, 2 or 3, not $FRAME_PERM_NEG" >&2; exit 2 ;; esac
case "$STAT_NEG" in 0|1) ;; *) echo "STAT_NEG: 0 or 1, not $STAT_NEG" >&2; exit 2 ;; esac
FRAME_SELFTEST=${FRAME_SELFTEST:-0}
HEAP_SELFTEST=${HEAP_SELFTEST:-0}
HEAP_NEG=${HEAP_NEG:-none}
# ZERO_CHECK=1 (x64; a test build) adds -zchk: every new block's group and every new run is checked zero
#         word by word as its refill returns it (a run once its zeroer has finished it), and at every refill
#         the current block's tail past cur, a PANIC naming the first nonzero word otherwise
#         (stub/zero_x64.cc). With it, and without HEAP_SELFTEST, HEAP_NEG may be
#         one of the zero step's knobs (skip_zero_block, skip_zero_run, zero_first_page, dirty_as_zeroed),
#         each of which the check must catch; skip_zero_run also with ZERO_NEG=no_low_water and no other
#         ZERO_NEG, the others with no ZERO_NEG.
ZERO_CHECK=${ZERO_CHECK:-0}
case "$ZERO_CHECK" in 0|1) ;; *) echo "ZERO_CHECK: 0 or 1, not $ZERO_CHECK" >&2; exit 2 ;; esac
case "$ZERO_CHECK:$HEAP_SELFTEST:$HEAP_NEG" in
  1:0:skip_zero_block|1:0:skip_zero_run|1:0:zero_first_page|1:0:dirty_as_zeroed) HEAP_NEG_ZERO_CHECK=1 ;;
  *) HEAP_NEG_ZERO_CHECK=0 ;;
esac
HEAP_BUDGET_ROUNDS=${HEAP_BUDGET_ROUNDS:-}
case "$HEAP_SELFTEST:$HEAP_BUDGET_ROUNDS" in *:|1:0) ;; *) echo "HEAP_BUDGET_ROUNDS: 0, with HEAP_SELFTEST=1" >&2; exit 2 ;; esac
case "$HEAP_SELFTEST:$HEAP_NEG:$HEAP_NEG_ZERO_CHECK" in 0:none:0|0:*:1|1:none:0|1:heap_remap:0|1:budget_no_backout:0|1:release_head_first:0|1:credit_twice:0|1:skip_zero_block:0|1:skip_zero_run:0|1:zero_first_page:0|1:dirty_as_zeroed:0|1:take_store_not_cas:0|1:cpu_oob:0|1:cpu_other:0|1:release_count_after_cas:0|1:budget_no_fifo:0|1:budget_odd_queue:0) ;; *) echo "HEAP_SELFTEST: 0 or 1; HEAP_NEG (with 1): heap_remap, budget_no_backout, release_head_first, credit_twice, skip_zero_block, skip_zero_run, zero_first_page, dirty_as_zeroed, take_store_not_cas, cpu_oob, cpu_other, release_count_after_cas, budget_no_fifo or budget_odd_queue" >&2; exit 2 ;; esac
if [ "$HEAP_NEG" = budget_odd_queue ] && [ "$HEAP_BUDGET_ROUNDS" != 0 ]; then
  echo "HEAP_NEG=budget_odd_queue: needs HEAP_BUDGET_ROUNDS=0 (every refill queues)" >&2; exit 2
fi
HEAP_BUDGET_MIX=${HEAP_BUDGET_MIX:-0}
case "$HEAP_SELFTEST:$HEAP_BUDGET_MIX:$HEAP_NEG:$HEAP_BUDGET_ROUNDS" in *:0:*:*|1:1:none:) ;; *) echo "HEAP_BUDGET_MIX: 0, or 1 with HEAP_SELFTEST=1 (no HEAP_NEG, no HEAP_BUDGET_ROUNDS)" >&2; exit 2 ;; esac
HEAP_RUN_STORM=${HEAP_RUN_STORM:-0}
case "$HEAP_SELFTEST:$HEAP_RUN_STORM" in *:0|1:1) ;; *) echo "HEAP_RUN_STORM: 0, or 1 with HEAP_SELFTEST=1" >&2; exit 2 ;; esac
HEAP_RELEASE_WAIT=${HEAP_RELEASE_WAIT:-0}
HEAP_MAXRUN=${HEAP_MAXRUN:-0}
HEAP_RELEASE_SELFTEST=${HEAP_RELEASE_SELFTEST:-0}
case "$HEAP_SELFTEST:$HEAP_RELEASE_SELFTEST:$HEAP_MAXRUN:$HEAP_RUN_STORM:$HEAP_NEG:$HEAP_BUDGET_ROUNDS:$GC_VERIFY:${DOMAINS:-0}" in ?:0:*:*:*:*:*:*|1:1:0:0:none::0:0|1:1:0:0:credit_twice::0:0|1:1:0:0:skip_zero_block::0:0|1:1:0:0:skip_zero_run::0:0|1:1:0:0:zero_first_page::0:0|1:1:0:0:dirty_as_zeroed::0:0) ;; *) echo "HEAP_RELEASE_SELFTEST: 0, or 1 with HEAP_SELFTEST=1 (no HEAP_MAXRUN, HEAP_RUN_STORM, HEAP_BUDGET_ROUNDS, GC_VERIFY or DOMAINS; HEAP_NEG none, credit_twice or a dirty-path one)" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_RELEASE_SELFTEST" in credit_twice:0) echo "HEAP_NEG=credit_twice: with HEAP_RELEASE_SELFTEST=1" >&2; exit 2 ;; esac
HEAP_DIRTY_CHECK=${HEAP_DIRTY_CHECK:-0}
case "$HEAP_DIRTY_CHECK:$HEAP_RELEASE_SELFTEST:$HEAP_NEG" in 0:*|1:1:none|1:1:skip_zero_block|1:1:skip_zero_run|1:1:zero_first_page|1:1:dirty_as_zeroed) ;; *) echo "HEAP_DIRTY_CHECK: 0, or 1 with HEAP_RELEASE_SELFTEST=1 and HEAP_NEG none or a dirty-path one" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_DIRTY_CHECK:$HEAP_NEG_ZERO_CHECK" in skip_zero_block:0:0|skip_zero_run:0:0|zero_first_page:0:0|dirty_as_zeroed:0:0) echo "HEAP_NEG=$HEAP_NEG: with HEAP_DIRTY_CHECK=1" >&2; exit 2 ;; esac
case "$HEAP_SELFTEST:$HEAP_MAXRUN:$HEAP_RUN_STORM:$HEAP_NEG:$HEAP_BUDGET_ROUNDS" in ?:0:*|1:[12]:0:none:) ;; *) echo "HEAP_MAXRUN: 0, or 1 or 2 with HEAP_SELFTEST=1 alone (no HEAP_RUN_STORM, HEAP_NEG or HEAP_BUDGET_ROUNDS)" >&2; exit 2 ;; esac
case "$HEAP_RUN_STORM:$HEAP_RELEASE_WAIT:$HEAP_NEG" in *:0:*|1:1:none) ;; *) echo "HEAP_RELEASE_WAIT: 0, or 1 with HEAP_RUN_STORM=1 and no HEAP_NEG" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_RUN_STORM:$BLOCK_KB" in release_head_first:1:256|release_head_first:0:*) echo "HEAP_NEG=release_head_first: with HEAP_RUN_STORM=1 and BLOCK_KB > 256" >&2; exit 2 ;; esac
HEAP_TAKE_WAIT=${HEAP_TAKE_WAIT:-0}
HEAP_SAME_HINT=${HEAP_SAME_HINT:-0}
case "$HEAP_SELFTEST:$HEAP_RELEASE_SELFTEST:$HEAP_MAXRUN:$HEAP_TAKE_WAIT:$HEAP_SAME_HINT" in *:*:*:0:0|1:0:0:[01]:[01]) ;; *) echo "HEAP_TAKE_WAIT, HEAP_SAME_HINT: 0, or 1 with HEAP_SELFTEST=1 (no HEAP_RELEASE_SELFTEST or HEAP_MAXRUN)" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_TAKE_WAIT:$HEAP_SAME_HINT" in take_store_not_cas:1:1) ;; take_store_not_cas:*) echo "HEAP_NEG=take_store_not_cas: with HEAP_TAKE_WAIT=1 and HEAP_SAME_HINT=1" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_RELEASE_SELFTEST:$HEAP_RUN_STORM:$HEAP_TAKE_WAIT:$HEAP_SAME_HINT:$HEAP_BUDGET_ROUNDS" in cpu_oob:0:0:0:0:|cpu_other:0:0:0:0:) ;; cpu_oob:*|cpu_other:*) echo "HEAP_NEG=$HEAP_NEG: with HEAP_SELFTEST=1 alone" >&2; exit 2 ;; esac
HEAP_RACE=${HEAP_RACE:-0}
case "$HEAP_RACE:$HEAP_SELFTEST:$HEAP_RELEASE_SELFTEST:$HEAP_MAXRUN:$HEAP_RUN_STORM:$HEAP_TAKE_WAIT:$HEAP_SAME_HINT:$HEAP_BUDGET_ROUNDS:$HEAP_NEG:$BLOCK_KB" in 0:*|1:1:0:0:0:0:0::none:256|1:1:0:0:0:0:0::release_count_after_cas:256) ;; *) echo "HEAP_RACE: 0, or 1 with HEAP_SELFTEST=1 alone (BLOCK_KB 256; HEAP_NEG none or release_count_after_cas)" >&2; exit 2 ;; esac
case "$HEAP_NEG:$HEAP_RACE" in release_count_after_cas:0) echo "HEAP_NEG=release_count_after_cas: with HEAP_RACE=1" >&2; exit 2 ;; esac
# ZERO_NEG=<name>[,<name>] (x64; a test build) adds -zeroneg-<names>: the zeroers' negative controls
#         (stub/zero_x64.cc), each breaking one step for its row to catch: no_low_water (no trigger and no
#         zeroing ahead: every zero group after the first release is zeroed on demand), zeroer_drop (each
#         zeroer's first group never finished: held 1), no_handoff_wake (a served waiter never woken: the
#         stalled-wait watchdog), kernel_wait_skip (a kernel-code direct caller's short refill not waited
#         for), masked_fill (heap_selftest's release fills keep their test thread's mask; both only with
#         HEAP_SELFTEST=1 HEAP_RELEASE_SELFTEST=1 HEAP_DIRTY_CHECK=1), write_past_cur (each refill leaves a
#         nonzero word at its block's last word, past cur, for ZERO_CHECK's tail check: only with ZERO_CHECK=1).
#         One alone, or no_low_water with kernel_wait_skip, masked_fill or no_handoff_wake; every other
#         combination is refused.
ZERO_NEG=${ZERO_NEG:-none}
case "$ZERO_NEG" in
  none) ZERO_NEG_N=0 ;;
  no_low_water) ZERO_NEG_N=1 ;;
  zeroer_drop) ZERO_NEG_N=2 ;;
  no_handoff_wake) ZERO_NEG_N=4 ;;
  kernel_wait_skip) ZERO_NEG_N=8 ;;
  no_low_water,kernel_wait_skip|kernel_wait_skip,no_low_water) ZERO_NEG=no_low_water,kernel_wait_skip; ZERO_NEG_N=9 ;;
  no_low_water,no_handoff_wake|no_handoff_wake,no_low_water) ZERO_NEG=no_low_water,no_handoff_wake; ZERO_NEG_N=5 ;;
  masked_fill) ZERO_NEG_N=16 ;;
  no_low_water,masked_fill|masked_fill,no_low_water) ZERO_NEG=no_low_water,masked_fill; ZERO_NEG_N=17 ;;
  no_low_water,resume_permit_lost|resume_permit_lost,no_low_water) ZERO_NEG=no_low_water,resume_permit_lost; ZERO_NEG_N=33 ;;
  write_past_cur) ZERO_NEG_N=64 ;;
  *) echo "ZERO_NEG=$ZERO_NEG: one of no_low_water, zeroer_drop, no_handoff_wake, kernel_wait_skip, masked_fill, write_past_cur, or no_low_water with kernel_wait_skip, masked_fill or no_handoff_wake" >&2; exit 2 ;;
esac
if [ "$ZERO_NEG" = write_past_cur ] && [ "$ZERO_CHECK" != 1 ]; then
  echo "ZERO_NEG=write_past_cur: only with ZERO_CHECK=1" >&2; exit 2
fi
if [ $((ZERO_NEG_N & 24)) != 0 ] && [ "$HEAP_SELFTEST:$HEAP_RELEASE_SELFTEST:$HEAP_DIRTY_CHECK" != 1:1:1 ]; then
  echo "ZERO_NEG=$ZERO_NEG: kernel_wait_skip and masked_fill only with HEAP_SELFTEST=1 HEAP_RELEASE_SELFTEST=1 HEAP_DIRTY_CHECK=1" >&2; exit 2
fi
if [ "$HEAP_NEG_ZERO_CHECK" = 1 ] && [ "$ZERO_NEG" != none ] && [ "$HEAP_NEG:$ZERO_NEG" != skip_zero_run:no_low_water ]; then
  echo "HEAP_NEG=$HEAP_NEG with ZERO_NEG=$ZERO_NEG: only skip_zero_run with no_low_water" >&2; exit 2
fi
# BLOCK_KB other than 256 only in HEAP_SELFTEST=1 images: above 256 a block is a group of several regions,
# whose take/retire/release protocol (heap_x64.cc SetTail, Release) is unmodelled and has had a real race in it.
case "$BLOCK_KB:$HEAP_SELFTEST" in 256:*|*:1) ;; *) echo "BLOCK_KB=$BLOCK_KB: only 256 outside HEAP_SELFTEST=1 images (multi-region groups are test-only until modelled)" >&2; exit 2 ;; esac
DOMAINS=${DOMAINS:-0}
case "$DOMAINS" in 0|1) ;; *) echo "DOMAINS: 0 or 1, not $DOMAINS" >&2; exit 2 ;; esac
if [ "$R37_NEG" != none ] && { [ "$DOMAINS" != 1 ] || [ "$DEVMEM_SELFTEST" != 1 ]; }; then
  echo "R37_NEG=forged_owner needs DOMAINS=1 and DEVMEM_SELFTEST=1" >&2; exit 2
fi
DOM_SELFTEST=${DOM_SELFTEST:-0}
case "$DOM_SELFTEST" in 0|1|2|3|4|5|6|7) ;; *) echo "DOM_SELFTEST: 0 to 7, not $DOM_SELFTEST" >&2; exit 2 ;; esac
# HEAL_SELFTEST=1 (COLOURS=1, DOMAINS=0; -healtest after -colours): the heal self-test without
# DOMAINS (stub/heal_raw_selftest_x64.cc) as the unit's main thread (qemu_smoke.py --heal-test).
# HEAL_FAULT=n (with DOM_SELFTEST=7 or HEAL_SELFTEST=1): after its checks the heal self-test calls
# slot 38 in a way that must end the unit with a fault frame naming 38 from the printed call site
# (qemu_smoke.py --heal-fault n): 1 kind 3, 2 rec 0 on the interrupt stack, 3 a pair slot not
# 16-aligned, 4 a handle word as rec, 5 no cycle published, 6 a slot in kernel memory, 7 kind 1
# without DOMAINS, 8 kind 2 without DOMAINS, 9 a record argument without DOMAINS; or (COLOURS=1)
# makes a HealCycleBegin that must PANIC (10, begun while open) or be refused (11, a colour not the phase's);
# or (HEAL_MARK, the marker with COLOURS=1) a mark probe after r4 that must PANIC in heal_mark_x64.cc:
# 12 HealMarkTams for a generation no published set holds, 13 a heal under a colour no set serves
# then HealMarkLogOf, 14 HealMarkRollover with one push not drained.
# or (LOS=1, HEAL_SELFTEST=1) an L probe: 15 a slot past the object's pages in its L slot, 16 a slot in a
# Retired L slot.
# DOM_SELFTEST=7 takes 1-6, and 10-11 with COLOURS=1; HEAL_SELFTEST=1 takes 1 and 5-11, 12-14 with HEAL_MARK,
# and 15-16 with LOS=1.
# HEAL_NEG=pair_push_before_dead_test (with DOM_SELFTEST=7): the pair heal pushes before its dead
# test; the dead-pair check must FAIL. HEAL_NEG=fs_colour (with HEAL_SELFTEST=1): the leaf takes
# the colour from the thread's bad mask, so t18 and t19 must FAIL. HEAL_NEG=open_ignored (with
# HEAL_SELFTEST=1): the leaf skips the open-bit test, so HEAL_FAULT=5 must not fault.
# HEAL_NEG=heal_outside (with HEAL_SELFTEST=1 and LOS=1): the slot test has no L arm, so hl1's heal ends
# the unit with slot 38's fault. HEAL_NEG=no_hdr_test (with HEAL_SELFTEST=1, LOS=1 and GC_MARKER_TEST=2):
# the mark-mode L push marks any word of a Live slot, so ml3 and ml4 must FAIL.
# HEAL_T20=1 (with DOM_SELFTEST=7 and SMP_SELFTEST=1, which compiles the round; -healt20): the
# quiescence row t20, CPU 1 healing in a loop while the self-test runs End, a round and Begin
# (qemu_smoke.py --heal-t20). HEAL_NEG=no_round (with HEAL_T20=1): the round is left out, so t20
# must FAIL. HEAL_NEG=writes_proto (with DOM_SELFTEST=7): the heal rewrites a page-table entry of S,
# so heal_check must refuse the build (and the page-table writer-site gate, the new site).
# HEAL_TIMING=1 (with DOM_SELFTEST=7, COLOURS=1 and SMP_SELFTEST=1, which compiles the round its
# rollovers take; -healtime): the timing row t23, the leaf's mark-mode push (heal_mark's) per heal
# form, 4096 calls each (a log-appending form in a fresh generation of its own), with its record in the
# record space's last frame; min, p50, p99.9 and max in ns (qemu_smoke.py --heal-timing; on a board,
# the numbers are the result).
# HEAL_T24=1 (with DOM_SELFTEST=7 and SMP_SELFTEST=1; -healt24): the per-CPU counts row t24, CPU 1
# and the self-test healing at once (qemu_smoke.py --heal-t24). HEAL_NEG=cnt_row0 (with HEAL_T24=1):
# every CPU counts in row 0 without a lock, so t24 must FAIL.
# HEAL_DRILL=1 (COLOURS=1, DOMAINS=0, no HEAL_SELFTEST; -healdrill after -colours; a test build):
# the E11 bridge's count-mode producer (stub/heal_drill_x64.cc). Before the unit's thread starts,
# a count cycle is published over the unit's heap, so the unit's slot-38 calls return instead of
# faulting; at its exit "heal drill: calls n, pushes n, ..." is printed.
HEAL_DRILL=${HEAL_DRILL:-0}
case "$HEAL_DRILL" in 0|1) ;; *) echo "HEAL_DRILL: 0 or 1, not $HEAL_DRILL" >&2; exit 2 ;; esac
HEAL_SELFTEST=${HEAL_SELFTEST:-0}
case "$HEAL_SELFTEST" in 0|1) ;; *) echo "HEAL_SELFTEST: 0 or 1, not $HEAL_SELFTEST" >&2; exit 2 ;; esac
if [ "$HEAL_SELFTEST" = 1 ] && { [ "$COLOURS" != 1 ] || [ "$DOMAINS" = 1 ] || [ "$KABI_COLOUR_SELFTEST" != 0 ]; }; then
  echo "HEAL_SELFTEST needs COLOURS=1, DOMAINS=0 and no KABI_COLOUR_SELFTEST" >&2; exit 2
fi
if [ "$HEAL_DRILL" = 1 ] && { [ "$COLOURS" != 1 ] || [ "$DOMAINS" = 1 ] || [ "$HEAL_SELFTEST" = 1 ]; }; then
  echo "HEAL_DRILL needs COLOURS=1, DOMAINS=0 and no HEAL_SELFTEST" >&2; exit 2
fi
# The GC maps' version-3 reader (stub/gctab_x64.cc, SccGcLoadMaps) and its test knobs, each a test
# build with its own suffix (before -msneg):
# GC_MARKER=1 (-marker): the marker (KRAKEN_GC_MARKER, a marking image, where a unit whose GC maps are
#   version 2, not collector-aware, is refused at load and by every lookup; and KRAKEN_MARKER, the
#   marker's code). Only with COLOURS=1 (the heal's mark mode, heal_mark_x64) and DOMAINS=1: each marker
#   generation is then one domain cycle and the marker is the image's only cycle driver
#   (marker_dom_x64.h), so no DOM_SELFTEST (each drives its own cycles), and GC_RECLAIM_TEST only with
#   GC_VERIFY_ALLTHREADS (the oracle classifies domain pairs and reads a dom unit's frame pairs,
#   gcmark_x64.h). No slot-reuse knob combined with it is supported. The marker model's theorem
#   covers the drive policy always, the only one left.
# GC_MARKER_TEST=2 (-gcmarkert): the same marker without DOMAINS, a test build only (no BOARD_* knob;
#   refused with DOMAINS=1, whose marker is GC_MARKER=1): the heal self-test's mark rows, the marker's
#   negative controls and the collecting image without domain admission (NODOMAINS_TEST). With
#   COLOURS=1 its heal's mark mode is heal_mark_x64's (KRAKEN_HEAL_MARK, trusted), whose cycle is the
#   only mark cycle HealCycleBegin admits there, so it may be built with the E11 bridge.
# GC_MARKER_TEST=1 (-gcmarker): the marking-image refusal alone, for its rows; a test build, not with
#   the E11 bridge (COLOURS=1 without DOMAINS: slot38_bridge_x64.h, valid only while no
#   heal-consuming marker can run in the image). One of GC_MARKER and GC_MARKER_TEST, not both.
# GC_LOADPASS_NEG=skip (-gclpneg): SccGcLoadMaps skips its per-entry pass, so a unit whose entries
#   break a version-3 rule loads, and the lazy per-lookup check refuses it later instead.
# GC_LOADMAPS_NEG=skip (-gclmneg): LoadRawUnit does not call SccGcLoadMaps (a loader that skips
#   it): the descriptor is never accepted, so the self-check refuses the unit.
# LOAD_BUMP_NEG=refuse (RAW_UNIT; -loadbumpneg): LoadRawUnit's bump check counts 2^40 pages more,
#   so the unit is refused ("the boot bump cannot hold its writable pages and their page tables")
#   before it maps anything: the refusal a too-large unit gets instead of AllocatePages' PANIC.
#   LOAD_BUMP_NEG=identity (-loadbumpidneg): the check is given one page fewer than its need, so
#   the window's need alone fits and only the tables of the read-only data's and the text's
#   identity splits refuse the unit (the same text).
# UNIT_RO_NEG=identity (RAW_UNIT under runtime/efi/units/; -uroneg): LoadRawUnit leaves its
#   read-only, non-executable segments' pages writable at their identity address (the text's are
#   still made read-only there), so the GC tables' load pass (gctab_x64.cc, SccGcLoadMaps) must
#   refuse the unit. UNIT_RO_NEG=window (with UNIT_PERMS=0, whose window leaves are writable;
#   -uronegw): the same pages stay writable at the unit window instead, and the load pass must
#   refuse the unit all the same. UNIT_RO_NEG=text (-uronegt): the text's pages stay writable at
#   their identity address (the read-only data's are made read-only there), and the load pass must
#   refuse the unit ("its text is not read-only and execute-disable at its identity address").
# DOMGC_BUMP_NEG=refuse (DOM_SELFTEST=6; -domgcbumpneg): every fresh packet page is refused, so the
#   collector's mark stack gets no packet page: the cycles FAIL closed ("the packet pool is at its
#   cap (fail closed)"), never AllocatePages' PANIC.
# KABI_NODOM_NEG=leave26 (DOMAINS=1; -nodomneg26): a non-domain unit's table keeps slot 26's real
#   routine (runtime_x64.cc, KabiNoDomRoutine), so the trusted reach check (gctab_x64.cc,
#   SccGcReachCheck) must refuse the unit, and the t8n self-test row must fail.
# GC_PAIRS_USE_TEST=1 (DOMAINS=1; -pairsuse): after the self-check, every entry's pair records are read
#   as a consumer reads them (SccGcEntryPairs) and the counts printed ("gc pairs use test: entries …,
#   pair records …, refused at use …"); a record naming a register past x64's 16 is refused there, and
#   so is every entry of a version-2 unit (RAW_UNIT=runtime/efi/test/dom_unit/store_only_v2.x64).
GC_MARKER=${GC_MARKER:-0}
case "$GC_MARKER" in 0|1) ;; *) echo "GC_MARKER: 0 or 1, not $GC_MARKER" >&2; exit 2 ;; esac
GC_MARKER_TEST=${GC_MARKER_TEST:-0}
case "$GC_MARKER_TEST" in 0|1|2) ;; *) echo "GC_MARKER_TEST: 0, 1 or 2, not $GC_MARKER_TEST" >&2; exit 2 ;; esac
if [ "$GC_MARKER" = 1 ] && [ "$GC_MARKER_TEST" != 0 ]; then
  echo "GC_MARKER=1 and GC_MARKER_TEST: two images; give one" >&2; exit 2
fi
if [ "$GC_MARKER" = 1 ]; then
  [ "$COLOURS" = 1 ] || { echo "GC_MARKER=1: needs COLOURS=1 (the heal's mark mode; a domain's threads can be killed and reaped mid-walk otherwise)" >&2; exit 2; }
  [ "$DOMAINS" = 1 ] || { echo "GC_MARKER=1: needs DOMAINS=1 (the marker without DOMAINS is the test image GC_MARKER_TEST=2)" >&2; exit 2; }
  [ "${DOM_SELFTEST:-0}" = 0 ] || { echo "GC_MARKER=1: not with DOM_SELFTEST (it drives domain cycles itself; the marker is the only cycle driver)" >&2; exit 2; }
  [ "${GC_RECLAIM_TEST:-0}" = 0 ] || [ "${GC_VERIFY_ALLTHREADS:-0}" != 0 ] || { echo "GC_MARKER=1: GC_RECLAIM_TEST only with GC_VERIFY_ALLTHREADS (the oracle that classifies domain pairs and reads a dom unit's frame pairs)" >&2; exit 2; }
fi
if [ "$GC_MARKER_TEST" = 2 ] && [ "$DOMAINS" = 1 ]; then
  echo "GC_MARKER_TEST=2: not with DOMAINS=1 (the marker with DOMAINS is GC_MARKER=1)" >&2; exit 2
fi
if [ "$GC_MARKER_TEST" = 1 ] && [ "$COLOURS" = 1 ] && [ "$DOMAINS" != 1 ]; then
  echo "GC_MARKER_TEST=1: not with the E11 bridge (COLOURS=1 without DOMAINS)" >&2; exit 2
fi
MARKER=0  # the marker's code is built: GC_MARKER=1, or its non-DOMAINS test image GC_MARKER_TEST=2
if [ "$GC_MARKER" = 1 ] || [ "$GC_MARKER_TEST" = 2 ]; then MARKER=1; fi
MARKING=0  # a marking image (KRAKEN_GC_MARKER): the marker, or GC_MARKER_TEST=1's refusal alone
if [ "$MARKER" = 1 ] || [ "$GC_MARKER_TEST" = 1 ]; then MARKING=1; fi
# -hrel gives groups back as free-dirty (HeapReleaseGroup): fail closed, no heap reader beside it.
if [ "$HEAP_RELEASE_SELFTEST" = 1 ]; then
  [ "$MARKING" = 0 ] || { echo "HEAP_RELEASE_SELFTEST=1: not with a marking image (a release under the marker's or the heal's mark records is not modelled)" >&2; exit 2; }
  [ "$COLOURS" = 0 ] || { echo "HEAP_RELEASE_SELFTEST=1: not with COLOURS (a heal or colour walker over S would meet free-dirty groups)" >&2; exit 2; }
  [ "$GC_DUMP" = 0 ] || { echo "HEAP_RELEASE_SELFTEST=1: not with GC_DUMP (a dump reads objects, and a released group is free-dirty)" >&2; exit 2; }
  [ "$LVB_RAW_TEST" = 0 ] || { echo "HEAP_RELEASE_SELFTEST=1: not with LVB_RAW_TEST (its loads read objects, and a released group is free-dirty)" >&2; exit 2; }
fi
# GC_RECLAIM_TEST=1 (-rcl; reclaim_x64.h): the marker's dead groups, fixed at the
# flip and released at the unit's next GC_VERIFY collection, the oracle first. A test image only.
#   An image with UNIT_LVB_ONLY (below).
GC_RECLAIM_TEST=${GC_RECLAIM_TEST:-0}
case "$GC_RECLAIM_TEST" in 0|1) ;; *) echo "GC_RECLAIM_TEST: 0 or 1, not $GC_RECLAIM_TEST" >&2; exit 2 ;; esac
if [ "$GC_RECLAIM_TEST" = 1 ]; then
  [ "$MARKER" = 1 ] || { echo "GC_RECLAIM_TEST=1: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2: its live bytes)" >&2; exit 2; }
  [ "$GC_VERIFY" != 0 ] || { echo "GC_RECLAIM_TEST=1: needs GC_VERIFY (the oracle before every release)" >&2; exit 2; }
  [ "${PHASE_HS:-0}" = 1 ] || { echo "GC_RECLAIM_TEST=1: needs PHASE_HS=1 (MarkFlip and the mark end run only in PhaseFlip)" >&2; exit 2; }
  [ "$HEAP_SELFTEST" = 0 ] || { echo "GC_RECLAIM_TEST=1: not with HEAP_SELFTEST (its rows release too)" >&2; exit 2; }
  # The readers of S beside a release (reclaim_x64.h): the heal drill's and the colour self-tests' walks are refused.
  [ "$HEAL_DRILL" = 0 ] && [ "$HEAL_SELFTEST" = 0 ] && [ "$KABI_COLOUR_SELFTEST" = 0 ] || { echo "GC_RECLAIM_TEST=1: not with HEAL_DRILL, HEAL_SELFTEST or KABI_COLOUR_SELFTEST (their walks over S would meet free-dirty groups)" >&2; exit 2; }
fi
# GC_RECLAIM=1 (-rclp; reclaim_x64.h): the product release. The marker's dead groups, fixed at the flip as
# with GC_RECLAIM_TEST and armed by its snapshot, are released by the flipper in MarkFlipDone right after
# the heal's TAMS, with no oracle and no GC_VERIFY. The release is HeapReclaimGroup per listed group, concurrent with the
# other CPUs' takes (heap_x64.cc: a search that a release overlapped runs again). It carries every
# GC_RECLAIM_TEST precondition but GC_VERIFY, and COLOURS=1 (the heal's mark mode, which the cycle gate
# reads). With DOMAINS it releases as without (the marker reads a dom unit's frame pairs, and
# GC_CLOSURE_CHECK=1's lever reads them too); with MARKER_DOM_HOLD every armed list is refused and counted
# (a held victim's objects are unmarked). A unit thread's refused place (the budget, or no free group for
# a block or run) waits for its generation to settle and retries (stub/thread_x64.cc, at its end): a refusal
# after a settle's wake is final, the heap abort, unless its search was refused at the rescan cap.
#   An image with UNIT_LVB_ONLY (below).
GC_RECLAIM=${GC_RECLAIM:-0}
# ZERO_XDOM_TEST=1|2 (x64; a test build, with DOMAINS=1) adds -zxdom (1) or -zxdomnw (2): the zeroers'
#         cross-domain self-test in place of the raw unit's main thread (stub/zero_xdom_selftest_x64.cc; qemu_smoke.py
#         --zero-xdom): a heavy domain's threads taking runs flat out (2: without writing them) beside a light
#         domain's periodic allocations, every zero wait counted by the waiter's domain. Refused with HEAP_SELFTEST,
#         GC_RECLAIM, DOM_SELFTEST, DOM_PUB_SELFTEST, and any ZERO_NEG but no_low_water and, with ZERO_XDOM_TEST=1,
#         no_low_water,resume_permit_lost (a zero wait keeps only the permit held at its block: the peer unpark
#         the test makes during L's zero wait is lost, which the line counts). The light domain is the raw unit
#         zxl (runtime/efi/units/zxl; RAW_UNIT's default here), unit code, which the self-test starts under L's HOME.
#         Refused in a collecting image (COLLECTING, below: the self-test's kernel-code heavy threads take runs).
# ZERO_XDOM_KNEG=1 (with ZERO_XDOM_TEST and ZERO_NEG=no_low_water) adds -zxkneg: also one kernel-code thread in L
#         allocating through slot 0 until a zero wait, whose PANIC ("kernel code waited on the heap") is the
#         row's declared end (qemu_smoke.py --zero-xdom-kneg).
ZERO_XDOM_TEST=${ZERO_XDOM_TEST:-0}
ZERO_XDOM_KNEG=${ZERO_XDOM_KNEG:-0}
case "$ZERO_XDOM_KNEG" in 0|1) ;; *) echo "ZERO_XDOM_KNEG: 0 or 1, not $ZERO_XDOM_KNEG" >&2; exit 2 ;; esac
if [ "$ZERO_XDOM_KNEG" = 1 ] && { [ "$ZERO_XDOM_TEST" = 0 ] || [ "$ZERO_NEG" != no_low_water ]; }; then
  echo "ZERO_XDOM_KNEG=1: only with ZERO_XDOM_TEST and ZERO_NEG=no_low_water" >&2; exit 2
fi
case "$ZERO_XDOM_TEST" in 0|1|2) ;; *) echo "ZERO_XDOM_TEST: 0, 1 or 2, not $ZERO_XDOM_TEST" >&2; exit 2 ;; esac
if [ "$ZERO_XDOM_TEST" != 0 ]; then
  if [ "${DOMAINS:-0}" != 1 ]; then echo "ZERO_XDOM_TEST=$ZERO_XDOM_TEST: needs DOMAINS=1" >&2; exit 2; fi
  for k in HEAP_SELFTEST GC_RECLAIM DOM_SELFTEST DOM_PUB_SELFTEST; do
    if [ "${!k:-0}" != 0 ]; then echo "ZERO_XDOM_TEST=$ZERO_XDOM_TEST: refused with $k=${!k}" >&2; exit 2; fi
  done
  case "$ZERO_XDOM_TEST:$ZERO_NEG" in ?:none|?:no_low_water|1:no_low_water,resume_permit_lost) ;; *) echo "ZERO_XDOM_TEST=$ZERO_XDOM_TEST: refused with ZERO_NEG=$ZERO_NEG" >&2; exit 2 ;; esac
elif [ "$ZERO_NEG" = no_low_water,resume_permit_lost ]; then
  echo "ZERO_NEG=$ZERO_NEG: only with ZERO_XDOM_TEST=1" >&2; exit 2
fi
# ZERO_ORPHAN_TEST=1 (x64; a test build, with DOMAINS=1) adds -zorph: the zeroers' orphan self-test in place of the
#         raw unit's main thread (stub/zero_orphan_selftest_x64.cc; qemu_smoke.py --zero-orphan): every zeroer held,
#         S left with no free-zeroed group, 128 kernel-code threads on CPU 1 each queued on a pending run, their
#         domain killed, so CPU 1's orphan list holds all 128 at once; then the zeroers let go and the list drained.
#         Needs 2 CPUs (the line says VOID with fewer). Refused with HEAP_SELFTEST, GC_RECLAIM, DOM_SELFTEST,
#         DOM_PUB_SELFTEST, ZERO_XDOM_TEST, any ZERO_NEG, and in a collecting image (COLLECTING, below: the
#         self-test's kernel-code threads take runs).
ZERO_ORPHAN_TEST=${ZERO_ORPHAN_TEST:-0}
case "$ZERO_ORPHAN_TEST" in 0|1) ;; *) echo "ZERO_ORPHAN_TEST: 0 or 1, not $ZERO_ORPHAN_TEST" >&2; exit 2 ;; esac
if [ "$ZERO_ORPHAN_TEST" = 1 ]; then
  if [ "${DOMAINS:-0}" != 1 ]; then echo "ZERO_ORPHAN_TEST=1: needs DOMAINS=1" >&2; exit 2; fi
  for k in HEAP_SELFTEST GC_RECLAIM DOM_SELFTEST DOM_PUB_SELFTEST ZERO_XDOM_TEST; do
    if [ "${!k:-0}" != 0 ]; then echo "ZERO_ORPHAN_TEST=1: refused with $k=${!k}" >&2; exit 2; fi
  done
  if [ "$ZERO_NEG" != none ]; then echo "ZERO_ORPHAN_TEST=1: refused with ZERO_NEG=$ZERO_NEG" >&2; exit 2; fi
fi
case "$GC_RECLAIM" in 0|1) ;; *) echo "GC_RECLAIM: 0 or 1, not $GC_RECLAIM" >&2; exit 2 ;; esac
if [ "$GC_RECLAIM" = 1 ]; then
  [ "$GC_RECLAIM_TEST" = 0 ] || { echo "GC_RECLAIM=1: not with GC_RECLAIM_TEST (one consumer of the dead lists per image)" >&2; exit 2; }
  [ "$GC_VERIFY" = 0 ] || { echo "GC_RECLAIM=1: not with GC_VERIFY (the oracle's release is GC_RECLAIM_TEST's)" >&2; exit 2; }
  [ "$MARKER" = 1 ] && [ "$COLOURS" = 1 ] || { echo "GC_RECLAIM=1: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2) and COLOURS=1 (the marker's live bytes and the heal's mark mode)" >&2; exit 2; }
  [ "${PHASE_HS:-0}" = 1 ] || { echo "GC_RECLAIM=1: needs PHASE_HS=1 (MarkFlip and the mark end run only in PhaseFlip)" >&2; exit 2; }
  [ "$HEAP_SELFTEST" = 0 ] || { echo "GC_RECLAIM=1: not with HEAP_SELFTEST (its rows release too)" >&2; exit 2; }
  [ "$HEAL_DRILL" = 0 ] && [ "$HEAL_SELFTEST" = 0 ] && [ "$KABI_COLOUR_SELFTEST" = 0 ] || { echo "GC_RECLAIM=1: not with HEAL_DRILL, HEAL_SELFTEST or KABI_COLOUR_SELFTEST (their walks over S would meet free-dirty groups)" >&2; exit 2; }
fi
# ALLOC_WAIT_FORCE_CAPPED=1 (-awfc; with GC_RECLAIM; a test build): the first retry's refusal of each allocation
# reads as refused at the rescan cap (stub/thread_x64.cc), so the capped re-wait runs.
ALLOC_WAIT_FORCE_CAPPED=${ALLOC_WAIT_FORCE_CAPPED:-0}
case "$ALLOC_WAIT_FORCE_CAPPED" in 0|1) ;; *) echo "ALLOC_WAIT_FORCE_CAPPED: 0 or 1, not $ALLOC_WAIT_FORCE_CAPPED" >&2; exit 2 ;; esac
if [ "$ALLOC_WAIT_FORCE_CAPPED" = 1 ] && [ "$GC_RECLAIM" != 1 ]; then
  echo "ALLOC_WAIT_FORCE_CAPPED=1: only with GC_RECLAIM=1 (the wait it forces)" >&2; exit 2
fi
# ALLOC_WAIT_SETTLE_CHECK=1 (-awsc; with GC_RECLAIM; a test build): every settle wake re-tests the waiter's generation
# under reclaim's lock (stub/reclaim_x64.cc, ReclaimSettledLocked) and PANICs if it is not settled there.
ALLOC_WAIT_SETTLE_CHECK=${ALLOC_WAIT_SETTLE_CHECK:-0}
case "$ALLOC_WAIT_SETTLE_CHECK" in 0|1) ;; *) echo "ALLOC_WAIT_SETTLE_CHECK: 0 or 1, not $ALLOC_WAIT_SETTLE_CHECK" >&2; exit 2 ;; esac
if [ "$ALLOC_WAIT_SETTLE_CHECK" = 1 ] && [ "$GC_RECLAIM" != 1 ]; then
  echo "ALLOC_WAIT_SETTLE_CHECK=1: only with GC_RECLAIM=1 (the wait it checks)" >&2; exit 2
fi
# ALLOC_WAIT_EARLY_WAKE=1 (-awew; with GC_RECLAIM; a test build): a waiter that links itself is unparked at once
# (stub/thread_x64.cc), as a unit's unpark would wake it before its generation settles, so its retry waits again.
ALLOC_WAIT_EARLY_WAKE=${ALLOC_WAIT_EARLY_WAKE:-0}
case "$ALLOC_WAIT_EARLY_WAKE" in 0|1) ;; *) echo "ALLOC_WAIT_EARLY_WAKE: 0 or 1, not $ALLOC_WAIT_EARLY_WAKE" >&2; exit 2 ;; esac
if [ "$ALLOC_WAIT_EARLY_WAKE" = 1 ] && [ "$GC_RECLAIM" != 1 ]; then
  echo "ALLOC_WAIT_EARLY_WAKE=1: only with GC_RECLAIM=1 (the wait it wakes)" >&2; exit 2
fi
# COLLECTING (derived, not a knob; -DKRAKEN_COLLECTING=1, stub/runtime_x64.cc at Place): an image whose collector
#   can judge a unit object dead: the marker (MARKER), the oracle (GC_VERIFY), a release (GC_RECLAIM,
#   GC_RECLAIM_TEST; each needs the marker). There a kernel-code thread's unit-heap refill with interrupts on is a
#   named PANIC (kernel-code threads); a new collector knob joins this line.
COLLECTING=0
if [ "$MARKER" = 1 ] || [ "$GC_VERIFY" != 0 ] || [ "$GC_RECLAIM" = 1 ] || [ "$GC_RECLAIM_TEST" = 1 ]; then COLLECTING=1; fi
# ZERO_XDOM_TEST: its heavy threads are kernel code taking runs, so it is refused in an image that collects.
if [ "$ZERO_XDOM_TEST" != 0 ] && [ "$COLLECTING" = 1 ]; then
  echo "ZERO_XDOM_TEST=$ZERO_XDOM_TEST: refused in a collecting image (COLLECTING=1)" >&2; exit 2
fi
if [ "$ZERO_ORPHAN_TEST" = 1 ] && [ "$COLLECTING" = 1 ]; then
  echo "ZERO_ORPHAN_TEST=1: refused in a collecting image (COLLECTING=1)" >&2; exit 2
fi
# KABI_COLOUR_SELFTEST: its kernel-code main thread holds its slot 0 object across routine calls with interrupts
# on, so it is refused in an image that collects.
if [ "$KABI_COLOUR_SELFTEST" != 0 ] && [ "$COLLECTING" = 1 ]; then
  echo "KABI_COLOUR_SELFTEST=$KABI_COLOUR_SELFTEST: not with the marker or GC_VERIFY (its main thread holds a unit object with interrupts on)" >&2; exit 2
fi
# UNIT_LVB_ONLY (derived, not a knob; -DKRAKEN_UNIT_LVB_ONLY=1, stub/runtime_x64.h at the end): an image that
#   releases unit memory (GC_RECLAIM=1 or GC_RECLAIM_TEST=1) or whose marker recolours it (HEAL_MARK: the marker with
#   COLOURS=1, with or without DOMAINS) runs only units with the loaded-value barrier: product units (SCCKABV1),
#   and test units (SCCKABT1) only with LVB_RAW_TEST=1; its kernel refuses a unit whose routine table has the
#   magic SCCKABI1. Not set where a kernel self-test
#   replaces the unit's main, so that the unit's code never runs (HEAL_SELFTEST, KABI_COLOUR_SELFTEST:
#   KRAKEN_COLOUR_MAIN_ENTRY); refused with DEVMEM_SELFTEST (its routine tables carry SCCKABI1).
UNIT_LVB_ONLY=0
if [ "$GC_RECLAIM_TEST" = 1 ] || [ "$GC_RECLAIM" = 1 ]; then UNIT_LVB_ONLY=1; fi
if [ "$MARKER" = 1 ] && [ "$COLOURS" = 1 ] && [ "$HEAL_SELFTEST" = 0 ] && [ "$KABI_COLOUR_SELFTEST" = 0 ]; then UNIT_LVB_ONLY=1; fi
# The locked exchange's bound (at most 3 attempts) holds only against the walk: no exchange without the bind
# lock may run where a walk does (LINE_STOP_TEST's holder and its bare stop, the devmem K6 kill test).
if [ "$MARKER" = 1 ] || [ "$GC_RECLAIM" = 1 ]; then
  [ "$LINE_STOP_TEST" = 0 ] || { echo "LINE_STOP_TEST: not with the marker or GC_RECLAIM=1 (an exchange without the bind lock beside the walk)" >&2; exit 2; }
fi
if [ "$MARKER" = 1 ]; then
  [ "$DEVMEM_SELFTEST" = 0 ] || { echo "DEVMEM_SELFTEST: not with the marker (its K6 kill test exchanges a closure without the bind lock beside the walk)" >&2; exit 2; }
fi
if [ "$LINE_XCHG_DRILL" != 0 ] || [ "$LINE_HEAL_DRILL" != 0 ] || [ "$LINE_ENV_NEG_N" != 0 ]; then
  [ "$LINE_ENV_SELFTEST" = 1 ] || { echo "LINE_XCHG_DRILL, LINE_HEAL_DRILL, LINE_ENV_NEG: only with LINE_ENV_SELFTEST=1 (test builds)" >&2; exit 2; }
fi
if [ "$LINE_ENV_L" = 1 ] && { [ "$LOS" != 1 ] || [ "$LINE_ENV_SELFTEST" != 1 ] ||
                               { [ "$LINE_HEAL_DRILL" != 2 ] && [ "$LINE_HEAL_DRILL" != 3 ]; }; }; then
  echo "LINE_ENV_L=1: only with LOS=1, LINE_ENV_SELFTEST=1 and LINE_HEAL_DRILL=2 or 3 (a test build)" >&2; exit 2
fi
if [ "$LINE_ENV_SELFTEST" = 1 ]; then
  { [ "$MARKER" = 1 ] && [ "$COLOURS" = 1 ] && [ "$GC_RECLAIM" = 0 ]; } ||
    { echo "LINE_ENV_SELFTEST=1: needs the marker and COLOURS=1, not with GC_RECLAIM=1 (a test build)" >&2; exit 2; }
  # The self-test waits on flips from the test flipper; without it the image spins until the smoke's wait ends.
  [ "${PHASE_SELFTEST:-0}" = 1 ] ||
    { echo "LINE_ENV_SELFTEST=1: needs PHASE_SELFTEST=1 (its flips come from the test flipper)" >&2; exit 2; }
  # The self-test spins on the boot CPU, where its thread runs; the flipper must flip elsewhere.
  [ "${PHASE_FLIPPER_CPU:-0}" != 0 ] ||
    { echo "LINE_ENV_SELFTEST=1: needs PHASE_FLIPPER_CPU=N (the flipper off the self-test's boot CPU)" >&2; exit 2; }
  # The census at each term is the detector its negative controls must trip.
  [ "${MARKER_CENSUS:-0}" = 1 ] ||
    { echo "LINE_ENV_SELFTEST=1: needs MARKER_CENSUS=1 (the census that judges the line envs)" >&2; exit 2; }
fi
if [ "$UNIT_LVB_ONLY" = 1 ]; then
  [ "$DEVMEM_SELFTEST" = 0 ] || { echo "GC_RECLAIM=1 or GC_RECLAIM_TEST=1, or the marker with COLOURS=1: not with DEVMEM_SELFTEST (its routine tables carry the magic SCCKABI1, which such a kernel refuses)" >&2; exit 2; }
fi
# GC_VERIFY_ALLTHREADS=1 (-at; with GC_RECLAIM_TEST=1; gcmark_x64.cc, at the end): the oracle walks every
# unit thread, so a release after a spawn is judged (or the cycle refused, by cause). ALLTHREADS_NEG=self_only
# (-atneg1; a test build): the peers are not walked and the refusal is still lifted (the control).
# GC_VERIFY_ALLTHREADS=2 (-at2): the same walk, plus the audit (reclaim_x64.cc, at the end): at the first
# collection after a cycle's term, an object the oracle reached in a group of that cycle's snapshot and
# unmarked by the marker is a PANIC; an old unmarked one elsewhere is only counted. No list is released.
# The marker's bits are judged as copied at the term; the PANIC rule needs that no list is released (no
# candidate group is reused within its cycle): a mode that releases must not inherit it.
GC_VERIFY_ALLTHREADS=${GC_VERIFY_ALLTHREADS:-0}
case "$GC_VERIFY_ALLTHREADS" in 0|1|2) ;; *) echo "GC_VERIFY_ALLTHREADS: 0, 1 or 2, not $GC_VERIFY_ALLTHREADS" >&2; exit 2 ;; esac
ALLTHREADS_NEG=${ALLTHREADS_NEG:-none}
case "$ALLTHREADS_NEG" in none|self_only) ;; *) echo "ALLTHREADS_NEG: none or self_only, not $ALLTHREADS_NEG" >&2; exit 2 ;; esac
if [ "$GC_VERIFY_ALLTHREADS" != 0 ]; then
  [ "$GC_RECLAIM_TEST" = 1 ] || { echo "GC_VERIFY_ALLTHREADS: only with GC_RECLAIM_TEST=1 (its gate is reclaim's)" >&2; exit 2; }
  [ "$GC_VERIFY_ALLCPU" = 0 ] && [ "$GC_VERIFY_APFIRST" = 0 ] || { echo "GC_VERIFY_ALLTHREADS: not with GC_VERIFY_ALLCPU or GC_VERIFY_APFIRST (their kernel jobs hold unit objects)" >&2; exit 2; }
  # With DOMAINS only in the marker's image (GC_MARKER=1, COLOURS=1): a reap sets the thread's
  # state KILLED before its stack joins the deferred free (thread_x64.cc Reap), on the thread's home
  # with interrupts masked, and every unit thread runs on the BSP, which a collection holds masked
  # (gcmark_x64.cc): no reap or free of a walked peer's stack during a walk, and a reaped peer is
  # classed KILLED, not walked. The marker is the only domain cycle driver there; the oracle drives none.
  [ "${DOMAINS:-0}" = 0 ] || { [ "$MARKER" = 1 ] && [ "$COLOURS" = 1 ]; } || { echo "GC_VERIFY_ALLTHREADS: with DOMAINS only in the marker's image with COLOURS=1 (a kill or reap may free a peer's stack mid-walk otherwise)" >&2; exit 2; }
elif [ "$ALLTHREADS_NEG" != none ]; then
  echo "ALLTHREADS_NEG: only with GC_VERIFY_ALLTHREADS=1" >&2; exit 2
fi
# FRAG_TRACE=1 (-frag; stub/reclaim_x64.cc, at its end): report-only lines on S's free groups for runs (the
# largest free stretch against all free groups) at each released list, at a refused run (by S's groups or by
# the budget) and at the unit's exit or abort. Needs GC_RECLAIM_TEST=1 (the release it samples after).
FRAG_TRACE=${FRAG_TRACE:-0}
case "$FRAG_TRACE" in 0|1) ;; *) echo "FRAG_TRACE: 0 or 1, not $FRAG_TRACE" >&2; exit 2 ;; esac
if [ "$FRAG_TRACE" = 1 ]; then
  [ "$GC_RECLAIM_TEST" = 1 ] || { echo "FRAG_TRACE=1: only with GC_RECLAIM_TEST=1" >&2; exit 2; }
fi
# FLIP_LINES=1 (-fliplines; stub/marker_roots_x64.cc, MarkFlip): one line per flip, "marker: flip to
# generation G", so a unit's own lines on the same serial can be placed against the collector's cycles (a test
# image; the report's flip count is the total). Needs the marker (GC_MARKER=1 or GC_MARKER_TEST=2). Not a
# collector-class knob: with no class knob named, FLIP_LINES=1 is the default collecting image with the lines.
FLIP_LINES=${FLIP_LINES:-0}
case "$FLIP_LINES" in 0|1) ;; *) echo "FLIP_LINES: 0 or 1, not $FLIP_LINES" >&2; exit 2 ;; esac
if [ "$FLIP_LINES" = 1 ] && [ "$MARKER" != 1 ]; then
  echo "FLIP_LINES=1: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2)" >&2; exit 2
fi
HEAL_MARK=0  # the heal's mark mode (heal_mark_x64): the marker with COLOURS=1 (GC_MARKER=1, or GC_MARKER_TEST=2)
if [ "$MARKER" = 1 ] && [ "$COLOURS" = 1 ]; then HEAL_MARK=1; fi
# The marker skips young objects (marktrace_x64.h, kTraceYoung): sound only with the load barrier's heal in its
# mark mode, which marks a loaded stale word before a thread can store it into a young object.
if [ "$MARKER" = 1 ] && [ "$HEAL_MARK" != 1 ]; then
  echo "the marker (GC_MARKER_TEST=2): only with COLOURS=1 (F-Y's young skip rests on the heal's mark mode)" >&2; exit 2
fi
# DOM_SELFTEST=7 with COLOURS=1 links the heal's mark mode too (the DOMAINS leaf's only one; its mark
# checks run on it); without COLOURS the heal self-test has count mode only. Not the marker's image.
# MARKER_DOM_NEG (GC_MARKER=1, so DOMAINS and COLOURS; -mkdomnegN): the marker's domain-side
# negative controls. stale_start (1): the drain's dead tests keep the first generation's cycle-start
# (marker_dom_x64.cc); interior (2): drain-side injection, not through the leaf: one real log entry
# rewritten to its object's interior word with its bit, which the drain must refuse (marker_heal_x64.cc);
# no_zero (3): the publication copies each touched record's charge without zeroing it, so the next
# generation copies more than it flushed and the publication's sum check must PANIC (marker_dom_x64.cc);
# skip_live (4): a thread whose HOME is alive and not the root is skipped as a victim would be (a victim
# test too wide), so its live objects go unmarked and the row must not end clean (marker_dom_x64.cc);
# null_live (5): every live pair is also offered to heal_mark's dead-pair release before it is marked as
# usual, so the release's own dead test must refuse each one: refused counts them, nulled stays as without
# it, and nothing else changes (marker_dom_x64.cc, the "marker dom null_live:" line); start_ahead (6): the
# drain's start is one past the generation's, so a record killed this cycle reads dead to the drain and live to
# the release, which refuses it; the drain must trace it ("traced", which qemu_smoke requires to be 0);
# no_frame_pairs (7): the marker's walk reads no frame's pairs, so their targets go unmarked and the
# all-thread oracle or the closure-check lever must fail the collection (needs GC_VERIFY_ALLTHREADS or
# GC_CLOSURE_CHECK=1); plain_begin (8): the marker's
# walk fills its iterator with 0xff bytes and begins without the opt-in, so a frame with pairs must refuse
# the walk (mark_x64.h, both); fp_skip_dead (9): the marker's frame pairs skip the dead test, every name read as
# live (an over-mark, which the oracle cannot fail; the row judges the counters); fp_scoped_as_dead (10): a dead
# SCOPED frame pair is read as dead unscoped, its target not followed (an under-mark: the audit must PANIC)
# (marker_dom_x64.cc, both); no_dead_recolour (11): the marker leaves a dead pair's target word (in a frame,
# a register copy or a TCB word) in the colour it had, not recoloured to the generation's (mark_x64.h,
# marker_heal_x64.cc); vo_cap64 (12): a generation whose victim-only count passes 64 is made INEXACT, as the
# removed 64-entry list's overflow did (marker_dom_x64.cc).
# GC_VERIFY_DOM_NEG (with MARKER_DOM_NEG's image and GC_VERIFY_ALLTHREADS; -gvdnegN): fp_skip_dead (1): the
# oracle follows a dead unscoped frame pair (counted dead as before), so it reaches what the marker rightly
# leaves and the audit must PANIC (gcmark_x64.cc).
# DOM_CYCLE_NEG (with GC_VERIFY_ALLTHREADS in the marker's image with DOMAINS; -dcycnegN): the oracle
# also drives a domain cycle around each collection (gcmark_x64.h): overlap (1) without the one-driver
# check (domain_x64.cc), drive (2) with it (the collection inside a marker generation must PANIC).
DOM_CYCLE_NEG=${DOM_CYCLE_NEG:-none}
case "$DOM_CYCLE_NEG" in none) DOM_CYCLE_NEG_N=0 ;; overlap) DOM_CYCLE_NEG_N=1 ;; drive) DOM_CYCLE_NEG_N=2 ;;
  *) echo "DOM_CYCLE_NEG: none, overlap or drive, not $DOM_CYCLE_NEG" >&2; exit 2 ;; esac
if [ "$DOM_CYCLE_NEG_N" != 0 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ] || [ "$GC_VERIFY_ALLTHREADS" = 0 ]; }; then
  echo "DOM_CYCLE_NEG: only with GC_MARKER=1 (DOMAINS=1, COLOURS=1) and GC_VERIFY_ALLTHREADS" >&2; exit 2
fi
MARKER_DOM_NEG=${MARKER_DOM_NEG:-none}
case "$MARKER_DOM_NEG" in none) MARKER_DOM_NEG_N=0 ;; stale_start) MARKER_DOM_NEG_N=1 ;; interior) MARKER_DOM_NEG_N=2 ;; no_zero) MARKER_DOM_NEG_N=3 ;; skip_live) MARKER_DOM_NEG_N=4 ;; null_live) MARKER_DOM_NEG_N=5 ;; start_ahead) MARKER_DOM_NEG_N=6 ;;
  no_frame_pairs) MARKER_DOM_NEG_N=7 ;; plain_begin) MARKER_DOM_NEG_N=8 ;; fp_skip_dead) MARKER_DOM_NEG_N=9 ;; fp_scoped_as_dead) MARKER_DOM_NEG_N=10 ;;
  no_dead_recolour) MARKER_DOM_NEG_N=11 ;; vo_cap64) MARKER_DOM_NEG_N=12 ;;
  *) echo "MARKER_DOM_NEG: none, stale_start, interior, no_zero, skip_live, null_live, start_ahead, no_frame_pairs, plain_begin, fp_skip_dead, fp_scoped_as_dead, no_dead_recolour or vo_cap64, not $MARKER_DOM_NEG" >&2; exit 2 ;; esac
if [ "$MARKER_DOM_NEG_N" != 0 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ]; }; then
  echo "MARKER_DOM_NEG: only with GC_MARKER=1 (DOMAINS=1 and COLOURS=1)" >&2; exit 2
fi
if [ "$MARKER_DOM_NEG_N" = 7 ] && [ "$GC_VERIFY_ALLTHREADS" = 0 ] && [ "${GC_CLOSURE_CHECK:-0}" != 1 ]; then
  echo "MARKER_DOM_NEG=no_frame_pairs: only with GC_VERIFY_ALLTHREADS or GC_CLOSURE_CHECK=1 (the oracle or the lever must fail the collection)" >&2; exit 2
fi
GC_VERIFY_DOM_NEG=${GC_VERIFY_DOM_NEG:-none}
case "$GC_VERIFY_DOM_NEG" in none) GC_VERIFY_DOM_NEG_N=0 ;; fp_skip_dead) GC_VERIFY_DOM_NEG_N=1 ;;
  *) echo "GC_VERIFY_DOM_NEG: none or fp_skip_dead, not $GC_VERIFY_DOM_NEG" >&2; exit 2 ;; esac
if [ "$GC_VERIFY_DOM_NEG_N" != 0 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ] || [ "$GC_VERIFY_ALLTHREADS" = 0 ]; }; then
  echo "GC_VERIFY_DOM_NEG: only with GC_MARKER=1 (DOMAINS=1 and COLOURS=1) and GC_VERIFY_ALLTHREADS" >&2; exit 2
fi
# LINE_REC_NEG (GC_MARKER=1, so DOMAINS and COLOURS; -linerecnegN; a test build): the line slots' record
# word's negative controls (line_x64.h, LineSlot::rec), each of which must FAIL its row: rec0 (1) the
# root walk charges a bound line's env to no record (marker_roots_x64.cc: uncharged, INEXACT); no_sweep
# (2) a kill leaves the subtree's names in the slots (LineKillSweep); no_p2word (3) Phase 2 roots no
# slot's record; no_p2clear (4) Phase 2 keeps (and roots) a dead_at_start slot record (LinePhase2Words).
LINE_REC_NEG=${LINE_REC_NEG:-none}
case "$LINE_REC_NEG" in none) LINE_REC_NEG_N=0 ;; rec0) LINE_REC_NEG_N=1 ;; no_sweep) LINE_REC_NEG_N=2 ;; no_p2word) LINE_REC_NEG_N=3 ;;
  no_p2clear) LINE_REC_NEG_N=4 ;;
  *) echo "LINE_REC_NEG: none, rec0, no_sweep, no_p2word or no_p2clear, not $LINE_REC_NEG" >&2; exit 2 ;; esac
if [ "$LINE_REC_NEG_N" != 0 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ]; }; then
  echo "LINE_REC_NEG: only with GC_MARKER=1 (DOMAINS=1 and COLOURS=1)" >&2; exit 2
fi
# MARKER_DOM_HOLD=1 (GC_MARKER=1, so DOMAINS and COLOURS; -mdhold; a test build): the kill's
# hand-off wakes no victim, so a parked victim stays blocked with its HOME dead and is never reaped
# (its stack, TCB and gLive count stay): the marker's victim skip and phase 2 see it every generation
# (debug.h, KRAKEN_MARKER_DOM_HOLD_RELEASE). Not with GC_VERIFY_ALLTHREADS=2: the audit's oracle walks
# a blocked victim and would count the marker's correct skip unmarked. Not with GC_RECLAIM_TEST: a
# release would free a held victim's objects (a release under it PANICs).
MARKER_DOM_HOLD=${MARKER_DOM_HOLD:-0}
case "$MARKER_DOM_HOLD" in 0|1) ;; *) echo "MARKER_DOM_HOLD: 0 or 1, not $MARKER_DOM_HOLD" >&2; exit 2 ;; esac
if [ "$MARKER_DOM_HOLD" = 1 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ] || [ "${GC_VERIFY_ALLTHREADS:-0}" = 2 ] || [ "$GC_RECLAIM_TEST" != 0 ]; }; then
  echo "MARKER_DOM_HOLD: only with GC_MARKER=1 (DOMAINS=1 and COLOURS=1), and not with GC_VERIFY_ALLTHREADS=2 or GC_RECLAIM_TEST" >&2; exit 2
fi
# NE_STEP=rh|rc|rk (GC_MARKER=1, so DOMAINS and COLOURS; -nesteprh, -nesteprc, -nesteprk; a test build;
# stub/ne_step_x64.cc): the name-edge step driver, with its units dom/dl11h (rh: a dead pair held in a frame across
# generations, then stored), dom/dl11c (rc: a dead pair copied from cell to cell) and dom/dl11k (rk: a domain handle
# copied from cell to cell; with HEAL_NEG=heal_no_record_edge its negative image).
# The unit's first spawn is the actor, parked at each of its dom_isdeadp calls until the flipper's script releases it;
# every unit spawn is placed on CPU 1 .. n-1 in turn. NE_STEP_WAIT_MS (default 5000, 1 to 600000) bounds the
# flipper's wait for the actor's next gate; past it the script stops (the row reads VOID). Not with DOM_SELFTEST, and
# needs SMP: run it with --smp 2 or more.
NE_STEP=${NE_STEP:-}
case "$NE_STEP" in
  "") NE_STEP_N=0 ;;
  rh) NE_STEP_N=1 ;;
  rc) NE_STEP_N=2 ;;
  rk) NE_STEP_N=3 ;;
  *) echo "NE_STEP: rh, rc or rk, not $NE_STEP" >&2; exit 2 ;;
esac
NE_STEP_WAIT_MS=${NE_STEP_WAIT_MS:-5000}
case "$NE_STEP_WAIT_MS" in ''|*[!0-9]*) echo "NE_STEP_WAIT_MS: a number of milliseconds, not $NE_STEP_WAIT_MS" >&2; exit 2 ;; esac
if [ "$NE_STEP_WAIT_MS" -lt 1 ] || [ "$NE_STEP_WAIT_MS" -gt 600000 ]; then echo "NE_STEP_WAIT_MS: 1 to 600000, not $NE_STEP_WAIT_MS" >&2; exit 2; fi
if [ "$NE_STEP_N" != 0 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ] || [ "${DOM_SELFTEST:-0}" != 0 ]; }; then
  echo "NE_STEP: only with GC_MARKER=1 (DOMAINS=1 and COLOURS=1), and not with DOM_SELFTEST" >&2; exit 2
fi
HEAL_MARK_DOM7=0
if [ "${DOM_SELFTEST:-0}" = 7 ] && [ "$COLOURS" = 1 ]; then HEAL_MARK_DOM7=1; fi
# LOS=1 under the marker reads L through the heal's mark mode (the marker with COLOURS=1: the marker's L arms,
# the reclaim's L lists, the heal's L push), with or without DOMAINS; the oracle (GC_VERIFY, and GC_RECLAIM_TEST's
# veto and release) and the closure check (GC_CLOSURE_CHECK) read L too. Still refused: a marker without the heal's
# mark mode, and DOM_SELFTEST=7's heal image.
if [ "$LOS" = 1 ] && { { [ "$MARKING" = 1 ] && [ "$HEAL_MARK" != 1 ]; } || [ "$HEAL_MARK_DOM7" = 1 ]; }; then
  echo "LOS=1: not with DOM_SELFTEST=7's heal image or a marker without the heal's mark mode (the marker needs COLOURS=1 with LOS=1)" >&2; exit 2
fi
# LOS_PARK_TEST's release of the previous large object would be a second releaser of Live slots beside the
# reclaim's (GC_RECLAIM, GC_RECLAIM_TEST), and outside the oracle's record (GC_VERIFY): it exists only because a
# plain LOS image has no collector.
if [ "$LOS_PARK_TEST" = 1 ] && { [ "${GC_RECLAIM:-0}" != 0 ] || [ "$GC_RECLAIM_TEST" != 0 ] || [ "$GC_VERIFY" != 0 ]; }; then
  echo "LOS_PARK_TEST=1: not with GC_RECLAIM, GC_RECLAIM_TEST or GC_VERIFY (the reclaim is the only releaser of a large object there)" >&2; exit 2
fi
case "$LOS_NEG" in
  reclaim_skips_l|backstop_skips_l|l_backstop)
    [ "${GC_RECLAIM:-0}" = 1 ] || { echo "LOS_NEG=$LOS_NEG goes with GC_RECLAIM=1 (the collecting image)" >&2; exit 2; } ;;
  l_no_rec)
    { [ "${GC_RECLAIM:-0}" = 1 ] && [ "$DOMAINS" = 1 ]; } || { echo "LOS_NEG=l_no_rec goes with GC_RECLAIM=1 and DOMAINS=1" >&2; exit 2; } ;;
  l_list_marked)
    [ "$GC_RECLAIM_TEST" = 1 ] || { echo "LOS_NEG=l_list_marked goes with GC_RECLAIM_TEST=1 (the oracle's veto)" >&2; exit 2; } ;;
esac
# LOS_SELFTEST=1's main thread replaces the unit's (stub/stack_x64.h, KRAKEN_LOS_MAIN_ENTRY), and HEAP_SELFTEST's
# end-of-unit rows hold the other CPUs masked: neither goes with it, whichever knob names the pair.
if [ "$LOS_SELFTEST" = 1 ] && { [ "$HEAP_SELFTEST" != 0 ] || [ "${THREAD_SELFTEST:-0}" -ge 2 ] || [ "${LINE_SELFTEST:-0}" != 0 ] ||
   [ "${TIMER_SELFTEST:-0}" != 0 ] || [ "${ALARM_SELFTEST:-0}" != 0 ] || [ "${DOM_SELFTEST:-0}" -ge 3 ] ||
   [ "${TLB_SELFTEST:-0}" != 0 ] || [ "${RSEQ_SELFTEST:-0}" != 0 ] || [ "${SMP_PARK_RACE:-0}" != 0 ] ||
   [ "${KABI_COLOUR_SELFTEST:-0}" != 0 ] || [ "${HEAL_SELFTEST:-0}" != 0 ]; }; then
  echo "LOS_SELFTEST=1 replaces the main thread: not with HEAP_SELFTEST, THREAD_SELFTEST >= 2, LINE_SELFTEST, TIMER_SELFTEST, ALARM_SELFTEST, DOM_SELFTEST >= 3, TLB_SELFTEST, RSEQ_SELFTEST, SMP_PARK_RACE, KABI_COLOUR_SELFTEST or HEAL_SELFTEST" >&2; exit 2
fi
# MARKER_NEG (the marker only; -mknegN): the marker's negative controls (marker_roots_x64.cc).
MARKER_NEG=${MARKER_NEG:-none}
if [ "$MARKER_NEG" = term_flag_late ]; then
  echo "MARKER_NEG=term_flag_late: removed with the single mark queue (MARKQ_NEG=markq_seal_unmasked is its successor)" >&2; exit 2
fi
case "$MARKER_NEG" in none|no_scan_check|scan_check_cas_only|walker_unmasked|no_place_tolerance|no_reclamp|term_one_round|grey_push_unmasked|no_yield_results|no_field_recolour|no_root_recolour|two_colours|no_source_map|skip_tams_if_pending|skip_one_walk|young_marked) ;; *) echo "MARKER_NEG: none, no_scan_check, scan_check_cas_only, walker_unmasked, no_place_tolerance, no_reclamp, term_one_round, grey_push_unmasked, no_yield_results, no_field_recolour, no_root_recolour, two_colours, no_source_map, skip_tams_if_pending, skip_one_walk or young_marked, not $MARKER_NEG" >&2; exit 2 ;; esac
case "$MARKER_NEG" in no_field_recolour|no_root_recolour|two_colours|no_source_map|skip_tams_if_pending)
  if [ "$HEAL_MARK" != 1 ]; then echo "MARKER_NEG=$MARKER_NEG: only with COLOURS=1 (the heal's mark mode)" >&2; exit 2; fi ;; esac
if [ "$MARKER_NEG" != none ] && [ "$MARKER" != 1 ]; then
  echo "MARKER_NEG: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2)" >&2; exit 2
fi
# MARKQ_STATS_CHECK (0 or 1; the marker only; -mqsc): the marker's per-CPU statistics (markq_x64.h) with
# the old shared words kept beside them; the unit-end report compares each sum with its word (a PANIC
# "markq: stats differ" otherwise) and prints "markq stats: checked at unit end, equal (K counters)".
MARKQ_STATS_CHECK=${MARKQ_STATS_CHECK:-0}
case "$MARKQ_STATS_CHECK" in 0|1) ;; *) echo "MARKQ_STATS_CHECK: 0 or 1, not $MARKQ_STATS_CHECK" >&2; exit 2 ;; esac
if [ "$MARKQ_STATS_CHECK" = 1 ] && [ "$MARKER" != 1 ]; then
  echo "MARKQ_STATS_CHECK=1: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2)" >&2; exit 2
fi
# MARKQ_SELFTEST=1 (the marker only; a test build, -mqtest1): the mark queue's chunk pool
#         (markq_pool_x64.cc, side-map slot kSmMarkQ) and its self-test (markq_selftest_x64.cc) on every CPU after
#         the APs are up: the churn on both lists, a growth by two frames returned at the cycle's end, and (2 CPUs
#         or more) the stale-CAS drill (qemu_smoke.py --markq-test 1). Every marker image has the pool.
# MARKQ_SELFTEST=5 (a test build, -mqtest5): the slice drill (stub/markq_slice_selftest_x64.cc), in place of the raw
#         unit's main thread, in the DOMAINS collecting marker image (DOMAINS=1 and GC_RECLAIM=1, whose driver it
#         raises for its cycles): an array whose elements each hold a domain-pointer pair, scanned as slices; prints
#         "markq selftest: slices across pairs: slices S, pairs split X, targets unmarked U, inexact I: ok|FAILED".
#         Not with DOM_SELFTEST, DOM_PUB_SELFTEST, DOM_RECLAIM, GC_RECLAIM_TEST, GC_VERIFY, LEAF_RACE_TEST,
#         ZERO_XDOM_TEST or ZERO_ORPHAN_TEST (each drives or replaces the same unit or cycle).
# MARKQ_SELFTEST=2 (the marker only; a test build, -mqtest2): the deques' steal drill
#         (stub/markq_steal_selftest_x64.cc) in the pool self-test's place: the BSP owns a ring and CPU 1 steals
#         from it, each held once at its point; prints "markq selftest: steal race owner first|thief first: held H,
#         taken T: ok|FAILED" (2 CPUs or more).
# MARKQ_SELFTEST=3 / 4 (a test build, -mqtest3 / -mqtest4): the close drills (stub/markq_close_selftest_x64.cc) in
#         the image and with the exclusions of 5: an append before the seal round (3: "markq selftest: close a:
#         held H, seal dirty D, late L: ok|FAILED"), or on a sealed CPU before the clearing round of a seal forced
#         dirty elsewhere (4: "markq selftest: close b: held H, scanned S, late L: ok|FAILED"; with
#         MARKQ_NEG=pool_dry that append goes to the backstop and the line reads "close b (backstop)"). 2 CPUs or more.
MARKQ_SELFTEST=${MARKQ_SELFTEST:-0}
case "$MARKQ_SELFTEST" in 0|1|2|3|4|5) ;; *) echo "MARKQ_SELFTEST: 0, 1, 2, 3, 4 or 5, not $MARKQ_SELFTEST" >&2; exit 2 ;; esac
if { [ "$MARKQ_SELFTEST" = 1 ] || [ "$MARKQ_SELFTEST" = 2 ]; } && [ "$MARKER" != 1 ]; then
  echo "MARKQ_SELFTEST=$MARKQ_SELFTEST: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2)" >&2; exit 2
fi
# MARKQ_NEG (the marker only; -mqneg-NAME): the mark queue's negative controls.
#   stats_skip_scanned: one Scan's per-CPU increment dropped (its shared word kept): needs MARKQ_STATS_CHECK=1,
#   whose unit-end check must PANIC on "scanned".
#   list_no_tag: the pool's list heads keep their tag on a change while the drill runs (needs MARKQ_SELFTEST=1):
#   the stale-CAS drill's line must read FAILED.
#   pool_no_return: the cycle's end keeps the first grown frame (needs MARKQ_SELFTEST=1): the growth line must read
#   FAILED.
#   slice_fixed_512: large objects are cut every 512 trace words, not at whole elements (needs MARKQ_SELFTEST=5):
#   the slice drill must read FAILED with a pair cut in two.
#   markq_no_pop_fence: a deque's pop loads top before it stores its new bottom, with no fence (needs
#   MARKQ_SELFTEST=2): a thief and the owner may both take a task (the steal drill's owner-first taken count
#   must read 2).
#   markq_seal_unmasked: each CPU's seal test runs on the flipper before the round, outside that CPU's masked
#   window, and the round only stores the seal (needs MARKQ_SELFTEST=3): the close drill's append between the two
#   is neither dirty nor late (its line must read FAILED, seal dirty 0).
#   markq_abort_keeps_late: an aborted seal keeps each CPU's late count (needs MARKQ_SELFTEST=4): the next commit
#   PANICs "marker: late marks at the term" (the close drill's abort).
#   pool_dry: the pool gives no chunk: every spill goes to the backstop (the repair's positive control; with
#   MARKQ_SELFTEST=4, the close drill's backstop arm).
#   no_flag_rescan: the backstop's flags are neither repaired nor waited for, and the first object pushed after
#   the first flip goes to the backstop: the term PANICs "marker: flags left set at the term".
#   markq_term_no_delta: the term test skips the count delta (only the outstanding count and the seal).
#   markq_term_ignores_flag (with GC_RECLAIM=1): the first object pushed after the first flip goes to the backstop, and
#   the term neither repairs the flags nor waits for them nor PANICs: it only counts them (the reclaim
#   gate's word 4), so the reclaim must refuse that cycle (refused cycles >= 1, mask bit 4).
MARKQ_NEG=${MARKQ_NEG:-none}
case "$MARKQ_NEG" in none|stats_skip_scanned|list_no_tag|pool_no_return|slice_fixed_512|markq_no_pop_fence|markq_seal_unmasked|markq_abort_keeps_late|pool_dry|no_flag_rescan|markq_term_no_delta|markq_term_ignores_flag) ;;
  *) echo "MARKQ_NEG: none, stats_skip_scanned, list_no_tag, pool_no_return, slice_fixed_512, markq_no_pop_fence, markq_seal_unmasked, markq_abort_keeps_late, pool_dry, no_flag_rescan, markq_term_no_delta or markq_term_ignores_flag, not $MARKQ_NEG" >&2; exit 2 ;; esac
if [ "$MARKQ_NEG" = markq_term_ignores_flag ] && [ "${GC_RECLAIM:-0}" != 1 ]; then
  echo "MARKQ_NEG=markq_term_ignores_flag: only with GC_RECLAIM=1 (the reclaim gate is its detector)" >&2; exit 2
fi
if [ "$MARKQ_NEG" = stats_skip_scanned ] && [ "$MARKQ_STATS_CHECK" != 1 ]; then
  echo "MARKQ_NEG=stats_skip_scanned: only with MARKQ_STATS_CHECK=1 (its detector)" >&2; exit 2
fi
case "$MARKQ_NEG:$MARKQ_SELFTEST" in list_no_tag:[02345]|pool_no_return:[02345]) echo "MARKQ_NEG=$MARKQ_NEG: only with MARKQ_SELFTEST=1 (its detector)" >&2; exit 2 ;; esac
case "$MARKQ_SELFTEST" in 3|4|5)
  { [ "$GC_MARKER" = 1 ] && [ "${DOMAINS:-0}" = 1 ] && [ "${GC_RECLAIM:-0}" = 1 ]; } ||
    { echo "MARKQ_SELFTEST=$MARKQ_SELFTEST: only in the DOMAINS collecting marker image (GC_MARKER=1, DOMAINS=1, GC_RECLAIM=1)" >&2; exit 2; }
  for k in DOM_SELFTEST DOM_PUB_SELFTEST DOM_RECLAIM GC_RECLAIM_TEST GC_VERIFY LEAF_RACE_TEST ZERO_XDOM_TEST ZERO_ORPHAN_TEST; do
    if [ "${!k:-0}" != 0 ]; then echo "MARKQ_SELFTEST=$MARKQ_SELFTEST: not with $k (it drives or replaces the same unit or cycle)" >&2; exit 2; fi
  done ;;
esac
case "$MARKQ_NEG:$MARKQ_SELFTEST" in
  markq_no_pop_fence:[!2]) echo "MARKQ_NEG=markq_no_pop_fence: only with MARKQ_SELFTEST=2 (its detector)" >&2; exit 2 ;;
  markq_seal_unmasked:[!3]) echo "MARKQ_NEG=markq_seal_unmasked: only with MARKQ_SELFTEST=3 (its detector)" >&2; exit 2 ;;
  markq_abort_keeps_late:[!4]) echo "MARKQ_NEG=markq_abort_keeps_late: only with MARKQ_SELFTEST=4 (its detector)" >&2; exit 2 ;;
esac
if [ "$MARKQ_NEG" = slice_fixed_512 ] && [ "$MARKQ_SELFTEST" != 5 ]; then
  echo "MARKQ_NEG=slice_fixed_512: only with MARKQ_SELFTEST=5 (its detector)" >&2; exit 2
fi
# SIDEMAP_NEG (the marker; test knobs for the collector's side maps, sidemap_x64.h):
#   short (-smneg1): SideMapInit sizes one slot a page short (gGreyDone, else gMarkLive), so its site's
#                    SideMapSlot must refuse the boot ("sidemap: a slot asked for another size").
#   norun (-smneg2): the pool's run take is refused, so SideMapInit must refuse the boot ("sidemap: no run").
SIDEMAP_NEG=${SIDEMAP_NEG:-none}
case "$SIDEMAP_NEG" in none|short|norun) ;; *) echo "SIDEMAP_NEG: none, short or norun, not $SIDEMAP_NEG" >&2; exit 2 ;; esac
if [ "$SIDEMAP_NEG" != none ] && [ "$MARKER" != 1 ]; then
  echo "SIDEMAP_NEG: only with the marker (GC_MARKER=1 or GC_MARKER_TEST=2)" >&2; exit 2
fi
# MARKER_TAMS_GAP_US (the marker with COLOURS=1, the heal's mark mode; -tamsgapN, 1 to 20000): a test
# knob. MarkFlipDone spins N us on the flipper between its first two statements, and Place's black arm
# counts a Place that finds the published heal set's TAMS not yet armed (mark_x64.h; marker_roots_x64.cc).
MARKER_TAMS_GAP_US=${MARKER_TAMS_GAP_US:-0}
# MARKER_CENSUS (0 or 1; the marker with COLOURS=1 and PHASE_HS=1; -mkcen): the untrusted young-record
# detectors (mark_x64.h): the colour line's `young window not grey` and the heal line's census; both feed
# the heal gate. MARKER_NEG=skip_tams_if_pending (19, -mkneg19) is its control: needs MARKER_CENSUS=1.
MARKER_CENSUS=${MARKER_CENSUS:-0}
case "$MARKER_CENSUS" in 0|1) ;; *) echo "MARKER_CENSUS: 0 or 1, not $MARKER_CENSUS" >&2; exit 2 ;; esac
if [ "$MARKER_CENSUS" = 1 ]; then
  [ "$HEAL_MARK" = 1 ] && [ "${PHASE_HS:-0}" = 1 ] || { echo "MARKER_CENSUS=1: only with the marker, COLOURS=1 (the heal's mark mode) and PHASE_HS=1" >&2; exit 2; }
fi
if [ "$MARKER_NEG" = skip_tams_if_pending ] && [ "$MARKER_CENSUS" != 1 ]; then
  echo "MARKER_NEG=skip_tams_if_pending: only with MARKER_CENSUS=1 (its detector)" >&2; exit 2
fi
if ! [[ "$MARKER_TAMS_GAP_US" =~ ^(0|[1-9][0-9]{0,4})$ ]] || [ "$MARKER_TAMS_GAP_US" -gt 20000 ]; then
  echo "MARKER_TAMS_GAP_US: 0 to 20000, not $MARKER_TAMS_GAP_US" >&2; exit 2
fi
if [ "$MARKER_TAMS_GAP_US" != 0 ]; then
  [ "$HEAL_MARK" = 1 ] || { echo "MARKER_TAMS_GAP_US: only with the marker and COLOURS=1 (the heal's mark mode)" >&2; exit 2; }
  [ "${PHASE_HS:-0}" = 1 ] || { echo "MARKER_TAMS_GAP_US: needs PHASE_HS=1 (MarkFlipDone runs only in PhaseFlip)" >&2; exit 2; }
fi
# HEAL_TAG_PERIOD (the heal's mark mode; -tagpN, 3 to 65535): a test knob. The young tags repeat every N
# generations instead of 0xFFFF (heal_mark_x64.h kHealTagPeriod), so HealMarkRollover's sweep of the reused tag
# runs within a short boot; the marker heal line adds the alias census (mark_x64.h). HEAL_TAG_NEG=no_sweep
# (-tagpneg1, only with HEAL_TAG_PERIOD): the sweep is not run, and the census must count aliases.
HEAL_TAG_PERIOD=${HEAL_TAG_PERIOD:-0}
if ! [[ "$HEAL_TAG_PERIOD" =~ ^(0|[1-9][0-9]{0,4})$ ]] || { [ "$HEAL_TAG_PERIOD" != 0 ] && { [ "$HEAL_TAG_PERIOD" -lt 3 ] || [ "$HEAL_TAG_PERIOD" -gt 65535 ]; }; }; then
  echo "HEAL_TAG_PERIOD: 0 or 3 to 65535, not $HEAL_TAG_PERIOD" >&2; exit 2
fi
HEAL_TAG_NEG=${HEAL_TAG_NEG:-none}
case "$HEAL_TAG_NEG" in none|no_sweep) ;; *) echo "HEAL_TAG_NEG: none or no_sweep, not $HEAL_TAG_NEG" >&2; exit 2 ;; esac
if [ "$HEAL_TAG_PERIOD" != 0 ]; then
  [ "$HEAL_MARK" = 1 ] || { echo "HEAL_TAG_PERIOD: only with the marker and COLOURS=1 (the heal's mark mode)" >&2; exit 2; }
fi
if [ "$HEAL_TAG_NEG" != none ] && [ "$HEAL_TAG_PERIOD" = 0 ]; then
  echo "HEAL_TAG_NEG: only with HEAL_TAG_PERIOD (the census that reads it)" >&2; exit 2
fi
# MARK_TW_TIME (0 or 1; the heal's mark mode; -twt): a diagnostic knob, never in a gate image. The marker
# TSC-times the tripwire, the whole heal rollover and its round's twin, a load-only twin of its tag sweep,
# the grey-done zeroing, the drain's grey scan, the census's marks scan and the generation, and counts per
# generation the termination rounds, the drained grey bits and the live bytes; one "marker tw time" line
# follows the marker heal line (mark_x64.h).
MARK_TW_TIME=${MARK_TW_TIME:-0}
case "$MARK_TW_TIME" in 0|1) ;; *) echo "MARK_TW_TIME: 0 or 1, not $MARK_TW_TIME" >&2; exit 2 ;; esac
if [ "$MARK_TW_TIME" = 1 ]; then
  [ "$HEAL_MARK" = 1 ] || { echo "MARK_TW_TIME=1: only with the marker and COLOURS=1 (the heal's mark mode)" >&2; exit 2; }
fi
# CPU_MASK_NEG=no_write (-cpumaskneg1; the heal's mark mode with PHASE_HS=1; a test build): PhaseAckLocal never writes
# the CPU's mask word (x64.h, Cpu::bad_mask), so the first dispatch after a flip must PANIC ("phase: a CPU's mask word
# is not its acknowledged generation's"). CPU_MASK_PROBE=1 (-cpumaskprobe; the same images; a test build; not with
# CPU_MASK_NEG): the word read back at each of the three idle waits and on the flipper before MarkFlipDone, against
# the CPU's acknowledged generation's mask (phase_x64.h); one "cpu mask:" line in the phase report.
CPU_MASK_NEG=${CPU_MASK_NEG:-none}
case "$CPU_MASK_NEG" in none|no_write) ;; *) echo "CPU_MASK_NEG: none or no_write, not $CPU_MASK_NEG" >&2; exit 2 ;; esac
CPU_MASK_PROBE=${CPU_MASK_PROBE:-0}
case "$CPU_MASK_PROBE" in 0|1) ;; *) echo "CPU_MASK_PROBE: 0 or 1, not $CPU_MASK_PROBE" >&2; exit 2 ;; esac
if [ "$CPU_MASK_NEG" != none ] || [ "$CPU_MASK_PROBE" = 1 ]; then
  { [ "$HEAL_MARK" = 1 ] && [ "${PHASE_HS:-0}" = 1 ]; } || { echo "CPU_MASK_NEG, CPU_MASK_PROBE: only with the marker, COLOURS=1 and PHASE_HS=1 (the CPU's mask word is written there)" >&2; exit 2; }
fi
if [ "$CPU_MASK_NEG" != none ] && [ "$CPU_MASK_PROBE" = 1 ]; then
  echo "CPU_MASK_PROBE: not with CPU_MASK_NEG (the probe would PANIC first)" >&2; exit 2
fi
# GC_CLOSURE_CHECK=1 (-ccheck; the marker with COLOURS=1, the heal's mark mode): the closure-check
# debug lever (stub/closure_check_x64.h): at each marker term, the roots its own walker found and every
# trace word of the marked and young objects must lie in marked + young, else a PANIC. A test image only.
# GC_CLOSURE_CHECK_NEG=drop_root (-ccheckneg1): its teeth, one root's bit cleared in its term copy.
# GC_CLOSURE_CHECK_NEG=drop_pair (-ccheckneg2; DOMAINS=1): the pair arm's teeth, one followed frame pair
# target's bit cleared in its term copy.
# GC_CLOSURE_CHECK_NEG=drop_name (-ccheckneg3; DOMAINS=1): the record arm's teeth, one reached record's bit
# cleared in its term copy of the slab page's reached word.
# GC_CLOSURE_CHECK_NEG=drop_heap_pair (-ccheckneg5; DOMAINS=1): the heap pair arm's teeth, the first old marked
# target of a live heap pair in a marked object has its bit cleared in the term copy, so :499 must PANIC (a dead
# pair's target is not judged, as the marker's rule; this shows a live one still is).
# GC_CLOSURE_CHECK_NEG=drop_l (-ccheckneg6; LOS=1): the L arm's teeth, one rooted, marked, non-young large
# object's slot bit cleared in its term copy.
# MARKER_NEG18_GEN=K (with MARKER_NEG=skip_one_walk; -mkneg18gK, 1 to 99999): the skipped claim is the
# first at a generation >= K whose roots hold a base in an allocated group (mark_x64.h), not the run's first.
# MARKER_NEG18_RUN=1 (with MARKER_NEG18_GEN; -mkneg18gKr): the base is the highest run head among the claim's
# roots, not the lowest small-object block (a thread's first held run; hello's live-set check).
MARKER_NEG18_GEN=${MARKER_NEG18_GEN:-0}
MARKER_NEG18_RUN=${MARKER_NEG18_RUN:-0}
if ! [[ "$MARKER_NEG18_GEN" =~ ^(0|[1-9][0-9]{0,4})$ ]]; then echo "MARKER_NEG18_GEN: 0 to 99999, not $MARKER_NEG18_GEN" >&2; exit 2; fi
if [ "$MARKER_NEG18_GEN" != 0 ] && [ "$MARKER_NEG" != skip_one_walk ]; then
  echo "MARKER_NEG18_GEN: only with MARKER_NEG=skip_one_walk" >&2; exit 2
fi
case "$MARKER_NEG18_RUN" in 0) ;; 1) [ "$MARKER_NEG18_GEN" != 0 ] || { echo "MARKER_NEG18_RUN=1: only with MARKER_NEG18_GEN" >&2; exit 2; } ;;
  *) echo "MARKER_NEG18_RUN: 0 or 1, not $MARKER_NEG18_RUN" >&2; exit 2 ;; esac
GC_CLOSURE_CHECK=${GC_CLOSURE_CHECK:-0}
case "$GC_CLOSURE_CHECK" in 0|1) ;; *) echo "GC_CLOSURE_CHECK: 0 or 1, not $GC_CLOSURE_CHECK" >&2; exit 2 ;; esac
GC_CLOSURE_CHECK_NEG=${GC_CLOSURE_CHECK_NEG:-none}
case "$GC_CLOSURE_CHECK_NEG" in none|drop_root|drop_pair|drop_name|judge_overflow|drop_heap_pair|drop_l) ;; *) echo "GC_CLOSURE_CHECK_NEG: none, drop_root, drop_pair, drop_name, judge_overflow, drop_heap_pair or drop_l, not $GC_CLOSURE_CHECK_NEG" >&2; exit 2 ;; esac
if [ "$GC_CLOSURE_CHECK" = 1 ]; then
  [ "$HEAL_MARK" = 1 ] || { echo "GC_CLOSURE_CHECK=1: only with the marker and COLOURS=1 (it reads the heal's young table)" >&2; exit 2; }
  [ "${PHASE_HS:-0}" = 1 ] || { echo "GC_CLOSURE_CHECK=1: needs PHASE_HS=1 (MarkFlipDone runs only in PhaseFlip)" >&2; exit 2; }
elif [ "$GC_CLOSURE_CHECK_NEG" != none ]; then
  echo "GC_CLOSURE_CHECK_NEG: only with GC_CLOSURE_CHECK=1" >&2; exit 2
fi
[ "$LINE_HEAL_TEST" = 0 ] || [ "$GC_CLOSURE_CHECK" = 1 ] || { echo "LINE_HEAL_TEST=1: only with GC_CLOSURE_CHECK=1 (a moved word's object must be closed over)" >&2; exit 2; }
if [ "$GC_CLOSURE_CHECK_NEG" = drop_pair ] && [ "$DOMAINS" != 1 ]; then
  echo "GC_CLOSURE_CHECK_NEG=drop_pair: only with DOMAINS=1 (frame pairs)" >&2; exit 2
fi
if [ "$GC_CLOSURE_CHECK_NEG" = drop_name ] && [ "$DOMAINS" != 1 ]; then
  echo "GC_CLOSURE_CHECK_NEG=drop_name: only with DOMAINS=1 (records)" >&2; exit 2
fi
if [ "$GC_CLOSURE_CHECK_NEG" = drop_heap_pair ] && [ "$DOMAINS" != 1 ]; then
  echo "GC_CLOSURE_CHECK_NEG=drop_heap_pair: only with DOMAINS=1 (heap pairs)" >&2; exit 2
fi
# NAME_EDGE_NEG (GC_CLOSURE_CHECK=1 with DOMAINS=1; -nedgenegN; a test build): one of the marker's name edges
# reverted to its plain form, so the closure check's record arm must PANIC naming the record. spawn_plain (1): a
# never-run thread's six spawn words greyed as plain roots (GreySpawnArgs), not by its entry's pairs; yield_plain
# (2): a yielded thread's three results greyed as plain roots, not by its call entry's pairs; adopt_no_edge (3): a
# heal log entry's record word passed to the adoption with no edge (MarkDomRecOf, not MarkDomNameEdge). Not with
# MARKER_NEG or GC_CLOSURE_CHECK_NEG (each revert stands alone). spawn_plain's rows need a thread that stays never
# run across a generation: runtime/efi/units/dom/dl8 or dl8d with GC_DRIVER_TEST=unrun_hold.
NAME_EDGE_NEG=${NAME_EDGE_NEG:-none}
case "$NAME_EDGE_NEG" in none) NAME_EDGE_NEG_N=0 ;; spawn_plain) NAME_EDGE_NEG_N=1 ;; yield_plain) NAME_EDGE_NEG_N=2 ;;
  adopt_no_edge) NAME_EDGE_NEG_N=3 ;;
  *) echo "NAME_EDGE_NEG: none, spawn_plain, yield_plain or adopt_no_edge, not $NAME_EDGE_NEG" >&2; exit 2 ;; esac
if [ "$NAME_EDGE_NEG_N" != 0 ] && { [ "$GC_CLOSURE_CHECK" != 1 ] || [ "$DOMAINS" != 1 ]; }; then
  echo "NAME_EDGE_NEG: only with GC_CLOSURE_CHECK=1 and DOMAINS=1 (the closure check's record arm must fail it)" >&2; exit 2
fi
if [ "$NAME_EDGE_NEG_N" != 0 ] && { [ "$MARKER_NEG" != none ] || [ "$GC_CLOSURE_CHECK_NEG" != none ]; }; then
  echo "NAME_EDGE_NEG: not with MARKER_NEG or GC_CLOSURE_CHECK_NEG (each revert stands alone)" >&2; exit 2
fi
# HANDLE_NEG (DOMAINS=1; -hnegN; a test build): one arm of a domain handle's trace-word treatment reverted, so that
# its row's check fails. mint_colour0 (1): DomKNew/DomKNewHere mint the handle bare (domain_x64.h, DomHandleMint),
# which GC_VERIFY's colour1 must count bad; walk_no_record_arm (2): the marker's walk skips a handle root
# (marker_roots_x64.cc); field_no_record_recolour (3): a scanned handle field keeps its colour (marker_heal_x64.cc);
# tcb_no_record_arm (4): a never-run thread's or a yield's handle words are neither greyed nor recoloured. 2-4 are the
# marker's: the marker with COLOURS=1.
HANDLE_NEG=${HANDLE_NEG:-none}
case "$HANDLE_NEG" in none) HANDLE_NEG_N=0 ;; mint_colour0) HANDLE_NEG_N=1 ;; walk_no_record_arm) HANDLE_NEG_N=2 ;;
  field_no_record_recolour) HANDLE_NEG_N=3 ;; tcb_no_record_arm) HANDLE_NEG_N=4 ;;
  *) echo "HANDLE_NEG: none, mint_colour0, walk_no_record_arm, field_no_record_recolour or tcb_no_record_arm, not $HANDLE_NEG" >&2; exit 2 ;; esac
if [ "$HANDLE_NEG_N" != 0 ] && [ "$DOMAINS" != 1 ]; then
  echo "HANDLE_NEG: only with DOMAINS=1 (domain handles exist only there)" >&2; exit 2
fi
if [ "$HANDLE_NEG_N" -ge 2 ] && [ "$HEAL_MARK" != 1 ]; then
  echo "HANDLE_NEG=$HANDLE_NEG: only with the marker and COLOURS=1 (the marker's record arm)" >&2; exit 2
fi
if [ "$GC_CLOSURE_CHECK_NEG" = drop_l ] && [ "$LOS" != 1 ]; then
  echo "GC_CLOSURE_CHECK_NEG=drop_l: only with LOS=1 (large objects)" >&2; exit 2
fi
GC_LOADPASS_NEG=${GC_LOADPASS_NEG:-none}
case "$GC_LOADPASS_NEG" in none|skip) ;; *) echo "GC_LOADPASS_NEG: none or skip, not $GC_LOADPASS_NEG" >&2; exit 2 ;; esac
GC_LOADMAPS_NEG=${GC_LOADMAPS_NEG:-none}
case "$GC_LOADMAPS_NEG" in none|skip) ;; *) echo "GC_LOADMAPS_NEG: none or skip, not $GC_LOADMAPS_NEG" >&2; exit 2 ;; esac
DOMGC_BUMP_NEG=${DOMGC_BUMP_NEG:-none}
case "$DOMGC_BUMP_NEG" in none|refuse) ;; *) echo "DOMGC_BUMP_NEG: none or refuse, not $DOMGC_BUMP_NEG" >&2; exit 2 ;; esac
if [ "$DOMGC_BUMP_NEG" != none ] && [ "${DOM_SELFTEST:-0}" != 6 ]; then
  echo "DOMGC_BUMP_NEG goes with DOM_SELFTEST=6" >&2; exit 2
fi
LOAD_BUMP_NEG=${LOAD_BUMP_NEG:-none}
case "$LOAD_BUMP_NEG" in none|refuse|identity) ;; *) echo "LOAD_BUMP_NEG: none, refuse or identity, not $LOAD_BUMP_NEG" >&2; exit 2 ;; esac
if [ "$LOAD_BUMP_NEG" != none ] && [ -z "$RAW_UNIT" ]; then
  echo "LOAD_BUMP_NEG needs RAW_UNIT" >&2; exit 2
fi
UNIT_RO_NEG=${UNIT_RO_NEG:-none}
case "$UNIT_RO_NEG" in none|identity|window|text) ;; *) echo "UNIT_RO_NEG: none, identity, window or text, not $UNIT_RO_NEG" >&2; exit 2 ;; esac
if [ "$UNIT_RO_NEG" = window ] && [ "$UNIT_PERMS" != 0 ]; then
  echo "UNIT_RO_NEG=window needs UNIT_PERMS=0 (with UNIT_PERMS=1 the window leaf is read-only already)" >&2; exit 2
fi
KABI_NODOM_NEG=${KABI_NODOM_NEG:-none}
case "$KABI_NODOM_NEG" in none|leave26) ;; *) echo "KABI_NODOM_NEG: none or leave26, not $KABI_NODOM_NEG" >&2; exit 2 ;; esac
if [ "$KABI_NODOM_NEG" != none ] && [ "$DOMAINS" != 1 ]; then
  echo "KABI_NODOM_NEG needs DOMAINS=1" >&2; exit 2
fi
GC_PAIRS_USE_TEST=${GC_PAIRS_USE_TEST:-0}
case "$GC_PAIRS_USE_TEST" in 0|1) ;; *) echo "GC_PAIRS_USE_TEST: 0 or 1, not $GC_PAIRS_USE_TEST" >&2; exit 2 ;; esac
if [ "$GC_PAIRS_USE_TEST" = 1 ] && [ "$DOMAINS" != 1 ]; then
  echo "GC_PAIRS_USE_TEST needs DOMAINS=1" >&2; exit 2
fi
# The three NEG knobs above are test builds only, and no board kit may set them (the gate's assert,
# loadpass_assert): each needs a test unit (RAW_UNIT under runtime/efi/units/) and refuses COLOURS
# and any BOARD_* knob set in the environment.
# - GC_LOADPASS_NEG turns off a check in a trusted file (gctab_x64.cc): RAW_UNIT under
#   runtime/efi/units/v3/, and also not with DOMAINS or a marking image.
# - GC_LOADMAPS_NEG: not with DOMAINS (a marking image allowed: the marking-image loader-skip row).
# - KABI_NODOM_NEG: needs DOMAINS (above); RAW_UNIT under runtime/efi/units/ or DOM_SELFTEST=5 (t8n);
#   not with a marking image.
board_knob_set() { env | grep -Eq '^BOARD_[A-Z0-9_]+=(.{2,}|[^0])'; }  # any BOARD_* set and not exactly 0
if [ "$GC_MARKER_TEST" = 2 ] && board_knob_set; then
  echo "GC_MARKER_TEST=2: the marker's test image is a test build only, not with a BOARD_* knob" >&2; exit 2
fi
# The collecting image's test, negative-control and report knobs: each is off at 0, none or empty. That image is
# GC_MARKER=1 with GC_RECLAIM=1, the product marker and release, which a board image may be, so GC_MARKER_TEST=2's
# refusal above no longer reaches the knobs that need the marker, the release, DOMAINS or COLOURS; each refuses a
# BOARD_* knob itself. So do the mark queue's self-tests, negative controls and stats check, the negative controls
# under DRIVE_TIMING and DOMAINS_K6, both board-legal, and DOMAINS_K6's production return and pass states, which no
# board image has yet.
for k in DOM_PUB_SELFTEST DOM_PUB_NEG DOM_RETURN_TEST DOM_RETURN_NEG DOM_FREE_TEST DOM_FREE_VETO DOM_FREE_NEG \
    GC_RECLAIM_TEST GC_VERIFY_ALLTHREADS GC_VERIFY_DOM_NEG GC_CLOSURE_CHECK LINE_ENV_SELFTEST LINE_REC_NEG \
    DOM_CYCLE_NEG MARKER_DOM_NEG MARKER_DOM_HOLD NE_STEP MARKER_NEG MARKER_NEG18_GEN MARKER_NEG18_RUN SIDEMAP_NEG \
    MARKER_CENSUS MARKER_TAMS_GAP_US MARK_TW_TIME HEAL_TAG_PERIOD CPU_MASK_NEG CPU_MASK_PROBE HANDLE_NEG HEAL_NEG \
    HEAL_FAULT HEAL_SELFTEST GC_DRIVER_NEG GC_DRIVER_TEST ALLOC_WAIT_SETTLE_CHECK ALLOC_WAIT_FORCE_CAPPED \
    ALLOC_WAIT_EARLY_WAKE DOM_WAIT_NEG DOM_ALLOC_AUDIT ALLOC_FAST_NEG ALLOC_PLACE_COUNT LOS_NEG TID_TEST TID_NEG \
    DRIVE_CT_GUARD_TEST R30_NEG SHARE_NEG DTIME_LINE_NEG DTIME_NICWAKE_NEG DTIME_SPLIT_NEG DTIME_REDRIVE_NEG \
    DTIME_CAUSE_NEG DTIME_DRIVER_NEG K6_NEG K6_END K6_PROD_RETURN DOMAINS_OPASS MARKQ_SELFTEST MARKQ_NEG \
    MARKQ_STATS_CHECK; do
  case "${!k:-}" in ''|0|none) ;; *)
    if board_knob_set; then echo "$k=${!k}: a test build only, not with a BOARD_* knob" >&2; exit 2; fi ;; esac
done
if [ "$GC_LOADPASS_NEG" != none ]; then
  case "$RAW_UNIT" in "$ROOT"/runtime/efi/units/v3/*) ;; *)
    echo "GC_LOADPASS_NEG: a test build only, with RAW_UNIT=runtime/efi/units/v3/<unit>" >&2; exit 2 ;; esac
  if [ "$COLOURS" = 1 ] || [ "$DOMAINS" = 1 ] || [ "$MARKING" = 1 ] || board_knob_set; then
    echo "GC_LOADPASS_NEG: a test build only, not with COLOURS, DOMAINS, a marking image or a BOARD_* knob" >&2; exit 2
  fi
fi
if [ "$GC_LOADMAPS_NEG" != none ]; then
  case "$RAW_UNIT" in "$ROOT"/runtime/efi/units/*) ;; *)
    echo "GC_LOADMAPS_NEG: a test build only, with RAW_UNIT=runtime/efi/units/<unit>" >&2; exit 2 ;; esac
  if [ "$COLOURS" = 1 ] || [ "$DOMAINS" = 1 ] || board_knob_set; then
    echo "GC_LOADMAPS_NEG: a test build only, not with COLOURS, DOMAINS or a BOARD_* knob" >&2; exit 2
  fi
fi
if [ "$KABI_NODOM_NEG" != none ]; then
  case "$RAW_UNIT" in "$ROOT"/runtime/efi/units/*) ;; *)
    [ "$DOM_SELFTEST" = 5 ] || { echo "KABI_NODOM_NEG: a test build only, with RAW_UNIT=runtime/efi/units/<unit> or DOM_SELFTEST=5" >&2; exit 2; } ;; esac
  if [ "$COLOURS" = 1 ] || [ "$MARKING" = 1 ] || board_knob_set; then
    echo "KABI_NODOM_NEG: a test build only, not with COLOURS, a marking image or a BOARD_* knob" >&2; exit 2
  fi
fi
if [ "$UNIT_RO_NEG" != none ]; then
  case "$RAW_UNIT" in "$ROOT"/runtime/efi/units/*) ;; *)
    echo "UNIT_RO_NEG: a test build only, with RAW_UNIT=runtime/efi/units/<unit>" >&2; exit 2 ;; esac
  if board_knob_set; then
    echo "UNIT_RO_NEG: a test build only, not with a BOARD_* knob" >&2; exit 2
  fi
fi
if [ "$GC_PAIRS_USE_TEST" = 1 ]; then
  case "$RAW_UNIT" in "$ROOT"/runtime/efi/units/v3/*|"$ROOT"/runtime/efi/test/dom_unit/store_only_v2.x64) ;; *)
    echo "GC_PAIRS_USE_TEST: a test build only, with RAW_UNIT=runtime/efi/units/v3/<unit> or runtime/efi/test/dom_unit/store_only_v2.x64 (a version-2 domain unit)" >&2; exit 2 ;; esac
  if [ "$COLOURS" = 1 ] || [ "$MARKING" = 1 ] || board_knob_set; then
    echo "GC_PAIRS_USE_TEST: a test build only, not with COLOURS, a marking image or a BOARD_* knob" >&2; exit 2
  fi
fi
# The unit's magic at build time: an image whose kernel runs only units with the barrier (UNIT_LVB_ONLY) is not
# built around a unit whose magic no such kernel runs: SCCKABV1 and the gs form's SCCKABV2, and also SCCKABT1 and
# SCCKABT2 with LVB_RAW_TEST=1 (KRAKEN_KABI_MAGICS, stub/runtime_x64.h). Whether this kernel runs a gs unit (the heal's
# mark mode with PHASE_HS=1, not CPU_MASK_NEG) is the kernel's to judge at load, with its own refusal line. The magic
# is read where the loader reads it (stub_x64.cc, LoadRawUnit): the first 8 bytes of the first writable PT_LOAD
# segment. UNIT_REFUSE_TEST=1 (a test build, not with a BOARD_* knob; no image byte changes, so no suffix) skips
# this refusal, so that the kernel's own load-time refusal of such a unit (KRAKEN_KABI_RECLAIM_REFUSE,
# stub/runtime_x64.h) stays testable.
UNIT_REFUSE_TEST=${UNIT_REFUSE_TEST:-0}
case "$UNIT_REFUSE_TEST" in 0|1) ;; *) echo "UNIT_REFUSE_TEST: 0 or 1, not $UNIT_REFUSE_TEST" >&2; exit 2 ;; esac
if [ "$UNIT_REFUSE_TEST" = 1 ] && board_knob_set; then
  echo "UNIT_REFUSE_TEST=1: a test build only, not with a BOARD_* knob" >&2; exit 2
fi
if [ "$UNIT_LVB_ONLY" = 1 ] && [ "$UNIT_REFUSE_TEST" = 0 ]; then
  unit_magic=$(python3 - "$RAW_UNIT" <<'EOF'
import struct, sys
b = open(sys.argv[1], "rb").read()
m = "none"
if len(b) >= 64 and b[:4] == b"\x7fELF" and b[4] == 2:
    phoff = struct.unpack_from("<Q", b, 0x20)[0]
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    for i in range(phnum):
        o = phoff + i * phentsize
        if o + 56 > len(b):
            break
        typ, flags = struct.unpack_from("<II", b, o)
        off, filesz = struct.unpack_from("<Q", b, o + 8)[0], struct.unpack_from("<Q", b, o + 32)[0]
        if typ == 1 and flags & 2:
            if filesz >= 8 and off + 8 <= len(b):
                m = b[off:off + 8].decode("ascii", "replace")
            break
print(m)
EOF
)
  unit_magics="SCCKABV1 or SCCKABV2"
  if [ "$LVB_RAW_TEST" = 1 ]; then unit_magics="SCCKABV1, SCCKABT1, SCCKABV2 or SCCKABT2"; fi
  case "$unit_magic:$LVB_RAW_TEST" in SCCKABV1:*|SCCKABV2:*|SCCKABT1:1|SCCKABT2:1) ;; *)
    echo "RAW_UNIT: this image runs only units with the loaded-value barrier (magic $unit_magics), and $RAW_UNIT's routine table has the magic $unit_magic; recompile it with scc --gc lvb --host raw" >&2; exit 2 ;; esac
fi
if { [ "$NOCOLLECT_TEST" = 1 ] || [ "$NODOMAINS_TEST" = 1 ]; } && board_knob_set; then
  echo "NOCOLLECT_TEST and NODOMAINS_TEST: test recipes only, not with a BOARD_* knob" >&2; exit 2
fi
HEAL_FAULT=${HEAL_FAULT:-}
case "$HEAL_FAULT" in ''|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16) ;; *) echo "HEAL_FAULT: 1 to 16, not $HEAL_FAULT" >&2; exit 2 ;; esac
HEAL_NEG=${HEAL_NEG:-none}
case "$HEAL_NEG" in none) HEAL_NEG_N=0 ;; pair_push_before_dead_test) HEAL_NEG_N=1 ;; fs_colour) HEAL_NEG_N=2 ;;
  open_ignored) HEAL_NEG_N=3 ;; no_round) HEAL_NEG_N=4 ;; writes_proto) HEAL_NEG_N=5 ;; cnt_row0) HEAL_NEG_N=6 ;;
  heal_outside) HEAL_NEG_N=7 ;; no_hdr_test) HEAL_NEG_N=8 ;; name_uncounted) HEAL_NEG_N=9 ;; names_never_close) HEAL_NEG_N=10 ;;
  names_every_attempt) HEAL_NEG_N=11 ;; dead_no_name) HEAL_NEG_N=12 ;; dead_stale_return) HEAL_NEG_N=13 ;;
  heal_no_record_edge) HEAL_NEG_N=14 ;;
  *) echo "HEAL_NEG: none, pair_push_before_dead_test, fs_colour, open_ignored, no_round, writes_proto, cnt_row0, heal_outside, no_hdr_test, name_uncounted, names_never_close, names_every_attempt, dead_no_name, dead_stale_return or heal_no_record_edge, not $HEAL_NEG" >&2; exit 2 ;; esac
# HEAL_NEG 9-13: a dead pair's name and colour (heal_mark_x64.h HealMarkNameIn, heal_x64.cc's dead pair path),
# each reverted in the DOMAINS marker image: name_uncounted (an entry moves no counted field), names_never_close
# (written after the window closed), names_every_attempt (every full-log load counted), dead_no_name (no entry),
# dead_stale_return (the target word returned in the colour it came with). HEAL_NEG 14, heal_no_record_edge: a domain
# handle the heal meets is not its record's edge (heal_x64.h KRAKEN_HEAL_RECORD_EDGE left out: counted outside), so a
# record reached only through a handle a heal saw goes unedged and the closure check must find it unreached.
if [ "$HEAL_NEG_N" -ge 9 ] && { [ "$HEAL_MARK" != 1 ] || [ "$DOMAINS" != 1 ] || [ "$HEAL_SELFTEST" = 1 ] || [ "$DOM_SELFTEST" = 7 ]; }; then
  echo "HEAL_NEG $HEAL_NEG: only with GC_MARKER=1 (COLOURS=1 and DOMAINS=1), without HEAL_SELFTEST or DOM_SELFTEST=7" >&2; exit 2
fi
if { [ "$HEAL_NEG_N" = 7 ] || [ "$HEAL_NEG_N" = 8 ]; } && { [ "$HEAL_SELFTEST" != 1 ] || [ "$LOS" != 1 ]; }; then
  echo "HEAL_NEG=heal_outside and no_hdr_test go with HEAL_SELFTEST=1 and LOS=1" >&2; exit 2
fi
if [ "$HEAL_NEG_N" = 8 ] && [ "$MARKER" != 1 ]; then
  echo "HEAL_NEG=no_hdr_test goes with the marker (the heal's mark mode)" >&2; exit 2
fi
HEAL_T20=${HEAL_T20:-0}
case "$HEAL_T20" in 0|1) ;; *) echo "HEAL_T20: 0 or 1, not $HEAL_T20" >&2; exit 2 ;; esac
if [ "$HEAL_T20" = 1 ] && { [ "$DOM_SELFTEST" != 7 ] || [ "${SMP_SELFTEST:-0}" != 1 ] || [ -n "$HEAL_FAULT" ]; }; then
  echo "HEAL_T20=1 needs DOM_SELFTEST=7 and SMP_SELFTEST=1, and no HEAL_FAULT" >&2; exit 2
fi
HEAL_TIMING=${HEAL_TIMING:-0}
case "$HEAL_TIMING" in 0|1) ;; *) echo "HEAL_TIMING: 0 or 1, not $HEAL_TIMING" >&2; exit 2 ;; esac
if [ "$HEAL_TIMING" = 1 ] && { [ "$DOM_SELFTEST" != 7 ] || [ -n "$HEAL_FAULT" ] || [ "$HEAL_NEG_N" != 0 ] || [ "$HEAL_T20" = 1 ] || [ "$HEAL_MARK_DOM7" != 1 ] || [ "${SMP_SELFTEST:-0}" != 1 ]; }; then
  echo "HEAL_TIMING=1 needs DOM_SELFTEST=7 with COLOURS=1 (t23 times heal_mark's mark-mode push) and SMP_SELFTEST=1 (the round of its rollovers), and no HEAL_FAULT, HEAL_NEG or HEAL_T20" >&2; exit 2
fi
HEAL_T24=${HEAL_T24:-0}
case "$HEAL_T24" in 0|1) ;; *) echo "HEAL_T24: 0 or 1, not $HEAL_T24" >&2; exit 2 ;; esac
if [ "$HEAL_T24" = 1 ] && { [ "$DOM_SELFTEST" != 7 ] || [ "${SMP_SELFTEST:-0}" != 1 ] || [ -n "$HEAL_FAULT" ] || [ "$HEAL_T20" = 1 ]; }; then
  echo "HEAL_T24=1 needs DOM_SELFTEST=7 and SMP_SELFTEST=1, and no HEAL_FAULT or HEAL_T20" >&2; exit 2
fi
if { [ "$HEAL_NEG_N" = 6 ] && [ "$HEAL_T24" != 1 ]; } || { [ "$HEAL_T24" = 1 ] && [ "$HEAL_NEG_N" != 0 ] && [ "$HEAL_NEG_N" != 6 ]; }; then
  echo "HEAL_NEG=cnt_row0 goes with HEAL_T24=1, and HEAL_T24=1 takes no other HEAL_NEG" >&2; exit 2
fi
if { [ "$HEAL_NEG_N" = 4 ] && [ "$HEAL_T20" != 1 ]; } || { [ "$HEAL_T20" = 1 ] && [ "$HEAL_NEG_N" != 0 ] && [ "$HEAL_NEG_N" != 4 ]; }; then
  echo "HEAL_NEG=no_round goes with HEAL_T20=1, and HEAL_T20=1 takes no other HEAL_NEG" >&2; exit 2
fi
if { [ -n "$HEAL_FAULT" ] || { [ "$HEAL_NEG_N" != 0 ] && [ "$HEAL_NEG_N" -lt 9 ]; }; } && [ "$DOM_SELFTEST" != 7 ] && [ "$HEAL_SELFTEST" != 1 ] &&
   ! { [ "$HEAL_NEG_N" = 2 ] && [ "${PHASE_COLOURS:-0}" = 1 ]; }; then
  echo "HEAL_FAULT and HEAL_NEG go with DOM_SELFTEST=7 or HEAL_SELFTEST=1 (HEAL_NEG=fs_colour also with PHASE_COLOURS=1)" >&2; exit 2
fi
if [ "$DOM_SELFTEST" = 7 ] && { case "$HEAL_FAULT" in 7|8|9|12|13|14|15|16) true ;; 10|11) [ "$COLOURS" != 1 ] ;; *) false ;; esac ||
                                [ "$HEAL_NEG_N" = 2 ] || [ "$HEAL_NEG_N" = 3 ]; }; then
  echo "DOM_SELFTEST=7: HEAL_FAULT 1-6 (10-11 with COLOURS=1), HEAL_NEG pair_push_before_dead_test (no_round with HEAL_T20)" >&2; exit 2
fi
if [ "$HEAL_SELFTEST" = 1 ] && { case "$HEAL_FAULT" in 2|3|4) true ;; 12|13|14) [ "$HEAL_MARK" != 1 ] ;; 15|16) [ "$LOS" != 1 ] ;; *) false ;; esac || [ "$HEAL_NEG_N" = 1 ] || [ "$HEAL_NEG_N" = 4 ] || [ "$HEAL_NEG_N" = 5 ]; }; then
  echo "HEAL_SELFTEST=1: HEAL_FAULT 1 or 5-11 (12-14, the mark probes, with the marker; 15-16, the L probes, with LOS=1), HEAL_NEG fs_colour, open_ignored, heal_outside or no_hdr_test" >&2; exit 2
fi
FR_NEG=${FR_NEG:-none}
case "$FR_NEG" in none|heal_before_dead_test) ;; *) echo "FR_NEG: none or heal_before_dead_test, not $FR_NEG" >&2; exit 2 ;; esac
if [ "$FR_NEG" != none ] && [ "$DOM_SELFTEST" != 6 ]; then
  echo "FR_NEG goes with DOM_SELFTEST=6" >&2; exit 2
fi
PAIR_NEG=${PAIR_NEG:-none}
case "$PAIR_NEG" in none|name_unchecked) ;; *) echo "PAIR_NEG: none or name_unchecked, not $PAIR_NEG" >&2; exit 2 ;; esac
if [ "$PAIR_NEG" != none ] && [ "$DOM_SELFTEST" != 6 ]; then
  echo "PAIR_NEG goes with DOM_SELFTEST=6" >&2; exit 2
fi
K7_NEG=${K7_NEG:-none}
case "$K7_NEG" in
  none) K7_NEG_N=0 ;; no_home_edge) K7_NEG_N=1 ;; no_victim_edge) K7_NEG_N=2 ;;
  victim_words) K7_NEG_N=3 ;; victims_in_phase1) K7_NEG_N=4 ;; early_record_only) K7_NEG_N=5 ;;
  late_ordinary) K7_NEG_N=6 ;;
  *) echo "K7_NEG: none, no_home_edge, no_victim_edge, victim_words, victims_in_phase1, early_record_only or late_ordinary, not $K7_NEG" >&2; exit 2 ;;
esac
if [ "$K7_NEG_N" != 0 ] && [ "$DOM_SELFTEST" != 6 ]; then
  echo "K7_NEG goes with DOM_SELFTEST=6" >&2; exit 2
fi
if [ "$DOM_SELFTEST" != 0 ] && [ "$DOMAINS" != 1 ]; then
  echo "DOM_SELFTEST needs DOMAINS=1" >&2; exit 2
fi
DOMAINS_K6=${DOMAINS_K6:-0}
case "$DOMAINS_K6" in 0|1) ;; *) echo "DOMAINS_K6: 0 or 1, not $DOMAINS_K6" >&2; exit 2 ;; esac
if [ "$COLOUR_NEG_N" = 2 ] && [ "$DOMAINS" != 1 ]; then
  echo "COLOUR_NEG=handle needs DOMAINS=1" >&2; exit 2
fi
if [ "$DOMAINS_K6" = 1 ] && [ "$DOMAINS" != 1 ]; then
  echo "DOMAINS_K6=1 needs DOMAINS=1" >&2; exit 2
fi
K6_NEG=${K6_NEG:-none}
case "$K6_NEG" in none|no_bump|no_leaf_gen|no_owner_check|owner_first|bme_on|keep_vouched|atc_allow|no_irte_clear|no_msix_mask|stale_target|tt_nonzero|no_park|forced_tearer|forced_holder|no_drain) ;;
  *) echo "K6_NEG: none, no_bump, no_leaf_gen, no_owner_check, owner_first, bme_on, keep_vouched, atc_allow, no_irte_clear, no_msix_mask, stale_target, tt_nonzero, no_park, forced_tearer, forced_holder or no_drain, not $K6_NEG" >&2; exit 2 ;; esac
# STOP_NEG=no_msi_off (x64; a test image, suffix -stopneg-no_msi_off): the
# unit-end stop (pci_x64.h, StopHandedOutInterrupts) leaves MSI and MSI-X
# Enable as they are, so its line says "on" and rtl_irq_test.py fails.
STOP_NEG=${STOP_NEG:-none}
case "$STOP_NEG" in none|no_msi_off) ;;
  *) echo "STOP_NEG: none or no_msi_off, not $STOP_NEG" >&2; exit 2 ;; esac
# PCI_NEG=ro_bme (x64; a test image, suffix -pcineg-ro_bme): the PCI walk
# meets a function whose Bus Master Enable is hardwired to 1 (pci_x64.h,
# KRAKEN_PCI_RO_BME_AT), as some boards' host bridges do.
# PCI_NEG=ro_bme_nic: the same fake on the walk's target (the network
# function), which must then be refused at its hand-out; ro_bme_all: on every
# function, with room for 2 in the stuck table, which must overflow and
# refuse every hand-out; nic_no_refuse and nic_no_record: ro_bme_nic with
# the refusal, or the walk's record of the stuck function, left out (the
# negative controls: the function is handed out). ro_bme_end: the
# handed-out function's bus-mastering stops (at the unit's end, at a DOMAINS
# K6 teardown) meet a Bus Master Enable that stays 1 (pci_x64.h,
# KRAKEN_PCI_STOP_AT): a function stuck after the walk, reported, not waited
# for.
PCI_NEG=${PCI_NEG:-none}
case "$PCI_NEG" in none|ro_bme|ro_bme_nic|ro_bme_all|nic_no_refuse|nic_no_record|ro_bme_end) ;;
  *) echo "PCI_NEG: none, ro_bme, ro_bme_nic, ro_bme_all, nic_no_refuse, nic_no_record or ro_bme_end, not $PCI_NEG" >&2; exit 2 ;; esac
K6_END=${K6_END:-none}
case "$K6_END" in none|stale_leaf|stale_full|wrap_stale|foreign_owner|line_foreign|torn_alive|commit_ln|commit_create|quarantine) ;;
  lend_passed|lend_returned|tb_held|qd_tb22|qd_ln19|qd_tbv_enf) ;;
  *) echo "K6_END: none, stale_leaf, stale_full, wrap_stale, foreign_owner, line_foreign, torn_alive, commit_ln, commit_create, quarantine, lend_passed, lend_returned, tb_held, qd_tb22, qd_ln19 or qd_tbv_enf, not $K6_END" >&2; exit 2 ;; esac
if [ "$K6_NEG" = forced_holder ] && [ "$DEBUG_ASSERT" != 1 ]; then
  echo "K6_NEG=forced_holder needs DEBUG_ASSERT=1 (the bind lock's 1 s assertion)" >&2; exit 2
fi
if [ "$K6_NEG" = forced_tearer ]; then
  if [ "$DOMAINS_K6" != 1 ] || [ "$DEVMEM_SELFTEST" = 1 ]; then
    echo "K6_NEG=forced_tearer needs DOMAINS_K6=1 and DEVMEM_SELFTEST=0 (a production image)" >&2; exit 2
  fi
elif [ "$K6_NEG" = no_owner_check ] && [ "$K6_END" = none ] && [ "$DOMAINS_K6" = 1 ] && [ "${KMSI_SELFTEST:-0}" = 1 ]; then
  :  # K-MSI: the gate's negative control against KMSI_END=torn_rearm
elif { [ "$K6_NEG" != none ] || [ "$K6_END" != none ]; } && { [ "$DOMAINS_K6" != 1 ] || [ "$DEVMEM_SELFTEST" != 1 ]; }; then
  echo "K6_NEG and K6_END need DOMAINS_K6=1 and DEVMEM_SELFTEST=1" >&2; exit 2
fi
K6_PROD_RETURN=${K6_PROD_RETURN:-0}
case "$K6_PROD_RETURN" in 0|1) ;; *) echo "K6_PROD_RETURN: 0 or 1, not $K6_PROD_RETURN" >&2; exit 2 ;; esac
if [ "$K6_PROD_RETURN" = 1 ] && [ "$DOMAINS_K6" != 1 ]; then
  echo "K6_PROD_RETURN=1 needs DOMAINS_K6=1" >&2; exit 2
fi
LEAF_RACE_TEST=${LEAF_RACE_TEST:-0}
case "$LEAF_RACE_TEST" in 0|1) ;; *) echo "LEAF_RACE_TEST: 0 or 1, not $LEAF_RACE_TEST" >&2; exit 2 ;; esac
if [ "$LEAF_RACE_TEST" = 1 ] && { [ "$DOMAINS_K6" != 1 ] || [ "${DOMAINS_OPASS:-0}" != 1 ] || [ "$DEVMEM_SELFTEST" != 1 ] ||
                                  [ "${LEND_MODE:-enforced}" != vouched ] || [ "$K6_PROD_RETURN" != 1 ] || [ "$DOM_SELFTEST" != 0 ] ||
                                  [ "$UNIT_PERMS" != 1 ]; }; then
  # UNIT_PERMS=1: the self-test maps its holder's code page R|X (KRAKEN_UNIT_MAP); without it the
  # map would be a writable and executable alias of kernel text.
  echo "LEAF_RACE_TEST=1 needs DOMAINS_K6=1 DOMAINS_OPASS=1 DEVMEM_SELFTEST=1 LEND_MODE=vouched K6_PROD_RETURN=1 DOM_SELFTEST=0 and UNIT_PERMS=1" >&2; exit 2
fi
DOMAINS_OPASS=${DOMAINS_OPASS:-0}
case "$DOMAINS_OPASS" in 0|1) ;; *) echo "DOMAINS_OPASS: 0 or 1, not $DOMAINS_OPASS" >&2; exit 2 ;; esac
if [ "$DOMAINS_OPASS" = 1 ] && [ "$DOMAINS_K6" != 1 ]; then
  echo "DOMAINS_OPASS=1 needs DOMAINS_K6=1" >&2; exit 2
fi
if [ "$DOMAINS_OPASS" != 1 ]; then
  case "$K6_END" in lend_passed|lend_returned|tb_held|qd_tb22|qd_ln19|qd_tbv_enf)
    echo "K6_END=$K6_END needs DOMAINS_OPASS=1" >&2; exit 2 ;; esac
fi
DOM_RECLAIM=${DOM_RECLAIM:-0}
case "$DOM_RECLAIM" in 0|1) ;; *) echo "DOM_RECLAIM: 0 or 1, not $DOM_RECLAIM" >&2; exit 2 ;; esac
if [ "$DOM_RECLAIM" = 1 ] && [ "$DOMAINS_OPASS" != 1 ]; then
  echo "DOM_RECLAIM=1 needs DOMAINS_OPASS=1" >&2; exit 2
fi
DOM_RECLAIM_END=${DOM_RECLAIM_END:-none}
case "$DOM_RECLAIM_END" in
  none) DOM_RECLAIM_END_N=0 ;; alive) DOM_RECLAIM_END_N=1 ;; dying) DOM_RECLAIM_END_N=2 ;;
  early) DOM_RECLAIM_END_N=3 ;; linked) DOM_RECLAIM_END_N=4 ;; given) DOM_RECLAIM_END_N=5 ;; device) DOM_RECLAIM_END_N=6 ;;
  charged) DOM_RECLAIM_END_N=7 ;; charged_t2) DOM_RECLAIM_END_N=8 ;; charged_res) DOM_RECLAIM_END_N=9 ;;
  *) echo "DOM_RECLAIM_END: none, alive, dying, early, linked, given, device, charged, charged_t2 or charged_res, not $DOM_RECLAIM_END" >&2; exit 2 ;;
esac
if [ "$DOM_RECLAIM_END_N" != 0 ] && { [ "$DOM_RECLAIM" != 1 ] || [ "$DEVMEM_SELFTEST" != 1 ]; }; then
  echo "DOM_RECLAIM_END needs DOM_RECLAIM=1 and DEVMEM_SELFTEST=1" >&2; exit 2
fi
PASS_SWEEP_RACE=${PASS_SWEEP_RACE:-0}
case "$PASS_SWEEP_RACE" in 0|1) ;; *) echo "PASS_SWEEP_RACE: 0 or 1, not $PASS_SWEEP_RACE" >&2; exit 2 ;; esac
if [ "$PASS_SWEEP_RACE" = 1 ] && { [ "$DOMAINS_OPASS" != 1 ] || [ "$DEVMEM_SELFTEST" != 1 ]; }; then
  echo "PASS_SWEEP_RACE=1 needs DOMAINS_OPASS=1 and DEVMEM_SELFTEST=1" >&2; exit 2
fi
PASS_SKIP_AUDIT=${PASS_SKIP_AUDIT:-0}
case "$PASS_SKIP_AUDIT" in 0|1) ;; *) echo "PASS_SKIP_AUDIT: 0 or 1, not $PASS_SKIP_AUDIT" >&2; exit 2 ;; esac
if [ "$PASS_SKIP_AUDIT" = 1 ] && [ "$DOMAINS_OPASS" != 1 ]; then
  echo "PASS_SKIP_AUDIT=1 needs DOMAINS_OPASS=1" >&2; exit 2
fi
K5_NEG=${K5_NEG:-none}
case "$K5_NEG" in
  none) K5_NEG_N=0 ;; no_reap_pick) K5_NEG_N=1 ;; no_recheck) K5_NEG_N=2 ;;
  *) echo "K5_NEG: none, no_reap_pick or no_recheck, not $K5_NEG" >&2; exit 2 ;;
esac
if [ "$K5_NEG_N" != 0 ] && [ "$DOM_SELFTEST" != 3 ]; then
  echo "K5_NEG goes with DOM_SELFTEST=3" >&2; exit 2
fi
K5_HANDOFF=${K5_HANDOFF:-none}
case "$K5_HANDOFF" in
  none) K5_HANDOFF_N=0 ;; on) K5_HANDOFF_N=1 ;; no_handoff) K5_HANDOFF_N=2 ;; reap_off_home) K5_HANDOFF_N=3 ;;
  *) echo "K5_HANDOFF: none, on, no_handoff or reap_off_home, not $K5_HANDOFF" >&2; exit 2 ;;
esac
if [ "$K5_HANDOFF_N" != 0 ] && [ "$DOM_SELFTEST" != 3 ]; then
  echo "K5_HANDOFF goes with DOM_SELFTEST=3" >&2; exit 2
fi
# GLIVE_ROW=a|b|ctl (x64; with DOMAINS=1 DOM_SELFTEST=3; -glive1..3; test-only): the
# unit's-end-after-a-kill rows in place of the K5 self-test (dom_kill_selftest_x64.cc's
# end): main leaves by exit_thread, K kills the
# domain of V (a: V parked; b: V queued, run at --smp 1) and leaves by exit_thread; ctl
# kills nothing (K unparks V, which leaves); s: as a with PARK_BOUND_US, and a detached spinner on
# V's CPU, so V's reap is at a bound expiry under it. Each wants the unit's end, exit status 0.
GLIVE_ROW=${GLIVE_ROW:-none}
case "$GLIVE_ROW" in
  none) GLIVE_ROW_N=0 ;; a) GLIVE_ROW_N=1 ;; b) GLIVE_ROW_N=2 ;; ctl) GLIVE_ROW_N=3 ;; s) GLIVE_ROW_N=4 ;;
  w) GLIVE_ROW_N=5 ;; p) GLIVE_ROW_N=6 ;; q) GLIVE_ROW_N=7 ;; o) GLIVE_ROW_N=8 ;;
  *) echo "GLIVE_ROW: none, a, b, ctl, s, w, p, q or o, not $GLIVE_ROW" >&2; exit 2 ;;
esac
if [ "$GLIVE_ROW_N" != 0 ] && { [ "$DOM_SELFTEST" != 3 ] || [ "$K5_HANDOFF_N" != 0 ] || [ "$K5_NEG_N" != 0 ]; }; then
  echo "GLIVE_ROW goes with DOM_SELFTEST=3, without K5_HANDOFF or K5_NEG" >&2; exit 2
fi
# GLIVE_NEG=reap_untested (x64; with GLIVE_ROW; -gliveneg1; test-only): Reap's decrement is not
# tested for the last (thread_x64.h, KRAKEN_DOM_END_DUE), the old behaviour: GLIVE_ROW=b must hang.
# GLIVE_NEG=end_unforced (-gliveneg2): end_due not forced (KRAKEN_DOM_END_FORCED): GLIVE_ROW=s must hang.
# GLIVE_NEG=no_kill_handoff (-gliveneg3): the kill's walk (domain_x64.h, KRAKEN DomKillHandOffWalk) hands nothing off: GLIVE_ROW=a must hang.
GLIVE_NEG=${GLIVE_NEG:-none}
case "$GLIVE_NEG" in
  none) GLIVE_NEG_N=0 ;; reap_untested) GLIVE_NEG_N=1 ;; end_unforced) GLIVE_NEG_N=2 ;; no_kill_handoff) GLIVE_NEG_N=3 ;;
  *) echo "GLIVE_NEG: none, reap_untested, end_unforced or no_kill_handoff, not $GLIVE_NEG" >&2; exit 2 ;;
esac
if [ "$GLIVE_NEG_N" != 0 ] && [ "$GLIVE_ROW_N" = 0 ]; then
  echo "GLIVE_NEG goes with GLIVE_ROW" >&2; exit 2
fi
if [ "$GLIVE_ROW_N" = 4 ] && [ "$((10#${PARK_BOUND_US:-0}))" = 0 ]; then
  echo "GLIVE_ROW=s needs PARK_BOUND_US" >&2; exit 2
fi
# K7BR_PROBE=1 (x64; with DOMAINS=1 DOM_SELFTEST=4; -k7brp; test-only): the probe of K7b-R's refund
# order (dom_alloc_x64.cc): every stack refund checks that its charge word still names the record when
# the refund is made; the K4 self-test prints the counts and checks them. The old order (clear, then
# refund; the mutant mCR) must FAIL its seg check.
K7BR_PROBE=${K7BR_PROBE:-0}
case "$K7BR_PROBE" in 0|1) ;; *) echo "K7BR_PROBE: 0 or 1, not $K7BR_PROBE" >&2; exit 2 ;; esac
if [ "$K7BR_PROBE" = 1 ] && { [ "$DOMAINS" != 1 ] || [ "$DOM_SELFTEST" != 4 ]; }; then
  echo "K7BR_PROBE=1 goes with DOMAINS=1 and DOM_SELFTEST=4" >&2; exit 2
fi
K7B=${K7B:-none}
case "$K7B" in
  none) K7B_N=0 ;; on) K7B_N=1 ;; reaped) K7B_N=2 ;; skip_t2) K7B_N=3 ;; skip_killed) K7B_N=4 ;;
  phase1_victims) K7B_N=5 ;; no_handoff) K7B_N=6 ;; short_walk) K7B_N=7 ;; handoff_live) K7B_N=8 ;;
  handoff_killed) K7B_N=9 ;; nested) K7B_N=10 ;; cap1) K7B_N=11 ;;
  *) echo "K7B: none, on, reaped, skip_t2, skip_killed, phase1_victims, no_handoff, short_walk, handoff_live, handoff_killed, nested or cap1, not $K7B" >&2; exit 2 ;;
esac
if [ "$K7B_N" != 0 ]; then
  if [ "$DOMAINS" != 1 ] || [ "$DOM_SELFTEST" != 3 ]; then
    echo "K7B goes with DOMAINS=1 DOM_SELFTEST=3" >&2; exit 2
  fi
  # A K7B cycle traces no stack, register or handle: it must never feed the record reclaim.
  if [ "$DOM_RECLAIM" = 1 ]; then
    echo "K7B: refused with DOM_RECLAIM=1 (a K7B cycle never feeds the record reclaim)" >&2; exit 2
  fi
  if [ "$DEVMEM_SELFTEST" = 1 ] || [ "$K5_HANDOFF_N" != 0 ]; then
    echo "K7B: refused with DEVMEM_SELFTEST=1 or K5_HANDOFF (their own cycle or hand-off)" >&2; exit 2
  fi
fi
K4_NEG=${K4_NEG:-none}
case "$K4_NEG" in
  none) K4_NEG_N=0 ;; no_room_test) K4_NEG_N=1 ;; pool_charge) K4_NEG_N=2 ;;
  *) echo "K4_NEG: none, no_room_test or pool_charge, not $K4_NEG" >&2; exit 2 ;;
esac
if [ "$K4_NEG_N" != 0 ] && [ "$DOM_SELFTEST" != 4 ]; then
  echo "K4_NEG goes with DOM_SELFTEST=4" >&2; exit 2
fi
# K4_SLAB_STRICT=1 (with DOM_SELFTEST=4; -k4strict): the K4 storm also checks that no thread
# stopped at its CPU's slab (for when every CPU has a slab as large as the unit's).
K4_SLAB_STRICT=${K4_SLAB_STRICT:-0}
case "$K4_SLAB_STRICT" in 0|1) ;; *) echo "K4_SLAB_STRICT: 0 or 1, not $K4_SLAB_STRICT" >&2; exit 2 ;; esac
if [ "$K4_SLAB_STRICT" = 1 ] && [ "$DOM_SELFTEST" != 4 ]; then
  echo "K4_SLAB_STRICT goes with DOM_SELFTEST=4" >&2; exit 2
fi
# DOM_WAIT_NEG (DOMAINS=1; -dwneg<n>): the domain budget wait's negative controls (dom_alloc_x64.cc, the wait; the
# side table, domain_x64.cc). side_fail: the second side frame refused (AddFrame false); side_keep: a freed record's
# side entry kept; fifo_off: no queue; gate_stale: the gate at the first claim after E0; no_wake: no wake at a
# kill; wait_skip: the site's abort instead of the wait; kill_skip: the site's abort instead of the gate's kill;
# winner_skip: every caller prints, counts and kills; claim_skip: no claim at a wake; run_term_off: the driver does
# not run for the waiters; no_clear: the block kept at the gate's kill; stale_off: no stale line; run_keep: a refused
# run-sized object's run kept (not given back); side_nozero: a new slab page's side entries not zeroed (with
# DOM_SIDE_TEST's poisoned side frames).
DOM_WAIT_NEG=${DOM_WAIT_NEG:-none}
case "$DOM_WAIT_NEG" in
  none) DOM_WAIT_NEG_N=0 ;; side_fail) DOM_WAIT_NEG_N=1 ;; side_keep) DOM_WAIT_NEG_N=2 ;; fifo_off) DOM_WAIT_NEG_N=3 ;;
  gate_stale) DOM_WAIT_NEG_N=4 ;; no_wake) DOM_WAIT_NEG_N=5 ;; wait_skip) DOM_WAIT_NEG_N=6 ;;
  kill_skip) DOM_WAIT_NEG_N=7 ;; winner_skip) DOM_WAIT_NEG_N=8 ;; claim_skip) DOM_WAIT_NEG_N=10 ;;
  run_term_off) DOM_WAIT_NEG_N=11 ;; no_clear) DOM_WAIT_NEG_N=12 ;; stale_off) DOM_WAIT_NEG_N=14 ;;
  run_keep) DOM_WAIT_NEG_N=15 ;; side_nozero) DOM_WAIT_NEG_N=16 ;;
  *) echo "DOM_WAIT_NEG: none, side_fail, side_keep, fifo_off, gate_stale, no_wake, wait_skip, kill_skip," \
       "winner_skip, claim_skip, run_term_off, no_clear, stale_off, run_keep or side_nozero, not $DOM_WAIT_NEG" >&2
     exit 2 ;;
esac
if [ "$DOM_WAIT_NEG_N" != 0 ] && [ "${DOMAINS:-0}" != 1 ]; then echo "DOM_WAIT_NEG goes with DOMAINS=1" >&2; exit 2; fi
# DOM_SIDE_TEST=1 (DOMAINS=1 DOM_SELFTEST=3; -sidetest): each new side frame poisoned (0xA5), and the side table's row
# at the self-test's end (DomTestSideLine).
DOM_SIDE_TEST=${DOM_SIDE_TEST:-0}
case "$DOM_SIDE_TEST" in 0|1) ;; *) echo "DOM_SIDE_TEST: 0 or 1, not $DOM_SIDE_TEST" >&2; exit 2 ;; esac
if [ "$DOM_SIDE_TEST" = 1 ] && { [ "${DOMAINS:-0}" != 1 ] || [ "${DOM_SELFTEST:-0}" != 3 ]; }; then
  echo "DOM_SIDE_TEST=1 goes with DOMAINS=1 DOM_SELFTEST=3" >&2; exit 2
fi
DOM_NEG=${DOM_NEG:-none}
case "$DOM_NEG" in
  none) DOM_NEG_N=0 ;; handle_no_bit3) DOM_NEG_N=1 ;; spawn_home_self) DOM_NEG_N=2 ;; guard_no_target) DOM_NEG_N=3 ;;
  build_no_restore) DOM_NEG_N=4 ;; build_no_retest) DOM_NEG_N=5 ;; build_trust_frame) DOM_NEG_N=6 ;;
  build_brake_home) DOM_NEG_N=7 ;; kill_no_kick) DOM_NEG_N=8 ;; kill_halts) DOM_NEG_N=9 ;;
  kill_no_retest) DOM_NEG_N=10 ;; keep_rec) DOM_NEG_N=11 ;; refill_no_recheck) DOM_NEG_N=12 ;;
  *) echo "DOM_NEG: none, handle_no_bit3, spawn_home_self, guard_no_target, build_no_restore, build_no_retest, build_trust_frame, build_brake_home, kill_no_kick, kill_halts, kill_no_retest, keep_rec or refill_no_recheck, not $DOM_NEG" >&2; exit 2 ;;
esac
if [ "$DOM_NEG_N" -ge 8 ] && [ "$DOM_SELFTEST" != 3 ] && [ "$DOM_SELFTEST" != 5 ]; then
  echo "DOM_NEG=$DOM_NEG goes with DOM_SELFTEST=3 or 5" >&2; exit 2
fi
if [ "$DOM_NEG_N" != 0 ] && [ "$DOM_NEG_N" -lt 8 ] && [ "$DOM_SELFTEST" != 5 ]; then
  echo "DOM_NEG goes with DOM_SELFTEST=5" >&2; exit 2
fi
# K10_SLOT_FAULT=n (24, 25, 31, 32, 37 or 38; with DOM_SELFTEST=5): after its
# checks the K10 self-test calls domain kabi slot n in a way that must end the
# unit with a fault frame naming n (qemu_smoke.py --unit-end fault:n).
K10_SLOT_FAULT=${K10_SLOT_FAULT:-}
case "$K10_SLOT_FAULT" in
  ''|24|25|31|32|37|38) ;;
  *) echo "K10_SLOT_FAULT: 24, 25, 31, 32, 37 or 38, not $K10_SLOT_FAULT" >&2; exit 2 ;;
esac
if [ -n "$K10_SLOT_FAULT" ] && [ "$DOM_SELFTEST" != 5 ]; then
  echo "K10_SLOT_FAULT goes with DOM_SELFTEST=5" >&2; exit 2
fi
if { [ "$DOM_SELFTEST" = 3 ] || [ "$DOM_SELFTEST" = 4 ] || [ "$DOM_SELFTEST" = 5 ] || [ "$DOM_SELFTEST" = 7 ]; } &&
   { [ "${THREAD_SELFTEST:-0}" -ge 2 ] || [ "${LINE_SELFTEST:-0}" != 0 ] || [ "${TIMER_SELFTEST:-0}" != 0 ]; }; then
  echo "DOM_SELFTEST=$DOM_SELFTEST replaces the main thread: not with THREAD_SELFTEST >= 2, LINE_SELFTEST or TIMER_SELFTEST" >&2
  exit 2
fi
case "$FRAME_SELFTEST" in 0|1|2|3) ;; *) echo "FRAME_SELFTEST: 0, 1, 2 or 3, not $FRAME_SELFTEST" >&2; exit 2 ;; esac
case "$PAGE_SELFTEST" in 0|1|2|3) ;; *) echo "PAGE_SELFTEST: 0, 1, 2 or 3, not $PAGE_SELFTEST" >&2; exit 2 ;; esac
THREAD_SELFTEST=${THREAD_SELFTEST:-0}
case "$THREAD_SELFTEST" in 0|1|2|3|4|5|6|7) ;; *) echo "THREAD_SELFTEST: 0 to 7, not $THREAD_SELFTEST" >&2; exit 2 ;; esac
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
  drive_no_end) THREAD_NEG_N=6 ;;
  drive_no_mid) echo "THREAD_NEG=drive_no_mid: removed with the mid-block dispatch" >&2; exit 2 ;;
  drive_sp_lie) echo "THREAD_NEG=drive_sp_lie: removed (every unit save is at a listed stop)" >&2; exit 2 ;;
  drive_tf_leak) echo "THREAD_NEG=drive_tf_leak: removed with DRIVE_STEP" >&2; exit 2 ;;
  drive_no_redrive) THREAD_NEG_N=10 ;;
  leak_stack) THREAD_NEG_N=11 ;;
  lose_range) THREAD_NEG_N=12 ;;
  lose_res) THREAD_NEG_N=13 ;;
  no_end_wait) THREAD_NEG_N=14 ;;
  slow_exit) THREAD_NEG_N=15 ;;
  keep_no_zero) THREAD_NEG_N=16 ;;
  keep_unmap) THREAD_NEG_N=17 ;;
  keep_miscount) THREAD_NEG_N=18 ;;
  charge_4x) THREAD_NEG_N=19 ;;
  charge_2x) THREAD_NEG_N=20 ;;
  cap_no_check|cap_fail_keep|cap_count_tier1)
    echo "THREAD_NEG=$THREAD_NEG: removed with the held-stack cap" >&2; exit 2 ;;
  reserve_cap) THREAD_NEG_N=24 ;;
  bump_floor) THREAD_NEG_N=25 ;;
  bump_floor_stack) THREAD_NEG_N=26 ;;
  spawn_no_slice) THREAD_NEG_N=27 ;;
  drive_ct_noguard) THREAD_NEG_N=28 ;;
  alloc_blk_skip) THREAD_NEG_N=29 ;;
  drive_lookup_refused) THREAD_NEG_N=30 ;;
  *) echo "THREAD_NEG: none, skip_r12, no_commit, no_preempt, lag_kept, no_charge, drive_no_end, drive_no_redrive, leak_stack, lose_range, lose_res, no_end_wait, slow_exit, keep_no_zero, keep_unmap, keep_miscount, charge_4x, charge_2x, reserve_cap, bump_floor, bump_floor_stack or spawn_no_slice, drive_ct_noguard, alloc_blk_skip or drive_lookup_refused, not $THREAD_NEG" >&2; exit 2 ;;
esac
SCHED_DRIVE=${SCHED_DRIVE:-0}
case "$SCHED_DRIVE" in
  0|1) ;;
  *) echo "SCHED_DRIVE: 0 or 1, not $SCHED_DRIVE" >&2; exit 2 ;;
esac
if [ "$SCHED_DRIVE" = 1 ]; then
  if [ -n "${DRIVE_POLICY:-}" ] && [ "$DRIVE_POLICY" != always ]; then
    echo "SCHED_DRIVE=1 implies DRIVE_POLICY=always, not $DRIVE_POLICY" >&2; exit 2
  fi
  DRIVE_POLICY=always
fi
SCHED_DRIVE_BLOCKS=${SCHED_DRIVE_BLOCKS:-8}
if ! [[ "$SCHED_DRIVE_BLOCKS" =~ ^[0-9]{1,7}$ ]] || [ "$((10#$SCHED_DRIVE_BLOCKS))" -lt 1 ] ||
    [ "$((10#$SCHED_DRIVE_BLOCKS))" -gt 1000000 ]; then
  echo "SCHED_DRIVE_BLOCKS: 1 to 1000000, not $SCHED_DRIVE_BLOCKS" >&2; exit 2
fi
SCHED_DRIVE_SEED=${SCHED_DRIVE_SEED:-1}
if ! [[ "$SCHED_DRIVE_SEED" =~ ^[0-9]{1,10}$ ]] || [ "$((10#$SCHED_DRIVE_SEED))" -lt 1 ] ||
    [ "$((10#$SCHED_DRIVE_SEED))" -gt 4294967295 ]; then
  echo "SCHED_DRIVE_SEED: 1 to 4294967295, not $SCHED_DRIVE_SEED" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 10 ] && [ "$SCHED_DRIVE" != 1 ]; then
  echo "THREAD_NEG=drive_no_redrive goes with SCHED_DRIVE=1" >&2; exit 2
fi
SCHED_WD_KSPIN=${SCHED_WD_KSPIN:-0}
case "$SCHED_WD_KSPIN" in
  0|1|2) ;;
  *) echo "SCHED_WD_KSPIN: 0, 1 or 2, not $SCHED_WD_KSPIN" >&2; exit 2 ;;
esac
if [ "$SCHED_WD_KSPIN" != 0 ] && [ "$SCHED_DRIVE" != 1 ]; then
  echo "SCHED_WD_KSPIN=$SCHED_WD_KSPIN goes with SCHED_DRIVE=1" >&2; exit 2
fi
DRIVE_POLICY=${DRIVE_POLICY:-}
case "$DRIVE_POLICY" in
  "") DRIVE_POLICY_N=0 ;;
  never|in-cycle) echo "DRIVE_POLICY=$DRIVE_POLICY: removed (the product-dead phase arms' move-out); always or unset" >&2; exit 2 ;;
  always) DRIVE_POLICY_N=2 ;;
  *) echo "DRIVE_POLICY: always (or unset), not $DRIVE_POLICY" >&2; exit 2 ;;
esac
PHASE_HS=${PHASE_HS:-0}
case "$PHASE_HS" in 0|1) ;; *) echo "PHASE_HS: 0 or 1, not $PHASE_HS" >&2; exit 2 ;; esac
PHASE_SELFTEST=${PHASE_SELFTEST:-0}
case "$PHASE_SELFTEST" in 0|1) ;; *) echo "PHASE_SELFTEST: 0 or 1, not $PHASE_SELFTEST" >&2; exit 2 ;; esac
for k in PHASE_NEG PHASE_SPIN_TEST PHASE_C3A_TEST PHASE_SCALE PHASE_ROUND_DELAY_US PHASE_RESIDUE_FIRST PHASE_RF_FRAC PHASE_RF_BURST_US PHASE_RF_NEG; do
  case "${!k:-}" in ""|0|none) ;; *) echo "$k: removed (the product-dead phase arms' move-out), not ${!k}" >&2; exit 2 ;; esac
done
PHASE_COLOURS=${PHASE_COLOURS:-0}
case "$PHASE_COLOURS" in 0|1) ;; *) echo "PHASE_COLOURS: 0 or 1, not $PHASE_COLOURS" >&2; exit 2 ;; esac
PHASE_COLOURS_NEG=${PHASE_COLOURS_NEG:-none}
case "$PHASE_COLOURS_NEG" in
  none) PHASE_COLOURS_NEG_N=0 ;; colour_end) PHASE_COLOURS_NEG_N=1 ;; no_mask_flip) PHASE_COLOURS_NEG_N=2 ;; narrow_range) PHASE_COLOURS_NEG_N=3 ;; skip_running) PHASE_COLOURS_NEG_N=4 ;; ack_late) PHASE_COLOURS_NEG_N=5 ;; mask_gen) PHASE_COLOURS_NEG_N=6 ;;
  *) echo "PHASE_COLOURS_NEG: none, colour_end, no_mask_flip, narrow_range, skip_running, ack_late or mask_gen (the last three with GC_VERIFY), not $PHASE_COLOURS_NEG" >&2; exit 2 ;;
esac
if [ "$PHASE_COLOURS" = 1 ] && { [ "$PHASE_SELFTEST" != 1 ] || [ "$DRIVE_POLICY" != always ] ||
                                 [ "$COLOURS" != 1 ] || [ "$HEAL_DRILL" != 1 ] || [ "${DOMAINS:-0}" = 1 ]; }; then
  echo "PHASE_COLOURS=1 needs PHASE_HS=1, PHASE_SELFTEST=1, DRIVE_POLICY=always, COLOURS=1 and HEAL_DRILL=1, without DOMAINS" >&2; exit 2
fi
if [ "$PHASE_COLOURS_NEG_N" != 0 ] && [ "$PHASE_COLOURS" != 1 ]; then
  echo "PHASE_COLOURS_NEG needs PHASE_COLOURS=1" >&2; exit 2
fi
if [ "$HEAL_MARK" = 1 ] && [ "$PHASE_COLOURS" = 1 ]; then  # the colour drill's NewObj bumps without Place: no TAMS record
  echo "The marker with COLOURS=1: not with PHASE_COLOURS (its drill allocates without Place)" >&2; exit 2
fi
if [ "$PHASE_COLOURS" = 1 ] && { [ -n "$HEAL_FAULT" ] || { [ "$HEAL_NEG_N" != 0 ] && [ "$HEAL_NEG_N" != 2 ]; } ||
                                 { [ "$HEAL_NEG_N" = 2 ] && [ "$PHASE_COLOURS_NEG_N" != 0 ]; }; }; then
  echo "PHASE_COLOURS=1 takes HEAL_NEG=fs_colour alone (no HEAL_FAULT, no other HEAL_NEG, not with PHASE_COLOURS_NEG)" >&2; exit 2
fi
PHASE_FLIPS=${PHASE_FLIPS:-64}
if ! [[ "$PHASE_FLIPS" =~ ^[0-9]{1,7}$ ]] || [ "$((10#$PHASE_FLIPS))" -lt 1 ] || [ "$((10#$PHASE_FLIPS))" -gt 1000000 ]; then
  echo "PHASE_FLIPS: 1 to 1000000, not $PHASE_FLIPS" >&2; exit 2
fi
PHASE_FLIP_US=${PHASE_FLIP_US:-1000}
if ! [[ "$PHASE_FLIP_US" =~ ^[0-9]{1,7}$ ]] || [ "$((10#$PHASE_FLIP_US))" -lt 10 ] || [ "$((10#$PHASE_FLIP_US))" -gt 1000000 ]; then
  echo "PHASE_FLIP_US: 10 to 1000000, not $PHASE_FLIP_US" >&2; exit 2
fi
PHASE_FLIPPER_CPU=${PHASE_FLIPPER_CPU:-0}
if ! [[ "$PHASE_FLIPPER_CPU" =~ ^[0-9]{1,2}$ ]] || [ "$((10#$PHASE_FLIPPER_CPU))" -gt 15 ]; then
  echo "PHASE_FLIPPER_CPU: 1 to 15, not $PHASE_FLIPPER_CPU" >&2; exit 2
fi
PHASE_FLIPPER_CPU=$((10#$PHASE_FLIPPER_CPU))
if [ "$PHASE_FLIPPER_CPU" != 0 ] && [ "$PHASE_SELFTEST" != 1 ]; then
  echo "PHASE_FLIPPER_CPU=$PHASE_FLIPPER_CPU: only with PHASE_SELFTEST=1 (the test flipper; a test build)" >&2; exit 2
fi
# GC_RECLAIM's flipper is the collection driver (stub/gc_driver_x64.cc): a kernel thread that runs a cycle
# when a heap budget take reaches its paced threshold or an allocation is refused, never on a period. So
# GC_RECLAIM refuses PHASE_SELFTEST (the test flipper) and PHASE_FLIPS / PHASE_FLIP_US (which only that
# flipper reads); PhaseReport prints the phase, reclaim, wait and driver lines.
#   GC_PACE_S (1/16ths, 1-256; default 32), GC_PACE_DELTA_US (1-1000000; 1000), GC_PACE_QMIN_DIV (1-4096; 64),
#   GC_PACE_HALF_LIFE (1-1024; 8), GC_PACE_X (2-16; 3), GC_PACE_CEIL (0-16; 0, off): the rule's constants
#   (gc_driver_x64.cc); a value other than the default adds -gcp<name><value>.
#   GC_DRIVER_NEG=no_pace (-gcdrvneg-no_pace; a test build): the pace raise compiled out. GC_DRIVER_NEG=refuse
#   (-gcdrvneg-refuse): the driver makes one refused take on itself, which must PANIC.
#   GC_DRIVER_TEST=end_masked (-gcdrvt-endmasked; a test build): the end takes its interrupts-off path.
#   GC_DRIVER_TEST=permit_held (-gcdrvt-permitheld; a test build): the allocation wait's block and the end's block
#   are entered holding a permit (gc_driver_x64.h). GC_DRIVER_TEST=empty_list (-gcdrvt-emptylist; a test build): every
#   mark end that lists no group keeps an empty list pending at its generation, which a waiter's settle then needs
#   released (reclaim_x64.cc). GC_DRIVER (the test flipper's driver) is retired and refused.
#   GC_DRIVER_NEG=unrun_child (-gcdrvneg-unrun_child; a test build): each mark end with a dead candidate group tests
#   one more word as a never-run child's, the base of an unmarked old object in it, so that cycle lists nothing
#   (reclaim_x64.cc). GC_DRIVER_TEST=unrun_interior (-gcdrvt-unruninterior; a test build): that object's header
#   address instead, a word in S that is no base, which the test ignores, moving no gate word.
#   GC_DRIVER_TEST=unrun_real (-gcdrvt-unrunreal; a test build): the unit's first spawned child is held off every
#   queue until a cycle has refused for it, and its r9 names an unmarked old object meanwhile (reclaim_x64.cc);
#   no list holding that object's group may be released while it is held. Not with MARKER_DOM_HOLD (every armed
#   list is refused there, so the test could not fail), nor with DOMAINS (the test's held child is a non-domain
#   unit's; it has not been shown with a domain unit). GC_DRIVER_TEST=unrun_hold (-gcdrvt-unrunhold; a test build):
#   the same hold with the child's words as spawned (nothing writes them), released at the mark end two generations
#   after the first that found it held; its "reclaim: unrun-hold:" line gives both generations, and the lists the
#   driver released and the cycles refused for an unrun child between them. Not with MARKER_DOM_HOLD.
#   GC_DRIVER_TEST=yield_hold (-gcdrvt-yieldhold; a test build; DOMAINS=1): the first unit thread whose build_exit
#   returns a name yields at that routine's return and is held blocked there, its results in its TCB, until the mark
#   end two generations after the first that found it held, when it takes the unpark's permit; its "reclaim:
#   yield-hold:" line gives the yields forced, the marks missed (its next yield another routine's), its early runs
#   (another unpark woke it first, dropping the hold) and both generations. Not with MARKER_DOM_HOLD.
if [ "$GC_RECLAIM" = 1 ] && [ "$PHASE_SELFTEST" != 0 ]; then
  echo "GC_RECLAIM=1: not with PHASE_SELFTEST (the collection driver is the image's flipper)" >&2; exit 2
fi
if [ "$GC_RECLAIM" = 1 ] && { [ "$((10#$PHASE_FLIPS))" != 64 ] || [ "$((10#$PHASE_FLIP_US))" != 1000 ]; }; then
  echo "GC_RECLAIM=1: not with PHASE_FLIPS or PHASE_FLIP_US (only the test flipper reads them)" >&2; exit 2
fi
GC_DRIVER_NEG=${GC_DRIVER_NEG:-none}
case "$GC_DRIVER_NEG" in none) GC_DRIVER_NEG_N=0 ;; no_pace) GC_DRIVER_NEG_N=1 ;; refuse) GC_DRIVER_NEG_N=2 ;; unrun_child) GC_DRIVER_NEG_N=3 ;;
  *) echo "GC_DRIVER_NEG: none, no_pace, refuse or unrun_child, not $GC_DRIVER_NEG" >&2; exit 2 ;; esac
GC_DRIVER_TEST=${GC_DRIVER_TEST:-none}
case "$GC_DRIVER_TEST" in none) GC_DRIVER_TEST_N=0 ;; end_masked) GC_DRIVER_TEST_N=1 ;; permit_held) GC_DRIVER_TEST_N=2 ;;
  empty_list) GC_DRIVER_TEST_N=3 ;; unrun_interior) GC_DRIVER_TEST_N=4 ;; unrun_real) GC_DRIVER_TEST_N=5 ;;
  unrun_hold) GC_DRIVER_TEST_N=6 ;; yield_hold) GC_DRIVER_TEST_N=7 ;;
  *) echo "GC_DRIVER_TEST: none, end_masked, permit_held, empty_list, unrun_interior, unrun_real, unrun_hold or yield_hold, not $GC_DRIVER_TEST" >&2; exit 2 ;; esac
if [ "$GC_DRIVER_TEST" = unrun_real ] && { [ "$DOMAINS" != 0 ] || [ "$MARKER_DOM_HOLD" != 0 ]; }; then
  echo "GC_DRIVER_TEST=unrun_real: not with DOMAINS (not shown with a domain unit) or MARKER_DOM_HOLD (every armed list is refused there)" >&2; exit 2
fi
if [ "$GC_DRIVER_TEST" = unrun_hold ] && [ "$MARKER_DOM_HOLD" != 0 ]; then
  echo "GC_DRIVER_TEST=unrun_hold: not with MARKER_DOM_HOLD (every armed list is refused there)" >&2; exit 2
fi
if [ "$GC_DRIVER_TEST" = yield_hold ] && { [ "$DOMAINS" != 1 ] || [ "$MARKER_DOM_HOLD" != 0 ]; }; then
  echo "GC_DRIVER_TEST=yield_hold: only with DOMAINS=1 (build_exit), not with MARKER_DOM_HOLD (every armed list is refused there)" >&2; exit 2
fi
if [ -n "${GC_DRIVER:-}" ]; then echo "GC_DRIVER: retired (GC_RECLAIM=1 runs the collection driver)" >&2; exit 2; fi
if { [ "$GC_DRIVER_NEG" != none ] || [ "$GC_DRIVER_TEST" != none ]; } && [ "$GC_RECLAIM" != 1 ]; then
  echo "GC_DRIVER_NEG and GC_DRIVER_TEST: only with GC_RECLAIM=1 (the collection driver)" >&2; exit 2
fi
GC_PACE_FLAGS=()
GC_PACE_SUFFIX=
for spec in S:32:1:256 DELTA_US:1000:1:1000000 QMIN_DIV:64:1:4096 HALF_LIFE:8:1:1024 X:3:2:16 CEIL:0:0:16; do
  IFS=: read -r name def lo hi <<< "$spec"
  var=GC_PACE_$name
  val=${!var:-$def}
  if ! [[ "$val" =~ ^[0-9]{1,7}$ ]] || [ "$((10#$val))" -lt "$lo" ] || [ "$((10#$val))" -gt "$hi" ]; then
    echo "$var: $lo to $hi, not $val" >&2; exit 2
  fi
  if [ "$((10#$val))" != "$def" ]; then
    [ "$GC_RECLAIM" = 1 ] || { echo "$var: only with GC_RECLAIM=1 (the collection driver's rule)" >&2; exit 2; }
    GC_PACE_FLAGS+=("-DKRAKEN_$var=$((10#$val))")
    low=${name,,}
    GC_PACE_SUFFIX=$GC_PACE_SUFFIX-gcp${low//_/}$((10#$val))
  fi
done
if [ "$PHASE_HS" != 1 ] && [ "$PHASE_SELFTEST" != 0 ]; then
  echo "PHASE_SELFTEST needs PHASE_HS=1" >&2; exit 2
fi
case "${PHASE_QUEUED:-lazy}" in lazy) ;; *) echo "PHASE_QUEUED=$PHASE_QUEUED: removed (the product-dead phase arms' move-out); lazy only" >&2; exit 2 ;; esac
if [ "$PHASE_HS" = 1 ]; then
  # Colourless (phase_x64.h), and only with the drive, under which no thread is switched
  # out in the middle of a block.
  # COLOURS=1 also with the marker (HEAL_MARK): the marker's image with the live barrier (marker_heal_x64.cc).
  if [ "${1:-all}" != x64 ] || { [ "$COLOURS" = 1 ] && [ "$PHASE_COLOURS" != 1 ] && [ "$HEAL_MARK" != 1 ]; } || { [ "${DOMAINS:-0}" = 1 ] && [ "$HEAL_MARK" != 1 ]; }; then
    echo "PHASE_HS=1: x64 only (build.sh x64), with COLOURS=0 (COLOURS=1 only with PHASE_COLOURS=1 or the marker) and DOMAINS=0 (DOMAINS=1 only with GC_MARKER=1, COLOURS=1)" >&2; exit 2
  fi
  if [ "$DRIVE_POLICY" != always ]; then
    echo "PHASE_HS=1 needs DRIVE_POLICY=always, not ${DRIVE_POLICY:-unset}" >&2; exit 2
  fi
fi
DRIVE_REDRIVE_US=${DRIVE_REDRIVE_US:-20}
if ! [[ "$DRIVE_REDRIVE_US" =~ ^[0-9]{1,6}$ ]] || [ "$((10#$DRIVE_REDRIVE_US))" -lt 1 ] ||
    [ "$((10#$DRIVE_REDRIVE_US))" -gt 100000 ]; then
  echo "DRIVE_REDRIVE_US: 1 to 100000, not $DRIVE_REDRIVE_US" >&2; exit 2
fi
if [ -n "${DRIVE_CYCLE_US:-}" ]; then
  echo "DRIVE_CYCLE_US: removed (the in-cycle drive policy's period), not $DRIVE_CYCLE_US" >&2; exit 2
fi
for k in DRIVE_STEP DRIVE_STEP_MAX DRIVE_STEP_PROBE; do
  if [ -n "${!k:-}" ]; then
    echo "$k: removed (the drive's TF single-step); unset" >&2; exit 2
  fi
done
# Slot 0 under COLOURS=1 is SccRtAllocFast, with the colour at birth in the asm (alloc_fast_x64.asm). Test images
#   keep SccRtAlloc in slot 0: GC_VERIFY (slot 0 is the verifier's wrapper), SCHED_DRIVE (a unit thread is never
#   switched inside the asm: the non-C3 drive is the one argued for) and ALLOC_SELFTEST (its slow path differs).
#   ALLOC_FAST_NEG=slow (-afcslow, a test build, PHASE_HS=1): the asm sends every
#   object to SccRtAlloc. With DOMAINS the asm also takes DomAllocCharge's no-refill case: an object below
#   kDomLargeBytes within lim, which AllocLimSet keeps at most the CPU's allowance (already charged to its
#   domain); anything else goes to SccRtAlloc, which charges. No interrupt mask: the limit load to the cursor
#   store is a window that an interrupt entry leaves by its exit to SccRtAlloc (alloc_fast_x64.asm, entry.asm).
#   ALLOC_FAST_NEG=dom_wide (-afcdw, a test build, DOMAINS): a pause loop widens that window and prints
#   its TSC length at boot; with RSEQ_NEG=no_kernel_window it is DOM_ALLOC_AUDIT's NEG (the publication's refund
#   round meets a bump). dom_unmasked and dom_noallow are gone: there is no mask and no separate allowance test
#   to leave out.
# DOM_ALLOC_AUDIT=1 (-domaudit, DOMAINS, a test build): every refill and allowance drop counts a cursor past
#   its admitted end (soft_end, plus the bytes a refill admitted as a run: an object charged to no word);
#   DomAllocReport's line reports `over-bumps N`; and lim <= soft_end at each of those points, else a PANIC;
#   and each CPU's allowance bytes are conserved at each publication's drop round, else a PANIC.
# ALLOC_LIM_NEG=tams_raw (-limneg, a test build: DOM_ALLOC_AUDIT=1 and GC_MARKER=1, no BOARD_*): the marker's
#   TAMS un-clamp stores lim raw, above soft_end, so DOM_ALLOC_AUDIT's `lim above soft_end` PANIC must end the run;
#   DomAllocReport's line adds `raw above soft_end N`.
#   ALLOC_LIM_NEG=run_raw (-limnegr, the same conditions): that raw store made right after each run's refill (Refill),
#   then the audit point, so the PANIC does not wait on an un-clamp landing in that window.
# DOM_AUDIT_NEG=abandon_uncounted|unrecorded_uncounted (-danegab/-danegun, a test build: DOM_ALLOC_AUDIT=1 and
#   GC_MARKER=1, no BOARD_*): an abandoned allowance's bytes, or a no-record refill's, left out of the audit's
#   counts, so its conservation PANIC at a publication's drop round must end the run.
[ -z "${ALLOC_FAST_COLOURS:-}" ] || {
  echo "ALLOC_FAST_COLOURS: removed; slot 0 under COLOURS=1 is SccRtAllocFast" >&2; exit 2; }
[ -z "${ALLOC_FAST_COLOURS_NEG:-}" ] || {
  echo "ALLOC_FAST_COLOURS_NEG: removed; ALLOC_FAST_NEG names its test builds" >&2; exit 2; }
ALLOC_FAST_NEG=${ALLOC_FAST_NEG:-none}
case "$ALLOC_FAST_NEG" in
  none|slow|dom_wide) ;;
  dom_unmasked|dom_noallow)
    echo "ALLOC_FAST_NEG=$ALLOC_FAST_NEG: removed (no mask, no separate allowance test;" \
      "its NEG is dom_wide with RSEQ_NEG=no_kernel_window)" >&2; exit 2 ;;
  *) echo "ALLOC_FAST_NEG: none, slow or dom_wide, not $ALLOC_FAST_NEG" >&2; exit 2 ;;
esac
case "$ALLOC_FAST_NEG" in dom_wide)
  [ "$DOMAINS" = 1 ] || {
    echo "ALLOC_FAST_NEG=$ALLOC_FAST_NEG: only with DOMAINS=1 (the allowance window it widens)" >&2
    exit 2; } ;;
esac
DOM_ALLOC_AUDIT=${DOM_ALLOC_AUDIT:-0}
case "$DOM_ALLOC_AUDIT" in 0|1) ;; *) echo "DOM_ALLOC_AUDIT: 0 or 1, not $DOM_ALLOC_AUDIT" >&2; exit 2 ;; esac
if [ "$DOM_ALLOC_AUDIT" = 1 ] && [ "$DOMAINS" != 1 ]; then
  echo "DOM_ALLOC_AUDIT=1: only with DOMAINS=1 (the allowances it audits)" >&2; exit 2
fi
ALLOC_LIM_NEG=${ALLOC_LIM_NEG:-none}
case "$ALLOC_LIM_NEG" in none|tams_raw|run_raw) ;; *) echo "ALLOC_LIM_NEG: none, tams_raw or run_raw, not $ALLOC_LIM_NEG" >&2; exit 2 ;; esac
if [ "$ALLOC_LIM_NEG" != none ]; then
  [ "$DOM_ALLOC_AUDIT" = 1 ] && [ "$GC_MARKER" = 1 ] || { echo "ALLOC_LIM_NEG=$ALLOC_LIM_NEG: only with DOM_ALLOC_AUDIT=1 and GC_MARKER=1 (the TAMS un-clamp and the check it breaks)" >&2; exit 2; }
  if board_knob_set; then echo "ALLOC_LIM_NEG=$ALLOC_LIM_NEG: a test build only, not with a BOARD_* knob" >&2; exit 2; fi
fi
DOM_AUDIT_NEG=${DOM_AUDIT_NEG:-none}
case "$DOM_AUDIT_NEG" in none|abandon_uncounted|unrecorded_uncounted) ;; *) echo "DOM_AUDIT_NEG: none, abandon_uncounted or unrecorded_uncounted, not $DOM_AUDIT_NEG" >&2; exit 2 ;; esac
if [ "$DOM_AUDIT_NEG" != none ]; then
  [ "$DOM_ALLOC_AUDIT" = 1 ] && [ "$GC_MARKER" = 1 ] || { echo "DOM_AUDIT_NEG=$DOM_AUDIT_NEG: only with DOM_ALLOC_AUDIT=1 and GC_MARKER=1 (the conservation check and the publication's drop round that runs it)" >&2; exit 2; }
  if board_knob_set; then echo "DOM_AUDIT_NEG=$DOM_AUDIT_NEG: a test build only, not with a BOARD_* knob" >&2; exit 2; fi
fi
COLOUR_ALLOC_FAST=0
if [ "$COLOURS" = 1 ] && [ "$GC_VERIFY" = 0 ] && [ "$SCHED_DRIVE" = 0 ] && [ "$ALLOC_SELFTEST" = 0 ]; then
  COLOUR_ALLOC_FAST=1
fi
if [ "$ALLOC_FAST_NEG" != none ] && [ "$COLOUR_ALLOC_FAST" != 1 ]; then
  echo "ALLOC_FAST_NEG: only where slot 0 is SccRtAllocFast under COLOURS=1" \
    "(not with GC_VERIFY, SCHED_DRIVE or ALLOC_SELFTEST)" >&2; exit 2
fi
if [ "$ALLOC_FAST_NEG" = slow ] && [ "$PHASE_HS" != 1 ]; then
  echo "ALLOC_FAST_NEG=slow: only with PHASE_HS=1 (its tooth is PhaseReport's counts line)" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 6 ] && [ "$DRIVE_POLICY_N" != 2 ]; then
  echo "THREAD_NEG=drive_no_end goes with DRIVE_POLICY=always" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 28 ] && [ "$DRIVE_POLICY_N" != 2 ]; then
  echo "THREAD_NEG=drive_ct_noguard goes with DRIVE_POLICY=always" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 30 ] && [ "$DRIVE_POLICY_N" != 2 ]; then
  echo "THREAD_NEG=drive_lookup_refused goes with DRIVE_POLICY=always" >&2; exit 2
fi
DRIVE_CT_GUARD_TEST=${DRIVE_CT_GUARD_TEST:-0}
case "$DRIVE_CT_GUARD_TEST" in 0|1) ;; *) echo "DRIVE_CT_GUARD_TEST: 0 or 1, not $DRIVE_CT_GUARD_TEST" >&2; exit 2 ;; esac
if [ "$DRIVE_CT_GUARD_TEST" = 1 ] && [ "$DRIVE_POLICY_N" != 2 ]; then
  echo "DRIVE_CT_GUARD_TEST=1 goes with DRIVE_POLICY=always" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 30 ] && { [ "$SCHED_DRIVE" = 1 ] || [ "$DRIVE_CT_GUARD_TEST" = 1 ]; }; then
  echo "THREAD_NEG=drive_lookup_refused: alone, not with SCHED_DRIVE or DRIVE_CT_GUARD_TEST" >&2; exit 2
fi
SLICE_US=${SLICE_US:-1000}
case "$SLICE_US" in
  50|100|200|250|500|1000) ;;
  *) echo "SLICE_US: 50, 100, 200, 250, 500 or 1000, not $SLICE_US" >&2; exit 2 ;;
esac
if [ "$SLICE_US" != 1000 ] && { [ "${THREAD_SELFTEST:-0}" != 0 ] || [ "${TIMER_SELFTEST:-0}" != 0 ] || [ "${ALARM_SELFTEST:-0}" != 0 ]; }; then
  echo "SLICE_US=$SLICE_US: the self-tests' bounds assume 1000 (THREAD_SELFTEST, TIMER_SELFTEST, ALARM_SELFTEST)" >&2; exit 2
fi
DRIVE_TIMING=${DRIVE_TIMING:-0}
case "$DRIVE_TIMING" in
  0|1) ;;
  *) echo "DRIVE_TIMING: 0 or 1, not $DRIVE_TIMING" >&2; exit 2 ;;
esac
if [ "$DRIVE_TIMING" = 1 ] && { [ "$DRIVE_POLICY_N" = 0 ] || [ "$SCHED_DRIVE" = 1 ]; }; then
  echo "DRIVE_TIMING=1 goes with a DRIVE_POLICY, without SCHED_DRIVE" >&2; exit 2
fi
DTIME_LINE=${DTIME_LINE:-0}
case "$DTIME_LINE" in 0|1) ;; *) echo "DTIME_LINE: 0 or 1, not $DTIME_LINE" >&2; exit 2 ;; esac
DTIME_LINE_NEG=${DTIME_LINE_NEG:-none}
case "$DTIME_LINE_NEG" in none) DTIME_LINE_NEG_N=0 ;; no_mark) DTIME_LINE_NEG_N=1 ;;
  *) echo "DTIME_LINE_NEG: none or no_mark, not $DTIME_LINE_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_LINE" = 1 ] && { [ "$DRIVE_TIMING" != 1 ] || [ "${PARK_TEST_TICKS:-0}" = 0 ] || [ "${LINE_SELFTEST:-0}" != 0 ]; }; then
  echo "DTIME_LINE=1 goes with DRIVE_TIMING=1 and PARK_TEST_TICKS, without LINE_SELFTEST" >&2; exit 2
fi
if [ "$DTIME_LINE_NEG_N" != 0 ] && [ "$DTIME_LINE" != 1 ]; then
  echo "DTIME_LINE_NEG goes with DTIME_LINE=1" >&2; exit 2
fi
DTIME_NICWAKE=${DTIME_NICWAKE:-0}
case "$DTIME_NICWAKE" in 0|1) ;; *) echo "DTIME_NICWAKE: 0 or 1, not $DTIME_NICWAKE" >&2; exit 2 ;; esac
DTIME_NICWAKE_NEG=${DTIME_NICWAKE_NEG:-none}
case "$DTIME_NICWAKE_NEG" in none) DTIME_NICWAKE_NEG_N=0 ;; no_mark) DTIME_NICWAKE_NEG_N=1 ;;
  *) echo "DTIME_NICWAKE_NEG: none or no_mark, not $DTIME_NICWAKE_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_NICWAKE" = 1 ] && { [ "$DRIVE_TIMING" != 1 ] || [ "$RAW_UNIT_START" != rtl8168 ] || [ "${RAW_UNIT_LINES:-0}" != 1 ] ||
                                  [ "$DTIME_LINE" = 1 ] || [ "${PARK_TEST_TICKS:-0}" != 0 ] || [ "${LINE_SELFTEST:-0}" != 0 ]; }; then
  echo "DTIME_NICWAKE=1 goes with DRIVE_TIMING=1, RAW_UNIT_START=rtl8168 and RAW_UNIT_LINES=1, without DTIME_LINE, PARK_TEST_TICKS or LINE_SELFTEST" >&2; exit 2
fi
if [ "$DTIME_NICWAKE_NEG_N" != 0 ] && [ "$DTIME_NICWAKE" != 1 ]; then
  echo "DTIME_NICWAKE_NEG goes with DTIME_NICWAKE=1" >&2; exit 2
fi
DTIME_SPLIT=${DTIME_SPLIT:-0}
case "$DTIME_SPLIT" in 0|1) ;; *) echo "DTIME_SPLIT: 0 or 1, not $DTIME_SPLIT" >&2; exit 2 ;; esac
if [ "$DTIME_SPLIT" = 1 ] && [ "$DRIVE_TIMING" != 1 ]; then
  echo "DTIME_SPLIT=1 goes with DRIVE_TIMING=1" >&2; exit 2
fi
DTIME_SPLIT_NEG=${DTIME_SPLIT_NEG:-none}
case "$DTIME_SPLIT_NEG" in none) DTIME_SPLIT_NEG_N=0 ;; no_site) DTIME_SPLIT_NEG_N=1 ;;
  *) echo "DTIME_SPLIT_NEG: none or no_site, not $DTIME_SPLIT_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_SPLIT_NEG_N" != 0 ] && [ "$DTIME_SPLIT" != 1 ]; then
  echo "DTIME_SPLIT_NEG goes with DTIME_SPLIT=1" >&2; exit 2
fi
DTIME_DEPTH=${DTIME_DEPTH:-0}
case "$DTIME_DEPTH" in 0|1) ;; *) echo "DTIME_DEPTH: 0 or 1, not $DTIME_DEPTH" >&2; exit 2 ;; esac
if [ "$DTIME_DEPTH" = 1 ] && { [ "$DRIVE_TIMING" != 1 ] || [ "$DTIME_SPLIT" = 1 ]; }; then
  echo "DTIME_DEPTH=1 goes with DRIVE_TIMING=1, without DTIME_SPLIT" >&2; exit 2
fi
DTIME_REDRIVE=${DTIME_REDRIVE:-0}
case "$DTIME_REDRIVE" in 0|1) ;; *) echo "DTIME_REDRIVE: 0 or 1, not $DTIME_REDRIVE" >&2; exit 2 ;; esac
if [ "$DTIME_REDRIVE" = 1 ] && [ "$DRIVE_TIMING" != 1 ]; then
  echo "DTIME_REDRIVE=1 goes with DRIVE_TIMING=1" >&2; exit 2
fi
DTIME_REDRIVE_NEG=${DTIME_REDRIVE_NEG:-none}
case "$DTIME_REDRIVE_NEG" in none) DTIME_REDRIVE_NEG_N=0 ;; no_kind) DTIME_REDRIVE_NEG_N=1 ;;
  *) echo "DTIME_REDRIVE_NEG: none or no_kind, not $DTIME_REDRIVE_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_REDRIVE_NEG_N" != 0 ] && [ "$DTIME_REDRIVE" != 1 ]; then
  echo "DTIME_REDRIVE_NEG goes with DTIME_REDRIVE=1" >&2; exit 2
fi
DTIME_PLACE=${DTIME_PLACE:-0}
case "$DTIME_PLACE" in 0|1) ;; *) echo "DTIME_PLACE: 0 or 1, not $DTIME_PLACE" >&2; exit 2 ;; esac
if [ "$DTIME_PLACE" = 1 ] && [ "$DTIME_REDRIVE" != 1 ]; then
  echo "DTIME_PLACE=1 goes with DTIME_REDRIVE=1" >&2; exit 2
fi
DTIME_CAUSE=${DTIME_CAUSE:-0}
case "$DTIME_CAUSE" in 0|1) ;; *) echo "DTIME_CAUSE: 0 or 1, not $DTIME_CAUSE" >&2; exit 2 ;; esac
DTIME_CAUSE_NEG=${DTIME_CAUSE_NEG:-none}
case "$DTIME_CAUSE_NEG" in none) DTIME_CAUSE_NEG_N=0 ;; no_forced) DTIME_CAUSE_NEG_N=1 ;;
  *) echo "DTIME_CAUSE_NEG: none or no_forced, not $DTIME_CAUSE_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_CAUSE" = 1 ] && { [ "$DRIVE_TIMING" != 1 ] || [ "${DTIME_WAKE:-0}" = 1 ] || [ "${DTIME_DRIVER:-0}" = 1 ]; }; then
  echo "DTIME_CAUSE=1 goes with DRIVE_TIMING=1, without DTIME_WAKE or DTIME_DRIVER" >&2; exit 2
fi
if [ "$DTIME_CAUSE_NEG_N" != 0 ] && [ "$DTIME_CAUSE" != 1 ]; then
  echo "DTIME_CAUSE_NEG goes with DTIME_CAUSE=1" >&2; exit 2
fi
DTIME_DRIVER=${DTIME_DRIVER:-0}
case "$DTIME_DRIVER" in 0|1) ;; *) echo "DTIME_DRIVER: 0 or 1, not $DTIME_DRIVER" >&2; exit 2 ;; esac
DTIME_DRIVER_NEG=${DTIME_DRIVER_NEG:-none}
case "$DTIME_DRIVER_NEG" in none) DTIME_DRIVER_NEG_N=0 ;; no_mark) DTIME_DRIVER_NEG_N=1 ;;
  *) echo "DTIME_DRIVER_NEG: none or no_mark, not $DTIME_DRIVER_NEG" >&2; exit 2 ;; esac
if [ "$DTIME_DRIVER_NEG_N" != 0 ] && [ "$DTIME_DRIVER" != 1 ]; then
  echo "DTIME_DRIVER_NEG goes with DTIME_DRIVER=1" >&2; exit 2
fi
DTIME_WAKE=${DTIME_WAKE:-0}
case "$DTIME_WAKE" in 0|1) ;; *) echo "DTIME_WAKE: 0 or 1, not $DTIME_WAKE" >&2; exit 2 ;; esac
[ "$DTIME_DRIVER" = 1 ] && DTIME_WAKE=1
if [ "$DTIME_WAKE" = 1 ] && { [ "$DRIVE_TIMING" != 1 ] || [ "${PARK_TEST_TICKS:-0}" = 0 ]; }; then
  echo "DTIME_WAKE=1 and DTIME_DRIVER=1 go with DRIVE_TIMING=1 and PARK_TEST_TICKS" >&2; exit 2
fi
SHARE_NEG=${SHARE_NEG:-none}
case "$SHARE_NEG" in none) SHARE_NEG_N=0 ;; double) SHARE_NEG_N=1 ;;
  no_mid|mid_stale) echo "SHARE_NEG=$SHARE_NEG: removed with the mid-block dispatch" >&2; exit 2 ;;
  *) echo "SHARE_NEG: none or double, not $SHARE_NEG" >&2; exit 2 ;; esac
if [ "$SHARE_NEG_N" != 0 ] && [ "$DRIVE_TIMING" != 1 ]; then
  echo "SHARE_NEG goes with DRIVE_TIMING=1" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 1 ] && [ "$THREAD_SELFTEST" != 2 ]; then
  echo "THREAD_NEG=skip_r12 goes with THREAD_SELFTEST=2" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 2 ] && [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=no_commit goes with THREAD_SELFTEST=4" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 24 ] && [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=reserve_cap goes with THREAD_SELFTEST=4" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 25 ] || [ "$THREAD_NEG_N" = 26 ]; } && [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=bump_floor and bump_floor_stack go with THREAD_SELFTEST=4" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 11 ] || [ "$THREAD_NEG_N" = 12 ] || [ "$THREAD_NEG_N" = 13 ] || [ "$THREAD_NEG_N" = 14 ] || [ "$THREAD_NEG_N" = 15 ]; } && [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=leak_stack, lose_range, lose_res, no_end_wait and slow_exit go with THREAD_SELFTEST=4" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 16 ] || [ "$THREAD_NEG_N" = 17 ] || [ "$THREAD_NEG_N" = 18 ]; } &&
   [ "$THREAD_SELFTEST" != 4 ]; then
  echo "THREAD_NEG=keep_no_zero, keep_unmap and keep_miscount go with THREAD_SELFTEST=4" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 19 ] || [ "$THREAD_NEG_N" = 20 ] || [ "$THREAD_NEG_N" = 27 ]; } && [ "$THREAD_SELFTEST" != 5 ]; then
  echo "THREAD_NEG=charge_4x, charge_2x and spawn_no_slice go with THREAD_SELFTEST=5" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 29 ] && [ "${ALARM_SELFTEST:-0}" != 1 ]; then
  echo "THREAD_NEG=alloc_blk_skip goes with ALARM_SELFTEST=1 (its n1 check)" >&2; exit 2
fi
if [ "$THREAD_NEG_N" = 3 ] && [ "$THREAD_SELFTEST" != 5 ]; then
  echo "THREAD_NEG=no_preempt goes with THREAD_SELFTEST=5" >&2; exit 2
fi
if { [ "$THREAD_NEG_N" = 4 ] || [ "$THREAD_NEG_N" = 5 ]; } && [ "$THREAD_SELFTEST" != 6 ]; then
  echo "THREAD_NEG=lag_kept and no_charge go with THREAD_SELFTEST=6" >&2; exit 2
fi
TIMER_SELFTEST=${TIMER_SELFTEST:-0}
case "$TIMER_SELFTEST" in 0|1|2|3|4) ;; *) echo "TIMER_SELFTEST: 0 to 4, not $TIMER_SELFTEST" >&2; exit 2 ;; esac
TIMER_NEG=${TIMER_NEG:-none}
case "$TIMER_NEG" in
  none) ;;
  clock_full_delay|no_bound_store|plain_push|no_cancel_wake|home_in_tstate|push_no_recheck|drop_no_recheck|bound_inf_idle|bound_stale_idle|preresolved_claim|no_rescan|merge_stale_clock|clock_drop_pass|no_sat_loop|late_i1|late_i2|late_mp|late_pp|late_rearm|double_visit|slow_pass_start|push_nolock)
    [ "$TIMER_SELFTEST" = 4 ] || { echo "TIMER_NEG goes with TIMER_SELFTEST=4" >&2; exit 2; } ;;
  *) echo "TIMER_NEG: none or a timer_lib negative control, not $TIMER_NEG" >&2; exit 2 ;;
esac
if [ "$TIMER_SELFTEST" != 0 ] && { [ "$THREAD_SELFTEST" -ge 2 ] || [ "$LINE_SELFTEST" != 0 ] ||
    [ "${PARK_TEST_TICKS:-0}" != 0 ]; }; then
  echo "TIMER_SELFTEST goes without THREAD_SELFTEST >= 2, LINE_SELFTEST and PARK_TEST_TICKS" >&2; exit 2
fi
TIMER_LINE_US=${TIMER_LINE_US:-0}
PARK_BOUND_US=${PARK_BOUND_US:-0}
ALARM_SELFTEST=${ALARM_SELFTEST:-0}
case "$ALARM_SELFTEST" in 0|1) ;; *) echo "ALARM_SELFTEST: 0 or 1, not $ALARM_SELFTEST" >&2; exit 2 ;; esac
if [ "$ALARM_SELFTEST" = 1 ] && { [ "$THREAD_SELFTEST" -ge 2 ] || [ "$LINE_SELFTEST" != 0 ] ||
    [ "$TIMER_SELFTEST" != 0 ] || [ "${PARK_TEST_TICKS:-0}" != 0 ] || [ "$((10#$PARK_BOUND_US))" != 0 ] ||
    [ "$DOM_SELFTEST" -ge 3 ]; }; then
  echo "ALARM_SELFTEST goes without THREAD_SELFTEST >= 2, LINE_SELFTEST, TIMER_SELFTEST, PARK_TEST_TICKS, PARK_BOUND_US and DOM_SELFTEST >= 3" >&2; exit 2
fi
ALARM_NEG=${ALARM_NEG:-}
case "$ALARM_NEG" in
  '') ALARM_NEG_N=0 ;; early_by_1) ALARM_NEG_N=1 ;; rearm_round_up) ALARM_NEG_N=2 ;; no_reap_unlink) ALARM_NEG_N=3 ;;
  any_thread) ALARM_NEG_N=4 ;; any_domain) ALARM_NEG_N=5 ;; pin_ignored) ALARM_NEG_N=6 ;;
  *) echo "ALARM_NEG: early_by_1, rearm_round_up, no_reap_unlink, any_thread, any_domain or pin_ignored, not $ALARM_NEG" >&2; exit 2 ;;
esac
if [ "$ALARM_NEG_N" != 0 ] && [ "$ALARM_SELFTEST" != 1 ]; then
  echo "ALARM_NEG goes with ALARM_SELFTEST=1" >&2; exit 2
fi
if [ "$ALARM_NEG_N" = 5 ] && [ "${DOMAINS:-0}" != 1 ]; then
  echo "ALARM_NEG=any_domain needs DOMAINS=1" >&2; exit 2
fi
ALARM_TEST_CAP=${ALARM_TEST_CAP:-0}
case "$ALARM_TEST_CAP" in 0|1) ;; *) echo "ALARM_TEST_CAP: 0 or 1, not $ALARM_TEST_CAP" >&2; exit 2 ;; esac
if [ "$ALARM_TEST_CAP" = 1 ] && [ "$ALARM_SELFTEST" != 1 ] && [ "$TIMER_SELFTEST" != 4 ]; then
  echo "ALARM_TEST_CAP goes with ALARM_SELFTEST=1 or TIMER_SELFTEST=4" >&2; exit 2
fi
if [ "$TIMER_NEG" = no_sat_loop ] && [ "$ALARM_TEST_CAP" != 1 ]; then
  echo "TIMER_NEG=no_sat_loop needs ALARM_TEST_CAP=1" >&2; exit 2
fi
if [ -n "${LINE_SLOTS+set}" ]; then echo "LINE_SLOTS: removed: lines are sized at boot" >&2; exit 2; fi
for v in TIMER_LINE_US PARK_BOUND_US; do
  case "${!v}" in ''|*[!0-9]*) echo "$v: a decimal number, not ${!v}" >&2; exit 2 ;; esac
done
if [ "$TIMER_SELFTEST" = 2 ] && [ "$((10#$TIMER_LINE_US))" = 0 ]; then
  echo "TIMER_SELFTEST=2 needs TIMER_LINE_US" >&2; exit 2
fi
if [ "$TIMER_SELFTEST" = 3 ] && [ "$((10#$PARK_BOUND_US))" = 0 ]; then
  echo "TIMER_SELFTEST=3 needs PARK_BOUND_US" >&2; exit 2
fi
TIMER_TEST_SLACK=${TIMER_TEST_SLACK:-0}
case "$TIMER_TEST_SLACK" in
  0) ;;
  [2-9]|[1-9][0-9]|100) [ "$TIMER_SELFTEST" = 3 ] || { echo "TIMER_TEST_SLACK goes with TIMER_SELFTEST=3" >&2; exit 2; } ;;
  *) echo "TIMER_TEST_SLACK: 0, or 2 to 100, not $TIMER_TEST_SLACK" >&2; exit 2 ;;
esac
PARK_TEST_NEG=${PARK_TEST_NEG:-none}
case "$PARK_TEST_NEG" in
  none) ;;
  w_doubled|block_with_permit) [ "$TIMER_SELFTEST" = 3 ] || { echo "PARK_TEST_NEG goes with TIMER_SELFTEST=3" >&2; exit 2; } ;;
  *) echo "PARK_TEST_NEG: none, w_doubled or block_with_permit, not $PARK_TEST_NEG" >&2; exit 2 ;;
esac
TIMER_LAPIC=${TIMER_LAPIC:-0}
if [ "$TIMER_LAPIC" != 0 ] && [ "$TIMER_LAPIC" != 1 ]; then
  echo "TIMER_LAPIC: 0 or 1, not $TIMER_LAPIC" >&2; exit 2
fi
CPU_CAP=${CPU_CAP:-}
if [ -n "$CPU_CAP" ] && { ! [[ "$CPU_CAP" =~ ^[0-9]{1,3}$ ]] || [ "$((10#$CPU_CAP))" -lt 1 ] || [ "$((10#$CPU_CAP))" -gt 256 ]; }; then
  echo "CPU_CAP: 1 to 256, not $CPU_CAP" >&2; exit 2
fi
CPU_CAP_NEG=${CPU_CAP_NEG:-none}
case "$CPU_CAP_NEG" in none|ignore) ;; *) echo "CPU_CAP_NEG: none or ignore, not $CPU_CAP_NEG" >&2; exit 2 ;; esac
if [ "$CPU_CAP_NEG" != none ] && [ -z "$CPU_CAP" ]; then
  echo "CPU_CAP_NEG goes with CPU_CAP" >&2; exit 2
fi
# Every x64 image is SMP (the APs join the scheduler). THREADS_SMP is gone; a command line that
# still sets it, to any value, is refused rather than ignored.
[ -z "${THREADS_SMP+set}" ] || { echo "THREADS_SMP is gone (every image is SMP): unset it" >&2; exit 2; }
SMP_SELFTEST=${SMP_SELFTEST:-0}
SMP_NEG=${SMP_NEG:-none}
SMP_BOUND_MS=${SMP_BOUND_MS:-1000}
SMP_PARK_RACE=${SMP_PARK_RACE:-0}
SMP_ROUNDS_NEG=${SMP_ROUNDS_NEG:-none}
UNIT_STOP_TEST=${UNIT_STOP_TEST:-0}
UNIT_STOP_NEG=${UNIT_STOP_NEG:-none}
case "$UNIT_STOP_TEST" in 0|1|2|3|4|5) ;; *) echo "UNIT_STOP_TEST: 0 to 5, not $UNIT_STOP_TEST" >&2; exit 2 ;; esac
case "$UNIT_STOP_TEST:$UNIT_STOP_NEG" in
  *:none|1:no_round|1:ack_in_routine|2:no_serve|2:no_skip|2:no_release|2:no_stop_test|3:trap_no_round|4:trap_no_claim|4:trap_no_record) ;;
  *) echo "UNIT_STOP_NEG: none; with UNIT_STOP_TEST=1 no_round or ack_in_routine; with 2 no_serve, no_skip, no_release or no_stop_test; with 3 trap_no_round; with 4 trap_no_claim or trap_no_record; not $UNIT_STOP_NEG" >&2; exit 2 ;;
esac
case "$SMP_PARK_RACE" in 0|1) ;; *) echo "SMP_PARK_RACE: 0 or 1, not $SMP_PARK_RACE" >&2; exit 2 ;; esac
LINE_PLACE_TEST=${LINE_PLACE_TEST:-0}
case "$LINE_PLACE_TEST" in 0) LINE_PLACE_TEST_N=0 ;; 1) LINE_PLACE_TEST_N=1 ;; no_moving) LINE_PLACE_TEST_N=2 ;;
  *) echo "LINE_PLACE_TEST: 0, 1 or no_moving, not $LINE_PLACE_TEST" >&2; exit 2 ;; esac
if [ "$LINE_PLACE_TEST_N" != 0 ] && [ "$LINE_SELFTEST" != 1 ]; then
  echo "LINE_PLACE_TEST needs LINE_SELFTEST=1" >&2; exit 2
fi
LINE_CAP_TEST=${LINE_CAP_TEST:-0}
case "$LINE_CAP_TEST" in 0|1) ;; *) echo "LINE_CAP_TEST: 0 or 1, not $LINE_CAP_TEST" >&2; exit 2 ;; esac
if [ "$LINE_CAP_TEST" = 1 ] && [ "$LINE_SELFTEST" != 1 ]; then
  echo "LINE_CAP_TEST needs LINE_SELFTEST=1" >&2; exit 2
fi
LINE_CAP_NEG=${LINE_CAP_NEG:-none}
case "$LINE_CAP_NEG" in none) LINE_CAP_NEG_N=0 ;; one_cpu) LINE_CAP_NEG_N=1 ;; no_free) LINE_CAP_NEG_N=2 ;; no_key) LINE_CAP_NEG_N=3 ;;
  *) echo "LINE_CAP_NEG: none, one_cpu, no_free or no_key, not $LINE_CAP_NEG" >&2; exit 2 ;; esac
if [ "$LINE_CAP_NEG_N" != 0 ] && [ "$LINE_CAP_TEST" != 1 ]; then
  echo "LINE_CAP_NEG needs LINE_CAP_TEST=1" >&2; exit 2
fi
case "$SMP_SELFTEST" in 0|1) ;; *) echo "SMP_SELFTEST: 0 or 1, not $SMP_SELFTEST" >&2; exit 2 ;; esac
case "$SMP_NEG" in none|no_ipi|masked_call|locked_round|switch_locked|no_answer) ;; *) echo "SMP_NEG: none, no_ipi, masked_call, locked_round, switch_locked or no_answer, not $SMP_NEG" >&2; exit 2 ;; esac
if [ "$SMP_NEG" = switch_locked ] && [ "${THREAD_COMPUTE:-0}" != 1 ]; then
  echo "SMP_NEG=switch_locked needs THREAD_COMPUTE=1" >&2; exit 2
fi
if ! [[ "$SMP_BOUND_MS" =~ ^[1-9][0-9]{0,5}$ ]]; then
  echo "SMP_BOUND_MS: 1 to 999999, not $SMP_BOUND_MS" >&2; exit 2
fi
if [ -n "${HELD_STACK_CAP+x}" ]; then
  echo "HELD_STACK_CAP: removed (a stack page is charged to its domain until its frame is freed)" >&2; exit 2
fi
SPAWN_NEG=${SPAWN_NEG:-none}
case "$SPAWN_NEG" in
  none) SPAWN_NEG_N=0 ;;
  idle_noclaim) SPAWN_NEG_N=1 ;;
  glive_plain) SPAWN_NEG_N=2 ;;
  home_skip) SPAWN_NEG_N=3 ;;
  hand_as_wake) SPAWN_NEG_N=4 ;;
  take_order) SPAWN_NEG_N=5 ;;
  drop_wake) SPAWN_NEG_N=6 ;;
  *) echo "SPAWN_NEG: none, idle_noclaim, glive_plain, home_skip, hand_as_wake, take_order or drop_wake, not $SPAWN_NEG" >&2; exit 2 ;;
esac
if [ "$SPAWN_NEG" != none ] && [ "$THREAD_SELFTEST" != 7 ]; then
  echo "SPAWN_NEG goes with THREAD_SELFTEST=7" >&2; exit 2
fi
SPAWN_STORM=${SPAWN_STORM:-0}
case "$SPAWN_STORM" in 0|1) ;; *) echo "SPAWN_STORM: 0 or 1, not $SPAWN_STORM" >&2; exit 2 ;; esac
if [ "$SPAWN_STORM" = 1 ] && [ "$THREAD_SELFTEST" != 7 ]; then
  echo "SPAWN_STORM=1 goes with THREAD_SELFTEST=7" >&2; exit 2
fi
if [ "$SPAWN_STORM" = 1 ] && [ "$SPAWN_NEG" != none ] && [ "$SPAWN_NEG" != drop_wake ]; then
  echo "SPAWN_STORM=1 takes SPAWN_NEG none or drop_wake, not $SPAWN_NEG" >&2; exit 2
fi
if [ "$SPAWN_NEG" = drop_wake ] && [ "$SPAWN_STORM" != 1 ]; then
  echo "SPAWN_NEG=drop_wake goes with SPAWN_STORM=1" >&2; exit 2
fi
SPAWN_LAT=${SPAWN_LAT:-0}
case "$SPAWN_LAT" in
  0) SPAWN_LAT_N=0 ;;
  1) SPAWN_LAT_N=1 ;;
  slot_spin) SPAWN_LAT_N=2 ;;
  *) echo "SPAWN_LAT: 0, 1 or slot_spin, not $SPAWN_LAT" >&2; exit 2 ;;
esac
if [ "$SPAWN_LAT" != 0 ] && [ "$THREAD_SELFTEST" != 7 ]; then
  echo "SPAWN_LAT goes with THREAD_SELFTEST=7" >&2; exit 2
fi
if [ "$SPAWN_LAT" != 0 ] && { [ "$SPAWN_STORM" = 1 ] || [ "$SPAWN_NEG" != none ]; }; then
  echo "SPAWN_LAT goes with SPAWN_STORM=0 and SPAWN_NEG=none" >&2; exit 2
fi
SLOT_EXHAUST=${SLOT_EXHAUST:-0}
case "$SLOT_EXHAUST" in 0|1) ;; *) echo "SLOT_EXHAUST: 0 or 1, not $SLOT_EXHAUST" >&2; exit 2 ;; esac
if [ "$SLOT_EXHAUST" = 1 ] && { [ "$THREAD_SELFTEST" != 7 ] || [ "$SPAWN_STORM" = 1 ] || [ "$SPAWN_LAT" != 0 ] || [ "$SPAWN_NEG" != none ]; }; then
  echo "SLOT_EXHAUST=1 goes with THREAD_SELFTEST=7, SPAWN_STORM=0, SPAWN_LAT=0 and SPAWN_NEG=none" >&2; exit 2
fi
SLOT_NEG=${SLOT_NEG:-none}
case "$SLOT_NEG" in
  none) ;;
  no_steal) if [ "$SLOT_EXHAUST" != 1 ]; then echo "SLOT_NEG=no_steal goes with SLOT_EXHAUST=1" >&2; exit 2; fi ;;
  no_state_test) if [ "$THREAD_SELFTEST" != 1 ]; then echo "SLOT_NEG=no_state_test goes with THREAD_SELFTEST=1" >&2; exit 2; fi ;;
  *) echo "SLOT_NEG: none, no_steal or no_state_test, not $SLOT_NEG" >&2; exit 2 ;;
esac
if [ "$SMP_NEG" != none ] && [ "$SMP_SELFTEST" = 0 ]; then
  echo "SMP_NEG needs SMP_SELFTEST=1" >&2; exit 2
fi
case "$SMP_ROUNDS_NEG" in none|prod_caller) ;; *) echo "SMP_ROUNDS_NEG: none or prod_caller, not $SMP_ROUNDS_NEG" >&2; exit 2 ;; esac
if [ "$SMP_ROUNDS_NEG" != none ] && { [ "$SMP_SELFTEST" != 0 ] || [ "$UNIT_STOP_TEST" != 0 ]; }; then
  echo "SMP_ROUNDS_NEG goes without SMP_SELFTEST and UNIT_STOP_TEST" >&2; exit 2
fi
R30_NEG=${R30_NEG:-none}
case "$R30_NEG" in none|heap_no_round|round_any_refusal|retry_place_only) ;; *) echo "R30_NEG: none, heap_no_round, round_any_refusal or retry_place_only, not $R30_NEG" >&2; exit 2 ;; esac
if [ "$R30_NEG" != none ] && [ "$SMP_SELFTEST" = 0 ] && [ "$UNIT_STOP_TEST" = 0 ] && [ "$PHASE_HS" != 1 ]; then
  echo "R30_NEG=$R30_NEG: needs an image with rounds (SMP_SELFTEST=1, UNIT_STOP_TEST or PHASE_HS=1)" >&2; exit 2
fi
if [ "$R30_NEG" = retry_place_only ] && { [ "$DOMAINS" != 1 ] || [ "$DOM_ALLOC_AUDIT" != 1 ]; }; then
  echo "R30_NEG=retry_place_only: with DOMAINS=1 and DOM_ALLOC_AUDIT=1 (the audit ends the run)" >&2; exit 2
fi
if [ "$LINE_STOP_TEST" != 0 ] && { [ "$END_HOLD_TEST" = 3 ] || [ "$END_HOLD_TEST" = 4 ] || [ "$RAW_UNIT_LINES" != 1 ]; }; then
  echo "LINE_STOP_TEST: needs RAW_UNIT_LINES=1, not with END_HOLD_TEST=3/4 (CPU 1 is the test's)" >&2; exit 2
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
case "$BOARD_INV_TIME" in 0|1) ;; *) echo "BOARD_INV_TIME: 0 or 1, not $BOARD_INV_TIME" >&2; exit 2 ;; esac
if [ "$BOARD_INV_TIME" = 1 ] && [ "$BOARD_IOMMU_CHECK" != 1 ]; then
  echo "BOARD_INV_TIME=1 times the board check's invalidations: it needs BOARD_IOMMU_CHECK=1" >&2; exit 2
fi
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
  fnpkg2) RAW_UNIT_START_KIND=4 ;;
  *) echo "RAW_UNIT_START: none, virtio-net, rtl8168, fnpkg or fnpkg2, not $RAW_UNIT_START" >&2; exit 2 ;;
esac
if [ "$KABI_COLOUR_SELFTEST" = 3 ] && [ "$RAW_UNIT_START" != virtio-net ]; then
  echo "KABI_COLOUR_SELFTEST=3 needs RAW_UNIT_START=virtio-net (its function is the self-test's device)" >&2; exit 2
fi
# The starts that take the Realtek function (FindRtl8168, FindFnPkgFunction).
RTL_START=0
case "$RAW_UNIT_START" in rtl8168|fnpkg|fnpkg2) RTL_START=1 ;; esac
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
# BOARD_HID_MBOX=1 (x64; a test image, only with RAW_UNIT_START=fnpkg and
#         RAW_UNIT_LINES=1): the HID mailbox (stub/hid_mbox_x64.h) in its own
#         directory (-hidmbox). scc_rt_print hands every line of the unit to
#         the mailbox's writer, which publishes the xHCI test unit's HID
#         reports ("usb: hidgo/hrep/hdat") for the display's vblank handler,
#         and keeps the hrep/hdat lines off the screen (the serial frames
#         keep them); the unit's exit prints "hidmbox: ..." with the counts.
# HID_MBOX_TEST=0|1|2|3|4 (only with BOARD_HID_MBOX=1; -mt<n>): negative
#         controls (hid_mbox_x64.cc): 1 each report's own motion instead of
#         the sums, 2 no second khead load, 3 the lap bound one short, 4 no
#         protocol map.
# HID_MBOX_SELFTEST=1 (only with BOARD_HID_MBOX=1; -mst): the key ring's
#         self-test at the unit's first line ("hidmbox: selftest ... PASS").
# HID_MBOX_KSTALL=N (only with BOARD_HID_MBOX=1; 1..60, with GB7_KEYS=1 1..300; default 1; -ks<N>
#         when not 1): keys are read only every N vblanks (GB7_KEYS=1: every
#         N key polls of the console thread, about 16 ms each; k2 uses 250,
#         so that its whole burst lands before the first read).
# HID_MBOX_MSTALL=N (only with BOARD_HID_MBOX=1; 1..60, default 1; -ms<N>
#         when not 1): motion is taken only every N vblanks, so reports
#         pile up between takes (the coalescing rows).
BOARD_HID_MBOX=${BOARD_HID_MBOX:-0}
HID_MBOX_TEST=${HID_MBOX_TEST:-0}
HID_MBOX_SELFTEST=${HID_MBOX_SELFTEST:-0}
HID_MBOX_KSTALL=${HID_MBOX_KSTALL:-1}
HID_MBOX_MSTALL=${HID_MBOX_MSTALL:-1}
case "$BOARD_HID_MBOX" in 0|1) ;; *) echo "BOARD_HID_MBOX: 0 or 1, not $BOARD_HID_MBOX" >&2; exit 2 ;; esac
case "$HID_MBOX_TEST" in 0|1|2|3|4) ;; *) echo "HID_MBOX_TEST: 0, 1, 2, 3 or 4, not $HID_MBOX_TEST" >&2; exit 2 ;; esac
case "$HID_MBOX_SELFTEST" in 0|1) ;; *) echo "HID_MBOX_SELFTEST: 0 or 1, not $HID_MBOX_SELFTEST" >&2; exit 2 ;; esac
for v in HID_MBOX_KSTALL HID_MBOX_MSTALL; do
  m=60; if [ "$v" = HID_MBOX_KSTALL ] && [ "$GB7_KEYS" = 1 ]; then m=300; fi  # the console thread's polls
  if ! [[ "${!v}" =~ ^[1-9][0-9]{0,2}$ ]] || [ "${!v}" -gt $m ]; then
    echo "$v: 1 to $m, not ${!v}" >&2; exit 2
  fi
done
if [ "$BOARD_HID_MBOX" = 1 ]; then
  if [ "${1:-all}" != x64 ] || [ "${RAW_UNIT_START:-none}" != fnpkg ] || [ "$RAW_UNIT_LINES" != 1 ]; then
    echo "BOARD_HID_MBOX=1: x64 only (build.sh x64), with RAW_UNIT_START=fnpkg and RAW_UNIT_LINES=1" >&2; exit 2
  fi
elif [ "$HID_MBOX_TEST" != 0 ] || [ "$HID_MBOX_SELFTEST" != 0 ] || [ "$HID_MBOX_KSTALL" != 1 ] || [ "$HID_MBOX_MSTALL" != 1 ]; then
  echo "HID_MBOX_TEST, HID_MBOX_SELFTEST, HID_MBOX_KSTALL, HID_MBOX_MSTALL: only with BOARD_HID_MBOX=1" >&2; exit 2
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
# K-MSI (FNPKG_FUNCTION, LINE_STORM*, KMSI_*; documented above).
FNPKG_FUNCTION=${FNPKG_FUNCTION:-}
KMSI_FLAGS=()
if [ -n "$FNPKG_FUNCTION" ]; then
  if ! [[ "$FNPKG_FUNCTION" =~ ^([0-9a-fA-F]{2}):([01][0-9a-fA-F])\.([0-7])$ ]]; then
    echo "FNPKG_FUNCTION: bus:device.function in hex (as 00:03.0), not $FNPKG_FUNCTION" >&2; exit 2
  fi
  if [ "${RAW_UNIT_START:-}" != fnpkg ] || [ "$RTL_MSIX" = 1 ] || [ -n "$RTL_FUNCTION" ]; then
    echo "FNPKG_FUNCTION: only with RAW_UNIT_START=fnpkg and RTL_IRQ=msi, without RTL_FUNCTION" >&2; exit 2
  fi
  KMSI_FLAGS+=(-DKRAKEN_FNPKG_FUNCTION=1 "-DKRAKEN_FNPKG_FUNCTION_BUS=0x${BASH_REMATCH[1]}"
               "-DKRAKEN_FNPKG_FUNCTION_DEV=0x${BASH_REMATCH[2]}" "-DKRAKEN_FNPKG_FUNCTION_FN=${BASH_REMATCH[3]}")
fi
LINE_STORM_LIMIT=${LINE_STORM_LIMIT:-0}
LINE_STORM=${LINE_STORM:-report}
if ! [[ "$LINE_STORM_LIMIT" =~ ^[0-9]{1,6}$ ]]; then
  echo "LINE_STORM_LIMIT: a count (0: no storm bound), not $LINE_STORM_LIMIT" >&2; exit 2
fi
case "$LINE_STORM" in report|enforce) ;; *) echo "LINE_STORM: report or enforce, not $LINE_STORM" >&2; exit 2 ;; esac
if [ "$((10#$LINE_STORM_LIMIT))" != 0 ]; then
  if [ -z "$FNPKG_FUNCTION" ] || [ "$RAW_UNIT_LINES" != 1 ]; then
    echo "LINE_STORM_LIMIT: only with FNPKG_FUNCTION and RAW_UNIT_LINES=1" >&2; exit 2
  fi
  LINE_STORM_US=${LINE_STORM_US:-$(( 10#${TIMER_LINE_US:-0} != 0 ? 10#${TIMER_LINE_US:-0} : 1000 ))}
  if ! [[ "$LINE_STORM_US" =~ ^[0-9]{1,7}$ ]] || [ "$((10#$LINE_STORM_US))" = 0 ]; then
    echo "LINE_STORM_US: a window in microseconds, not $LINE_STORM_US" >&2; exit 2
  fi
  KMSI_FLAGS+=("-DKRAKEN_LINE_STORM_LIMIT=$((10#$LINE_STORM_LIMIT))" "-DKRAKEN_LINE_STORM_US=$((10#$LINE_STORM_US))"
               "-DKRAKEN_LINE_STORM_ENFORCE=$([ "$LINE_STORM" = enforce ] && echo 1 || echo 0)")
elif [ "$LINE_STORM" != report ] || [ -n "${LINE_STORM_US:-}" ]; then
  echo "LINE_STORM, LINE_STORM_US: only with LINE_STORM_LIMIT" >&2; exit 2
fi
KMSI_SELFTEST=${KMSI_SELFTEST:-0}
KMSI_END=${KMSI_END:-none}
KMSI_NEG=${KMSI_NEG:-none}
case "$KMSI_SELFTEST" in 0|1) ;; *) echo "KMSI_SELFTEST: 0 or 1, not $KMSI_SELFTEST" >&2; exit 2 ;; esac
case "$KMSI_END" in
  none) ;; rearm_race) KMSI_FLAGS+=(-DKRAKEN_KMSI_END=1) ;; bind_race) KMSI_FLAGS+=(-DKRAKEN_KMSI_END=2) ;;
  torn_rearm) KMSI_FLAGS+=(-DKRAKEN_KMSI_END=3) ;;
  *) echo "KMSI_END: none, rearm_race, bind_race or torn_rearm, not $KMSI_END" >&2; exit 2 ;;
esac
if [ "$KMSI_SELFTEST" = 1 ]; then
  if [ "$LINE_STORM" != enforce ] || [ "$((10#$LINE_STORM_LIMIT))" = 0 ] || [ "${DOMAINS_K6:-0}" != 1 ]; then
    echo "KMSI_SELFTEST=1: only with FNPKG_FUNCTION, LINE_STORM_LIMIT, LINE_STORM=enforce and DOMAINS_K6=1" >&2; exit 2
  fi
  KMSI_FLAGS+=(-DKRAKEN_KMSI_SELFTEST=1)
elif [ "$KMSI_END" != none ]; then
  echo "KMSI_END: only with KMSI_SELFTEST=1" >&2; exit 2
fi
case "$KMSI_NEG" in
  none) ;;
  no_msi_off|no_step2b) [ "${DOMAINS_K6:-0}" = 1 ] || { echo "KMSI_NEG=$KMSI_NEG: only with DOMAINS_K6=1" >&2; exit 2; } ;;
  no_mask|maskbit_only|allow_raise|count_wake|no_strip|rearm_no_torn|keep_closure)
    [ "$((10#$LINE_STORM_LIMIT))" != 0 ] || { echo "KMSI_NEG=$KMSI_NEG: only with LINE_STORM_LIMIT" >&2; exit 2; } ;;
  vendor_walk) [ -n "$FNPKG_FUNCTION" ] || { echo "KMSI_NEG=vendor_walk: only with FNPKG_FUNCTION" >&2; exit 2; } ;;
  *) echo "KMSI_NEG: none, no_msi_off, no_step2b, no_mask, maskbit_only, allow_raise, count_wake, no_strip, rearm_no_torn, keep_closure or vendor_walk, not $KMSI_NEG" >&2; exit 2 ;;
esac
[ "$KMSI_NEG" = none ] || KMSI_FLAGS+=("-DKRAKEN_KMSI_NEG_$(echo "$KMSI_NEG" | tr a-z A-Z)=1")
# Two functions: fnpkg2's second function, the pool split and the two-function
# self-test. Nothing of it reaches a build without fnpkg2 or D2_SELFTEST=1.
D2_SELFTEST=${D2_SELFTEST:-0}
case "$D2_SELFTEST" in 0|1) ;; *) echo "D2_SELFTEST: 0 or 1, not $D2_SELFTEST" >&2; exit 2 ;; esac
DEVMEM_SPLIT_A=${DEVMEM_SPLIT_A:-0}
if ! [[ "$DEVMEM_SPLIT_A" =~ ^[0-9]{1,4}$ ]]; then
  echo "DEVMEM_SPLIT_A: a count of 2 MiB units (0: half), not $DEVMEM_SPLIT_A" >&2; exit 2
fi
RTL_FUNCTION2=${RTL_FUNCTION2:-}
D2=0
D2_FLAGS=()
if [ "$RAW_UNIT_START" = fnpkg2 ] || [ "$D2_SELFTEST" = 1 ]; then
  D2=1
  D2_FLAGS=(-DKRAKEN_D2=1 "-DKRAKEN_D2_SELFTEST=$D2_SELFTEST" "-DKRAKEN_DEVMEM_SPLIT_A=$((10#$DEVMEM_SPLIT_A))")
fi
# D2_FORGE=1 (fnpkg2 with RTL_IRQ=msix only): the cross-domain interrupt forge before the unit
# runs (stub_x64.cc D2ForgeRun). Builds into .lake/efi/x64[...]-d2-d2forge/.
D2_FORGE=${D2_FORGE:-0}
case "$D2_FORGE" in 0|1) ;; *) echo "D2_FORGE: 0 or 1, not $D2_FORGE" >&2; exit 2 ;; esac
if [ "$D2_FORGE" = 1 ]; then
  if [ "$RAW_UNIT_START" != fnpkg2 ] || [ "${RTL_IRQ:-msi}" != msix ]; then
    echo "D2_FORGE=1: only with RAW_UNIT_START=fnpkg2 and RTL_IRQ=msix" >&2; exit 2
  fi
  D2_FLAGS+=(-DKRAKEN_D2_FORGE=1)
fi
if [ "$D2_SELFTEST" = 1 ] && [ "${DEVMEM_SELFTEST:-0}" != 1 ]; then
  echo "D2_SELFTEST=1: only with DEVMEM_SELFTEST=1" >&2; exit 2
fi
if [ "$DEVMEM_SPLIT_A" != 0 ] && [ "$D2" != 1 ]; then
  echo "DEVMEM_SPLIT_A: only with RAW_UNIT_START=fnpkg2 or D2_SELFTEST=1" >&2; exit 2
fi
if [ "$RAW_UNIT_START" = fnpkg2 ]; then
  if ! [[ "$RTL_FUNCTION2" =~ ^([0-9a-fA-F]{2}):([01][0-9a-fA-F])\.([0-7])$ ]]; then
    echo "RTL_FUNCTION2: required with RAW_UNIT_START=fnpkg2, bus:device.function in hex (as 02:00.0), not '$RTL_FUNCTION2'" >&2
    exit 2
  fi
  D2_FLAGS+=("-DKRAKEN_RTL_FUNCTION2_BUS=0x${BASH_REMATCH[1]}" "-DKRAKEN_RTL_FUNCTION2_DEV=0x${BASH_REMATCH[2]}"
             "-DKRAKEN_RTL_FUNCTION2_FN=${BASH_REMATCH[3]}")
  if [ "${RTL_FUNCTION,,}" = "${RTL_FUNCTION2,,}" ]; then
    echo "RTL_FUNCTION2: the same function as RTL_FUNCTION ($RTL_FUNCTION)" >&2; exit 2
  fi
elif [ -n "$RTL_FUNCTION2" ]; then
  echo "RTL_FUNCTION2: only with RAW_UNIT_START=fnpkg2" >&2; exit 2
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
# -nostdlib++: the tool uses the C library only (its header comment), so it
# builds whatever C++ standard library the host has, or none.
FONT_TOOL_CMD=("$HOSTCXX" -std=c++20 -O2 -Wall -Wextra -Werror -nostdlib++ -fno-exceptions -fno-rtti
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
         cflags=(-mno-red-zone -mgeneral-regs-only) ;;
    a64) target=aarch64-w64-windows-gnu; arch=aarch64; boot=BOOTAA64.EFI
         cflags=(-mgeneral-regs-only) ;;
    *) echo "unknown isa $1 (x64, a64, all, compdb)" >&2; exit 2 ;;
  esac
  if [ "$1" = x64 ]; then
    # The assembler's %gs offsets as it has them, read from their equ lines for static_asserts against
    # offsetof(Cpu, ...) and the rseq table's word offsets, in every image: entry.asm's RSEQ_* Cpu lines,
    # CPU_CURRENT, CPU_WAKE_REMOTE, CPU_WAKE_HEAD, CPU_HAND_REMOTE and the table entry's RSEQ_E_* words
    # (thread_x64.cc), ord_x64.asm's RSEQ_FB_ACT, and smp_ord_x64.asm's CPU_* lines (smp_ord_x64.h).
    # A name missing here leaves its macro undefined: no build.
    for v in $(awk 'BEGIN { n = split("RSEQ_FB_R RSEQ_FB_C RSEQ_FB_N RSEQ_FB_DUE RSEQ_FB_T RSEQ_FB_ACT RSEQ_FB_L RSEQ_REWINDS RSEQ_FB RSEQ_FB_OVERRUN RSEQ_FB_SKIPPED RSEQ_DRIVE_HITS CPU_CURRENT CPU_WAKE_REMOTE CPU_WAKE_HEAD CPU_HAND_REMOTE RSEQ_E_START RSEQ_E_COMMIT RSEQ_E_RESTART RSEQ_E_FAIL RSEQ_E_KIND RSEQ_KWIN RSEQ_K1 RSEQ_ENTRIES", a); for (i = 1; i <= n; i++) w[a[i]] = 1 }
                   $2 == "equ" && ($1 in w) && $3 ~ /^[0-9]+$/ { print "KRAKEN_ASM_" $1 "=" $3 }' "$ROOT/runtime/efi/stub/entry.asm") \
             $(awk '$1 == "RSEQ_FB_ACT" && $2 == "equ" && $3 ~ /^[0-9]+$/ { print "KRAKEN_ORD_RSEQ_FB_ACT=" $3 }' "$ROOT/runtime/efi/stub/ord_x64.asm") \
             $(awk 'BEGIN { n = split("CPU_INDEX CPU_LOCK_DEPTH CPU_WAKE_REMOTE CPU_WAKE_HEAD CPU_RESCHED CPU_WAKE_PUSHES CPU_ISR_TOP", a); for (i = 1; i <= n; i++) w[a[i]] = 1 }
                    $2 == "equ" && ($1 in w) && $3 ~ /^[0-9]+$/ { print "KRAKEN_SORD_" $1 "=" $3 }' "$ROOT/runtime/efi/stub/smp_ord_x64.asm"); do
      cflags+=("-D$v")
    done
  fi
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
  if [ "$1" = x64 ]; then
    srcs+=(x64_mmu runtime_x64 thread_x64 sched_eevdf stack_x64 pci_x64 dmar_x64 devmem_x64 board_check_x64 gctab_x64 rseq_load_x64 gcroots_x64 irq_x64 line_x64 page_alloc_x64 frame_alloc_x64 heap_x64 heap_budget_x64 zero_x64 mtrr_ram_x64)
    # DOMAINS=1 (x64; DOMAINS stage 1, K1: stub/domain_x64.h): the domain
    # record, the record space and the root domain (-dom). Without it no
    # flag and no source is added, so no object changes.
    # DOM_SELFTEST=1 (-domtest): the K1 self-test (encodings, refusals,
    # per-creator slab pages); 2 (-domtest2): its negative control (the
    # record-base check skipped: the interior-offset refusal must FAIL);
    # 3 (-domtest3): the boot self-test, then the K5 kill self-test in place
    # of the unit's main thread (stub/dom_kill_selftest_x64.cc; its k1 step
    # needs an AP). K5_NEG=no_reap_pick (-k5neg1) and no_recheck (-k5neg2),
    # with DOM_SELFTEST=3: its negative controls (KRAKEN_K5_NEG).
    # K5_HANDOFF=on (-k5handoff1), with DOM_SELFTEST=3: step 3 hands the
    # parked victim to its home (DomHandOffVictim); no_handoff (-k5handoff2)
    # and reap_off_home (-k5handoff3): its negative controls (KRAKEN_K5_HANDOFF).
    # K7B=on (-k7b1), with DOM_SELFTEST=3: step 3 runs one K7B cycle (the TCB
    # walk finds the victims and hands them off; stub/dom_k7b_x64.cc, plus
    # domgc_x64); reaped (-k7b2) and handoff_killed (-k7b9): a victim reaped
    # before its hand-off; skip_t2, skip_killed, phase1_victims, no_handoff,
    # short_walk, handoff_live, nested (-k7b3..8, -k7b10): its negative
    # controls (KRAKEN_K7B); cap1 (-k7b11): one victim remembered, the
    # others overflow (an error; their names still taken, no hand-off).
    # Refused with DOM_RECLAIM, DEVMEM_SELFTEST, K5_HANDOFF.
    # 4 (-domtest4): the K4 allocation self-test in place of the unit's
    # main thread (stub/dom_alloc_selftest_x64.cc); K4_NEG=no_room_test
    # (-k4neg1) and pool_charge (-k4neg2), with it: its negative controls
    # (KRAKEN_K4_NEG).
    # 5 (-domtest5): the boot self-test, then the K10a handle-routine
    # self-test in place of the unit's main thread
    # (stub/dom_k10_selftest_x64.cc). DOM_NEG=handle_no_bit3 (-domneg1),
    # spawn_home_self (-domneg2) and guard_no_target (-domneg3), with
    # DOM_SELFTEST=5: its negative controls
    # (KRAKEN_DOM_NEG). The K10 routines (stub/dom_k10_x64.cc) are in every
    # DOMAINS image.
    if [ "$DOMAINS" = 1 ]; then
      d=$d-dom; if [ "$HANDLE_NEG_N" != 0 ]; then d=$d-hneg$HANDLE_NEG_N; cflags+=("-DKRAKEN_HANDLE_NEG=$HANDLE_NEG_N"); fi
      srcs+=(domain_x64 dom_alloc_x64 dom_k10_x64 dom_unit_x64 kabi_nodom_x64)  # dom_unit_x64: the loader's .scc_dom carrier (trusted); kabi_nodom_x64: a non-domain unit's fault entries (trusted)
      srcs+=(heal_x64)  # slot 38's heal leaf (trusted); its stack and call checks follow the compile
      cflags+=(-DKRAKEN_DOMAINS=1)
      if [ "$DOM_WAIT_NEG_N" != 0 ]; then
        d=$d-dwneg$DOM_WAIT_NEG_N; cflags+=("-DKRAKEN_DOM_WAIT_NEG=$DOM_WAIT_NEG_N")
      fi
      if [ "$DOM_SIDE_TEST" = 1 ]; then d=$d-sidetest; cflags+=(-DKRAKEN_DOM_SIDE_TEST=1); fi
      if [ "$DOM_ALLOC_AUDIT" = 1 ]; then d=$d-domaudit; cflags+=(-DKRAKEN_DOM_ALLOC_AUDIT=1); fi
      if [ "$ALLOC_LIM_NEG" = tams_raw ]; then d=$d-limneg; cflags+=(-DKRAKEN_ALLOC_LIM_NEG=1); fi
      if [ "$ALLOC_LIM_NEG" = run_raw ]; then d=$d-limnegr; cflags+=(-DKRAKEN_ALLOC_LIM_NEG=2); fi
      if [ "$DOM_AUDIT_NEG" = abandon_uncounted ]; then d=$d-danegab; cflags+=(-DKRAKEN_DOM_AUDIT_NEG=1); fi
      if [ "$DOM_AUDIT_NEG" = unrecorded_uncounted ]; then d=$d-danegun; cflags+=(-DKRAKEN_DOM_AUDIT_NEG=2); fi
      if [ "$DOM_SELFTEST" != 0 ]; then
        case "$DOM_SELFTEST" in 2) d=$d-domtest2 ;; 3) d=$d-domtest3 ;; 4) d=$d-domtest4 ;; 5) d=$d-domtest5 ;; 6) d=$d-domtest6 ;; 7) d=$d-domtest7 ;; *) d=$d-domtest ;; esac
        cflags+=("-DKRAKEN_DOM_SELFTEST=$DOM_SELFTEST")
        # 6 (-domtest6): the boot self-test, then the K7a marker-core self-test over C-built
        # heaps (stub/domgc_x64.cc, stub/dom_gc_selftest_x64.cc); FR_NEG=heal_before_dead_test
        # (-frneg): its negative control (a dead pair's target followed before the name test).
        # PAIR_NEG=name_unchecked (-pairneg): the negative control for the pair read (the refusal of
        # a pair whose name changed between the classifying read and the 16-byte load left out).
        if [ "$DOM_SELFTEST" = 6 ]; then
          srcs+=(domgc_x64 dom_gc_selftest_x64)
          if [ "$PAIR_NEG" != none ]; then
            d=$d-pairneg
            cflags+=(-DKRAKEN_PAIR_NEG=1)
          fi
          if [ "$FR_NEG" != none ]; then
            d=$d-frneg
            cflags+=(-DKRAKEN_FR_NEG=1)
          fi
          # K7_NEG=no_home_edge (-k7neg1): a thread root no longer keeps its HOME record alive;
          # no_victim_edge (-k7neg2): a record-only root takes no edge; victim_words (-k7neg3): a
          # victim root traces the victim's stack words; victims_in_phase1 (-k7neg4): nothing is
          # listed as held only by victims; early_record_only (-k7neg5): a record-only root is
          # taken before the second phase; late_ordinary (-k7neg6): an ordinary root is taken in it
          if [ "$K7_NEG_N" != 0 ]; then
            d=$d-k7neg$K7_NEG_N
            cflags+=("-DKRAKEN_K7_NEG=$K7_NEG_N")
          fi
        fi
        # 7 (-domtest7): the boot self-test, then the heal self-test in place of the unit's
        # main thread (stub/heal_selftest_x64.cc); HEAL_FAULT=n (-healfault<n>), HEAL_NEG (-healneg1).
        if [ "$DOM_SELFTEST" = 7 ]; then
          srcs+=(heal_selftest_x64)
          if [ "$HEAL_MARK_DOM7" = 1 ]; then
            srcs+=(heal_mark_x64)  # the heal's mark mode (trusted; heal_mark_x64.h): the mark checks run on it
            cflags+=(-DKRAKEN_HEAL_MARK=1)
          fi
          if [ -n "$HEAL_FAULT" ]; then
            d=$d-healfault$HEAL_FAULT
            cflags+=("-DKRAKEN_HEAL_FAULT=$HEAL_FAULT")
          fi
          if [ "$HEAL_NEG_N" != 0 ]; then
            d=$d-healneg$HEAL_NEG_N
            cflags+=("-DKRAKEN_HEAL_NEG=$HEAL_NEG_N")
          fi
          if [ "$HEAL_NEG_N" = 5 ]; then cflags+=(-DKRAKEN_HEAL_NEG_PROTO=1); fi
          if [ "$HEAL_T20" = 1 ]; then
            d=$d-healt20
            cflags+=(-DKRAKEN_HEAL_T20=1)
          fi
          if [ "$HEAL_TIMING" = 1 ]; then
            d=$d-healtime
            cflags+=(-DKRAKEN_HEAL_TIMING=1)
          fi
          if [ "$HEAL_T24" = 1 ]; then
            d=$d-healt24
            cflags+=(-DKRAKEN_HEAL_T24=1)
          fi
        fi
        if [ "$DOM_SELFTEST" = 3 ]; then
          srcs+=(dom_kill_selftest_x64)
          if [ "$K5_HANDOFF_N" != 0 ]; then
            d=$d-k5handoff$K5_HANDOFF_N
            cflags+=("-DKRAKEN_K5_HANDOFF=$K5_HANDOFF_N")
          fi
          if [ "$K7B_N" != 0 ]; then
            d=$d-k7b$K7B_N
            cflags+=("-DKRAKEN_K7B=$K7B_N")
            srcs+=(domgc_x64 dom_k7b_x64)
          fi
          if [ "$K5_NEG_N" != 0 ]; then
            d=$d-k5neg$K5_NEG_N
            cflags+=("-DKRAKEN_K5_NEG=$K5_NEG_N")
          fi
          if [ "$GLIVE_ROW_N" != 0 ]; then
            d=$d-glive$GLIVE_ROW_N
            cflags+=("-DKRAKEN_GLIVE_ROW=$GLIVE_ROW_N")
            # GLIVE_ROW=w: GLIVE_W_SLOTS=N threads spawned before the walk is timed (default 960; -wN)
            if [ "$GLIVE_ROW_N" = 5 ] && [ -n "${GLIVE_W_SLOTS:-}" ]; then
              case "$GLIVE_W_SLOTS" in *[!0-9]*|'') echo "GLIVE_W_SLOTS: a number" >&2; exit 2 ;; esac
              d=$d-w$GLIVE_W_SLOTS; cflags+=("-DKRAKEN_GLIVE_W_SLOTS=$GLIVE_W_SLOTS")
            fi
          fi
          if [ "$GLIVE_NEG_N" != 0 ]; then
            d=$d-gliveneg$GLIVE_NEG_N
            cflags+=("-DKRAKEN_GLIVE_NEG=$GLIVE_NEG_N")
          fi
          # DOM_NEG=kill_no_kick, kill_halts, kill_no_retest (-domneg8..10): the
          # remote kill's negative controls, with its kick cases. keep_rec (-domneg11):
          # the allowance round leaves each CPU's record named (dom_alloc_x64.cc), so a
          # killed domain stays a root; refill_no_recheck (-domneg12): a refill admits
          # to a domain killed after its charge domain was read.
          if [ "$DOM_NEG_N" != 0 ]; then
            d=$d-domneg$DOM_NEG_N
            cflags+=("-DKRAKEN_DOM_NEG=$DOM_NEG_N")
          fi
        fi
        if [ "$DOM_SELFTEST" = 4 ]; then
          srcs+=(dom_alloc_selftest_x64)
          if [ "$K4_NEG_N" != 0 ]; then
            d=$d-k4neg$K4_NEG_N
            cflags+=("-DKRAKEN_K4_NEG=$K4_NEG_N")
          fi
          if [ "$K4_SLAB_STRICT" = 1 ]; then
            d=$d-k4strict
            cflags+=("-DKRAKEN_K4_SLAB_STRICT=1")
          fi
          if [ "$K7BR_PROBE" = 1 ]; then
            d=$d-k7brp
            cflags+=("-DKRAKEN_K7BR_PROBE=1")
            cflags+=(-DKRAKEN_STACK_TIER2_TEST=1)  # stack_x64.cc's tier-2 driver
          fi
        fi
        if [ "$DOM_SELFTEST" = 5 ]; then
          srcs+=(dom_k10_selftest_x64)
          if [ "$DOM_NEG_N" != 0 ]; then
            d=$d-domneg$DOM_NEG_N
            cflags+=("-DKRAKEN_DOM_NEG=$DOM_NEG_N")
          fi
          if [ -n "$K10_SLOT_FAULT" ]; then
            d=$d-slotfault$K10_SLOT_FAULT
            cflags+=("-DKRAKEN_K10_SLOT_FAULT=$K10_SLOT_FAULT")
          fi
        fi
      fi
    fi
    if [ "$GC_VERIFY" != 0 ]; then
      srcs+=(gcmark_x64)
    fi
    if [ "$GC_VERIFY" != 0 ] || [ "$MARKER" = 1 ] || [ "${HEAL_MARK_DOM7:-0}" = 1 ] || [ "$LOS" = 1 ]; then
      srcs+=(sidemap_x64)  # the collector's side maps from frames (sidemap_x64.h; its KRAKEN_SIDEMAP condition)
    fi
    if [ "$BOARD_GFX_READOUT" = 1 ]; then
      d=$d-gfxro
      srcs+=(gfx_readout_x64)
      cflags+=(-DKRAKEN_BOARD_GFX_READOUT=1 "-DKRAKEN_GFXRO_HOLD_S=$GFXRO_HOLD_S" "-DKRAKEN_GFXRO_CYCLES=$GFXRO_CYCLES")
    elif [ "$BOARD_GFX_READOUT" = 2 ] || [ "$BOARD_GFX_READOUT" = 3 ]; then
      d=$d-gfxfw${BOARD_GFX_READOUT#2}  # -gfxfw, -gfxfw3
      srcs+=(gfx_fwpage_x64)
      cflags+=("-DKRAKEN_BOARD_GFX_READOUT=$BOARD_GFX_READOUT" "-DKRAKEN_GFXRO_HOLD_S=$GFXRO_HOLD_S" "-DKRAKEN_GFXRO_CYCLES=$GFXRO_CYCLES")
    fi
    if [ "$BOARD_HID_MBOX" = 1 ]; then
      d=$d-hidmbox
      if [ "$HID_MBOX_TEST" != 0 ]; then d=$d-mt$HID_MBOX_TEST; fi
      if [ "$HID_MBOX_SELFTEST" = 1 ]; then d=$d-mst; fi
      if [ "$HID_MBOX_KSTALL" != 1 ]; then d=$d-ks$HID_MBOX_KSTALL; fi
      if [ "$HID_MBOX_MSTALL" != 1 ]; then d=$d-ms$HID_MBOX_MSTALL; fi
      srcs+=(hid_mbox_x64)
      cflags+=(-DKRAKEN_BOARD_HID_MBOX=1 "-DKRAKEN_HID_MBOX_TEST=$HID_MBOX_TEST"
               "-DKRAKEN_HID_MBOX_SELFTEST=$HID_MBOX_SELFTEST" "-DKRAKEN_HID_MBOX_KSTALL=$HID_MBOX_KSTALL"
               "-DKRAKEN_HID_MBOX_MSTALL=$HID_MBOX_MSTALL")
    fi
    if [ "$BOARD_GFX_FLIP" = 1 ]; then
      d=$d-gfxflip
      if [ "$GB2_TEST" != 0 ]; then d=$d-t$GB2_TEST; fi
      if [ "$GB_FORCE_DSM" = 1 ]; then d=$d-fdsm; cflags+=(-DKRAKEN_GB_FORCE_DSM=1); fi
      srcs+=(gfx_flip_x64)
      cflags+=(-DKRAKEN_BOARD_GFX_FLIP=1 "-DKRAKEN_GB2_TEST=$GB2_TEST")
      if [ -n "$BOARD_P2P_TARGETS" ]; then cflags+=("-DKRAKEN_P2P_TARGETS=$BOARD_P2P_TARGETS"); fi
      if [ "$BOARD_GFX_GUC" = 1 ]; then
        d=$d-guc
        if [ "$GB5_TEST" != 0 ]; then d=$d-t$GB5_TEST; fi
        if [ "$GB5_CT_DROP" != 0 ]; then d=$d-ctdrop$GB5_CT_DROP; fi
        cflags+=(-DKRAKEN_BOARD_GFX_GUC=1 "-DKRAKEN_GB5_TEST=$GB5_TEST" "-DKRAKEN_GB5_CT_DROP=$GB5_CT_DROP" "-DKRAKEN_GUC_BYTES=$BOARD_GFX_GUC_BYTES"
                 "-DKRAKEN_GUC_SHA256=$(printf '%s' "$BOARD_GFX_GUC_SHA256" | sed 's/../0x&,/g; s/,$//')")
        if [ "$BOARD_GFX_RCS" = 1 ]; then
          d=$d-rcs
          if [ "$GB6_TEST" != 0 ]; then d=$d-t$GB6_TEST; fi
          cflags+=(-DKRAKEN_BOARD_GFX_RCS=1 "-DKRAKEN_GB6_TEST=$GB6_TEST")
        fi
        if [ "$BOARD_GFX_WIN" != 0 ]; then
          d=$d-win; if [ "$BOARD_GFX_WIN" = 2 ]; then d=$d-con; fi
          if [ "$GB7_KEYS" = 1 ]; then d=$d-keys; cflags+=(-DKRAKEN_GB7_KEYS=1); fi
          if [ "$BOARD_GFX_WIN" = 3 ]; then d=$d-cube; fi
          if [ "$GB7T_RCS_ONESHOT" = 1 ]; then d=$d-oneshot; cflags+=(-DKRAKEN_GB7T_RCS_ONESHOT=1); fi
          if [ "$GB7_STATS" = 1 ]; then d=$d-stats; cflags+=(-DKRAKEN_GB7_STATS=1); fi
          if [ "$GB7_HOLIDAY" = 1 ]; then d=$d-holiday; cflags+=(-DKRAKEN_GB7_HOLIDAY=1); fi
          if [ "$GB7_TEST" != 0 ]; then d=$d-t$GB7_TEST; fi
          if [ "$GB7_SHORT" != 0 ]; then d=$d-short; fi
          cflags+=("-DKRAKEN_BOARD_GFX_WIN=$BOARD_GFX_WIN" "-DKRAKEN_GB7_TEST=$GB7_TEST" "-DKRAKEN_GB7_SHORT=$GB7_SHORT")
        fi
      elif [ "$BOARD_GFX_CURSOR" = 1 ]; then
        d=$d-cursor
        if [ "$GB3_TEST" != 0 ]; then d=$d-t$GB3_TEST; fi
        if [ "$BOARD_GFX_CURSOR_SRC" != 0 ]; then d=$d-src$BOARD_GFX_CURSOR_SRC; fi
        cflags+=(-DKRAKEN_BOARD_GFX_CURSOR=1 "-DKRAKEN_GB3_TEST=$GB3_TEST" "-DKRAKEN_GB3_TUNING=$BOARD_GFX_CURSOR_WM"
                 "-DKRAKEN_GB3_SRC=$BOARD_GFX_CURSOR_SRC")
      fi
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
    if [ "$DMAR_NEG" = no_eim ]; then d=$d-dmarneg-no_eim; cflags+=("-DKRAKEN_DMAR_NEG=3"); fi
    if [ "$IR_SELFTEST" = 1 ] || [ "$IR_SELFTEST" = 3 ]; then
      if [ "$IR_SELFTEST" = 1 ]; then d=$d-irremap; else d=$d-irblock; fi
      if [ "${IR_TO_AP:-0}" = 1 ] && [ "$IR_SELFTEST" = 1 ]; then d=$d-irap; cflags+=("-DKRAKEN_IR_TO_AP=1"); fi
      if [ "${IR_TO_AP_NEG:-}" = keep_dst ] && [ "${IR_TO_AP:-0}" = 1 ]; then d=$d-irapneg; cflags+=("-DKRAKEN_IR_RETARGET_NEG=1"); fi
      if [ "$IR_LINE_MOVE" = 1 ]; then d=$d-irlmove; cflags+=("-DKRAKEN_IR_LINE_MOVE=1"); fi
      if [ "$IR_LINE_MOVE_NEG" = free_before_drain ]; then d=$d-irlmoveneg; cflags+=("-DKRAKEN_IR_LINE_MOVE_NEG=1"); fi
      if [ "$IR_LINE_TORN" = 1 ]; then d=$d-irltorn; cflags+=("-DKRAKEN_IR_LINE_TORN=1"); fi
      if [ "$IR_LINE_TORN" = keep_vector ]; then d=$d-irltorn-irltornneg; cflags+=("-DKRAKEN_IR_LINE_TORN=2"); fi
      if [ "$IR_TABLE_TEST" = 1 ]; then d=$d-irtable; cflags+=("-DKRAKEN_IR_TABLE_TEST=1"); fi
      if [ "$IR_TABLE_TEST" = 2 ]; then d=$d-irtable-irtbig; cflags+=("-DKRAKEN_IR_TABLE_TEST=2"); fi
      case "$IR_TABLE_NEG" in
        no_reuse) d=$d-irtableneg-no_reuse; cflags+=("-DKRAKEN_IR_TABLE_NEG=1") ;;
        halt) d=$d-irtableneg-halt; cflags+=("-DKRAKEN_IR_TABLE_NEG=2") ;;
        no_sid) d=$d-irtableneg-no_sid; cflags+=("-DKRAKEN_IR_TABLE_NEG=3") ;;
      esac
      srcs+=(ir_selftest_x64)
      case "$DMAR_NEG" in
        ir_other) d=$d-dmarneg-ir_other; cflags+=("-DKRAKEN_DMAR_NEG=1") ;;
        other_unit) d=$d-dmarneg-other_unit; cflags+=("-DKRAKEN_DMAR_NEG=2") ;;
      esac
    elif [ "$IR_SELFTEST" = 2 ]; then
      if [ "$RAW_UNIT_START" != rtl8168 ] && [ -z "$FNPKG_FUNCTION" ]; then
        echo "IR_SELFTEST=2: only with RAW_UNIT_START=rtl8168, or fnpkg with FNPKG_FUNCTION" >&2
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
    if [ "$DMAR_FW_QI_TEST" != 0 ]; then
      d=$d-fwqi$DMAR_FW_QI_TEST
      cflags+=("-DKRAKEN_DMAR_FW_QI_TEST=$DMAR_FW_QI_TEST")
    fi
    cflags+=("-DKRAKEN_DMAR_RMRR_PROBE=$DMAR_RMRR_PROBE")
    cflags+=("-DKRAKEN_DMAR_PROBE_RESET=$DMAR_PROBE_RESET")
    cflags+=("-DKRAKEN_DMAR_ALL_UNITS=$DMAR_ALL_UNITS")
    cflags+=("-DKRAKEN_DMAR_RMRR_WRITABLE=$DMAR_RMRR_WRITABLE")
    if [ "$LINE_SELFTEST" != 0 ]; then
      d=$d-line$LINE_SELFTEST
      srcs+=(line_selftest_x64)
      if [ "$LINE_CAP_TEST" = 1 ]; then srcs+=(line_cap_selftest_x64); fi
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
    # The unpark/spawn checks (KRAKEN_UNIT_CHECKS): only in the images that try them.
    if [ "$UNPARK_SELFTEST" != 0 ]; then cflags+=(-DKRAKEN_UNIT_CHECKS=1); fi
    if [ "$HEDGE_SELFTEST" != 0 ]; then cflags+=(-DKRAKEN_UNIT_CHECKS=1); fi
    if [ "$HEDGE_SELFTEST" != 0 ]; then
      if [ "$THREAD_SELFTEST" -ge 2 ] || [ "$TIMER_SELFTEST" != 0 ] || [ "$LINE_SELFTEST" != 0 ] ||
         [ "$ALARM_SELFTEST" != 0 ] || [ "$DOM_SELFTEST" != 0 ] || [ "$KABI_COLOUR_SELFTEST" != 0 ] ||
         [ "$HEAL_SELFTEST" != 0 ] || [ "$UNPARK_SELFTEST" != 0 ]; then
        echo "HEDGE_SELFTEST: its own main thread, not with another self-test's" >&2; exit 2
      fi
      d=$d-hedgetest$HEDGE_SELFTEST
      cflags+=("-DKRAKEN_HEDGE_SELFTEST=$HEDGE_SELFTEST")
      srcs+=(hedge_selftest_x64)
    fi
    if [ "$UNPARK_SELFTEST" != 0 ]; then
      d=$d-unpark$UNPARK_SELFTEST
    fi
    cflags+=("-DKRAKEN_UNPARK_SELFTEST=$UNPARK_SELFTEST")
    if [ "$ALLOC_SELFTEST" = 1 ]; then
      if [ "$DOMAINS" = 1 ] || [ "$GC_VERIFY" != 0 ]; then
        echo "ALLOC_SELFTEST=1: not with DOMAINS=1 or GC_VERIFY" >&2; exit 2
      fi
      d=$d-alloctest
      cflags+=(-DKRAKEN_ALLOC_SELFTEST=1)
      srcs+=(alloc_selftest_x64)
    fi
    if [ "$ALLOC_PLACE_COUNT" = 1 ]; then
      [ "$PHASE_HS" = 1 ] || { echo "ALLOC_PLACE_COUNT=1: only with PHASE_HS=1 (PhaseReport prints the counts)" >&2; exit 2; }
      d=$d-apc
      cflags+=(-DKRAKEN_ALLOC_PLACE_COUNT=1)
    fi
    if [ "$DOM_PUB_SELFTEST" = 1 ]; then
      d=$d-dompubtest
      cflags+=(-DKRAKEN_DOM_PUB_SELFTEST=1 -DKRAKEN_STACK_TIER2_TEST=1)  # its held row moves threads onto tier-2
      srcs+=(dom_pub_selftest_x64)
    fi
    if [ "$LINE_REC_TEST" = 1 ]; then
      d=$d-linerectest
      cflags+=(-DKRAKEN_LINE_REC_TEST=1)
    fi
    if [ "$LINE_HEAL_TEST" = 1 ]; then
      d=$d-lineheal
      cflags+=(-DKRAKEN_LINE_HEAL_TEST=1)
    fi
    if [ "$STACKB_TEST" = 1 ]; then
      d=$d-stackbtest
      cflags+=(-DKRAKEN_STACKB_TEST=1)
    elif [ "$STACKB_TEST" != 0 ]; then  # SBM (2) and SBS (3): every STACKB_TEST hook, plus their own rows
      d=$d-stackbtest$STACKB_TEST
      cflags+=("-DKRAKEN_STACKB_TEST=$STACKB_TEST")
    fi
    if [ "$STACKB_NEG_N" != 0 ]; then
      d=$d-stackbneg$STACKB_NEG_N
      cflags+=("-DKRAKEN_STACKB_NEG=$STACKB_NEG_N")
    fi
    if [ "$LINE_HEAL_CHAIN_NEG" = 1 ]; then
      d=$d-lhchainneg
      cflags+=(-DKRAKEN_LINE_HEAL_CHAIN_NEG=1)
    fi
    if [ "$STACKB_HOLD" = 1 ]; then
      d=$d-sbhold
      cflags+=("-DKRAKEN_STACKB_HOLD=1")
    fi
    if [ "$DOM_PUB_NEG_N" != 0 ]; then
      d=$d-dompubneg-$DOM_PUB_NEG
      cflags+=("-DKRAKEN_DOM_PUB_NEG=$DOM_PUB_NEG_N")
    fi
    if [ "$DOM_RETURN_TEST" = 1 ]; then
      d=$d-domrettest
      cflags+=(-DKRAKEN_DOM_RETURN_TEST=1 -DKRAKEN_STACK_TIER2_TEST=1)  # its threaded row moves a thread onto tier-2
      srcs+=(dom_return_selftest_x64)
    fi
    if [ "$DOM_RETURN_NEG_N" != 0 ]; then
      d=$d-domretneg-$DOM_RETURN_NEG
      cflags+=("-DKRAKEN_DOM_RETURN_NEG=$DOM_RETURN_NEG_N")
    fi
    if [ "$DOM_FREE" = 1 ]; then
      d=$d-domfree
      cflags+=(-DKRAKEN_DOM_FREE=1)
    fi
    if [ "$DOM_FREE_NEG_N" != 0 ]; then
      d=$d-domfreeneg-$DOM_FREE_NEG
      cflags+=("-DKRAKEN_DOM_FREE_NEG=$DOM_FREE_NEG_N")
    fi
    if [ "$DOM_FREE_VETO" = 1 ]; then
      d=$d-domfreeveto
      cflags+=(-DKRAKEN_DOM_FREE_VETO=1)
      srcs+=(dom_free_veto_x64)
    fi
    if [ "$DOM_FREE_TEST" = 1 ]; then
      d=$d-domfreetest
      cflags+=(-DKRAKEN_DOM_FREE_TEST=1)
      srcs+=(dom_free_selftest_x64)
    fi
    if [ "$LINE_STOP_TEST" != 0 ]; then
      d=$d-linestop$LINE_STOP_TEST
      cflags+=("-DKRAKEN_LINE_STOP_TEST=$LINE_STOP_TEST")
    fi
    if [ "$LINE_ENV_SELFTEST" = 1 ]; then
      d=$d-lenvtest
      cflags+=(-DKRAKEN_LINE_ENV_SELFTEST=1)
      srcs+=(line_env_selftest_x64)
    fi
    if [ "$LINE_XCHG_DRILL" != 0 ]; then d=$d-lxd$LINE_XCHG_DRILL; cflags+=("-DKRAKEN_LINE_XCHG_DRILL=$LINE_XCHG_DRILL"); fi
    if [ "$LINE_HEAL_DRILL" != 0 ]; then d=$d-lhd$LINE_HEAL_DRILL; cflags+=("-DKRAKEN_LINE_HEAL_DRILL=$LINE_HEAL_DRILL"); fi
    if [ "$LINE_ENV_L" = 1 ]; then d=$d-lenvl; cflags+=(-DKRAKEN_LINE_ENV_L=1); fi
    if [ "$LINE_ENV_NEG_N" != 0 ]; then d=$d-lenvneg$LINE_ENV_NEG_N; cflags+=("-DKRAKEN_LINE_ENV_NEG=$LINE_ENV_NEG_N"); fi
    if [ "$END_HOLD_TEST" != 0 ]; then
      d=$d-endhold$END_HOLD_TEST
      cflags+=("-DKRAKEN_END_HOLD_TEST=$END_HOLD_TEST")
    fi
    if [ "$PAGE_SELFTEST" = 1 ]; then
      d=$d-pagetest
    elif [ "$PAGE_SELFTEST" = 2 ]; then
      d=$d-pagetest2
    elif [ "$PAGE_SELFTEST" = 3 ]; then
      d=$d-pagetest3
    fi
    cflags+=("-DKRAKEN_PAGE_SELFTEST=$PAGE_SELFTEST")
    if [ "$FRAME_SELFTEST" = 1 ]; then
      d=$d-frametest
    elif [ "$FRAME_SELFTEST" = 2 ]; then
      d=$d-frametest2
    elif [ "$FRAME_SELFTEST" = 3 ]; then
      d=$d-frametest3
    fi
    cflags+=("-DKRAKEN_FRAME_SELFTEST=$FRAME_SELFTEST")
    if [ "$LOS" = 1 ]; then d=$d-los; srcs+=(los_zero_x64); cflags+=(-DKRAKEN_LOS=1); fi  # the large-object space (heap_x64.h) and its zeroer
    if [ "$LOS_SELFTEST" = 1 ]; then d=$d-lostest; srcs+=(los_selftest_x64); cflags+=(-DKRAKEN_LOS_SELFTEST=1); fi
    if [ "$LOS_PARK_TEST" = 1 ]; then d=$d-losparktest; cflags+=(-DKRAKEN_LOS_PARK_TEST=1); fi  # the large-object wait's test form
    if [ "$LOS_NEG" != none ]; then d=$d-losneg-$LOS_NEG; cflags+=("-DKRAKEN_LOS_NEG_$LOS_NEG=1"); fi
    if [ "$R30_NEG" != none ]; then d=$d-r30neg-$R30_NEG; cflags+=("-DKRAKEN_R30_NEG_$R30_NEG=1"); fi
    if [ "$HEAP_SELFTEST" = 1 ]; then
      d=$d-heaptest; srcs+=(heap_selftest_x64); cflags+=(-DKRAKEN_HEAP_SELFTEST=1)
      if [ "$HEAP_NEG" != none ]; then d=$d-heapneg-$HEAP_NEG; cflags+=("-DKRAKEN_HEAP_NEG_$HEAP_NEG=1"); fi
      if [ -n "$HEAP_BUDGET_ROUNDS" ]; then d=$d-hbr$HEAP_BUDGET_ROUNDS; cflags+=("-DKRAKEN_HEAP_BUDGET_ROUNDS=$HEAP_BUDGET_ROUNDS"); fi
      if [ "$HEAP_BUDGET_MIX" = 1 ]; then d=$d-hbmix; cflags+=(-DKRAKEN_HEAP_BUDGET_MIX=1); fi
      if [ "$HEAP_RUN_STORM" = 1 ]; then d=$d-hrs; cflags+=(-DKRAKEN_HEAP_RUN_STORM=1); fi
      if [ "$HEAP_RELEASE_WAIT" = 1 ]; then d=$d-hrw; cflags+=(-DKRAKEN_HEAP_RELEASE_WAIT=1); fi
      if [ "$HEAP_TAKE_WAIT" = 1 ]; then d=$d-htw; cflags+=(-DKRAKEN_HEAP_TAKE_WAIT=1); fi
      if [ "$HEAP_SAME_HINT" = 1 ]; then d=$d-hsh; cflags+=(-DKRAKEN_HEAP_SAME_HINT=1); fi
      case "$HEAP_MAXRUN" in 1) d=$d-hmr ;; 2) d=$d-hmf ;; esac
      if [ "$HEAP_MAXRUN" != 0 ]; then cflags+=(-DKRAKEN_HEAP_MAXRUN="$HEAP_MAXRUN"); fi
      if [ "$HEAP_RELEASE_SELFTEST" = 1 ]; then d=$d-hrel; cflags+=(-DKRAKEN_HEAP_RELEASE=1); fi
      if [ "$HEAP_DIRTY_CHECK" = 1 ]; then d=$d-hdz; cflags+=(-DKRAKEN_HEAP_DIRTY_CHECK=1); fi
      if [ "$HEAP_RACE" = 1 ]; then d=$d-hrace; cflags+=(-DKRAKEN_HEAP_RACE=1); fi
    fi
    if [ "$BLOCK_KB" != 256 ]; then d=$d-bk$BLOCK_KB; fi  # qemu_smoke --block-kb N
    if [ "$R37_NEG" = forged_owner ]; then
      d=$d-r37neg
      cflags+=(-DKRAKEN_R37_NEG=1)
    fi
    if [ "$DOMAINS_K6" = 1 ]; then
      d=$d-k6
      cflags+=(-DKRAKEN_DOMAINS_K6=1)
      if [ "$K6_NEG" != none ]; then
        d=$d-k6neg-$K6_NEG
        cflags+=("-DKRAKEN_K6_NEG_$(echo "$K6_NEG" | tr a-z A-Z)=1")
      fi
      case "$K6_END" in
        stale_leaf) cflags+=(-DKRAKEN_K6_END=1) ;;
        stale_full) cflags+=(-DKRAKEN_K6_END=2) ;;
        wrap_stale) cflags+=(-DKRAKEN_K6_END=3) ;;
        foreign_owner) cflags+=(-DKRAKEN_K6_END=4) ;;
        line_foreign) cflags+=(-DKRAKEN_K6_END=5) ;;
        torn_alive) cflags+=(-DKRAKEN_K6_END=6) ;;
        commit_ln) cflags+=(-DKRAKEN_K6_END=7) ;;
        commit_create) cflags+=(-DKRAKEN_K6_END=8) ;;
        quarantine) cflags+=(-DKRAKEN_K6_END=15) ;;
        lend_passed) cflags+=(-DKRAKEN_K6_END=9) ;;
        lend_returned) cflags+=(-DKRAKEN_K6_END=10) ;;
        tb_held) cflags+=(-DKRAKEN_K6_END=11) ;;
        qd_tb22) cflags+=(-DKRAKEN_K6_END=12) ;;
        qd_ln19) cflags+=(-DKRAKEN_K6_END=13) ;;
        qd_tbv_enf) cflags+=(-DKRAKEN_K6_END=14) ;;
      esac
      if [ "$K6_PROD_RETURN" = 1 ]; then
        d=$d-k6prodret
        cflags+=(-DKRAKEN_K6_PROD_RETURN=1)
      fi
      if [ "$LEAF_RACE_TEST" = 1 ]; then
        d=$d-leafrace
        cflags+=(-DKRAKEN_LEAF_RACE_TEST=1)
        srcs+=(leafrace_selftest_x64)
      fi
      [ "$K6_END" != none ] && d=$d-k6end-$K6_END
      if [ "$DOMAINS_OPASS" = 1 ]; then
        d=$d-opass
        cflags+=(-DKRAKEN_DOMAINS_OPASS=1)
      fi
      if [ "$DOM_RECLAIM" = 1 ]; then
        d=$d-reclaim
        cflags+=(-DKRAKEN_DOM_RECLAIM=1)
        if [ "$DOM_RECLAIM_END_N" != 0 ]; then
          d=$d-reclaimend-$DOM_RECLAIM_END
          cflags+=("-DKRAKEN_DOM_RECLAIM_END=$DOM_RECLAIM_END_N")
        fi
      fi
      if [ "$PASS_SWEEP_RACE" = 1 ]; then
        d=$d-sweeprace
        cflags+=(-DKRAKEN_PASS_SWEEP_RACE=1)
      fi
      if [ "$PASS_SKIP_AUDIT" = 1 ]; then
        d=$d-skipaudit
        cflags+=(-DKRAKEN_PASS_SKIP_AUDIT=1)
      fi
    fi
    if [ "$STAT_NEG" = 1 ]; then
      d=$d-statneg
      cflags+=(-DKRAKEN_STAT_NEG=1)
    fi
    if [ "$CARVE_NEG" = 1 ]; then
      d=$d-carveneg
      cflags+=(-DKRAKEN_CARVE_NEG=1)
    fi
    if [ "$FRAME_PERM_NEG" = 1 ]; then
      d=$d-permneg
      cflags+=(-DKRAKEN_FRAME_PERM_NEG=1)
    elif [ "$FRAME_PERM_NEG" = 2 ]; then
      d=$d-permneg2
      cflags+=(-DKRAKEN_FRAME_PERM_NEG=2)
    elif [ "$FRAME_PERM_NEG" = 3 ]; then
      d=$d-permneg3
      cflags+=(-DKRAKEN_FRAME_PERM_NEG=3)
    fi
    if [ "$HEAP_TIME" = 1 ]; then
      d=$d-heaptime
      cflags+=(-DKRAKEN_HEAP_TIME=1)
    fi
    if [ "$DEBUG_ASSERT" = 1 ]; then
      d=$d-dbgassert
      cflags+=(-DKRAKEN_DEBUG_ASSERT=1)
    fi
    if [ "$STACK_NEG" = no_zero ]; then
      d=$d-nozero
      cflags+=(-DKRAKEN_STACK_NO_ZERO=1)
    fi
    if [ "$STACK_NEG" = no_mem ]; then
      d=$d-nomem
      cflags+=(-DKRAKEN_STACK_NO_MEM=1)
    fi
    if [ "$STACK_NEG" = table_refuse ]; then
      d=$d-tablerefuse
      cflags+=(-DKRAKEN_STACK_TABLE_REFUSE=1)
    fi
    if [ "$STACK_NEG" = window_one ]; then
      d=$d-windowone
      cflags+=(-DKRAKEN_STACK_WINDOW_ONE=1)
    fi
    if [ "$STACK_NEG" = res_table_refuse ]; then
      d=$d-restablerefuse
      cflags+=(-DKRAKEN_STACK_RES_TABLE_REFUSE=1)
    fi
    if [ "$STACK_NEG" = bump_tables ]; then
      d=$d-bumptables
      cflags+=(-DKRAKEN_STACK_BUMP_TABLES=1)
    fi
    if [ "$STACK_NEG" = no_cas ]; then
      d=$d-nocas
      cflags+=(-DKRAKEN_STACK_CACHE_NEG=1)
    fi
    if [ "$STACK_NEG" = no_zero_cached ]; then
      d=$d-nozerocached
      cflags+=(-DKRAKEN_STACK_CACHE_NEG=2)
    fi
    case "${STACK_LOCK_TEST:-0}:${STACK_LOCK_NEG:-none}" in
      0:none) ;;
      1:none|1:uncached|1:no_rehint|2:none|2:uncached) d=$d-slt$STACK_LOCK_TEST; cflags+=("-DKRAKEN_STACK_LOCK_TEST=$STACK_LOCK_TEST") ;;
      *) echo "STACK_LOCK_TEST: 0, 1 or 2; STACK_LOCK_NEG with 1: uncached or no_rehint; with 2: uncached" >&2; exit 2 ;;
    esac
    if [ "${STACK_LOCK_TEST:-0}" = 2 ] && { [ "${TLB_SELFTEST:-0}" != 0 ] || [ "$THREAD_SELFTEST" -ge 2 ]; }; then
      echo "STACK_LOCK_TEST=2 replaces the main thread: not with TLB_SELFTEST or THREAD_SELFTEST >= 2" >&2; exit 2
    fi
    if [ "${STACK_LOCK_TEST:-0}" != 0 ] && [ "${DOMAINS:-0}" = 1 ]; then  # the "T5" row's TrimOne would claim and refund charge words
      echo "STACK_LOCK_TEST: not with DOMAINS=1 (its T5 trim runs TrimOne, which under DOMAINS claims and refunds a reservation's charge word)" >&2; exit 2
    fi
    case "${STACK_LOCK_NEG:-none}" in
      none) ;;
      uncached) d=$d-slneg-uncached; cflags+=(-DKRAKEN_STACK_LOCK_NEG=1) ;;
      no_rehint) d=$d-slneg-no_rehint; cflags+=(-DKRAKEN_STACK_LOCK_NEG=2) ;;
    esac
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
    elif [ "$THREAD_NEG_N" = 11 ]; then
      d=$d-leakstack
    elif [ "$THREAD_NEG_N" = 12 ]; then
      d=$d-loserange
    elif [ "$THREAD_NEG_N" = 13 ]; then
      d=$d-loseres
    elif [ "$THREAD_NEG_N" = 14 ]; then
      d=$d-noendwait
    elif [ "$THREAD_NEG_N" = 15 ]; then
      d=$d-slowexit
    elif [ "$THREAD_NEG_N" = 16 ]; then
      d=$d-keepnozero
    elif [ "$THREAD_NEG_N" = 17 ]; then
      d=$d-keepunmap
    elif [ "$THREAD_NEG_N" = 18 ]; then
      d=$d-keepmiscount
    elif [ "$THREAD_NEG_N" = 24 ]; then
      d=$d-reservecap
    elif [ "$THREAD_NEG_N" = 25 ]; then
      d=$d-bumpfloor
    elif [ "$THREAD_NEG_N" = 26 ]; then
      d=$d-bumpfloorstack
    elif [ "$THREAD_NEG_N" = 3 ]; then
      d=$d-nopreempt
    elif [ "$THREAD_NEG_N" = 4 ]; then
      d=$d-lagkept
      cflags+=("-DKRAKEN_RQ_MUTANT=2")
    elif [ "$THREAD_NEG_N" = 5 ]; then
      d=$d-nocharge
      cflags+=("-DKRAKEN_RQ_MUTANT=7")
    elif [ "$THREAD_NEG_N" = 19 ]; then
      d=$d-charge4x
      cflags+=("-DKRAKEN_RQ_MUTANT=9")
    elif [ "$THREAD_NEG_N" = 20 ]; then
      d=$d-charge2x
      cflags+=("-DKRAKEN_RQ_MUTANT=10")
    elif [ "$THREAD_NEG_N" = 27 ]; then
      d=$d-spawnnoslice
    elif [ "$THREAD_NEG_N" = 29 ]; then
      d=$d-allocblkskip
    fi
    if [ "$TIMER_SELFTEST" != 0 ]; then
      d=$d-timertest${TIMER_SELFTEST#1}
      srcs+=(timer_selftest_x64)
      if [ "$TIMER_SELFTEST" = 4 ]; then
        srcs+=(timer_lib_x64 timer_lib_selftest_x64)
        # T_c calls alarm_rearm (slot 54).
        cflags+=("-DKRAKEN_ALARM_SLOTS=1")
        if [ "$TIMER_NEG" != none ]; then
          d=$d-tlneg${TIMER_NEG//_/}
          cflags+=("-DKRAKEN_TL_NEG_$(echo "$TIMER_NEG" | tr a-z A-Z)=1" "-DKRAKEN_TL_NEG=1")
        fi
      fi
    fi
    cflags+=("-DKRAKEN_TIMER_SELFTEST=$TIMER_SELFTEST")
    if [ "$TIMER_TEST_SLACK" != 0 ]; then
      d=$d-tslack$TIMER_TEST_SLACK
      cflags+=("-DKRAKEN_TIMER_TEST_SLACK=$TIMER_TEST_SLACK")
    fi
    case "$PARK_TEST_NEG" in
      w_doubled) d=$d-ptnegwd; cflags+=("-DKRAKEN_PARK_TEST_NEG_W_DOUBLED=1") ;;
      block_with_permit) d=$d-ptnegbp; cflags+=("-DKRAKEN_PARK_TEST_NEG_BLOCK=1") ;;
    esac
    if [ "$ALARM_SELFTEST" = 1 ]; then
      d=$d-alarmtest
      srcs+=(alarm_selftest_x64)
      cflags+=("-DKRAKEN_ALARM_SELFTEST=1" "-DKRAKEN_ALARM_SLOTS=1")
    fi
    if [ "$ALARM_NEG_N" != 0 ]; then
      d=$d-alarmneg$ALARM_NEG_N
      cflags+=("-DKRAKEN_ALARM_NEG=$ALARM_NEG_N")
    fi
    if [ "$ALARM_TEST_CAP" = 1 ]; then
      d=$d-alarmcap
      cflags+=("-DKRAKEN_ALARM_TEST_CAP=1")
    fi
    cflags+=("-DKRAKEN_TIMER_LINE_US=$((10#$TIMER_LINE_US))" "-DKRAKEN_PARK_BOUND_US=$((10#$PARK_BOUND_US))")
    if [ "$TIMER_LAPIC" = 1 ]; then
      d=$d-lapic
    fi
    if [ -n "$CPU_CAP" ]; then
      d=$d-cpucap$((10#$CPU_CAP)); cflags+=("-DKRAKEN_CPU_CAP=$((10#$CPU_CAP))")
      if [ "$CPU_CAP_NEG" = ignore ]; then d=$d-cpucapneg; cflags+=("-DKRAKEN_CPU_CAP_NEG=1"); fi
    fi
    srcs+=(smp_x64)  # the APs in the scheduler (every image)
    cflags+=("-DKRAKEN_SMP_BOUND_MS=$((10#$SMP_BOUND_MS))")
    if [ "$SMP_SELFTEST" = 1 ]; then
      d=$d-smptest
      cflags+=("-DKRAKEN_SMP_SELFTEST=1")
    fi
    case "$SMP_NEG" in
      no_ipi) d=$d-smpnoipi; cflags+=("-DKRAKEN_SMP_NEG=1") ;;
      masked_call) d=$d-smpmasked; cflags+=("-DKRAKEN_SMP_NEG=2") ;;
      locked_round) d=$d-smplocked; cflags+=("-DKRAKEN_SMP_NEG=3") ;;
      switch_locked) d=$d-smpswitchlocked; cflags+=("-DKRAKEN_SMP_NEG=4") ;;
      no_answer) d=$d-smpnoanswer ;;  # NASM only (smp_ord_nasm_defs)
    esac
    if [ "$SMP_ROUNDS_NEG" = prod_caller ]; then
      d=$d-smproundsneg
      cflags+=("-DKRAKEN_SMP_ROUNDS_NEG=1")
    fi
    if [ "$SMP_PARK_RACE" = 1 ]; then
      d=$d-smpparkrace
      cflags+=("-DKRAKEN_SMP_PARK_RACE=1")
    fi
    if [ "$UNIT_STOP_TEST" != 0 ]; then
      d=$d-ustoptest$UNIT_STOP_TEST
      cflags+=("-DKRAKEN_UNIT_STOP_TEST=$UNIT_STOP_TEST")
    fi
    case "$UNIT_STOP_NEG" in
      no_round) d=$d-ustopnoround; cflags+=("-DKRAKEN_UNIT_STOP_NEG=1") ;;
      no_serve) d=$d-ustopnoserve; cflags+=("-DKRAKEN_UNIT_STOP_NEG=2") ;;
      no_skip) d=$d-ustopnoskip; cflags+=("-DKRAKEN_UNIT_STOP_NEG=3") ;;
      no_release) d=$d-ustopnorelease; cflags+=("-DKRAKEN_UNIT_STOP_NEG=4") ;;
      no_stop_test) d=$d-ustopnostoptest; cflags+=("-DKRAKEN_UNIT_STOP_NEG=5") ;;
      ack_in_routine) d=$d-ustopackinroutine; cflags+=("-DKRAKEN_UNIT_STOP_NEG=6") ;;
      trap_no_claim) d=$d-ustoptrapnoclaim; cflags+=("-DKRAKEN_UNIT_STOP_NEG=7") ;;
      trap_no_round) d=$d-ustoptrapnoround; cflags+=("-DKRAKEN_UNIT_STOP_NEG=8") ;;
      trap_no_record) d=$d-ustoptrapnorecord; cflags+=("-DKRAKEN_UNIT_STOP_NEG=9") ;;
    esac
    cflags+=("-DKRAKEN_SPAWN_NEG=$SPAWN_NEG_N")
    case "$SPAWN_NEG" in
      idle_noclaim) d=$d-spawnnoclaim ;;
      glive_plain) d=$d-spawnliveplain ;;
      home_skip) d=$d-spawnhomeskip ;;
      hand_as_wake) d=$d-spawnhandwake ;;
      take_order) d=$d-spawntakeorder ;;
      drop_wake) d=$d-spawndropwake ;;
    esac
    if [ "$SPAWN_STORM" = 1 ]; then
      d=$d-t7storm
      cflags+=("-DKRAKEN_SPAWN_STORM=1")
    fi
    if [ "$SPAWN_LAT_N" = 1 ]; then
      d=$d-t7lat
    elif [ "$SPAWN_LAT_N" = 2 ]; then
      d=$d-t7latspin
    fi
    if [ "$SPAWN_LAT_N" != 0 ]; then cflags+=("-DKRAKEN_SPAWN_LAT=$SPAWN_LAT_N"); fi
    if [ "$SLOT_EXHAUST" = 1 ]; then d=$d-t7slotx; cflags+=("-DKRAKEN_SLOT_EXHAUST=1"); fi
    if [ "$SLOT_NEG" = no_steal ]; then d=$d-slotnosteal; cflags+=("-DKRAKEN_SLOT_NEG=1"); fi
    if [ "$SLOT_NEG" = no_state_test ]; then d=$d-slotnostate; fi
    if [ "$LINE_PLACE_TEST_N" = 1 ]; then
      d=$d-lplace
    elif [ "$LINE_PLACE_TEST_N" = 2 ]; then
      d=$d-lplaceneg
    fi
    if [ "$LINE_PLACE_TEST_N" != 0 ]; then cflags+=("-DKRAKEN_LINE_PLACE_TEST=$LINE_PLACE_TEST_N"); fi
    if [ "$LINE_CAP_TEST" = 1 ]; then d=$d-lcap; cflags+=("-DKRAKEN_LINE_CAP_TEST=1"); fi
    if [ "$LINE_CAP_NEG_N" != 0 ]; then d=$d-lcapneg-$LINE_CAP_NEG; cflags+=("-DKRAKEN_LINE_CAP_NEG=$LINE_CAP_NEG_N"); fi
    if [ "$((10#$TIMER_LINE_US))" != 0 ]; then
      d=$d-tline
    fi
    if [ "$((10#$PARK_BOUND_US))" != 0 ]; then
      d=$d-pbound
    fi
    if [ "$DRIVE_POLICY_N" = 2 ]; then
      d=$d-drive
    fi
    if [ "$THREAD_NEG_N" = 6 ]; then
      d=$d-noend
    elif [ "$THREAD_NEG_N" = 10 ]; then
      d=$d-noredrive
    elif [ "$THREAD_NEG_N" = 28 ]; then
      d=$d-ctnoguard
    elif [ "$THREAD_NEG_N" = 30 ]; then
      d=$d-lkrefused
    fi
    if [ "$DRIVE_CT_GUARD_TEST" = 1 ]; then
      d=$d-ctguard
      cflags+=("-DKRAKEN_DRIVE_CT_GUARD_TEST=1")
    fi
    if [ "$SCHED_DRIVE" = 1 ]; then
      d=$d-sched
      [ "$SCHED_WD_KSPIN" = 1 ] && d=$d-wdkspin; [ "$SCHED_WD_KSPIN" = 2 ] && d=$d-wdkspin2
    fi
    if [ "$SLICE_US" != 1000 ]; then
      d=$d-slice$SLICE_US
      cflags+=("-DKRAKEN_SLICE_US=$SLICE_US")
    fi
    if [ "$ZERO_NEG_N" != 0 ]; then d=$d-zeroneg-${ZERO_NEG//,/-}; cflags+=("-DKRAKEN_ZERO_NEG=$ZERO_NEG_N"); fi
    case "$ZERO_XDOM_TEST" in
      1) d=$d-zxdom; cflags+=(-DKRAKEN_ZERO_XDOM_TEST=1); srcs+=(zero_xdom_selftest_x64) ;;
      2) d=$d-zxdomnw; cflags+=(-DKRAKEN_ZERO_XDOM_TEST=2); srcs+=(zero_xdom_selftest_x64) ;;
    esac
    if [ "$ZERO_XDOM_KNEG" = 1 ]; then d=$d-zxkneg; cflags+=(-DKRAKEN_ZERO_XDOM_KNEG=1); fi
    if [ "$ZERO_ORPHAN_TEST" = 1 ]; then
      d=$d-zorph; cflags+=(-DKRAKEN_ZERO_ORPHAN_TEST=1); srcs+=(zero_orphan_selftest_x64)
    fi
    if [ "$ZERO_CHECK" = 1 ]; then
      d=$d-zchk; cflags+=(-DKRAKEN_ZERO_CHECK=1)
      if [ "$HEAP_NEG_ZERO_CHECK" = 1 ]; then d=$d-heapneg-$HEAP_NEG; cflags+=("-DKRAKEN_HEAP_NEG_$HEAP_NEG=1"); fi
    fi
    if [ "$DRIVE_TIMING" = 1 ]; then
      d=$d-dtime
      srcs+=(drive_timing_x64)
      cflags+=("-DKRAKEN_DRIVE_TIMING=1")
      if [ "$DTIME_LINE" = 1 ]; then
        d=$d-dline
        cflags+=("-DKRAKEN_DTIME_LINE_TEST=1")
        if [ "$DTIME_LINE_NEG_N" != 0 ]; then
          d=$d-dlineneg$DTIME_LINE_NEG_N
          cflags+=("-DKRAKEN_DTIME_LINE_TEST_NEG=$DTIME_LINE_NEG_N")
        fi
      fi
      if [ "$DTIME_NICWAKE" = 1 ]; then
        d=$d-dnic
        cflags+=("-DKRAKEN_DTIME_NICWAKE=1")
        if [ "$DTIME_NICWAKE_NEG_N" != 0 ]; then
          d=$d-dnicneg$DTIME_NICWAKE_NEG_N
          cflags+=("-DKRAKEN_DTIME_NICWAKE_NEG=$DTIME_NICWAKE_NEG_N")
        fi
      fi
      if [ "$DTIME_SPLIT" = 1 ]; then
        d=$d-dsplit
        cflags+=("-DKRAKEN_DTIME_SPLIT=1")
        if [ "$DTIME_SPLIT_NEG_N" != 0 ]; then
          d=$d-dsplitneg$DTIME_SPLIT_NEG_N
          cflags+=("-DKRAKEN_DTIME_SPLIT_NEG=$DTIME_SPLIT_NEG_N")
        fi
      fi
      if [ "$DTIME_DEPTH" = 1 ]; then
        d=$d-ddepth
        cflags+=("-DKRAKEN_DTIME_DEPTH=1")
      fi
      if [ "$DTIME_REDRIVE" = 1 ]; then
        d=$d-dredrive
        srcs+=(dtime_redrive_x64)
        cflags+=("-DKRAKEN_DTIME_REDRIVE=1")
        if [ "$DTIME_REDRIVE_NEG_N" != 0 ]; then
          d=$d-dredriveneg$DTIME_REDRIVE_NEG_N
          cflags+=("-DKRAKEN_DTIME_REDRIVE_NEG=$DTIME_REDRIVE_NEG_N")
        fi
        if [ "$DTIME_PLACE" = 1 ]; then
          d=$d-dplace
          cflags+=("-DKRAKEN_DTIME_PLACE=1")
        fi
        # The unit's function ranges, from its ELF symbols (nm -n: a function
        # ends at the next symbol), relative to its entry (readelf); none: "fn none".
        dtr_sym=$(nm -n "$RAW_UNIT" 2>/dev/null | awk '
          { a[NR] = $1; n[NR] = $3 } END {
            for (i = 1; i < NR; i++) if (n[i] == "wc_coldSum" || n[i] == "wc_warmIn" || n[i] == "wc_work") print n[i], a[i], a[i + 1] }')
        dtr_entry=$(readelf -h "$RAW_UNIT" 2>/dev/null | awk '/Entry point address:/ { print $4 }')
        if [ -n "$dtr_entry" ] && [ "$(echo "$dtr_sym" | awk 'NF' | wc -l)" = 3 ]; then
          cflags+=("-DKRAKEN_DTR_FN_ENTRY=$dtr_entry")
          while read -r dtr_n dtr_lo dtr_hi; do
            case "$dtr_n" in wc_coldSum) dtr_k=COLD ;; wc_warmIn) dtr_k=WARM ;; wc_work) dtr_k=WORK ;; esac
            cflags+=("-DKRAKEN_DTR_FN_${dtr_k}_LO=0x$dtr_lo" "-DKRAKEN_DTR_FN_${dtr_k}_HI=0x$dtr_hi")
          done <<< "$dtr_sym"
        fi
      fi
      if [ "$DTIME_CAUSE" = 1 ]; then
        d=$d-dcause
        cflags+=("-DKRAKEN_DTIME_CAUSE=1")
        if [ "$DTIME_CAUSE_NEG_N" != 0 ]; then
          d=$d-dcauseneg$DTIME_CAUSE_NEG_N
          cflags+=("-DKRAKEN_DTIME_CAUSE_NEG=$DTIME_CAUSE_NEG_N")
        fi
      fi
      if [ "$DTIME_WAKE" = 1 ]; then
        [ "$DTIME_DRIVER" = 1 ] && d=$d-ddriver || d=$d-dwake
        cflags+=("-DKRAKEN_DTIME_WAKE=1")
        if [ "$DTIME_DRIVER" = 1 ]; then
          cflags+=("-DKRAKEN_DTIME_DRIVER=1")
          if [ "$DTIME_DRIVER_NEG_N" != 0 ]; then
            d=$d-ddriverneg$DTIME_DRIVER_NEG_N
            cflags+=("-DKRAKEN_DTIME_DRIVER_NEG=$DTIME_DRIVER_NEG_N")
          fi
        fi
      fi
      if [ "$SHARE_NEG_N" != 0 ]; then
        d=$d-dshareneg$SHARE_NEG_N
        cflags+=("-DKRAKEN_SHARE_NEG=$SHARE_NEG_N")
      fi
    fi
    if [ "$DRIVE_POLICY_N" != 0 ]; then
      cflags+=("-DKRAKEN_DRIVE_POLICY=$DRIVE_POLICY_N" "-DKRAKEN_DRIVE_REDRIVE_US=$((10#$DRIVE_REDRIVE_US))")
      entry_nasm_defs=("-dKRAKEN_DRIVE_POLICY=$DRIVE_POLICY_N")
      if [ "$SCHED_DRIVE" = 1 ]; then
        entry_nasm_defs+=("-dKRAKEN_DRIVE_C3=1")
        cflags+=("-DKRAKEN_DRIVE_C3=1" "-DKRAKEN_SCHED_DRIVE=1" "-DKRAKEN_SCHED_DRIVE_BLOCKS=$((10#$SCHED_DRIVE_BLOCKS))"
                 "-DKRAKEN_SCHED_DRIVE_SEED=$((10#$SCHED_DRIVE_SEED))ull")
        [ "$SCHED_WD_KSPIN" != 0 ] && cflags+=("-DKRAKEN_SCHED_WD_KSPIN=$SCHED_WD_KSPIN")
      fi
    else
      entry_nasm_defs=()
    fi
    # entry.asm's IrqDispatch calls the storm hook (irq_x64.h).
    if [ "$((10#$LINE_STORM_LIMIT))" != 0 ]; then entry_nasm_defs+=("-dKRAKEN_LINE_STORM_LIMIT"); fi
    if [ "$LINE_XCHG_DRILL" != 0 ]; then entry_nasm_defs+=("-dKRAKEN_LINE_XCHG_DRILL=$LINE_XCHG_DRILL"); fi
    # isr_standard_stub's wake work also tests the hand-over list.
    if [ "$D2" = 1 ]; then
      d=$d-d2
      [ "$D2_FORGE" = 1 ] && d=$d-d2forge
      cflags+=("${D2_FLAGS[@]}")
    fi
    ap_nasm_defs=()
    if [ "$IOAPIC_TEST" != 0 ]; then cflags+=(-DKRAKEN_IOAPIC_TEST=1); fi
    if [ "$WINDOW_NEG" = 1 ]; then cflags+=(-DKRAKEN_WINDOW_NEG=1); fi
    if [ "$UNIT_PERMS" = 0 ]; then
      d=$d-nouperms
    else
      srcs+=(unit_perms_x64)
      cflags+=(-DKRAKEN_UNIT_PERMS=1)
      if [ "$UNIT_PERM_SELFTEST" != 0 ]; then
        d=$d-upermtest$UNIT_PERM_SELFTEST
        cflags+=("-DKRAKEN_UNIT_PERM_SELFTEST=$UNIT_PERM_SELFTEST")
      fi
      if [ "$UNIT_PERMS_NEG_N" != 0 ]; then
        d=$d-upneg$UNIT_PERMS_NEG_N
        cflags+=("-DKRAKEN_UNIT_PERMS_NEG=$UNIT_PERMS_NEG_N")
        if [ "$UNIT_PERMS_NEG_N" = 2 ]; then ap_nasm_defs=(-dKRAKEN_NO_AP_NXE); fi
      fi
    fi
    if [ "$IMGB" = 1 ]; then
      d=$d-imgb
      srcs+=(imgb_x64)
      cflags+=(-DKRAKEN_IMGB=1)
      if [ "$IMGB_MAX_FILES" != 16 ]; then d=$d-imgbf$IMGB_MAX_FILES; cflags+=("-DKRAKEN_IMGB_MAX_FILES=$IMGB_MAX_FILES"); fi
      if [ "$IMGB_MAX_BYTES" != 8388608 ]; then d=$d-imgbb$IMGB_MAX_BYTES; cflags+=("-DKRAKEN_IMGB_MAX_BYTES=${IMGB_MAX_BYTES}ull"); fi
      if [ "$IMGB_SELFTEST" = 1 ]; then
        d=$d-imgbtest
        srcs+=(imgb_selftest_x64)
        cflags+=(-DKRAKEN_IMGB_SELFTEST=1)
      fi
      if [ "$IMGB_NEG_N" != 0 ]; then d=$d-imgbneg-$IMGB_NEG; cflags+=("-DKRAKEN_IMGB_NEG=$IMGB_NEG_N"); fi
      [ "$IMGB_BOARD" = 1 ] && d=$d-imgbboard
    fi
    if [ "$STOP_NEG" != none ]; then
      d=$d-stopneg-$STOP_NEG
      cflags+=("-DKRAKEN_STOP_NEG_$(echo "$STOP_NEG" | tr a-z A-Z)=1")
    fi
    if [ "$PCI_NEG" != none ]; then
      d=$d-pcineg-$PCI_NEG
      case "$PCI_NEG" in
        ro_bme) cflags+=("-DKRAKEN_PCI_NEG_RO_BME=1") ;;
        ro_bme_nic) cflags+=("-DKRAKEN_PCI_NEG_RO_BME=1" "-DKRAKEN_PCI_STUCK_WHO=1") ;;
        ro_bme_all) cflags+=("-DKRAKEN_PCI_NEG_RO_BME=1" "-DKRAKEN_PCI_STUCK_WHO=2") ;;
        nic_no_refuse) cflags+=("-DKRAKEN_PCI_NEG_RO_BME=1" "-DKRAKEN_PCI_STUCK_WHO=1" "-DKRAKEN_PCI_NEG_NO_REFUSE=1") ;;
        nic_no_record) cflags+=("-DKRAKEN_PCI_NEG_RO_BME=1" "-DKRAKEN_PCI_STUCK_WHO=1" "-DKRAKEN_PCI_NEG_NO_RECORD=1") ;;
        ro_bme_end) cflags+=("-DKRAKEN_PCI_STUCK_END=1") ;;
      esac
    fi
    # K-MSI: before TRAP_IST1's suffix, the last.
    [ -n "$FNPKG_FUNCTION" ] && d=$d-fn
    if [ "$((10#$LINE_STORM_LIMIT))" != 0 ]; then
      d=$d-storm
      [ "$LINE_STORM" = enforce ] && d=$d-enf
    fi
    if [ "$((10#$LINE_STORM_LIMIT))" != 0 ] || [ "$DOMAINS_K6" = 1 ]; then
      srcs+=(line_storm_x64)
    fi
    if [ "$KMSI_SELFTEST" = 1 ]; then
      d=$d-kmsitest
      srcs+=(kmsi_selftest_x64)
      [ "$KMSI_END" != none ] && d=$d-kmsiend-$KMSI_END
    fi
    [ "$KMSI_NEG" != none ] && d=$d-kmsineg-$KMSI_NEG
    cflags+=("${KMSI_FLAGS[@]}")
    # Rule L's test image (TLB_SELFTEST=1, -tlbtest: the stack report's tlb line, tlb_selftest_x64.cc) and its
    # negative controls (TLB_NEG, -tlbneg-NAME: off8 TLB_SEEN 8 off in the assembler; trim_count the held count
    # not taken down; trim_partial one page left mapped; no_unpark no pass asked for). Before TRAP_IST1's suffix.
    # TLB_SELFTEST=3 (-tlbtest3, tlb_selftest_x64.cc): the bound's test; TLB_NEG=no_tlb_bound: ThreadPreemptCheck's gate removed.
    # TLB_NEG=flushed_max (with 2): TlbFlushedRaise (smp_x64.cc) drops the walk's minimum, so the word reaches the
    # generation while a CPU that runs a thread has not flushed; the probe's "T3" blocked take must FAIL.
    # TLB_NEG=no_take_wake (with 2): a take's hint wakes no laggard (stack_x64.cc, GateRaise); the probe's "T6" reuse
    # must FAIL.
    TLB_NASM_DEFS=(); case "${TLB_SELFTEST:-0}:${TLB_NEG:-none}" in  # 2: the staleness probe (stack_x64.cc, end)
      0:none) ;; 1:none|1:off8|1:trim_count|1:trim_partial|1:no_unpark) d=$d-tlbtest; TLB_NASM_DEFS=(-dKRAKEN_TLB_SELFTEST); srcs+=(tlb_selftest_x64) ;;
      2:none|2:no_flush|2:idle_no_exit|2:no_check|2:no_dgate|2:flushed_max|2:no_take_wake) d=$d-tlbtest2 ;;
      3:none|3:no_tlb_bound) d=$d-tlbtest3; srcs+=(tlb_selftest_x64) ;;
      *) echo "TLB_SELFTEST: 0, 1, 2 or 3; TLB_NEG with 1: off8, trim_count, trim_partial, no_unpark; with 2: no_flush, idle_no_exit, no_check, no_dgate, flushed_max, no_take_wake; with 3: no_tlb_bound" >&2; exit 2 ;; esac
    [ "${TLB_NEG:-none}" != none ] && d=$d-tlbneg-$TLB_NEG && TLB_NASM_DEFS+=("-dKRAKEN_TLB_NEG_${TLB_NEG^^}")
    cflags+=("-DKRAKEN_TLB_SELFTEST=${TLB_SELFTEST:-0}" "-DKRAKEN_TLB_NEG_${TLB_NEG:-none}=1")
    # TLB_KICK_TEST=1 (with TLB_SELFTEST=2, TLB_NEG none or no_dgate; -tlbkick): ThreadWakeKick sends no kick from
    # thread context (ord_x64.asm), the probe's "T2" pair hands CPU 1 off strictly, and CPU 1's gates outside a
    # dispatch are counted over the "T2" window (stack_x64.cc). With TLB_NEG none "T2" must pass (the dispatch gate alone);
    # with no_dgate it must FAIL; a gate counted in the window, or no hand-off in it, makes the boot VOID.
    case "${TLB_KICK_TEST:-0}:${TLB_SELFTEST:-0}:${TLB_NEG:-none}" in
      0:*) ;;
      1:2:none|1:2:no_dgate) d=$d-tlbkick; TLB_NASM_DEFS+=(-dKRAKEN_TLB_KICK_TEST); cflags+=(-DKRAKEN_TLB_KICK_TEST=1) ;;
      *) echo "TLB_KICK_TEST: 0 or 1; 1 with TLB_SELFTEST=2 and TLB_NEG none or no_dgate" >&2; exit 2 ;;
    esac
    # STACKW_TEST=1 (with TLB_SELFTEST=2; -stackwtest): the stack window's take rows after the probe (stack_x64.cc,
    # StackwTake; qemu_smoke.py --stackw). STACKW_NEG=no_relocate (with it; -stackwneg-no_relocate): a doubling of
    # the reservation ring moves no entry, so the take line must FAIL (the ring's set differs).
    case "${STACKW_TEST:-0}:${STACKW_NEG:-none}" in
      0:none) ;;
      1:none) d=$d-stackwtest; cflags+=(-DKRAKEN_STACKW_TEST=1) ;;
      1:no_relocate) d=$d-stackwtest-stackwneg-no_relocate; cflags+=(-DKRAKEN_STACKW_TEST=1 -DKRAKEN_STACKW_NEG=1) ;;
      *) echo "STACKW_TEST: 0 or 1; STACKW_NEG with 1: no_relocate" >&2; exit 2 ;;
    esac
    if [ "${STACKW_TEST:-0}" != 0 ] && [ "${TLB_SELFTEST:-0}" != 2 ]; then
      echo "STACKW_TEST=1 runs after the staleness probe: only with TLB_SELFTEST=2" >&2; exit 2
    fi
    # The restartable sequences' test image (RSEQ_SELFTEST=1, -rseqtest: a
    # version 3 descriptor accepted, rseq_selftest_x64.cc) and its negative
    # controls (RSEQ_NEG, -rseqneg-NAME, with RSEQ_SELFTEST=1; the rewind tests):
    # in the assembler (entry.asm, ord_x64.asm) no_rewind, restart_at_start,
    # late, commit_incl, no_fallback, fb_no_restore, fb_timer_32,
    # fb_arm_through, fb_kick_lost, fb_wrong_thread; in the self-test
    # (rseq_selftest_x64.cc, with RSEQ_STORM=1) storm_g, storm_late; drive_step_window is
    # removed with DRIVE_STEP and refused by name. Unset: nothing added.
    RSEQ_NASM_DEFS=(); case "${RSEQ_SELFTEST:-0}:${RSEQ_NEG:-none}" in
      0:none) ;;
      0:no_kernel_window|0:no_kind1|0:drive_drop_restart)
        # Not self-test values: the allocation routine's window (no_kernel_window) or the allocation blocks
        # (no_kind1) counted at the interrupt entries but not moved; the unit runs (entry.asm, RSEQ_KWIN/SLOW).
        # drive_drop_restart (with DRIVE_POLICY): the drive drops a stop at an allocation block's start too
        # (thread_x64.cc, DriveStops' filter as before it kept that stop).
        # The suffix and the define follow below, as for the self-test values.
        ;;
      1:none|1:no_rewind|1:restart_at_start|1:late|1:commit_incl|1:no_fallback|1:fb_no_restore|1:fb_timer_32|1:fb_arm_through|1:fb_kick_lost|1:fb_wrong_thread|1:storm_g|1:storm_late)
        d=$d-rseqtest; RSEQ_NASM_DEFS=(-dKRAKEN_RSEQ_SELFTEST); cflags+=(-DKRAKEN_RSEQ_SELFTEST=1); srcs+=(rseq_selftest_x64) ;;
      *:drive_step_window)
        echo "RSEQ_NEG=drive_step_window: removed with DRIVE_STEP" >&2; exit 2 ;;
      *) echo "RSEQ_SELFTEST: 0 or 1; RSEQ_NEG (with 0): no_kernel_window, no_kind1, drive_drop_restart; (with 1): no_rewind, restart_at_start, late, commit_incl, no_fallback, fb_no_restore, fb_timer_32, fb_arm_through, fb_kick_lost, fb_wrong_thread, storm_g, storm_late" >&2; exit 2 ;; esac
    # Its main thread replaces the unit's (rseq_selftest_x64.h): not with
    # another self-test that does.
    if [ "${RSEQ_SELFTEST:-0}" = 1 ] && { [ "$THREAD_SELFTEST" -ge 2 ] || [ "$LINE_SELFTEST" != 0 ] ||
       [ "$TIMER_SELFTEST" != 0 ] || [ "$ALARM_SELFTEST" = 1 ] || [ "${DOM_SELFTEST:-0}" -ge 3 ] ||
       [ "${TLB_SELFTEST:-0}" != 0 ]; }; then
      echo "RSEQ_SELFTEST=1 replaces the main thread: not with THREAD_SELFTEST >= 2, LINE_SELFTEST, TIMER_SELFTEST, ALARM_SELFTEST, DOM_SELFTEST >= 3 or TLB_SELFTEST" >&2; exit 2
    fi
    # RSEQ_STORM=1 (with RSEQ_SELFTEST=1, -rseqstorm): the fallback's storm
    # rows and its mechanism rows in place of st_a (rseq_selftest_x64.cc),
    # for qemu_smoke.py --rseq-test --rseq-storm; RSEQ_STORM=2 (-rseqmech):
    # the mechanism rows only, for --rseq-test --rseq-mech.
    case "${RSEQ_STORM:-0}:${RSEQ_SELFTEST:-0}" in
      0:*) ;;
      1:1) d=$d-rseqstorm; cflags+=(-DKRAKEN_RSEQ_STORM=1) ;;
      2:1) d=$d-rseqmech; cflags+=(-DKRAKEN_RSEQ_STORM=2) ;;
      *) echo "RSEQ_STORM: 0, or 1 or 2 with RSEQ_SELFTEST=1" >&2; exit 2 ;; esac
    # RSEQ_BOARD=1 (with RSEQ_STORM=1, -rseqboard): at the end, one summary
    # page in decimal for a photo (the storm and mechanism rows' numbers, the
    # (h) and mechanism verdicts; rseq_selftest_x64.cc BoardPage), for
    # qemu_smoke.py --rseq-test --rseq-storm --rseq-board.
    case "${RSEQ_BOARD:-0}:${RSEQ_STORM:-0}" in
      0:*) ;;
      1:1) d=$d-rseqboard; cflags+=(-DKRAKEN_RSEQ_BOARD=1) ;;
      *) echo "RSEQ_BOARD: 0, or 1 with RSEQ_STORM=1" >&2; exit 2 ;; esac
    if [ "${RSEQ_NEG:-none}" != none ]; then
      d=$d-rseqneg-$RSEQ_NEG; RSEQ_NASM_DEFS+=("-dKRAKEN_RSEQ_NEG_${RSEQ_NEG^^}"); cflags+=("-DKRAKEN_RSEQ_NEG_${RSEQ_NEG^^}=1")
    fi
    # The interrupt entries' count (entry.asm, rseq_entries; the rseq line's rate): test images only, those
    # that test the restart windows (an ALLOC_FAST_NEG window, DOM_ALLOC_AUDIT, any RSEQ_NEG). No suffix:
    # each of those has its own. Product images do not count (one fewer write per interrupt entry).
    case "$ALLOC_FAST_NEG:$DOM_ALLOC_AUDIT:${RSEQ_NEG:-none}" in
      none:0:none|slow:0:none) ;;
      *) RSEQ_NASM_DEFS+=(-dKRAKEN_RSEQ_ENTRIES); cflags+=(-DKRAKEN_RSEQ_ENTRIES=1) ;; esac
    # RSEQ_KWIN_CLAMP=1 (-kwclamp, test only, DOM_ALLOC_AUDIT=1, slot 0 SccRtAllocFast): every interrupt entry
    # whose rip is in the allocation routine's window [.s, .c) first stores lim := cur in this CPU's block, as ClampFn
    # does (entry.asm, RSEQ_KWIN), so that the hazard the window closes happens at every hit: Q-POS (sent to the
    # exit: no in-flight bump) and Q-NEG (RSEQ_NEG=no_kernel_window: in-flight bumps). Unset: nothing added.
    case "${RSEQ_KWIN_CLAMP:-0}" in
      0) ;;
      1) if [ "$COLOUR_ALLOC_FAST" != 1 ] || [ "$DOM_ALLOC_AUDIT" != 1 ]; then
           echo "RSEQ_KWIN_CLAMP=1: only with DOM_ALLOC_AUDIT=1, where slot 0 is SccRtAllocFast" >&2; exit 2; fi
         d=$d-kwclamp; RSEQ_NASM_DEFS+=(-dKRAKEN_RSEQ_KWIN_CLAMP) ;;
      *) echo "RSEQ_KWIN_CLAMP: 0 or 1" >&2; exit 2 ;; esac
    # COLOURS (stub/runtime_x64.h, KRAKEN_COLOURS): before -trapist1, so
    # that no COLOURS=1 image overwrites a default one (qemu_smoke.py).
    if [ "$COLOURS" = 1 ]; then
      d=$d-colours
      srcs+=(colours_x64)
      cflags+=(-DKRAKEN_COLOURS=1)
      if [ "$COLOUR_NEG_N" != 0 ]; then
        d=$d-colourneg$COLOUR_NEG_N
        cflags+=("-DKRAKEN_COLOUR_NEG=$COLOUR_NEG_N")
      fi
      if [ "$COLOUR_ALLOC_FAST" = 1 ]; then
        cflags+=(-DKRAKEN_COLOUR_ALLOC_FAST=1)
        if [ "$ALLOC_FAST_NEG" = slow ]; then
          d=$d-afcslow
          cflags+=(-DKRAKEN_ALLOC_FAST_NEG_SLOW=1)
        fi
        if [ "$ALLOC_FAST_NEG" = dom_wide ]; then d=$d-afcdw; cflags+=(-DKRAKEN_ALLOC_FAST_DOM_WIDE=1); fi
      fi
      # slot 38's heal leaf without DOMAINS (trusted; with DOMAINS it is in already): the E11
      # bridge gives it to every unit as slot 38 (runtime_x64.cc, KRAKEN_SLOT38_BRIDGE; count mode
      # only, a fault with no cycle), and HEAL_SELFTEST calls it directly. No heal-consuming marker
      # other than heal_mark_x64's reaches here: GC_MARKER=1 needs DOMAINS; GC_MARKER_TEST=1 is refused
      # with the bridge above; =2 has the heal's mark mode, heal_mark_x64.
      if [ "$DOMAINS" != 1 ]; then srcs+=(heal_x64); fi
      if [ "$HEAL_DRILL" = 1 ]; then
        d=$d-healdrill
        srcs+=(heal_drill_x64)
        cflags+=(-DKRAKEN_HEAL_DRILL=1)
        if [ "$PHASE_COLOURS" = 1 ] && [ "$HEAL_NEG_N" = 2 ]; then  # the colour drill's HEAL_NEG=fs_colour
          d=$d-healneg2
          cflags+=(-DKRAKEN_HEAL_NEG=2)
        fi
      fi
      if [ "$HEAL_SELFTEST" = 1 ]; then
        d=$d-healtest
        srcs+=(heal_raw_selftest_x64)
        cflags+=(-DKRAKEN_HEAL_SELFTEST=1)
        if [ -n "$HEAL_FAULT" ]; then
          d=$d-healfault$HEAL_FAULT
          cflags+=("-DKRAKEN_HEAL_FAULT=$HEAL_FAULT")
        fi
        if [ "$HEAL_NEG_N" != 0 ]; then
          d=$d-healneg$HEAL_NEG_N
          cflags+=("-DKRAKEN_HEAL_NEG=$HEAL_NEG_N")
        fi
      fi
      if [ "$KABI_COLOUR_SELFTEST" != 0 ]; then
        d=$d-kcolourtest$KABI_COLOUR_SELFTEST
        srcs+=(colour_selftest_x64)
        cflags+=("-DKRAKEN_KABI_COLOUR_SELFTEST=$KABI_COLOUR_SELFTEST")
      fi
      if [ "$KABI_COLOUR_NEG" != 0 ]; then
        d=$d-kcolourneg$KABI_COLOUR_NEG
        cflags+=("-DKRAKEN_KABI_COLOUR_NEG=$KABI_COLOUR_NEG")
      fi
      if [ "$TID_TEST" = 1 ]; then
        d=$d-tidt
        cflags+=(-DKRAKEN_TID_TEST=1)
      fi
      if [ "$TID_NEG_N" != 0 ]; then
        d=$d-tidneg$TID_NEG_N
        cflags+=("-DKRAKEN_TID_NEG=$TID_NEG_N")
      fi
      if [ "$IRM_NEG_N" != 0 ]; then
        d=$d-irmneg$IRM_NEG_N
        cflags+=("-DKRAKEN_IRM_NEG=$IRM_NEG_N")
      fi
      if [ "$BD5_NEG_N" != 0 ]; then
        d=$d-bd5neg$BD5_NEG_N
        cflags+=("-DKRAKEN_BD5_NEG=$BD5_NEG_N")
      fi
      if [ "$IDLE_NEG_N" != 0 ]; then
        d=$d-idleneg$IDLE_NEG_N
        cflags+=("-DKRAKEN_IDLE_NEG=$IDLE_NEG_N")
      fi
      if [ "$PHASE_THREAD_NEG_N" != 0 ]; then
        d=$d-phtneg-$PHASE_THREAD_NEG
        cflags+=("-DKRAKEN_PHASE_THREAD_NEG=$PHASE_THREAD_NEG_N")
      fi
    fi
    # LVB_RAW_TEST (stub/runtime_x64.h, KRAKEN_LVB_RAW_TEST): a kernel that also accepts a test
    # unit's routine table ("SCCKABT1", scc --lvb-raw-test): before -trapist1.
    if [ "$LVB_RAW_TEST" = 1 ]; then d=$d-lvbrawtest; cflags+=(-DKRAKEN_LVB_RAW_TEST=1); fi
    # The phase handshake (stub/phase_x64.h, KRAKEN_PHASE_HS): before -trapist1.
    if [ "$PHASE_HS" = 1 ]; then
      d=$d-phase
      srcs+=(phase_x64)
      cflags+=(-DKRAKEN_PHASE_HS=1)
      if [ "$PHASE_SELFTEST" = 1 ]; then
        d=$d-phasetest
        if [ "$((10#$PHASE_FLIPS))" != 64 ]; then d=$d-phf$((10#$PHASE_FLIPS)); fi
        if [ "$((10#$PHASE_FLIP_US))" != 1000 ]; then d=$d-phus$((10#$PHASE_FLIP_US)); fi
        if [ "$PHASE_FLIPPER_CPU" != 0 ]; then d=$d-phfcpu$PHASE_FLIPPER_CPU; cflags+=("-DKRAKEN_PHASE_FLIPPER_CPU=$PHASE_FLIPPER_CPU"); fi
        cflags+=(-DKRAKEN_PHASE_SELFTEST=1 "-DKRAKEN_PHASE_FLIPS=$((10#$PHASE_FLIPS))" "-DKRAKEN_PHASE_FLIP_US=$((10#$PHASE_FLIP_US))")
      fi
      if [ "$PHASE_COLOURS" = 1 ]; then
        d=$d-phcol
        srcs+=(phase_colour_x64)
        cflags+=(-DKRAKEN_PHASE_COLOURS=1)
        if [ "$PHASE_COLOURS_NEG_N" != 0 ]; then
          d=$d-phcolneg-$PHASE_COLOURS_NEG
          cflags+=("-DKRAKEN_PHASE_COLOURS_NEG=$PHASE_COLOURS_NEG_N")
        fi
      fi
    fi
    # The GC maps reader's test images (before -msneg).
    if [ "$GC_MARKER_TEST" = 1 ]; then
      d=$d-gcmarker
      cflags+=(-DKRAKEN_GC_MARKER=1)
    elif [ "$MARKER" = 1 ]; then
      if [ "$GC_MARKER" = 1 ]; then d=$d-marker; else d=$d-gcmarkert; fi
      cflags+=(-DKRAKEN_GC_MARKER=1 -DKRAKEN_MARKER=1)
      srcs+=(marker_x64)  # the marker's mark bitmap and live totals (marker_x64.h)
      srcs+=(marktrace_x64)  # the marker's tracing (marktrace_x64.h)
      srcs+=(markq_pool_x64 markq_x64)  # the mark queues: the chunk pool, the deques, workers, backstop and close (markq_x64.h)
      if [ "$HEAL_MARK" = 1 ]; then
        srcs+=(heal_mark_x64)  # the heal's mark mode (trusted; heal_mark_x64.h)
        srcs+=(marker_heal_x64)  # the marker's wiring to it (mark_x64.h)
        if [ "$DOMAINS" = 1 ]; then srcs+=(marker_dom_x64); fi  # the marker's domain side (marker_dom_x64.h)
        if [ "$MARKER_DOM_NEG_N" != 0 ]; then d=$d-mkdomneg$MARKER_DOM_NEG_N; cflags+=("-DKRAKEN_MARKER_DOM_NEG=$MARKER_DOM_NEG_N"); fi
        if [ "$GC_VERIFY_DOM_NEG_N" != 0 ]; then d=$d-gvdneg$GC_VERIFY_DOM_NEG_N; cflags+=("-DKRAKEN_GC_VERIFY_DOM_NEG=$GC_VERIFY_DOM_NEG_N"); fi
        if [ "$LINE_REC_NEG_N" != 0 ]; then d=$d-linerecneg$LINE_REC_NEG_N; cflags+=("-DKRAKEN_LINE_REC_NEG=$LINE_REC_NEG_N"); fi
        if [ "$HEAL_NEG_N" -ge 9 ]; then d=$d-healneg$HEAL_NEG_N; cflags+=("-DKRAKEN_HEAL_NEG=$HEAL_NEG_N"); fi
        if [ "$MARKER_DOM_HOLD" = 1 ]; then d=$d-mdhold; cflags+=(-DKRAKEN_MARKER_DOM_HOLD=1); fi
        if [ "$DOM_CYCLE_NEG_N" != 0 ]; then d=$d-dcycneg$DOM_CYCLE_NEG_N; cflags+=("-DKRAKEN_DOM_CYCLE_NEG=$DOM_CYCLE_NEG_N"); fi
        if [ "$NE_STEP_N" != 0 ]; then d=$d-nestep$NE_STEP; srcs+=(ne_step_x64); cflags+=("-DKRAKEN_NE_STEP=$NE_STEP_N" "-DKRAKEN_NE_STEP_WAIT_MS=$NE_STEP_WAIT_MS"); fi  # the name-edge step driver (ne_step_x64.h)
        cflags+=(-DKRAKEN_HEAL_MARK=1)
      fi
      if [ "$UNIT_LVB_ONLY" = 1 ]; then cflags+=(-DKRAKEN_UNIT_LVB_ONLY=1); fi  # only units with the barrier (runtime_x64.h)
      srcs+=(marker_roots_x64)  # the marker's roots and its calls from the phase layer (marker_roots_x64.h)
      srcs+=(marker_colour_x64)  # the marker's allocation colour, TAMS and young test (mark_x64.h)
      if [ "$FLIP_LINES" = 1 ]; then d=$d-fliplines; cflags+=(-DKRAKEN_FLIP_LINES=1); fi  # a line per flip (marker_roots_x64.cc)
      if [ "$GC_RECLAIM_TEST" = 1 ]; then
        d=$d-rcl
        srcs+=(reclaim_x64)  # the marker's dead groups, released (reclaim_x64.h)
        cflags+=(-DKRAKEN_GC_RECLAIM_TEST=1)
        if [ "$FRAG_TRACE" = 1 ]; then d=$d-frag; cflags+=(-DKRAKEN_FRAG_TRACE=1); fi  # S's free groups for runs (reclaim_x64.cc)
        if [ "$GC_VERIFY_ALLTHREADS" != 0 ]; then
          if [ "$GC_VERIFY_ALLTHREADS" = 2 ]; then d=$d-at2; else d=$d-at; fi
          cflags+=(-DKRAKEN_GC_VERIFY_ALLTHREADS=$GC_VERIFY_ALLTHREADS)
          if [ "$ALLTHREADS_NEG" = self_only ]; then d=$d-atneg1; cflags+=(-DKRAKEN_GC_ALLTHREADS_NEG=1); fi
        fi
      fi
      if [ "$GC_RECLAIM" = 1 ]; then
        d=$d-rclp
        srcs+=(reclaim_x64)  # the marker's dead groups, released by the flipper (reclaim_x64.h)
        srcs+=(gc_driver_x64)  # the collection driver, the image's flipper (gc_driver_x64.h)
        cflags+=(-DKRAKEN_GC_RECLAIM=1)
        if [ "$GC_DRIVER_NEG" != none ]; then d=$d-gcdrvneg-$GC_DRIVER_NEG; cflags+=(-DKRAKEN_GC_DRIVER_NEG=$GC_DRIVER_NEG_N); fi
        if [ "$GC_DRIVER_TEST" != none ]; then d=$d-gcdrvt-${GC_DRIVER_TEST/_/}; cflags+=(-DKRAKEN_GC_DRIVER_TEST=$GC_DRIVER_TEST_N); fi
        if [ -n "$GC_PACE_SUFFIX" ]; then d=$d$GC_PACE_SUFFIX; cflags+=("${GC_PACE_FLAGS[@]}"); fi
        if [ "$ALLOC_WAIT_FORCE_CAPPED" = 1 ]; then d=$d-awfc; cflags+=(-DKRAKEN_ALLOC_WAIT_FORCE_CAPPED=1); fi  # a retry's refusal read as capped (thread_x64.cc)
        if [ "$ALLOC_WAIT_SETTLE_CHECK" = 1 ]; then d=$d-awsc; cflags+=(-DKRAKEN_ALLOC_WAIT_SETTLE_CHECK=1); fi  # each settle wake re-tested under reclaim's lock
        if [ "$ALLOC_WAIT_EARLY_WAKE" = 1 ]; then d=$d-awew; cflags+=(-DKRAKEN_ALLOC_WAIT_EARLY_WAKE=1); fi  # each wait woken once before its settle
      fi
      case "$MARKER_NEG" in
        none) ;;
        no_scan_check) d=$d-mkneg1; cflags+=(-DKRAKEN_MARKER_NEG=1) ;;        # a dispatch never waits for a claim
        scan_check_cas_only) d=$d-mkneg2; cflags+=(-DKRAKEN_MARKER_NEG=2) ;;  # it waits only after a flip try
        walker_unmasked) d=$d-mkneg3; cflags+=(-DKRAKEN_MARKER_NEG=3) ;;      # the walker is preemptible while claimed
        no_place_tolerance) d=$d-mkneg4; cflags+=(-DKRAKEN_MARKER_NEG=4) ;;   # Place keeps today's lim check in the clamp
        no_reclamp) d=$d-mkneg5; cflags+=(-DKRAKEN_MARKER_NEG=5) ;;           # a refill un-clamps
        term_one_round) d=$d-mkneg6; cflags+=(-DKRAKEN_MARKER_NEG=6) ;;       # termination after one round, pushes or not
        grey_push_unmasked) d=$d-mkneg7; cflags+=(-DKRAKEN_MARKER_NEG=7) ;;   # interrupts back before the grey push
        no_yield_results) d=$d-mkneg9; cflags+=(-DKRAKEN_MARKER_NEG=9) ;;     # a yield's routine results are not greyed (4-8 are taken)
        no_field_recolour) d=$d-mkneg10; cflags+=(-DKRAKEN_MARKER_NEG=10) ;;  # (a) off: scanned fields keep their colour
        no_root_recolour) d=$d-mkneg11; cflags+=(-DKRAKEN_MARKER_NEG=11) ;;   # (b) off: roots keep their colour
        two_colours) d=$d-mkneg12; cflags+=(-DKRAKEN_MARKER_NEG=12) ;;        # marking colours of period 2
        no_source_map) d=$d-mkneg13; cflags+=(-DKRAKEN_MARKER_NEG=13) ;;      # (b) writes synthesized registers back
        skip_tams_if_pending) d=$d-mkneg19; cflags+=(-DKRAKEN_MARKER_NEG=19) ;;  # Place's black arm makes no TAMS record
        young_marked) d=$d-mkyoung; cflags+=(-DKRAKEN_MARKER_NEG=20) ;;       # no young test: young objects marked
        skip_one_walk) d=$d-mkneg18; cflags+=(-DKRAKEN_MARKER_NEG=18)       # the stopped walk skips one thread's roots once (14-17 are taken)
          if [ "$MARKER_NEG18_GEN" != 0 ]; then d=${d}g$MARKER_NEG18_GEN; cflags+=(-DKRAKEN_MARKER_NEG18_GEN=$MARKER_NEG18_GEN); fi
          if [ "$MARKER_NEG18_RUN" = 1 ]; then d=${d}r; cflags+=(-DKRAKEN_MARKER_NEG18_RUN=1); fi ;;
      esac
      if [ "$MARKER_CENSUS" = 1 ]; then d=$d-mkcen; cflags+=(-DKRAKEN_MARKER_CENSUS=1); fi  # the young-record detectors (mark_x64.h)
      if [ "$MARKQ_STATS_CHECK" = 1 ]; then d=$d-mqsc; cflags+=(-DKRAKEN_MARKQ_STATS_CHECK=1); fi  # per-CPU sums vs the shared words (markq_x64.h)
      if [ "$MARKQ_NEG" != none ]; then d=$d-mqneg-${MARKQ_NEG//_/}; cflags+=(-DKRAKEN_MARKQ_NEG_$MARKQ_NEG=1); fi
      if [ "$MARKQ_SELFTEST" = 1 ]; then d=$d-mqtest1; srcs+=(markq_selftest_x64); cflags+=(-DKRAKEN_MARKQ_SELFTEST=1); fi  # the chunk pool's self-test (markq_pool_x64.h)
      if [ "$MARKQ_SELFTEST" = 5 ]; then d=$d-mqtest5; cflags+=(-DKRAKEN_MARKQ_SELFTEST=5); srcs+=(markq_slice_selftest_x64); fi  # the slice drill
      if [ "$MARKQ_SELFTEST" = 2 ]; then d=$d-mqtest2; cflags+=(-DKRAKEN_MARKQ_SELFTEST=2); srcs+=(markq_steal_selftest_x64); fi  # the steal drill
      case "$MARKQ_SELFTEST" in 3|4) d=$d-mqtest$MARKQ_SELFTEST; cflags+=(-DKRAKEN_MARKQ_SELFTEST=$MARKQ_SELFTEST); srcs+=(markq_close_selftest_x64) ;; esac  # the close drills
      if [ "$MARKER_TAMS_GAP_US" != 0 ]; then d=$d-tamsgap$MARKER_TAMS_GAP_US; cflags+=(-DKRAKEN_MARKER_TAMS_GAP_US=$MARKER_TAMS_GAP_US); fi  # the heal TAMS arm's order test
      if [ "$HEAL_TAG_PERIOD" != 0 ]; then d=$d-tagp$HEAL_TAG_PERIOD; cflags+=(-DKRAKEN_HEAL_TAG_PERIOD=$HEAL_TAG_PERIOD); fi  # the young tags' period (heal_mark_x64.h)
      if [ "$HEAL_TAG_NEG" = no_sweep ]; then d=$d-tagpneg1; cflags+=(-DKRAKEN_HEAL_TAG_NEG=1); fi  # the rollover's tag sweep not run
      if [ "$MARK_TW_TIME" = 1 ]; then d=$d-twt; cflags+=(-DKRAKEN_MARK_TW_TIME=1); fi  # the per-generation timing (mark_x64.h)
      if [ "$CPU_MASK_NEG" = no_write ]; then d=$d-cpumaskneg1; cflags+=(-DKRAKEN_CPU_MASK_NEG=1); fi  # the CPU's mask word never written
      if [ "$CPU_MASK_PROBE" = 1 ]; then d=$d-cpumaskprobe; cflags+=(-DKRAKEN_CPU_MASK_PROBE=1); fi  # the CPU's mask word read back (phase_x64.h)
      if [ "$GC_CLOSURE_CHECK" = 1 ]; then
        d=$d-ccheck
        srcs+=(closure_check_x64)  # the closure-check lever (closure_check_x64.h)
        cflags+=(-DKRAKEN_GC_CLOSURE_CHECK=1)
        if [ "$GC_CLOSURE_CHECK_NEG" = drop_root ]; then d=$d-ccheckneg1; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=1); fi
        if [ "$GC_CLOSURE_CHECK_NEG" = drop_pair ]; then d=$d-ccheckneg2; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=2); fi
        if [ "$GC_CLOSURE_CHECK_NEG" = drop_name ]; then d=$d-ccheckneg3; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=3); fi
        if [ "$GC_CLOSURE_CHECK_NEG" = judge_overflow ]; then d=$d-ccheckneg4; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=4); fi
        if [ "$GC_CLOSURE_CHECK_NEG" = drop_heap_pair ]; then d=$d-ccheckneg5; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=5); fi
        if [ "$NAME_EDGE_NEG_N" != 0 ]; then d=$d-nedgeneg$NAME_EDGE_NEG_N; cflags+=("-DKRAKEN_NAME_EDGE_NEG=$NAME_EDGE_NEG_N"); fi
        if [ "$GC_CLOSURE_CHECK_NEG" = drop_l ]; then d=$d-ccheckneg6; cflags+=(-DKRAKEN_GC_CLOSURE_CHECK_NEG=6); fi
      fi
    fi
    if [ "$GC_LOADPASS_NEG" = skip ]; then
      d=$d-gclpneg
      cflags+=(-DKRAKEN_GC_LOADPASS_NEG=1)
    fi
    if [ "$GC_LOADMAPS_NEG" = skip ]; then
      d=$d-gclmneg
      cflags+=(-DKRAKEN_GC_LOADMAPS_NEG=1)
    fi
    if [ "$LOAD_BUMP_NEG" = refuse ]; then
      d=$d-loadbumpneg
      cflags+=(-DKRAKEN_LOAD_BUMP_NEG=0x10000000000ULL)
    fi
    if [ "$LOAD_BUMP_NEG" = identity ]; then
      d=$d-loadbumpidneg
      cflags+=(-DKRAKEN_LOAD_BUMP_IDENTITY_NEG=1)
    fi
    if [ "$UNIT_RO_NEG" = identity ]; then
      d=$d-uroneg
      cflags+=(-DKRAKEN_UNIT_RO_NEG=1)
    fi
    if [ "$UNIT_RO_NEG" = window ]; then
      d=$d-uronegw
      cflags+=(-DKRAKEN_UNIT_RO_NEG=2)
    fi
    if [ "$UNIT_RO_NEG" = text ]; then
      d=$d-uronegt
      cflags+=(-DKRAKEN_UNIT_RO_NEG=3)
    fi
    if [ "$DOMGC_BUMP_NEG" = refuse ]; then
      d=$d-domgcbumpneg
      cflags+=(-DKRAKEN_DOMGC_BUMP_NEG=1)
    fi
    if [ "$KABI_NODOM_NEG" = leave26 ]; then
      d=$d-nodomneg26
      cflags+=(-DKRAKEN_KABI_NODOM_NEG=1)
    fi
    if [ "$GC_PAIRS_USE_TEST" = 1 ]; then
      d=$d-pairsuse
      cflags+=(-DKRAKEN_GC_PAIRS_USE_TEST=1)
    fi
    # Morestack's test images (before TRAP_IST1's suffix and the AP entry's path).
    if [ "$RAW_UNIT_MS_PATCH" != 0 ]; then
      d=$d-msneg$RAW_UNIT_MS_PATCH
    fi
    if [ "$UNIT_TRAP_PATCH" != none ]; then d=$d-utrap$UNIT_TRAP_PATCH; fi
    if [ "$UNIT_TRAP_NEG" = no_route ]; then d=$d-utrapneg1; cflags+=(-DKRAKEN_UNIT_TRAP_NEG=1); fi  # runtime_x64.h
    if [ "$UNIT_TRAP_NEG" = fs_tcb ]; then d=$d-utrapneg2; cflags+=(-DKRAKEN_UNIT_TRAP_NEG=2); fi
    if [ "$UNIT_TRAP_LATE" = 1 ]; then d=$d-utraplate; cflags+=(-DKRAKEN_UNIT_TRAP_LATE=1); fi  # thread_x64.h
    if [ "$UNIT_TRAP_LINE" = 1 ]; then d=$d-utrapline; cflags+=(-DKRAKEN_UNIT_TRAP_LINE=1); fi
    if [ "$UNIT_TRAP_STK" = 1 ]; then d=$d-utrapstk; cflags+=(-DKRAKEN_UNIT_TRAP_STK=1); fi
    if [ "$MSTEST" != 0 ]; then
      d=$d-mstest$MSTEST
      cflags+=("-DKRAKEN_MSTEST=$MSTEST")
    fi
    if [ "$SIDEMAP_NEG" = short ]; then d=$d-smneg1; cflags+=(-DKRAKEN_SIDEMAP_NEG=1); fi  # sidemap_x64.cc
    if [ "$SIDEMAP_NEG" = norun ]; then d=$d-smneg2; cflags+=(-DKRAKEN_SIDEMAP_NEG=2); fi
    # Last, after every other suffix (qemu_smoke.py, image_dir).
    if [ "$TRAP_IST1" = 1 ]; then
      d=$d-trapist1
    fi
    case "$MTRR_NEG" in
      force) d=$d-mtrrforce; cflags+=("-DKRAKEN_MTRR_NEG=1") ;;
      uc_ram) d=$d-mtrrucram; cflags+=("-DKRAKEN_MTRR_NEG=2") ;;
      pat_ram) d=$d-mtrrpatram; cflags+=("-DKRAKEN_MTRR_NEG=3") ;;
    esac
    if [ "$MTRR_REFUSE" = 0 ]; then
      d=$d-mtrrreport
    fi
    if [ "$PANIC_LINE0" = 1 ]; then
      d=$d-panicl0
      cflags+=(-DKRAKEN_PANIC_LINE=0)
    fi
    if [ "$SECTION_GC" = 1 ]; then
      d=$d-secgc
      cflags+=(-ffunction-sections -fdata-sections)
    fi
    # The board check's knobs, last of all (qemu_smoke.py --board-no-dma, --board-inv-time).
    if [ "$BOARD_IOMMU_CHECK" = 1 ] && [ "$BOARD_DMA_TEST" = 0 ]; then d=$d-bnodma; fi
    if [ "$BOARD_INV_TIME" = 1 ]; then d=$d-binv; fi
    cflags+=("-DKRAKEN_MTRR_REFUSE=$MTRR_REFUSE")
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
    if [ "$RAW_UNIT_MISALIGN" != 0 ]; then
      d=$d-rumis$RAW_UNIT_MISALIGN
      cflags+=("-DKRAKEN_RAW_UNIT_MISALIGN=$RAW_UNIT_MISALIGN")
    fi
    cflags+=("-DKRAKEN_GC_VERIFY=$GC_VERIFY")
    cflags+=("-DKRAKEN_COLLECTING=$COLLECTING")  # derived above (Place's kernel-code refill check)
    cflags+=("-DKRAKEN_GC_VERIFY_EVERY=$GC_VERIFY_EVERY")
    if [ "$GC_VERIFY_KNEG_N" != 0 ]; then
      cflags+=("-DKRAKEN_GC_VERIFY_KNEG=$GC_VERIFY_KNEG_N")
    fi
    if [ "$GC_VERIFY_APFIRST" = 1 ]; then
      cflags+=("-DKRAKEN_GC_VERIFY_APFIRST=1")
    fi
    if [ "$GC_VERIFY_ALLCPU" != 0 ]; then
      cflags+=("-DKRAKEN_GC_VERIFY_ALLCPU=$GC_VERIFY_ALLCPU")
    fi
    if [ -n "$GC_VERIFY_BP" ]; then
      cflags+=("-DKRAKEN_GC_BP_SITES=$(echo $GC_VERIFY_BP | tr ' ' ',')")
    fi
    cflags+=("-DKRAKEN_DEVMEM_POOL_MB=$DEVMEM_POOL_MB")
    cflags+=("-DKRAKEN_HEAP_MB=$HEAP_MB")
    cflags+=("-DKRAKEN_BLOCK_KB=$BLOCK_KB")
    cflags+=("-DKRAKEN_BOARD_IOMMU_CHECK=$BOARD_IOMMU_CHECK")
    cflags+=("-DKRAKEN_BOARD_IOMMU_VENDOR=0x${BOARD_IOMMU_DEVICE%%:*}")
    cflags+=("-DKRAKEN_BOARD_IOMMU_DEVICE=0x${BOARD_IOMMU_DEVICE##*:}")
    cflags+=("-DKRAKEN_BOARD_READOUTS=$BOARD_READOUTS")
    cflags+=("-DKRAKEN_BOARD_COUNTDOWN_S=$BOARD_COUNTDOWN_S")
    cflags+=("-DKRAKEN_BOARD_DMA_TEST=$BOARD_DMA_TEST")
    cflags+=("-DKRAKEN_BOARD_INV_TIME=$BOARD_INV_TIME")
    cflags+=("-DKRAKEN_TSC_CHECK_TEST=$TSC_CHECK_TEST")
    cflags+=("-DKRAKEN_TSC_CHECK_SKEW=${TSC_CHECK_SKEW}LL")
  fi
}

# DOMAINS or COLOURS: slot 38's leaf runs on the unit's stack and may run in an interrupt
# handler, so heal_x64.obj is checked after its compile:
# HealLeaf's frame is static and at most kHealLeafStack (256) bytes (-fstack-usage), and
# the object's undefined symbols are exactly the allowed ones: UnitFault (its fault paths),
# the leaf routines of heal_ord_x64.asm (each a leaf that pushes at most one quadword, so a call
# adds at most 16 bytes, counted against kHealLeafStack with the frame) and the data words it reads (with DOMAINS domain_x64.cc's frame list
# and entry.asm's LineEntry records and line-slot bound for a line handler's heal,
# stub_x64.cc's IST size; with COLOURS colours_x64.cc's phase word; with HEAL_MARK heal_mark_x64.cc's gHealMark and gHealMarkCpu); also Panic,
# called only from HealCycleBegin (thread context, never the leaf); no memcpy, memset,
# __stack_chk or any other routine. A direct jump to a symbol is only SccKabiLeaf38's to HealLeaf.
# The quiescence bracket (heal_x64.cc, HealLeaf): HealLeaf's first call is its one HealIrqSave,
# and every ret ends a straight run that starts at a call of HealIrqRestore (no jump lands
# inside the run), so every return path restores.
HEAL_ORD_RE='^Heal(Load32|Load64|Store64|Or64|And64|Inc64|IncLocal64|Cas64|Cas128|Bts64|IrqSave|IrqRestore)$'
heal_check() {
  local su="$1/heal_x64.su" bad
  # (awk runs END after an exit in a rule, so the verdict is decided in END alone)
  if ! awk -F'\t' '$1 ~ /:HealLeaf$/ { found = 1; if ($3 != "static" || $2 + 16 > 256) bad = 1 }
                    END { exit (found && !bad) ? 0 : 1 }' "$su"; then
    echo "heal_x64: HealLeaf's frame is not static or exceeds 240 bytes (256 with a heal_ord call) ($su):" >&2
    cat "$su" >&2
    exit 1
  fi
  bad=$(nm -u "$1/heal_x64.obj" | awk '{print $NF}' |
        awk -v dom="$DOMAINS" -v col="$COLOURS" -v hm="$([ "$HEAL_MARK" = 1 ] || [ "$HEAL_MARK_DOM7" = 1 ] && echo 1 || echo 0)" -v ord="$HEAL_ORD_RE" '
          $0 == "_Z9UnitFaultyyPKc" || $0 == "gIsrStackBytes" || $0 ~ ord { next }
          dom == 1 && ($0 == "gDomFrames" || $0 == "gDomFrameCount") { next }
          dom == 1 && $0 == "gLineCpu" { next }
          $0 == "gLineSlotsBase" || $0 == "gLineSlotsCount" { next }  # the slot bound of HealLineEnv (every image)
          $0 == "_Z5PanicPKc" { next }
          col == 1 && $0 == "gGcPhase" { next }
          hm == 1 && ($0 == "gHealMark" || $0 == "gHealMarkCpu") { next }
          { print }')
  if [ -n "$bad" ]; then
    echo "heal_x64: undefined symbols outside the allowlist: $bad" >&2
    exit 1
  fi
  # Every call in the object is a direct call to UnitFault or a heal_ord_x64.asm leaf, or (HealCycleBegin and
  # HealLineEnv, kernel callers only) to Panic: no
  # indirect call or jump, no other callee; a jump to a symbol is SccKabiLeaf38's tail jump to HealLeaf.
  bad=$(objdump -dr --no-show-raw-insn "$1/heal_x64.obj" |
        awk -v ord="$HEAL_ORD_RE" '/^[0-9a-f]+ <[^>]*>:$/ { fn = $2; gsub(/[<>:]/, "", fn); c = j = 0; next }
             /\t(rex\.W )?(call|jmp)[a-z]* +\*/ { print "indirect: " $0; next }
             /\tcall/ { c = 1; next }
             /\tjmp/ { j = 1; next }
             c && /IMAGE_REL_AMD64/ { if ($NF != "_Z9UnitFaultyyPKc" && $NF !~ ord &&
                                         !($NF == "_Z5PanicPKc" && (fn == "_Z14HealCycleBeginRK13HealCycleDesc" || fn == "HealLineEnv")))
                                       print "callee: " fn " -> " $NF; c = 0; next }
             j && /IMAGE_REL_AMD64/ { if (!($NF == "HealLeaf" && fn == "SccKabiLeaf38")) print "jump: " fn " -> " $NF;
                                      j = 0; next }
             { c = j = 0 }')
  if [ -n "$bad" ]; then
    echo "heal_x64: a call that is not a direct call to UnitFault: $bad" >&2
    exit 1
  fi
  bad=$(objdump -dr --no-show-raw-insn "$1/heal_x64.obj" |
        awk '/^[0-9a-f]+ <[^>]*>:$/ { infn = ($2 == "<HealLeaf>:"); c = 0; next }
             !infn { next }
             /^ *[0-9a-f]+:\t/ { a = strtonum("0x" substr($1, 1, length($1) - 1)) }
             /^ *[0-9a-f]+:\tj[a-z]+ +[0-9a-f]+ </ { tgt[strtonum("0x" $3)] = 1 }
             /\tcall/ { c = 1; ca = a; next }
             c && /IMAGE_REL_AMD64/ { c = 0; n++
               if ($NF == "HealIrqSave") { saves++; if (n != 1) print "HealIrqSave is not the first call" }
               last = $NF; lasta = ca; next }
             { c = 0 }
             /\tret/ { rets++; if (last != "HealIrqRestore") print "a ret whose last call is not HealIrqRestore"
                        else { nr++; from[nr] = lasta; to[nr] = a } }
             END { if (saves != 1 || rets < 1) print saves + 0 " HealIrqSave, " rets + 0 " ret"
                   for (k in tgt) for (r = 1; r <= nr; r++) if (k + 0 > from[r] && k + 0 <= to[r])
                     printf "a jump into the restore-ret run at %x\n", k }')
  if [ -n "$bad" ]; then
    echo "heal_x64: HealLeaf's interrupts-masked bracket: $bad" >&2
    exit 1
  fi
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
  # SECTION_GC=1: the unreferenced sections dropped, none folded.
  if [ "$isa" = x64 ] && [ "$SECTION_GC" = 1 ]; then ldflags+=(/opt:ref /opt:noicf); fi
  # The default unit is the collection diagnostic (runtime/efi/units/lvb/hello): its churn runs out of heap in an image
  # that releases nothing, so such an image (GC_RECLAIM=0 and GC_RECLAIM_TEST=0, however reached, at any HEAP_MB)
  # refuses it and names the print-only unit. A path test, not bytes: RAW_UNIT unset or naming
  # runtime/efi/units/lvb/hello/raw; a copy elsewhere is not refused. It comes after every recipe and knob check (the
  # top level's, then isa_config's) and before the image's first output, so a recipe with its own refusal fails on that
  # first.
  if [ "$GC_RECLAIM" = 0 ] && [ "$GC_RECLAIM_TEST" = 0 ] &&
     [ "$RAW_UNIT" = "$(cd "$ROOT/runtime/efi/units/lvb/hello" && pwd)/raw" ]; then
    echo "RAW_UNIT: runtime/efi/units/lvb/hello (the default unit, a collection diagnostic) needs an image" \
      "that releases (GC_RECLAIM=1 or GC_RECLAIM_TEST=1); an image that releases nothing takes" \
      "RAW_UNIT=runtime/efi/units/lvb/hellomin/raw" >&2
    exit 2
  fi
  mkdir -p "$d"
  # GB-6's pixel shaders (BOARD_GFX_RCS=1): assembled and checked against
  # their pins into the output directory (gfx_kernels/gb6_kernels.py).
  if [ "$isa" = x64 ] && [ "$BOARD_GFX_RCS" = 1 ]; then
    python3 -B "$ROOT/runtime/efi/stub/gfx_kernels/gb6_kernels.py" "$d/gb6_kernels.h" | sed 's/, sha256 .*, pin/, pin/' ||
      { echo "BOARD_GFX_RCS: the kernels do not match their pins (gfx_kernels/kernels.sha256)" >&2; rm -f "$d/gb6_kernels.h"; exit 2; }
    cflags+=("-DKRAKEN_GB6_KERNELS=\"$d/gb6_kernels.h\"")
  fi
  if [ "$isa" = x64 ]; then
    "$NASM" --reproducible -f win64 "${entry_nasm_defs[@]}" "${TLB_NASM_DEFS[@]}" "${RSEQ_NASM_DEFS[@]}" -o "$d/entry.obj" "$ROOT/runtime/efi/stub/entry.asm"
    objs+=("$d/entry.obj")
    "$NASM" --reproducible -f win64 "${TLB_NASM_DEFS[@]}" -o "$d/runtime.obj" "$ROOT/runtime/efi/stub/runtime.asm"
    objs+=("$d/runtime.obj")
    # The allocation fast path and its window (stub/alloc_fast_x64.asm, a trusted file): the defines its
    # test and report arms take.
    alloc_fast_nasm_defs=()
    if [ "$ALLOC_SELFTEST" = 1 ]; then alloc_fast_nasm_defs+=(-dKRAKEN_ALLOC_SELFTEST); fi
    if [ "$ALLOC_PLACE_COUNT" = 1 ]; then alloc_fast_nasm_defs+=(-dKRAKEN_ALLOC_PLACE_COUNT); fi
    if [ "$COLOUR_ALLOC_FAST" = 1 ]; then
      alloc_fast_nasm_defs+=(-dKRAKEN_COLOUR_ALLOC_FAST)
      if [ "$COLOUR_NEG_N" = 3 ]; then alloc_fast_nasm_defs+=(-dKRAKEN_COLOUR_NEG3); fi
      if [ "$ALLOC_FAST_NEG" = slow ]; then alloc_fast_nasm_defs+=(-dKRAKEN_ALLOC_FAST_NEG_SLOW); fi
      # the kDomLargeBytes test (dom_alloc_x64.cc)
      if [ "$DOMAINS" = 1 ]; then alloc_fast_nasm_defs+=(-dKRAKEN_DOMAINS); fi
      # the in-flight audit: as KRAKEN_RSEQ_ENTRIES
      case "$ALLOC_FAST_NEG:$DOM_ALLOC_AUDIT:${RSEQ_NEG:-none}" in
        none:0:none|slow:0:none) ;;
        *) alloc_fast_nasm_defs+=(-dKRAKEN_RSEQ_ENTRIES) ;; esac
      case "$ALLOC_FAST_NEG" in
        dom_wide) alloc_fast_nasm_defs+=(-dKRAKEN_ALLOC_FAST_DOM_WIDE) ;;
      esac
    fi
    "$NASM" --reproducible -f win64 "${alloc_fast_nasm_defs[@]}" -o "$d/alloc_fast.obj" "$ROOT/runtime/efi/stub/"alloc_fast_x64.asm
    objs+=("$d/alloc_fast.obj")
    # The spin locks' instructions (stub/ord_x64.asm, K-ORD 1a): every image.
    # ord_nasm_defs: the defines ord_x64.asm's conditional routines take
    # (DOMAINS: DomParkKilled's entry; DOMAINS K6: CfgUpdate16OrGone); empty
    # elsewhere, so that its object is the same as without them.
    ord_nasm_defs=()
    if [ "$IOAPIC_TEST" = no_ret ]; then ord_nasm_defs+=(-dKRAKEN_IOAPIC_NEG_NO_RET); fi
    if [ "$DOMAINS" = 1 ]; then ord_nasm_defs+=(-dKRAKEN_DOMAINS); fi
    if [ "$DOMAINS_K6" = 1 ]; then ord_nasm_defs+=(-dKRAKEN_DOMAINS_K6); fi
    # Load16: the images with a 16-byte pair reader (DOMAINS K6: line_storm_x64's
    # torn-rebind line and the devmem and kmsi self-tests; DOM_SELFTEST=6:
    # domgc_x64; LINE_PLACE_TEST: line_selftest_x64's closure count; the marker:
    # the marker's line closures, marker_roots_x64); LineStopWaitLoad16: LINE_STOP_TEST.
    if [ "$DOMAINS_K6" = 1 ] || { [ "$DOMAINS" = 1 ] && { [ "$DOM_SELFTEST" = 6 ] || [ "$K7B_N" != 0 ]; }; } ||
       [ "$LINE_PLACE_TEST_N" != 0 ] || [ "$MARKER" = 1 ]; then
      ord_nasm_defs+=(-dKRAKEN_LOAD16)
    fi
    if [ "$LINE_STOP_TEST" != 0 ]; then ord_nasm_defs+=(-dKRAKEN_LINE_STOP_TEST); fi
    if [ "$SLOT_NEG" = no_state_test ]; then ord_nasm_defs+=(-dKRAKEN_SLOT_NEG_NO_STATE); fi
    "$NASM" --reproducible -f win64 "${ord_nasm_defs[@]}" "${TLB_NASM_DEFS[@]}" "${RSEQ_NASM_DEFS[@]}" -o "$d/ord_x64.obj" "$ROOT/runtime/efi/stub/ord_x64.asm"
    objs+=("$d/ord_x64.obj")
    # The domain pairs' instructions (stub/dom_ord_x64.asm): DOMAINS images.
    if [ "$DOMAINS" = 1 ]; then
      "$NASM" --reproducible -f win64 -o "$d/dom_ord_x64.obj" "$ROOT/runtime/efi/stub/dom_ord_x64.asm"
      objs+=("$d/dom_ord_x64.obj")
    fi
    # The CPUs' cooperation instructions (stub/smp_ord_x64.asm): every image.
    # smp_ord_nasm_defs: SPAWN_NEG's arm, and the round's routines below.
    smp_ord_nasm_defs=()
    smp_ord_nasm_defs+=("-dKRAKEN_SPAWN_NEG=${SPAWN_NEG_N:-0}")
    # The round's routines: the images that compile the round (thread_x64.h,
    # KRAKEN_SMP_ROUNDS: SMP_SELFTEST, UNIT_STOP_TEST or PHASE_HS).
    if [ "$SMP_SELFTEST" = 1 ] || [ "$UNIT_STOP_TEST" != 0 ] || [ "$PHASE_HS" = 1 ]; then smp_ord_nasm_defs+=(-dKRAKEN_SMP_ROUNDS); fi
    if [ "$SMP_NEG" = no_answer ]; then smp_ord_nasm_defs+=(-dKRAKEN_SMP_NO_ANSWER); fi
    # Slot 4's slot test (KRAKEN_UNIT_CHECKS): only in the images that try it.
    if [ "$isa" = x64 ] && [ "$UNPARK_SELFTEST" != 0 ]; then smp_ord_nasm_defs+=(-dKRAKEN_UNIT_CHECKS); fi
    if [ "$isa" = x64 ] && [ "$HEDGE_SELFTEST" != 0 ]; then smp_ord_nasm_defs+=(-dKRAKEN_UNIT_CHECKS); fi
    "$NASM" --reproducible -f win64 "${smp_ord_nasm_defs[@]}" -o "$d/smp_ord_x64.obj" "$ROOT/runtime/efi/stub/smp_ord_x64.asm"
    objs+=("$d/smp_ord_x64.obj")
    if [ "$DOMAINS" = 1 ] || [ "$COLOURS" = 1 ]; then  # the heal's and the phase word's accesses
      "$NASM" --reproducible -f win64 -o "$d/heal_ord_x64.obj" "$ROOT/runtime/efi/stub/heal_ord_x64.asm"
      objs+=("$d/heal_ord_x64.obj")
    fi
    # The page-flip image's instructions (stub/gfx_ord_x64.asm): BOARD_GFX_FLIP=1 only.
    # gfx_ord_nasm_defs: the GuC image's copy routine (empty elsewhere, so
    # that the page-flip image's object is the same as without it).
    if [ "$BOARD_GFX_FLIP" = 1 ]; then
      gfx_ord_nasm_defs=()
      if [ "$BOARD_GFX_GUC" = 1 ]; then gfx_ord_nasm_defs+=(-dKRAKEN_GFX_GUC); fi
      if [ "$BOARD_GFX_GUC" = 1 ] && [ "$GB5_TEST" = 2 ]; then gfx_ord_nasm_defs+=(-dKRAKEN_GB5_NO_SFENCE); fi
      "$NASM" --reproducible -f win64 "${gfx_ord_nasm_defs[@]}" -o "$d/gfx_ord_x64.obj" "$ROOT/runtime/efi/stub/gfx_ord_x64.asm"
      objs+=("$d/gfx_ord_x64.obj")
    fi
    # The GuC blob (BOARD_GFX_GUC=1): the checked bytes copied into the
    # image's own output directory, zero-padded to a multiple of 8 past the
    # end only, checked again (size, sha256 of the first BYTES bytes, the pad
    # all zero), then linked by gfx_guc_blob_x64.asm with -i that directory.
    # The undecompressed copy is removed after the check.
    if [ "$BOARD_GFX_GUC" = 1 ]; then
      guc_cat >"$d/guc_raw.bin" || { echo "BOARD_GFX_GUC_FILE: could not be read or decompressed (zstd -dc failed)" >&2; rm -f "$d/guc_raw.bin"; exit 2; }
      guc_pad=$(( (8 - BOARD_GFX_GUC_BYTES % 8) % 8 ))
      { cat "$d/guc_raw.bin"; head -c "$guc_pad" /dev/zero; } >"$d/guc_blob.bin"
      rm -f "$d/guc_raw.bin"
      if [ "$(wc -c <"$d/guc_blob.bin" | tr -d ' ')" != $(( BOARD_GFX_GUC_BYTES + guc_pad )) ] ||
         [ "$(head -c "$BOARD_GFX_GUC_BYTES" "$d/guc_blob.bin" | sha256sum | cut -d' ' -f1)" != "$BOARD_GFX_GUC_SHA256" ] ||
         [ "$(tail -c "$guc_pad" "$d/guc_blob.bin" | od -An -v -tx1 | tr -d ' 0\n')" != "" ]; then
        echo "BOARD_GFX_GUC_FILE: the copy in the output directory does not match the pins; nothing linked" >&2
        rm -f "$d/guc_blob.bin"; exit 2
      fi
      "$NASM" --reproducible -f win64 -i "$d/" -o "$d/gfx_guc_blob_x64.obj" "$ROOT/runtime/efi/stub/gfx_guc_blob_x64.asm"
      objs+=("$d/gfx_guc_blob_x64.obj")
    fi
    if [ "$LINE_SELFTEST" != 0 ] || [ "$DTIME_LINE" = 1 ]; then  # DTIME_LINE: its handler
      line_nasm_defs=()  # LINE_PLACE_TEST: its handler (empty elsewhere: the object as before)
      if [ "$LINE_PLACE_TEST_N" != 0 ]; then line_nasm_defs+=(-dKRAKEN_LINE_PLACE_TEST); fi
      "$NASM" --reproducible -f win64 "${line_nasm_defs[@]}" -o "$d/line_selftest.obj" "$ROOT/runtime/efi/stub/line_selftest.asm"
      objs+=("$d/line_selftest.obj")
    fi
    if [ "${RSEQ_SELFTEST:-0}" = 1 ]; then
      # The restartable sequences' self-test's windows (rseq_selftest_x64.h).
      "$NASM" --reproducible -f win64 -o "$d/rseq_selftest.obj" "$ROOT/runtime/efi/stub/rseq_selftest.asm"
      objs+=("$d/rseq_selftest.obj")
    fi
    if [ "$TIMER_SELFTEST" = 4 ]; then
      tl_nasm_defs=()
      case "$TIMER_NEG" in
        no_bound_store|drop_no_recheck|no_rescan|push_nolock) tl_nasm_defs+=("-dTL_NEG_$(echo "$TIMER_NEG" | tr a-z A-Z)") ;;
      esac
      "$NASM" --reproducible -f win64 "${tl_nasm_defs[@]}" -o "$d/timer_lib_asm_x64.obj" "$ROOT/runtime/efi/stub/timer_lib_x64.asm"
      objs+=("$d/timer_lib_asm_x64.obj")
    fi
    if [ "$DB_SELFTEST" = 1 ] || [ "$DTIME_REDRIVE" = 1 ]; then  # DTIME_REDRIVE: DbSafeRdmsr, DbGpEntry
      "$NASM" --reproducible -f win64 -o "$d/db_selftest.obj" "$ROOT/runtime/efi/stub/db_selftest.asm"
      objs+=("$d/db_selftest.obj")
    fi
    # The device-memory self-test's virtio send (stub/devmem_selftest.asm): the
    # images that build devmem_selftest_x64.
    if [ "$DEVMEM_SELFTEST" = 1 ] || [ "$DEVMEM_TIMING" = 1 ]; then
      "$NASM" --reproducible -f win64 -o "$d/devmem_selftest.obj" "$ROOT/runtime/efi/stub/devmem_selftest.asm"
      objs+=("$d/devmem_selftest.obj")
    fi
    if [ "$DOMAINS" = 1 ]; then
      "$NASM" --reproducible -f win64 -o "$d/dom_x64.obj" "$ROOT/runtime/efi/stub/dom_x64.asm"
      objs+=("$d/dom_x64.obj")
    fi
    if [ "$DOMAINS_OPASS" = 1 ]; then
      "$NASM" --reproducible -f win64 -o "$d/pass_x64.obj" "$ROOT/runtime/efi/stub/pass_x64.asm"
      objs+=("$d/pass_x64.obj")
    fi
    "$NASM" --reproducible -f bin "${ap_nasm_defs[@]}" -o "$d/ap_entry.bin" "$ROOT/runtime/efi/stub/ap_entry.asm"
  fi
  for src in "${srcs[@]}"; do
    compile_cmd "$src"
    if [ "$src" = heal_x64 ]; then cmd+=(-fstack-usage); fi
    "${cmd[@]}"
    objs+=("$d/$src.obj")
    if [ "$src" = heal_x64 ]; then heal_check "$d"; fi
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
  # No compiler runtime helper (__udivti3, __chkstk, ...): with /nodefaultlib it
  # would be an undefined symbol, so name it first (efi_libcall_check.py).
  python3 "$ROOT/runtime/efi/efi_libcall_check.py" "${objs[@]}"
  "$LLDLINK" /nologo /subsystem:efi_application /entry:efi_main /nodefaultlib \
    /Brepro /dynamicbase /base:0x10000000 ${ldflags[@]+"${ldflags[@]}"} /out:"$d/stub.efi" "${objs[@]}"
  local esp_args=()
  if [ "$isa" = x64 ] && [ "$IMGB" = 1 ]; then
    # IMG-B: the files mkimgb.py checks against their units' constants, in
    # the manifest's order, then the test image's extra arguments.
    rm -rf "$d/imgb"
    local mk=()
    [ "$IMGB_BOARD" = 1 ] && mk+=(--board)
    local u
    for u in $IMGB_USER; do mk+=(--user "$u"); done
    python3 "$ROOT/tools/imgb/mkimgb.py" ${mk[@]+"${mk[@]}"} "$d/imgb"
    mapfile -t esp_args <"$d/imgb/mkesp.args"
    if [ -n "$IMGB_ESP_ARGS" ]; then
      local extra=()
      mapfile -t extra <"$IMGB_ESP_ARGS"
      esp_args+=("${extra[@]}")
    fi
  fi
  python3 "$ROOT/runtime/efi/mkesp.py" "$d/esp.img" "$boot" "$d/stub.efi" ${esp_args[@]+"${esp_args[@]}"}
  # knobs.txt: this image's board check knobs, written as it is built, one
  # -DKRAKEN_BOARD_* flag per line ("none" if it has none, as every a64
  # image); qemu_smoke.py --board-check reads it from the directory it boots.
  # Not in the image.
  local knobs=knobs.txt
  if [ "$isa" = x64 ] && [ "$BOARD_IOMMU_CHECK" = 1 ]; then
    printf '%s\n' "${cflags[@]}" | sed -n 's/^-DKRAKEN_\(BOARD_[A-Z_]*=.*\)$/KRAKEN_\1/p' >"$d/$knobs"
  else
    echo none >"$d/$knobs"
  fi
  # confined (x64): DMAR_ALL_UNITS=1 or DOMAINS=1, the images in which a
  # unit that cannot remap interrupts or translate stops the boot
  # (stub/dmar_x64.cc kConfined); the stub prints the same line.
  local confined=""
  if [ "$isa" = x64 ]; then
    if [ "$DMAR_ALL_UNITS" = 1 ] || [ "$DOMAINS" = 1 ]; then confined="; confined: yes"; else confined="; confined: no"; fi
  fi
  echo "built $d/stub.efi ($(wc -c <"$d/stub.efi" | tr -d ' ') bytes; sha256 $(sha256sum "$d/stub.efi" | cut -c1-16)$confined)"
}

if [ "$IMGB" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "IMGB=1: x64 only (build.sh x64)" >&2; exit 2
fi
if [ "$DOMAINS" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "DOMAINS=1: x64 only (build.sh x64)" >&2; exit 2
fi
if [ "$DEVMEM_SELFTEST" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "DEVMEM_SELFTEST=1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DEVMEM_TIMING" = 1 ] && [ "${1:-all}" != x64 ]; then
  echo "DEVMEM_TIMING=1: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$DRIVE_POLICY_N" != 0 ] && [ -n "$GC_VERIFY_BP" ]; then
  # GC_VERIFY_BP's int3 handler runs kernel code on IST 1 without clearing
  # DR7 (gcmark_x64.cc); harmless (stops lie in unit text) but not worth a case.
  echo "DRIVE_POLICY: not with GC_VERIFY_BP" >&2
  exit 2
fi
if [ "$DRIVE_POLICY_N" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "DRIVE_POLICY=$DRIVE_POLICY: x64 only (build.sh x64)" >&2
  exit 2
fi
if [ "$TRAP_IST1" != 0 ] && [ "${1:-all}" != x64 ]; then
  echo "TRAP_IST1=$TRAP_IST1: x64 only (build.sh x64)" >&2
  exit 2
fi
if { [ "$MTRR_REFUSE" != 1 ] || [ "$MTRR_NEG" != none ]; } && [ "${1:-all}" != x64 ]; then
  echo "MTRR_REFUSE=$MTRR_REFUSE MTRR_NEG=$MTRR_NEG: x64 only (build.sh x64)" >&2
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
  # Its cold rows read the loaded unit's GC tables, and the stub loads only
  # scc --host raw output whose executable segment is whole 64 KiB granules
  # (stub_x64.cc, LoadRawUnit). The default RAW_UNIT is not in that form.
  if ! python3 - "$RAW_UNIT" <<'PY'
import struct, sys
d = open(sys.argv[1], "rb").read()
ok = d[:5] == b"\x7fELF\x02"
if ok:
    phoff, = struct.unpack_from("<Q", d, 0x20)
    n, = struct.unpack_from("<H", d, 0x38)
    x = [struct.unpack_from("<IIQQQQ", d, phoff + 56 * i) for i in range(n)]
    x = [(v, sz) for t, fl, off, v, pa, sz in x if t == 1 and fl & 1]
    ok = len(x) == 1 and x[0][0] % 0x10000 == 0 and x[0][1] % 0x10000 == 0 and x[0][1] > 0
sys.exit(0 if ok else 1)
PY
  then
    echo "DB_SELFTEST=1: RAW_UNIT ($RAW_UNIT) is not scc --host raw output in 64 KiB granules;" \
      "give one, as RAW_UNIT=\$PWD/.lake/board-rtl/rtl_a (make -C Scc/Test/rtl unit UNIT=rtl_a)" >&2
    exit 2
  fi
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
write_compdb
if [ "${1:-}" = compdb ]; then exit 0; fi
build_font
case "${1:-all}" in
  all) build_isa x64; build_isa a64 ;;
  *) build_isa "$1" ;;
esac
