# EFI runtime (manual path)

<table align="right" width="160">
  <tr><td><img src="fred.png" width="128" height="144"
    alt="a stuffed possum on a desk in a cardboard box"></td></tr>
  <tr><td><sub>project mascot fred. they live in the cardboard box of free
    e-waste outside the sysadmin's office. don't touch their garbage!</sub></td></tr>
</table>

The starting point for Kraken's raw runtime as a UEFI application on x86-64
and AArch64. On x86-64 the stub exits boot services, sets up paging, its
descriptor tables and the local APICs, sets up a modern virtio-net PCI
function if there is one (its registers mapped uncached, nothing else done
with it yet), starts the other CPUs, and runs the
`hello` unit (`runtime/efi/units/lvb/hello/raw`, hello1.w as a product unit, embedded in the image;
`RAW_UNIT=` for `build.sh` embeds another raw unit) on one thread on the boot
CPU, which prints `Hello, world` and halts. On AArch64 it prints its banner,
exits boot services and halts.

The general goals here are:
  * Investigate interoperability between managed and unmanaged languages and
    systems at a foundational level; develop techniques for system-level
    interop between languages like Rust and traditional high-trust but
    unsafe contexts like kernel code and device drivers
  * Build infrastructure for testing memory models, including weak memory,
    *and* special flavors of memory that are not well explored (such as
    the kind used to interact with hardware devices)
  * Explore programming language-level features that can be used to safely
    reason about weak and device memory on today's hardware, treating
    shared memory (between many kinds of participants) as a first-class feature

**Status: an unverified preview.** Nothing here is covered by any
correctness statements; it is ordinary C++ and assembly, tested only by
`qemu_smoke.py` and by booting it. Every x86-64 raw unit has the 24 kernel
routine slots (`SccKabiSlot`), or the first 17 for a unit from before slots
17-23 (rebind and the lend routines); the loader refuses a unit with any other
count and fills only the unit's slots. 12 routines are implemented; the other
12 (`scc_rt_alloc_tcb`, `scc_rt_exit_thread`, `scc_rt_thread_reserve`,
`scc_rt_thread_init`, `scc_rt_spawn`, and slots 17-23 for now) end the unit
with a fault frame, so only single-thread raw units (such as `hello1`) run. There is one thread,
on the boot CPU; the other CPUs start and idle.

This directory is **not** part of the Lean build, the merge gates or
`Scc/Test`. The certified tests keep running as Linux ELF binaries (x86-64
native, AArch64 under `qemu-aarch64`); nothing here boots a full system on
that path.

## Files

| File | What it is |
|---|---|
| `stub/stub.cc` | the stub's ISA-independent part, freestanding C++ (no exceptions, RTTI or runtime library): the font tables embedded as `FontData` (`.incbin`, about 3.8 MB) with `GetBitsForCharacter` to look glyphs up (checked at startup: a warning if the font has no `'?'`), banner on the firmware console, GetMemoryMap + ExitBootServices (retrying on a changed map key), then the halt loop |
| `stub/stub_x64.cc`, `stub/stub_a64.cc` | the per-ISA parts (`build.sh` compiles the image's one): `InitPlatform` (x64: TSC calibration from CPUID, the PIT or `Stall`), `halt_forever`, and on x64 the embedded AP startup code (`ApBootstrap`) and the raw-host `hello1` executable (`RawUnit`..`RawUnitEnd`: `Scc/Test/elf/hello1rawx64/hello1` byte for byte, 16 KiB aligned), which the stub loads before the other CPUs start (`LoadRawUnit`: read-only segments mapped in place, the writable segment copied, the unit's routine table checked, filled and made read-only; a unit without a valid table is refused and not run) and `CpuEntryPoint` runs on a thread on the boot CPU (`AllocThread`, `EnterThread`), with its start block (`BuildStartBlock`: no words for `hello1`; with `RAW_UNIT_START=virtio-net` for `build.sh`, the carved package of the virtio-net function `FindVirtioNet` accepted, with `RAW_UNIT_START=rtl8168` that of the 10ec:8168 function `FindRtl8168` accepted (the first, or the one `RTL_FUNCTION` names) and the TSC rate, whose words it shows, or the unit is not run); before any function is set up, `MaskIoApics` masks every redirection entry of every I/O APIC the MADT lists and prints how many were unmasked, so that no line interrupt bypasses remapping |
| `stub/stub.h` | what they share: `InitPlatform`, `halt_forever`, and `debug.h` |
| `stub/debug.h`, `stub/debug.cc` | debugging aids for every file of the stub: `EFIConOut`, `DV`, `cpu_relax`, and in debug images the debugger wait (`debug_wait`, `kraken_debug_wait`) that `kraken-attach` finds by name |
| `stub/x64.h` | x86-64 helpers: port I/O (`inb`, `outb`), `rdtsc`, control registers (`readcr0`, `writecr0`, `readcr3`, `writecr3`, `readcr4`, `writecr4`), `<cpuid.h>`, and local APIC and descriptor-table definitions |
| `stub/pci_x64.h`, `stub/pci_x64.cc` | x64: `FindVirtioNet` (its uncached mappings select PA3 = UC through PCD and PWT; IA32_PAT is `kKrakenPat`, `stub/x64.h`, loaded by `ProgramPat` in `stub_x64.cc` and by `ap_entry.asm`): walks PCI configuration space through ECAM (the MCFG table's ranges, remapped uncached) for the first modern virtio-net function (1af4:1041), sizes its BAR 4, finds its virtio structures (common, notify, ISR, device configuration) in BAR 4, maps the BAR uncached, turns memory decoding on and bus mastering off, and reads its MAC address; it refuses the function, saying why, when anything does not fit (a `notify_off_multiplier` other than 4, for one). Also `FindCapability` (a function's capability list) and `EnableMsi` (MSI-X off, INTx off, then one MSI message, the address and data `DmarRemapInterrupt` returned; the capability read back); `FindMsixTable` (a function's MSI-X table: its BAR sized and mapped uncached) and `EnableMsix` (MSI off, INTx off, MSI-X on with the function masked, every entry masked, entry 0 written with that message and unmasked, the function unmasked); `BehindConventionalBridge` (a bridge above the function that is conventional PCI or PCI Express-to-PCI, so its requests may carry the bridge's requester id); `StopHandedOutBusMastering` (at every ending of the unit, exit, abort, fault or trap: Bus Master Enable cleared on each function bus mastering was turned on for and read back, so the function issues no new DMA or MSI; requests it issued before may still complete, so a future path that reuses its buffers must also wait for its pending transactions). Built into the x64 image |
| `stub/dmar_x64.h`, `stub/dmar_x64.cc` | x64: `SetupDMAR` reads the ACPI DMAR table (remapping units, reserved memory regions) and, for the function handed to the unit, sets up the remapping unit that covers it (Intel VT-d, legacy mode; invalidation through the invalidation queue, with a wait descriptor whose status write is polled, when the unit has one (ECAP.QI), else through the registers; the boot log prints the unit's version and which is used): a root table, a context entry for that function alone with a second-stage table that maps nothing yet, the global invalidations, translation on; it handles caching mode, refuses a function a reserved memory region names, and leaves units that cover no such function as the firmware left them; with `DMAR_ALL_UNITS=1` it takes over every unit instead (see Every remapping unit below). `PollDmarFaults` prints and clears the recorded faults (polled at fixed points, no fault interrupt). For device memory: `DmarPrepareRange` builds a domain's tables for a range once at boot, `DmarMapIdentity` (readable, and writable or not) and `DmarUnmap` write its leaf entries (bus address = physical address), with write-back when the unit does not snoop, write-buffer flushes when it asks, and IOTLB invalidation (after a map with caching mode, or when it changes a present entry's permissions; after an unmap always; draining, waited for): page-selective within the domain over the smallest size-aligned block of pages holding the range when the unit has CAP.PSI and the block's address mask is at most CAP.MAMV, domain-selective otherwise; the boot log says which the unit allows. Interrupt remapping: `SetupDMAR` turns it on in that unit with an empty table (compatibility format blocked, xAPIC destinations) and prints one line, `irq remap: on: ...`, or `irq remap: OFF (<reason>): interrupts NOT confined` when it cannot (see Interrupt remapping below); it stays on to the end. `DmarRemapInterrupt`, before the function's MSI or MSI-X is turned on, gives the interrupt the next table entry (fixed, edge, physical destination, source-id checked against the function's own requester id), invalidates that entry in the interrupt entry cache, prints the entry and the unit's status (IRES, CFIS), and returns the remappable message for it, or with remapping OFF the compatibility-format message. Interrupt faults print the entry's index. Built into the x64 image |
| `park/park5.w`, `park/park5_x64.s`, `park/run.sh` | x64: the park test: a raw unit whose main thread parks five times (`scc_rt_park`, slot 3: for threads on one CPU, the TCB's permit word, taken with interrupts masked, else `sti; hlt` and again; `scc_rt_unpark`, slot 4, a release store of the permit, also from an interrupt handler; `runtime_x64.cc`), its committed `scc --host raw` text, and the script that links it, builds the image with `PARK_TEST_TICKS` (the BSP's timer interrupt unparks the unit's main thread every so many ticks) and runs `qemu_smoke.py x64 --park-calls 5` |
| `stub/irq_x64.h`, `stub/irq_x64.cc` | x64: the interrupt vector registry: per vector a handler (System V convention, `KRAKEN_SCC_ABI`, as scc-compiled code will be), its word and a run count; `IrqAllocate` hands out device vectors from 0x40 up (a priority class above the timer's), and `InterruptStub` (`stub_x64.cc`) runs a registered vector's handler, then sends the EOI; `IrqPrintCounts`, at the unit's exit (`runtime_x64.cc`), one line per vector registered with a name and how many interrupts it took; also `IrqPrintCpuFeatures`, which prints at boot whether the CPU has AVX (aligned 16-byte loads and stores are then atomic) and whether it has NX (execute-disable is used only then; NX is not required). Device interrupts and every exception but NMI, #DF and #MC share IST 1, and the CPU restarts IST 1 at its top on each, so the invariant is: every exception taken in handler context (rsp inside IST 1) ends the unit and never returns. TrapStub (all of vectors 0-31, among them #DB, #UD, #GP and #PF: no page fault is resolved, since thread stacks are committed by the check, `stub/stack_x64.h`) never returns. A separate IST for device interrupts is not built yet |
| `stub/line_x64.h`, `stub/line_x64.cc` | x64: interrupt lines, native (WeakCore's binding start without line threads): a slot record per line made at boot (`LineCreate`: bind lock, closure {code, env}, vector, owner CPU), `scc_rt_rebind` (slot 17, `SccRtRebind`: checks the slot, the line word, the CPU and that the code is the unit's; with interrupts masked takes the lock, swaps the closure in one 16-byte store, releases the lock, then a self-IPI on the line's vector, so the new handler runs once when interrupts are unmasked, before rebind returns), and in `entry.asm` `LineEntry`, the interrupt-time call: one 16-byte load of the closure, `code(env)` with the System V convention on IST 1, every general register and the XSAVE state kept around it. Line slots are collector roots: each root walk marks every bound slot's env (`marker_roots_x64.cc` `MarkKernelRoots`) and recolours it in the slot (`MarkHealLineEnv`), and every closure exchange heals the new env (`HealLineEnv`) |
| `stub/line_selftest_x64.h`, `stub/line_selftest_x64.cc`, `stub/line_selftest.asm` | x64, only with `LINE_SELFTEST=1..4`: the line self-test, run as the unit's thread instead of the raw unit. A handler in the unit's convention (assembly: changes every general register and, with `vzeroall`, every vector register) is bound to a test line through slot 17, and the routines are called through their slot entries. 1: rebind returns {0, 0} and runs the handler once before it returns; a run interrupting thread code keeps every general register, rsp and a ymm upper half; the handler unparks the thread while it is parked in `scc_rt_park` and the thread's rbx, rbp, r12-r15, rsp and ymm upper half are kept; the second rebind returns the first closure. 2: the handler calls print, and the unit ends with a fault frame naming slot 2. 3: the handler faults (the page under IST 1), and the unit ends with a trap frame. 4: rebind with a wrong line word ends the unit with a fault frame naming slot 17. For `qemu_smoke.py --line-test N` |
| `stub/ir_selftest_x64.h`, `stub/ir_selftest_x64.cc` | x64, only with `IR_SELFTEST=1` or `3`: the interrupt remapping self-test, under QEMU with an `edu` device next to the virtio-net function. At boot it gives edu a context entry (one page mapped read-only) and remapping entries to the virtio-net function (0) and edu (1); before the unit runs it makes edu send its interrupt through its own entry (delivered), then forged messages, each of which must be blocked and recorded with its fault and deliver nothing: through the virtio-net function's entry (26h, source id), a not-present entry (22h), an entry beyond the table (21h), and, by a DMA write from edu to the interrupt address, data with a reserved bit set (20h); then its own entry again (delivered). Compatibility-format forgeries are not tested: QEMU does not model CFIS. With `IR_SELFTEST=3` (and `DMAR_ALL_UNITS=1`) no function is handed out and edu, alone, is under a blocking unit: no context entry, entry 0 of that unit's table; its interrupt through the entry is delivered, entry 255 is blocked (22h), a DMA write by edu is blocked (the page unchanged, a fault), and its entry delivers again |
| `stub/ir_forge_x64.h`, `stub/ir_forge_x64.cc` | x64, only with `IR_SELFTEST=2` and `RAW_UNIT_START=rtl8168`: the interrupt remapping forge, for a board with two RTL8168s (under QEMU, an `edu` device stands in). Another function under the handed-out RTL8168's unit, never handed out, sends messages it was not given: the handed-out function's own (blocked, fault 26h) and one in compatibility format (blocked, fault 25h; QEMU does not model CFIS, so there it is delivered), between two controls through an entry of its own (delivered). Then a summary screen for a photograph: each unit set up with its version and interrupt remapping line, the entries' handles, the case lines and `FORGE PASS` or `FORGE FAIL`, held 60 s before the unit runs |
| `rtl_irq_test.sh`, `rtl_irq_test.py` | x64: the RTL8168's MSI under QEMU. The script links the stage R-a unit (`Scc/Test/rtl/board/rtl_a_x64.s`), builds the image with it and `RAW_UNIT_START=rtl8168`, and runs the test with a `tools/rtldev` binary (`RTLDEV=`; that tool is not in this tree) as the NIC behind `vfio-user-pci`. Cases: `msi` and `msi-edge` (rtldev's `--irq-unmask-edge on`) need the stub's MSI line (on, INTx off, and the message in remappable format through the handle of an entry the stub printed for the BSP, the vector and the function's own source id; or, with `irq remap: OFF`, compatibility format for the BSP and the vector), the `irq remap` line, the unit's status with remapping on and compatibility format not allowed, the unit's link up and exit 0, rtldev's "interrupt" lines (at least one, none "not sent") the stub's count at the unit's end plus its pending-at-exit bit (an interrupt accepted after the unit's end, held in the IRR) equal to them, with at least one taken, and bus mastering off again for the function at the unit's end (its command register read back with Bus Master Enable clear); `intx`, the negative control, a function without MSI (rtldev `--intx-only`): refused, the unit not run, nothing sent, and the `msi` check must fail on it. Every case also needs the interrupt QEMU set up last for rtldev to be the one asked for. With `RTL_IRQ=msix` the image is built with MSI-X and the same cases check it: the table's BAR outside the unit's windows, MSI-X on and the function unmasked, entry 0 for the BSP and the vector and unmasked, every other entry masked, MSI off; `intx` is then refused for its missing MSI-X capability. With `RAW_UNIT_LINES=1` the image hands the unit the RTL8168's interrupt as a line (start version 4), and the one case, `lines`, needs the line made, the version 4 block with its slot and line word, and the stage R-a unit (compiled for version 3) refusing it with abort code 6. With `IR_SELFTEST=2` (and `DMAR_ALL_UNITS=1` if the image was built with it) the one case, `forge`, adds QEMU's `edu` and needs the msi checks, the forge's lines (26h blocked, the controls delivered, the 25h line BAD as QEMU does not model CFIS), exactly that one fault, and the summary screen |
| `drive_suite.sh` | x64: the safe-point drive's QEMU suite (`DRIVE_POLICY`, `SCHED_DRIVE`): builds each case's image and runs `qemu_smoke.py` with its `--drive*` flags, one case at a time, one of them a negative control that must trip the watchdog; a table of PASS/FAIL at the end. The raw units (`UNITS=`: spin7, grow3) are not built here |
| `stub/devmem_x64.h`, `stub/devmem_x64.cc` | x64: device memory, the kernel routines in slots 14-16 (`runtime_x64.h`; the next free slots after spawn, interrupt-line binding will come after them): `scc_rt_devmem_create` (device handle, bytes, alignment: zeroed whole pages from a pool reserved at boot, `DEVMEM_POOL_MB`, physically contiguous, identity-mapped write-back below 2^39, never freed or reused; 0 on failure), `scc_rt_devmem_map` (device handle, address: maps the whole allocation in the device's VT-d domain at the same addresses and returns that address as the bus word; 0 if the handle is not a device's, the address is not the start of an allocation, or it is mapped for that device already, for 4 devices, or in the device's domain through another handle; the device may read and write it: `DevMemMapFor` with writable set, which the self-test and board check also call without it, for a mapping the device may only read, its writes blocked and recorded as DMA faults), `scc_rt_devmem_unmap` (device handle, bus word: clears the entries, invalidates the IOTLB for it (page-selective where the unit can) with draining and waits; a pair that names no live mapping changes nothing, prints one line and is counted). Bookkeeping out of line, under one lock (the IOMMU changes under a lock of their own). Device memory's budget is the pool alone (`DEVMEM_POOL_MB`), apart from the heap's (`HEAP_MB`, objects only): a creation takes pool memory and nothing else, and returns 0, taking nothing, when the pool cannot serve it. Built into the x64 image; and the lendable buffers, slots 18-23 (`scc_rt_ln_try`, `scc_rt_ln_new`, `scc_rt_lend`, `scc_rt_lend_try`, `scc_rt_take_back`, `scc_rt_devmap_o`; k in 8-byte cells): pool memory whose cells start a page in, page-aligned and zeroed, the word below left for scc's array header and never mapped; ln_try reserves and charges the buffer so that ln_new cannot fail; lend maps the cells writable and returns their address as token and bus word; take_back ends the device's access and returns the same cells, uncharged; devmap_o maps a buffer of the unit's (a taken-back one included) read-only, else 0; a broken contract (a lend of other memory, ln_new without a reservation, a wrong token or count) ends the unit with a fault frame. Each device has a lend mode, set at boot in the kernel's device table (build.sh `LEND_MODE` for the function handed to the unit; the boot log prints it; fixed by `DevMemSeal` before the unit runs; no routine a unit calls changes it): enforced (the default, as above) or vouched. In vouched mode every lendable buffer of the device is mapped writable for it once, at ln_new, and stays mapped while the unit runs: it is device-writable from ln_new on, lent or not, and that the device writes only what it was lent, and only reads what devmap_o handed it, is the device's contract. Lend, take_back and devmap_o then only check and record state, with no IOMMU work. Known limit: in vouched mode a buffer serves only the device it was made for (lend to another device ends the unit, devmap_o for another returns 0); streaming across devices needs the enforced mode for now. Lent or device-mapped buffers are roots for a collector: never reclaimed while lent. A lendable buffer's record is on its own header page (the page below the cells, which no device is given): the words below the cells hold scc's array header, a state word (state, mode, the owner's index, the last collector cycle that touched it; no mark bit), the owner's handle, k, a word for the collector and the owner's list link; so a buffer is found from its cells' address with no search, through a bitmap of the pool's header pages, and lendable buffers have no limit but the pool's (8192 per device and more; creations keep the table of 256). Each device has its own lock for its buffers, which no other device's IOMMU wait holds. Slots 16, 20, 22 and 23 have leaf entries: for a vouched buffer in the expected state the leaf loads the state word, compares it and stores the new one (a plain store), with no TCB access, no stack switch and no lock; everything else (enforced buffers, refusals, broken contracts) goes on to the full entry, whose routines change the state word with lock cmpxchg under the owner's lock. The leaves keep the handler check: handlers may not lend or take back. Cost: a buffer of up to 4 KiB takes 8 KiB of pool (its header page and one page of cells), so 8192 buffers of 2 KiB take 64 MiB; `DEVMEM_POOL_MB` goes up to 1024. A thread is never stopped with its pc inside a leaf entry (slots 16, 20, 22, 23, and slot 4's), which is not in the unit's code and which the collector's walk would refuse (`gctab_x64.cc` `SccGcFindUnit`, `gcroots_x64.cc` `SccGcRootsBegin` "pc is not in the loaded unit's code"): a leaf saves nothing in the TCB and never yields, and a preemption, and the drive that runs a thread on to a safe point, that find a unit thread's pc in the kernel's image try again later instead (`thread_x64.cc` `ThreadPreemptCheck`, `DriveContinue`), so the walk meets only a thread preempted at a safe point in unit code or left at a call's return address (`marker_roots_x64.cc` `MarkRegsOf`); GC_VERIFY_ALLTHREADS PANICs on a unit thread preempted in the kernel's image (`gcmark_x64.cc`). Known gap: an abort from a line handler (slot 5, which keeps the standard entry without the guard and never returns, `runtime_x64.cc`) taken while the interrupted thread is inside an enforced take_back abandons that take_back between clearing the buffer's entries and the end of its IOTLB wait, so the device may still use a stale translation of that buffer until the unit's end turns its bus mastering off; the buffer is the dead unit's own, so no other memory becomes reachable, and the locks the take_back held stay held, which nothing after the unit's end takes |
| `stub/devmem_selftest_x64.h`, `stub/devmem_selftest_x64.cc` | x64, only with `DEVMEM_SELFTEST=1`: the device-memory self-test, run before the unit: through routine tables of 17 and of 24 slots filled as a unit's are, it creates and maps a virtio-net send queue and buffer, brings the function up (VERSION_1 and ACCESS_PLATFORM), sends frames from the mapped buffer, tries every refusal of create, map and unmap, maps the buffer for a second device (an xHCI) and unmaps it there, then unmaps it for the function and checks that the function's read of it faults; maps it again read-only, sends from it with no fault, and checks the refusals of a second map (also through another handle with the function's domain); then the lendable buffers in the image's lend mode (and a lendable buffer made while the record table is full), and the lend routines' timing rows (`DevMemTiming`, 1000 iterations per run: a functional check under QEMU); then exhausts the pool. One line per check, for `qemu_smoke.py --devmem`. With `DEVMEM_TIMING=1` instead (no unit runs): `DevMemTiming` with 100 000 iterations per run on the function handed out, a second handle in the other lend mode so that both modes are measured, rows E0 (empty loop), E1/E2 (an empty call through a leaf and a full entry), V1/N1 (lend + take_back, vouched / enforced), V2/N2 (devmap_o + unmap), V3 (the vouched pair through the full entries), I1/I2 (the candidate inline sequences, plain stores / lock cmpxchg) and C1 (the vouched pair on the 8192nd buffer of one device), each the least and the median of 5 runs in cycles (lfence; rdtsc); then one static screen (cleared to black first, white text from the top left, decimal, a check value (min + median) mod 97 per row and the sum of all numbers mod 9973 for the table, PASS or the first failing row last) and halt |
| `stub/board_check_x64.h`, `stub/board_check_x64.cc` | x64, only with `BOARD_IOMMU_CHECK=1`: the board IOMMU check, for a machine read off its screen. It does to one named function (`BOARD_IOMMU_DEVICE`, default the Realtek `10ec:8168`) what the stub does to the virtio-net function, leaves the display's remapping unit alone (refusing the function if it shares that unit), then clears the screen, shows one summary of numbered lines (`I1` ... `I18`, twice the usual size where it fits; its title line also shows the firmware's IA32_PAT, as read before `ProgramPat` replaced it) ending with `PASS` or the first failing line, and halts. Counts and line numbers on these screens are decimal; register values, addresses and IDs are hex, with a fixed number of digits. Before the summary, a numbered progress line precedes each step that could hang. With `BOARD_READOUTS=1` (the default) a first screen of read-only read-outs (`A1` ... `A18`, with `A15` ... `A18` between `A13` and `A14`: the function's and the display engine's registers as the firmware left them) stays up for `BOARD_COUNTDOWN_S` seconds (default 60) with a countdown before anything is written. With `BOARD_DMA_TEST=1` (the default), after a second countdown on the summary, a DMA test: the first xHCI controller (class `0C0330`) gets a context entry under the same unit pointing at an empty table, is taken from the firmware, reset, given a command ring with one No Op command and an event ring, all in pages nothing maps for it, and run; its first read must fault. Its screen (`C1` ... `C10`) shows the first fault from the controller's source id (address, read or write, reason) and ends with `PASS`, `INCONCLUSIVE` (no fault seen) or `NOT RUN` at the first line that could not be done. Then (`C11` ... `C14`) the same controller through device memory: its structures (and any scratchpad buffers it asks for) created and mapped for it by the kernel routines of slots 14-16, not flushed from the caches (device memory is write-back and its DMA coherent); its No Op must complete with no fault, and after the command ring's unmap its next read of the ring must fault; `M-RESULT` is `PASS`, `FAIL` or `NOT RUN`. Then (`C15` ... `C17`), on a fresh run, read-only mappings: with the command ring mapped read-only its No Op must complete with no fault; with the event ring unmapped and mapped again read-only, the next event's write must fault (reason 5, a write, at the event ring) and leave the event unwritten; `R-RESULT` is `PASS`, `FAIL` or `NOT RUN`. The reset ends USB input from that controller until a power cycle |
| `stub/runtime_x64.h`, `stub/runtime_x64.cc` | the host side of scc's raw ABI (`scc --host raw`, `Scc/Lower/Raw.lean`), for raw units such as `RawUnit`: the TCB (`SccTcb`: scc's fields and argument words, offsets checked against `Scc/IR/Core.lean`, then the kernel's saved registers and XSAVE area), the kernel routines and their slots (`SccKabi`, `SccKabiSlot`, `gKabi`), the routine table each unit carries (`SccUnitKabi`) and its check (`kSccKabiSlotCount` slots, or `kSccKabiSlotCountDevmem` for a unit from before slots 17-23) and fill (`CheckUnitKabi`, `FillUnitKabi`), the slot entries (`SccKabiEntry<n>`: slot 4, unpark, has its own entry that touches neither the TCB nor the kernel stack, so an interrupt handler may call it; every other entry but abort's starts with `KRAKEN_KABI_GUARD`, which ends the unit with a fault frame naming the slot when it is called in handler context, rsp inside IST 1, before any store), `KRAKEN_SCC_ABI` (System V, which raw units use, where the stub defaults to the Microsoft convention), and `AllocThread`/`EnterThread` (a thread starts with its TCB in `%rdi` and the start block in `%rsi`); built into the x64 image |
| `stub/gctab_x64.h`, `stub/gctab_x64.cc` | x64: a reader of the raw unit's GC tables (scc's format: descriptor version 2 and root maps of format version 2; tables from an older compiler, a version 1 descriptor or maps of another version, are refused by name; block successors), and on it `SccNextSafePoints` (where a thread at a pc must be stopped so that its stack can be traced: the pc itself at a safe point, else its block's successors, or morestack's ret label inside morestack), `SccDumpSafePoint` (a debug print of a stopped thread's roots, frame by frame up the frame-pointer chain) and the boot self-check `SccGcSelfCheck` (every byte of the unit's text through `SccNextSafePoints`; the "gc tables:" lines). `LoadRawUnit` refuses a unit whose executable range is not whole 64 KiB granules (every `scc --host raw` unit is: the granule pass is part of it), reads the descriptor from the first granule's word, and records the range and descriptor (`gRawUnitCode`); the reader reads the granule word at each pc; `SccPcInUnitCode` answers from the record. Built into the x64 image |
| `stub/start.h` | the start hand-over of scc's raw ABI, for both ISAs: the entry's registers and the rules for the kernel, the start block (`SccStartBlock`: a 64-byte header with a magic, a version and the word count, then the start argument's words), and the two layouts of a function package, the words that describe one PCI function: windows (`SccFnPkg`, start version 1, 57 words: the device handle, the pieces of its memory BARs and its configuration window; nothing fills it in yet) and carved virtio-net registers (`SccVirtioNetPkg`, start version 2, provisional, 9 words: the device handle and 8 register handles), with what a handle word is. Definitions and offset checks, included by `runtime_x64.cc`, `stub_x64.cc` and `stub_a64.cc` so that both images compile them |
| `stub/x64_mmu.h`, `stub/x64_mmu.cc` | x86-64 paging: the page-table entry types, `GetRootPageTable`, `DisableWriteProtection` (`x64_mmu.cc` is built into the x64 image) |
| `stub/entry.asm` | x64, NASM syntax: `EnterRuntime` (each CPU's switch to the stub's own descriptor tables and stack, enabling SSE, AVX and XSAVE, then `CpuEntryPoint`), the idle loop, the interrupt entry stubs, and `kraken_halt` (`cli`, then `hlt` / `jmp` back forever). AArch64 keeps an inline `msr daifset; wfi` loop (NASM has no AArch64 target) |
| `stub/runtime.asm` | the x64 runtime's assembler routines (NASM syntax), the host side of scc's raw ABI with `runtime_x64.h` and `runtime_x64.cc`; assembled with `nasm -f win64` and linked into the x64 image like `entry.asm`. Its header notes the two calling conventions in play (Microsoft for the stub's C++, System V for raw units and `KRAKEN_SCC_ABI`). It holds `RuntimeEnterThread`, which loads a thread's saved state from its TCB and enters it |
| `stub/alloc_fast_x64.asm` | x64, NASM syntax, a trusted file (`tools/runtime_trusted.txt`): `SccRtAllocFast`, scc_rt_alloc's usual case with no call, and `gAllocFastWin`, its window [.r, .s, .c) and exit, which the interrupt entries in `entry.asm` read. Its header states the window's shape those entries depend on (one store, the commit, last; no argument register written). Assembled with `nasm -f win64` like `runtime.asm`. |
| `stub/ap_entry.asm` | startup code for the other CPUs (APs): flat binary at 0x8000, real mode to protected mode to long mode, then a jump to a kernel entry address it is given. `build.sh` assembles it with NASM `-f bin` and `stub_x64.cc` embeds it (`.incbin`) as `ApBootstrap`..`ApBootstrapEnd`; `SetupBootstrap` copies it to the bootstrap page (`gApBootstrapAddress`) and `WakeupAPs` starts the APs there |
| `build.sh` | builds `.lake/efi/{x64,a64}/stub.efi` with clang + lld-link (PE32+, subsystem EFI application) and a FAT16 `esp.img` per ISA; the same sources and settings give byte-identical images, in any directory (nasm `--reproducible`, lld-link `/Brepro`, clang `-ffile-prefix-map`, `mkfs.fat --invariant` in `mkesp.py`) |
| `generate_font.cc` | host tool: reads a GNU Unifont `.hex` font on standard input and writes the font tables (`build.sh` pipes in the gunzipped `stub/unifont_all-17.0.05.hex.gz`, giving `.lake/efi/font/offsets.bin` and `bits.bin`); the format is in its header comment |
| `volatile_check.py` | lists every compound assignment (`|=`, `+=`, ...) and `++`/`--` on a volatile object in `stub/` (deprecated in C++20; some compilers reject it under `-Werror`, clang 21 and g++ 15 accept it), from clang's syntax tree in several sets of build switches; exit 1 if there is one. Run `runtime/efi/volatile_check.py` before a board build; a hit is fixed with an explicit read and then a write. `--self-test` scans `volatile_check_cases.cc` (prefix, postfix and compound forms, typedefs, struct members, subscripts, volatile pointers, and the non-hits) and must find exactly its `// hit` lines |
| `mkesp.py` | writes the `esp.img`: `/EFI/BOOT/BOOTX64.EFI` or `BOOTAA64.EFI` on a bare FAT16 filesystem |
| `qemu_smoke.py` | boots `esp.img` under QEMU's bundled edk2 firmware, TCG only, inside `unshare -rn`; PASS = banner seen, then only the expected output (a64: none; x64, under `-cpu max`: AP startup, all 4 CPUs online, `EnterRuntime`, `BSP entry point`, then the raw `hello1`'s `Hello, world` and `scc_rt_exit_process: status 0`, followed, for each function bus mastering was turned on for, by its line saying bus mastering is off again at the unit's end (the command register read back with Bus Master Enable clear), and, when a remapping unit was set up, by the unit's-end fault poll with 0 faults), then the CPU idle: a64 parked on `wfi`; x64, whose APIC timer keeps firing, inside the stub and either at its `hlt` or moving through the interrupt path (stuck anywhere else, as on a fault, fails). x64, every mode: also the GC tables' self-check summary, with 0 failures, and the counter check's line (`tsc: rate N Hz, invariant yes|no|test, cross-cpu ok|FAIL (bound K ticks)`, `stub_x64.cc` `CheckTsc`) after all CPUs are online; `--tsc-expect REGEX` also needs that line to match REGEX. x64 only: `--gc-dump`, for an image built with `GC_DUMP=1`, also needs the safe-point dumps' shape (one at the unit's entry, one per call of `scc_rt_alloc` and `scc_rt_print`, each a complete walk, no refusal); `--nic` adds a virtio-net device (no network behind it) and also needs the stub's lines for it, ending with the MAC address QEMU was given; `--nic` also needs the IOMMU lines (bus mastering off everywhere, the function's context entry with translation on, bus mastering on for it, no DMA fault), the unit's version with queued invalidation and `irq remap: on` (QEMU is given `intremap=on,eim=off`), and runs twice, with intel-iommu's `caching-mode=on` and `=off`; `--nic-root-port` puts the device behind a `pcie-root-port` (a PCI Express function on bus 1: bus mastering also on for the bridge, and its Device Control printed with relaxed ordering and no snoop off, which QEMU hardwires to 0), in both caching modes; `--nic-page-per-vq` adds it with `page-per-vq=on` and needs the stub to refuse it and set up no remapping unit. `--board-check`, for an image built with `BOARD_IOMMU_CHECK=1 BOARD_IOMMU_DEVICE=1af4:1041`, needs the summary screen: the refusal at `I6` when the display shares the function's remapping unit (q35), and `PASS` when it does not (root bus bypassing the IOMMU, the device under a `pxb-pcie` root port), in both caching modes; it adds a `qemu-xhci` controller (on the root bus with the display, or behind a second `pxb-pcie` root port) and needs the DMA test screen: `NOT RUN` at `C2` in the first case, and in the second the controller's read of its event ring segment table faulting and `PASS`, then the mapped No Op completing, the read after the unmap faulting at the command ring, and `M-RESULT: PASS`. `--devmem`, for the image `DEVMEM_SELFTEST=1 build.sh x64` builds (`.lake/efi/x64-devmem/`), gives the virtio-net function a hub port whose frames a `filter-dump` captures (the hub's other port is unattached: no host network) and a `qemu-xhci` as a second device, and needs every line of the device-memory self-test ok: frames sent from mapped memory (in the capture with their markers), the refusals, and after the buffer's unmap a read fault from the function at the buffer's address and no frame of it in the capture, in both caching modes. `--irq-test`, for the image `IRQ_SELFTEST=1 build.sh x64` builds (`.lake/efi/x64-irqtest/`), needs the interrupt self-test's lines: each interrupt the BSP sends itself on a vector nothing handles counted and out of service afterwards, a handler that used the 128 KiB interrupt stack to within a page of its bottom and returned, and the stub's one line for that vector; `--irq-test-pf`, for the image of `IRQ_SELFTEST=2` (`.lake/efi/x64-irqpf/`), needs the same and then, instead of hello1's run, the trap frame of the page fault a handler takes on the unmapped page under the interrupt stack; `--line-test N`, for the image of `LINE_SELFTEST=N` (`.lake/efi/x64-line<N>/`), needs the line self-test's lines and its end (1: every check ok, both changed-register masks 0, 4 interrupts taken on the line and none pending at the end, exit 0; 2: a fault frame naming slot 2; 3: a trap frame for the page under IST 1; 4: a fault frame naming slot 17); `--ir-test`, for the image of `IR_SELFTEST=1` (`.lake/efi/x64-irremap/`), adds QEMU's `edu` device to the `--nic` setup and needs the interrupt remapping self-test's lines all ok with the four faults it provokes (reasons 26h, 22h, 21h, 20h, with their interrupt indexes) and no other fault, in both caching modes; `--ir-test-blocking`, for the image of `IR_SELFTEST=3 DMAR_ALL_UNITS=1` (`.lake/efi/x64-irblock-allunits/`), runs with `edu` and no virtio-net function and needs nothing handed out, the unit blocking every function with `irq remap: on`, and the self-test's lines all ok with the one interrupt fault (22h, index ffh) and at least one DMA fault, in both caching modes (`--dmar-neg` goes with it too); `--all-units` with `--nic`, `--nic-root-port` or `--nic-page-per-vq`, for the image of `DMAR_ALL_UNITS=1` (`.lake/efi/x64-allunits/`), also needs the line saying every unit is taken over (with the DMAR table's flags) and each unit's protected memory line, and with `--nic-page-per-vq` the unit blocking every function with `irq remap: on` and no fault instead of being left as found |
| `qemu_fbtest.py` | the framebuffer self-test under QEMU (images from `FB_SELFTEST=1 build.sh`, same machine and policy as `qemu_smoke.py`): after the stub's `fbtest done` line (on x64 it ends with the IA32_PAT the stub reads back, whose entry 5 must be 01, WC), an HMP `screendump` compared pixel by pixel with the pattern (x64 std VGA, a64 ramfb); a walk of the guest's page tables (every framebuffer page identity-mapped, with PAT entry 5, WC, on x64 and with the MAIR_EL1 attribute 0x44, Normal Non-cacheable, on a64, and no other mapping of it but, on x64, the colourings of the lower-half mirror); with `--cohcheck PLUGIN.so` (x64) the cohcheck QEMU plugin must find no unflushed write-back line in the framebuffer, and the guest's IA32_PAT must equal the plugin's (default the stub's `kKrakenPat`); with `--pat 0x0007060600070406` (entry 5 = WB) it must find them (negative control) |
| `qemu_window.sh` | boots `esp.img` with a display window (x64: 4 CPUs) in the Windows QEMU from WSL, or the native QEMU on macOS, rebuilding the image first when it is missing or out of date; `--gdb` boots the debug image with QEMU's gdb server open |
| `run_nodebug.sh` | a program for an editor's "run without debugging" configuration: `qemu_window.sh` (the release image) in a child process, so that gdb does not trace it when the editor runs it under gdb, and closing QEMU when the session ends, even on SIGKILL |
| `gdb/kraken.py` | gdb command `kraken-attach`: finds the debug stub, loads its symbols at its load address, releases it |

Headers come from `third_party/gnu-efi/inc` (BSD; see its `VENDOR.md`). No
gnu-efi library or glue code is linked.

## Use

The font is not part of this repository: put the file named in
`stub/font.note` (GNU Unifont, `unifont_all-17.0.05.hex.gz`) in `stub/`;
`build.sh` checks it against the SHA-256 in that note and stops if it is
missing or different.

```sh
runtime/efi/build.sh                 # both ISAs; needs clang, lld-link, nasm (x64), mkfs.fat
runtime/efi/qemu_smoke.py            # both ISAs; ~25 s each under TCG
runtime/efi/volatile_check.py        # no compound assignment to a volatile object (needs clang++)
runtime/efi/volatile_check.py --self-test   # the checker finds its known cases
runtime/efi/qemu_smoke.py x64 --nic  # x64 with a virtio-net device
runtime/efi/qemu_smoke.py x64 --nic-root-port  # the same behind a PCIe root port
GC_DUMP=1 runtime/efi/build.sh x64 && runtime/efi/qemu_smoke.py x64 --gc-dump  # safe-point dumps
BOARD_IOMMU_CHECK=1 BOARD_IOMMU_DEVICE=1af4:1041 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --board-check  # the board IOMMU check, on virtio-net
BOARD_IOMMU_CHECK=1 runtime/efi/build.sh x64  # the same for the board's Realtek NIC
DEVMEM_SELFTEST=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --devmem  # device memory, map and unmap, .lake/efi/x64-devmem/
IRQ_SELFTEST=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --irq-test  # self-sent interrupts, .lake/efi/x64-irqtest/
IRQ_SELFTEST=2 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --irq-test-pf  # the same, then a page fault in a handler
make -C Scc/Test/rtl unit UNIT=rtl_a  # a granule-form raw unit for the next two
RAW_UNIT=$PWD/.lake/board-rtl/rtl_a DB_SELFTEST=1 DB_SELFTEST_ROUNDS=10000 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --db-test  # debug-trap timing: its checks only, .lake/efi/x64-dbtest/
RAW_UNIT=$PWD/.lake/board-rtl/rtl_a DB_SELFTEST=1 runtime/efi/build.sh x64  # the board: one screen, halt
IR_SELFTEST=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --ir-test  # forged interrupts blocked, .lake/efi/x64-irremap/
IR_SELFTEST=3 DMAR_ALL_UNITS=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --ir-test-blocking  # under a blocking unit, .lake/efi/x64-irblock-allunits/
DMAR_ALL_UNITS=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --nic --all-units  # every unit blocks, .lake/efi/x64-allunits/
IR_SELFTEST=2 DMAR_ALL_UNITS=1 RTLDEV=... runtime/efi/rtl_irq_test.sh  # the forge, with edu
UNITS=... runtime/efi/drive_suite.sh  # the drive cases (DRIVE_POLICY, SCHED_DRIVE), a PASS/FAIL table
runtime/efi/park/run.sh              # park5.w parks, the timer unparks it (needs as, ld)
TSC_CHECK_TEST=1 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --tsc-expect 'rate [1-9][0-9]* Hz, invariant test, cross-cpu ok'
TSC_CHECK_TEST=1 TSC_CHECK_SKEW=1000000000 runtime/efi/build.sh x64 &&
  runtime/efi/qemu_smoke.py x64 --tsc-expect 'rate 0 Hz, invariant test, cross-cpu FAIL'
FB_SELFTEST=1 runtime/efi/build.sh   # the framebuffer self-test images, .lake/efi/<isa>-fbtest/
runtime/efi/qemu_fbtest.py           # their pixel and mapping checks; --cohcheck PLUGIN.so (x64)
runtime/efi/build.sh compdb          # only .lake/efi/compile_commands.json; needs clang++, python3
```

On macOS, with Xcode's clang: `brew install lld nasm dosfstools qemu gdb`.

On hardware: write `.lake/efi/x64/esp.img` to a USB stick
(`dd if=.lake/efi/x64/esp.img of=/dev/sdX bs=1M conv=fsync`) and boot it
from the firmware's boot menu. Expected on x86-64: the banner, the CPU
count, `Hello, world` and `scc_rt_exit_process: status 0` on screen, then
the machine stays halted (no return to the boot menu). If a machine refuses the
partitionless image, copy `stub.efi` to `EFI/BOOT/BOOTX64.EFI` on a GPT ESP.

## Interrupt remapping

With interrupt remapping on, the function handed out can raise only the
interrupts the stub gave it table entries for, and only as itself: any other
message, or one in compatibility format, is blocked and recorded as a fault.
When the stub cannot turn it on it says so on screen and goes on:
`irq remap: OFF (<reason>): interrupts NOT confined`. The reasons: the DMAR
table's INTR_REMAP flag is clear; the unit has no interrupt remapping
(ECAP.IR) or no queued invalidation (ECAP.QI); x2APIC is on at hand-over
(the stub writes xAPIC destinations only); or the function is behind a
conventional or PCI Express-to-PCI bridge, whose requests may carry the
bridge's requester id. Known gap: in that OFF case the function can send
any compatibility-format message (any vector, any CPU, NMI or INIT), as
before remapping existed; the tests accept the OFF line only with its
reason, and QEMU's tests require remapping on. QEMU does not model
CFIS, so the compatibility-format block is checked on hardware only.
In a confined image (`DMAR_ALL_UNITS=1` or `DOMAINS=1`; build.sh and the
stub both print `confined: yes`) there is no OFF case: a unit that cannot
remap interrupts, or supports neither 3- nor 4-level tables, stops the boot
with `dmar: ... in the unit at <base>, and this image confines interrupts:
stopped`, since with remapping off any single-dword write to the interrupt
window is a compatibility-format interrupt, not subject to DMA remapping
(VT-d 3.15). qemu_smoke.py's `--no-intremap` is the negative control.
Remapping, once on, stays on: the stub never turns it off at the unit's end
or on a trap.

## Every remapping unit

By default only the unit covering the function handed out is set up; the
others stay as the firmware left them, translating or not. With
`DMAR_ALL_UNITS=1` (build.sh) the stub takes over every unit, also when no
function is handed out: each gets interrupt remapping (or its OFF line), a
root table and translation on, so that every function it does not list is
blocked, and its protected memory regions are then turned off (PMEN), with
a line for each unit: `dmar: unit at <base> blocks every function it does
not list`. A function a reserved memory region (RMRR) names as an endpoint
gets its own domain with an identity map of exactly that region, each
logged as `dmar: reserved memory [<base>, <limit>] identity-mapped for
<bus>:<dev>.<fn> (read-only|writable), domain <n>`; one named as a bridge
gets nothing, which is said. The map is read-only, except on a unit whose
Device Scope lists display functions only (as Linux's `gfx_dedicated`):
there it is writable, with a line saying so, unless a page of the region
is conventional, boot-services or loader memory in the EFI memory map
(memory the stub may hand out or occupies), which is said and leaves it
read-only. On the board the graphics function writes its stolen memory
through the unit, the firmware's framebuffer among it: with a read-only
map the screen stops showing what the stub draws once translation is on.
`DMAR_RMRR_WRITABLE=1` makes every such map writable. A DMA fault in a
reserved region is printed with the region and the function, `dmar: fault
in RMRR <base>-<limit> of <bus>:<dev>.<fn>: write blocked (its map
read-only)`, which tells firmware DMA there (such as legacy USB emulation)
apart from a function's DMA escaping. The boot log also prints
the DMAR table's flags, DMA_CTRL_PLATFORM_OPT_IN among them. QEMU's DMAR
table has one unit and no reserved region, so the identity maps and the
blocking of a second unit are checked on hardware only.

## A line for any MSI function, and its storm bound

`FNPKG_FUNCTION=BB:DD.F` (with `RAW_UNIT_START=fnpkg`, `RAW_UNIT_LINES=1`)
hands out the function at that address, whatever its IDs, with its MSI as a
line ("fn MSI"). It is a test-image address knob: production selection
comes from the hand-out description. The runtime reads no device register
and compares no ID; everything goes through configuration space (standard
capabilities) and the IOMMU.

- **Teardown** (`DOMAINS_K6=1`, `DevMemTeardown`): MSI and MSI-X Enable
  cleared and read back (step 2a), and once more after the TORN store
  (step 2b), with the line unbound again (step 3b). Each of 2a and 2b then
  clears the MSI vector's mask bit (`stub/msi_mask_x64.h`, only once MSI
  Enable reads 0), so that the next owner inherits no storm mask.
- **Storm bound** (`LINE_STORM_LIMIT=N`; 0, the default, builds nothing):
  deliveries per `LINE_STORM_US` window, counted in `IrqDispatch`;
  `LINE_STORM=report` prints, `enforce` masks (mask bit, or MSI Enable := 0
  for a function without per-vector masking). The unit's side is in
  `stub/line_x64.h`: bit 63 of rebind's returned code says the line was
  masked; passing the closure back as it is re-arms it.
- **Rebind against a teardown:** rebind re-reads the device's TORN flag
  after its swap and any re-arm write, behind a full fence; teardown stores
  TORN sequentially consistent before steps 2b and 3b. In every interleaving
  the device ends with MSI Enable 0 and the line's closure {0, 0}.

Tests: `KRAKEN_QEMU_DIR=... QEMU_GATE=<slot gate> runtime/efi/kmsi_test.sh`
builds the xHC unit (`Scc/Test/xhc/board/xhc_x64.s`) and one image per
case, and runs `kmsi_test.py` on each under QEMU (q35, intel-iommu with
interrupt remapping, one `qemu-xhci,msi=on,msix=off`): the self-test
(`KMSI_SELFTEST=1`: limit lowering, the mask and re-arm, bit 63, teardown,
a re-arm inside teardown), the three `KMSI_END` races, the unit's No Op,
storm and report runs, the forge, and the `KMSI_NEG` negative controls,
each of which must fail its case. The self-test, END and storm images use a
20 ms storm window (`LINE_STORM_US=20000`; the build's default stays 1000):
at 1 ms, a self-test image that passes on a quiet host failed its "masked"
check with the host's load average near 17, because a stalled TCG ended the
window between deliveries. `selftest-1ms` keeps that build as a reference
that does not count (opt-in: name it, or `KMSI_REF=1`), and
`neg-st_no_mask` shows the mask checks still fail without the storm mask at
20 ms. The per-vector mask-bit branch has no QEMU case (qemu-xhci is not
maskable); it needs a board run. A host test,
`runtime/efi/test/msi_mask_test.sh`, checks the write sequences of the
teardown's unmask (offsets 0x10 and 0x0C, the other mask bits kept, the
read-back, nothing written while MSI Enable reads 1) and of the torn
re-arm's undo (MSI off first, then the vector unmasked, never masked
again), with six mutants of the header that must fail.

## The HID mailbox (test image, BOARD_HID_MBOX=1)

A test-only channel from the xHCI test unit (`Scc/Test/xhc/q3`, built with
`hidLive`) to stub test code. It is for the cursor image's pointer
(`BOARD_GFX_CURSOR_SRC=1`) and for a later console window's keys. The unit
needs no new routine. `scc_rt_print` hands every line to the writer,
`HidMboxTap` (`stub/hid_mbox_x64.h`). The writer reads the unit's HID
report lines ("usb: hidgo", "usb: hrep", "usb: hdat") and publishes them
into one 64-byte cell:

- `pos` holds the X and Y sums mod 2^24, the buttons and a report count,
  in one word written with one `OrdStore64`. A reader takes motion as the
  difference of the sums, so reports that pile up within a frame lose no
  motion.
- Key press edges (usage | modifiers << 8) go into a ring of 12. The
  writer stores the entry, then `khead`. The reader loads `khead`, the
  entries, then `khead` again, and drops every entry t with t + 12 <= the
  second `khead`, because the writer may have begun overwriting it. At
  most 11 keys per read are therefore safe; the rest are counted in
  `kdrop`.

There is one writer, the unit's main thread inside `scc_rt_print`. A
second caller is refused by a `CasTry32` flag and counted (`writer2`).
There are two readers, each with private state: the cursor's vblank
handler (`HidMboxMotion`) and the one key reader, the console
(`HidMboxKeyFrame` once per frame, then `HidMboxKey` until it returns 0;
`HidMboxKeyAscii` maps a key to its US-layout character). Each side keeps its own state private, and the cell is
touched only through the ord routines. A report shorter than a boot
report (3 bytes for a mouse, 8 for a keyboard) is refused and counted
(`rej`). The pointer reader counts a frame as new when the report count,
the sums or the buttons moved, so a count that wraps within a frame loses
nothing. In this image the hrep/hdat lines
go to the serial frames only, not to the screen. At the unit's exit,
"hidmbox: ..." prints the counts in hex.

`HID_MBOX_SELFTEST=1` runs the ring through every point at which a writer
can interleave with a read, including a writer stopped between its two
stores. `HID_MBOX_TEST=1..4` are the negative controls: per-report motion
instead of sums, no second `khead` load, a lap bound one short, and no
protocol map. `HID_MBOX_KSTALL=N` reads keys only every N vblanks, and
`HID_MBOX_MSTALL=N` takes motion only every N vblanks, so that reports pile
up between takes; the coalescing rows use it, and NEG 1 must then leave the
cursor short.
`hidmbox_test.py` boots the image under QEMU with a usb-kbd and a
usb-mouse on a qemu-xhci at 00:14.0. It feeds both through the monitor
and checks the end line against the script. With `HM_GFXDEV` it runs the
combined image under gfxdev and also checks the cursor's end position.

The combined image's unit is committed as `units/live_xhci.unit` (a test
image's data, on this kit branch only; sha256
2295f10b7b009f978b80c51da8e1b32f43ecb1346819dbdf242fed61fc06d578). It
regenerates byte for byte as follows. The source is `Scc/Test/xhc/q3/xhc_q3.u`
from compiler commit 909f03cd, with the live variant's two knobs set in
place (`hidReps` returns 1 and `hidLive` 30000; the old bodies kept as
`hidRepsOff` and `hidLiveOff`), saved as `xhc_q3_live.u`. The compiler is
an existing scc binary, sha256
72c676bccab6f55d2f0149257a9d6814533a644f0c0c8dea2023ac4e8f28d2fa (the
USB C5/C6 kit's scc), not one built at 909f03cd. From the root of a
909f03cd tree:

    scc --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl \
      -I Scc/Test/xhc/q2 -o live.s xhc_q3_live.u
    as -o u.o live.s
    ld -static -T "$KIT"/Scc/Test/elf/raw.ld -z max-page-size=65536 \
      -z noexecstack -o live_xhci.unit u.o

where `$KIT` is this kit tree: the link script is this tree's
`Scc/Test/elf/raw.ld`, not the compiler tree's file of the same name, which
differs. GNU binutils 2.47.

**Limit: this branch does not build the image.** Every image collects
unless its recipe names a collector-class knob, and an image that collects
runs only units compiled with the loaded-value barrier (magic SCCKABV1 or
SCCKABV2). `units/live_xhci.unit` is a `--gc none` unit (magic SCCKABI1),
and `NOCOLLECT_TEST=1`, the recipe for such a unit, is refused with any
BOARD_* knob. The unit cannot yet be compiled with the barrier: its device
start takes a 57-word argument, which `--gc lvb` passes by reference and
has no lowering for. Where it builds, the image takes
`RAW_UNIT=$PWD/units/live_xhci.unit RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1
TIMER_LINE_US=1000 FNPKG_FUNCTION=00:14.0 BOARD_HID_MBOX=1` and the cursor
knobs (`BOARD_GFX_CURSOR=1 BOARD_GFX_CURSOR_SRC=1 BOARD_GFX_CURSOR_WM=...`,
with `BOARD_GFX_FLIP=1 DMAR_ALL_UNITS=1`).

## Page walks after a slot mark (x64, a stated assumption)

A thread's TCB lives in a slot of the slot window. AllocSlot maps the slot's
pages (Map4kPage, under the page-table lock: a new table page is zeroed
before the entry that points to it is written, then the leaf entry) and
then, last, raises the slot mark (SlotPublish, smp_ord_x64.asm). Other CPUs
read the mark without the lock: slot 4's entry, IsSlotTcb, and then the TCB
itself (unpark, spawn, thread_init, spawn_flags, the device-memory gates).
A CPU's stores are seen by the others in the order it performs them (Intel
SDM Vol. 3A (253668-090US) §11.2.2; the slot pages' `rep stosq` fill by
SDM §11.2.4.1's third principle). A not-present entry is never cached, so
the 0 to 1 change needs no TLB flush (SDM §5.10.4.3, SDM §5.10.2.3).

What the SDM does not state is the reading side's page walk: that a walk
made for an access program-ordered after a load sees every paging-structure
store, and every store to a table page, that was visible to that load,
including the walk's lower-level reads, which depend on the address the
upper read returned. The stub assumes it. The code before these routines
relied on the same property without saying so. If a processor broke it, the
reader would take a page fault on the TCB in kernel mode and the trap
handler would halt: fail-stop, not a walk through stale table contents,
since a table page's zero fill is written before the entry that points to
it.

## The drive's debug mode (SCHED_DRIVE=1)

`SCHED_DRIVE=1 build.sh x64` drives every unit thread from
safe point to safe point for its whole run: each dispatch and each full
routine's return arms the next stops (DR0/DR1), the timer never preempts a
unit thread, and a slice is 1 to `SCHED_DRIVE_BLOCKS` stops drawn from
`SCHED_DRIVE_SEED`. Its watchdog is a deadline-queue entry (the timer queue
of `line_x64.cc`, on the LAPIC or TSC-deadline timer; not the slice timer,
which no longer preempts unit threads) that fires every 100 ms: a fire that
finds a drive live and no stop and no switch since the last one marks the
CPU, and that interrupt's end prints the thread's pc and stops the system.
`THREAD_NEG=drive_no_redrive` turns the re-drive off, so a thread spinning
in a callee never reaches its stop and the watchdog must fire
(`qemu_smoke.py --drive --sched-drive --sched-no-redrive`).

## Serial output

Before `ExitBootServices` the stub writes through the firmware console,
which the firmware mirrors to COM1. After it, on x86-64, the stub draws text
on the framebuffer itself and echoes it to COM1 (`debug.cc`: ASCII as is,
`?` for other characters). On AArch64 nothing is written after the banner.

| Path | Serial output |
|---|---|
| `qemu_window.sh`, the "run in QEMU" task, VS Code's "run" configuration | the terminal it runs in (`-serial stdio`) |
| `kraken-attach`, VS Code's "debug" configuration | `.lake/efi/qemu-<isa>-debug.log` |
| `qemu_smoke.py` | a temporary file the script checks and deletes; its tail is printed on FAIL |
| hardware | the screen; COM1 before `ExitBootServices` only if the machine's firmware mirrors its console there |

## Debugging (x64, Windows QEMU, gdb in WSL)

The debug image (`DEBUG=1 runtime/efi/build.sh x64`: `.lake/efi/x64-debug/`,
-O0, DWARF in the PE) prints `kraken efi stub: waiting for debugger` and spins
in `debug_wait`. From the repository root, in gdb:

```
gdb -ex 'source runtime/efi/gdb/kraken.py' -ex 'kraken-attach x64'
```

`kraken-attach` runs `qemu_window.sh --gdb` (which rebuilds the debug image
if it is out of date; serial output in `.lake/efi/qemu-x64-debug.log`) and
waits for the stub, or with `--no-launch` uses a QEMU already started that
way. It connects to the Windows host at WSL's default gateway, finds the CPU
in `debug_wait`, loads the symbols at the stub's load address (the firmware
picks it) and releases the stub with all CPUs stopped, with a temporary
breakpoint in `efi_main` where `debug_wait` returns: continuing stops there,
and breakpoints set earlier hit as usual. The QEMU it started closes when gdb
exits.

Editor launch configurations are not checked in. A debug configuration can
run the gdb command above; `build.sh` writes `.lake/efi/compile_commands.json`
for C/C++ tooling, and `run_nodebug.sh x64` is the program for running the
release image without a debugger.

From WSL, QEMU runs on
Windows, so Windows Firewall must allow inbound TCP 1234 on the
`vEthernet (WSL)` interface, and no Block rule for `qemu-system-x86_64.exe`
may cover the Public profile (WSL's network is Public; a Block rule wins over
any Allow).

## Debugging on macOS

QEMU runs natively, under TCG on Apple silicon, with its gdb server on
localhost, so there is no firewall to set up. The `gdb` command and `kraken-attach`
are as above, with Homebrew's `gdb`: it reads the PE stub, which `x86_64-elf-gdb`
does not. It needs no codesigning, because it only talks to QEMU's gdb server.

An editor's debug configuration works as above; to run the release image
without a debugger, use `run_nodebug.sh x64` directly, because gdb cannot
start a local program without codesigning.

## QEMU firmware

`qemu_smoke.py` uses the QEMU binaries in `$KRAKEN_QEMU_DIR` (required; it
exits with an error if unset). x86-64 needs
`edk2-x86_64-code.fd` and `edk2-i386-vars.fd` in `.lake/efi/fw/` (gitignored),
decompressed from QEMU's `pc-bios/*.fd.bz2`; AArch64 uses
`$KRAKEN_QEMU_DIR/fw/edk2-aarch64-code.fd`. On macOS `$KRAKEN_QEMU_DIR` is optional
(default: where the `PATH` finds QEMU), both firmwares come from `share/qemu` next
to it, and the script runs without `unshare`, which macOS lacks; only `-nic none`
then keeps the guest off the network. No firmware is checked into this repository.
