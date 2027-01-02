#!/usr/bin/env python3
"""Manual smoke test of the EFI stub under QEMU (TCG only, no network).

Usage: runtime/efi/qemu_smoke.py [x64|a64|all] [--wait SECONDS]
                                 [--nic | --nic-page-per-vq | --nic-root-port]
                                 [--gc-dump] [--board-check [--board-no-dma] [--board-inv-time]] [--devmem [--acs-topo rp|sw|rp0|rcmf]]
                                 [--unit-out REGEX] [--unit-end KIND:N | exit:failed]
                                 [--nocollect-test | --nodomains-test]
                                 [--reload-test] [--irq-test | --irq-test-pf]
                                 [--park-calls N] [--kernel-exits N|+] [--reg-inval]
                                 [--gc-verify | --gc-verify-strict | --gc-verify-neg]
                                 [--tsc-expect REGEX] [--no-nx]
       runtime/efi/qemu_smoke.py x64 --dmar-await-test [--wait SECONDS]
       runtime/efi/qemu_smoke.py x64 --db-test [--wait SECONDS]
       runtime/efi/qemu_smoke.py x64 --w16-neg [--wait SECONDS]
       (x64, any run: [--snoop-control] [--smp-test | --smp-park-race | --smp-neg no_ipi|masked_call|locked_round|switch_locked|no_answer])
       runtime/efi/qemu_smoke.py --self-test

Boots the image build.sh built as a virtio-blk disk, under .lake/efi/ at the
directory its knobs name. With no image-class flag (the flags of build.sh's
collector-class knobs: --domains (or --dom-test, which implies it),
--drive*, --colours, --phase, --marker-image, --gc-marker-image,
--gc-marker-test, --reclaim, --reclaim-product), that is build.sh's
default image, the collecting one (as if given --domains --drive
--colours --phase --marker-image --reclaim-product --gc-driver-product),
also for a unit with a device start (RAW_UNIT_START, a program compiled
with --gc lvb). A --board-check image is that image too; it runs the
board check in place of the unit and halts there, before the APs join,
so the judges of the unit's collection, the SMP join and the unit's
domains do not apply to its runs;
--nocollect-test and --nodomains-test name build.sh's NOCOLLECT_TEST and
NODOMAINS_TEST images and take no class flag; class flags given name the
image as they always have, the others off (.lake/efi/<isa> with none).
It boots with
QEMU's bundled edk2 firmware, which finds /EFI/BOOT/BOOT*.EFI by the
removable-media rule. The machine has what the stub requires: a display with
a linear framebuffer (InitVideo), and on x64 an IOMMU, for the ACPI DMAR table,
and 4 CPUs, as in qemu_window.sh, with -cpu max (EnterRuntime needs XSAVE).
After the wait it samples the boot CPU's program counter through the QEMU
monitor. PASS means: the stub's banner appeared on the serial console, what
followed it is what the stub prints after boot services are gone (a64:
nothing; x64: the APs' startup, ending with all CPUs online, EnterRuntime,
CpuEntryPoint's "BSP entry point", then the unit's exit line), what the unit
did is what it must do (below), and the CPU is where the stub leaves it:
- a64: in the halt loop (PC stable across samples, at a `wfi`);
- x64: idle, with the APIC timer re-armed on every interrupt, so a sample
  may land in the idle loop's `hlt` or in the interrupt path. Every sample
  must be inside the stub's image (the load address the stub prints, and
  SizeOfImage from stub.efi), and the CPU must not be stuck: samples all at
  one PC must be at a `hlt`. A CPU exception sends a trap frame and halts
  (entry.asm isr_stub, stub_x64.cc TrapStub), which FAILs unless
  --unit-end expects it; a return to the firmware leaves the image and
  FAILs.
x64 also needs the stub's lines saying whether the CPU has AVX and whether
it has NX (irq_x64.h), which it prints; the NX line must say yes, or no with
--no-nx, which runs x64 on -cpu max without NX: NX is optional (CheckW16
records it, and execute-disable is used only with it), so that boot must be
the normal one. --park-calls N (x64), for an image built with
PARK_TEST_TICKS and a unit that parks: the stub's line at the unit's exit
must say the unit called scc_rt_park N times; it is printed, with the
spurious wakes. --kernel-exits N (x64; a tripwire): the thread report's
"kernel threads exited" count (threads with kernel_code that left by
scc_rt_exit_thread) must be N; "+" means at least 1. A default image must
show 0: no production kernel thread exits (the trimmer never does).

x64 only, a modern virtio-net function for the stub to find (pci_x64.cc),
with a fixed MAC address, no option ROM (romfile=) and no network behind
it (no netdev, which QEMU only warns about):
- --nic: PASS also needs the stub's lines for it: the function, BAR 4, the
  four virtio structures in BAR 4, the MAC address it read through its
  uncached mapping, equal to NIC_MAC, the BAR's upper-half mapping for the
  unit (start.h, "Placement"), and the 9 words of the carved package
  (start.h, SccVirtioNetPkg) it built, each at the address that mapping and
  the structures' offsets give. The lines are printed.
  It also needs the IOMMU lines (pci_x64.cc, dmar_x64.cc): bus mastering
  turned off on every function, a context entry for the function in the
  remapping unit, which reports caching mode exactly when QEMU's
  intel-iommu has it, bus mastering turned on for the function (and for no
  bridge: it is on the root bus), no DMA fault at any of the three polls,
  and no PCI Express capability. The run is made twice, with intel-iommu's
  caching-mode=on and caching-mode=off.
- --nic-root-port: the same, with the device behind a pcie-root-port, so
  that it is a PCI Express function on bus 1: bus mastering must also be
  turned on for one bridge, and the stub must print its Device Control
  register with relaxed ordering and no snoop off (QEMU hardwires both to
  0, so it reads the same before and after). Also run with both caching
  modes.
- --nic-page-per-vq: the same device with page-per-vq=on, so its
  notify_off_multiplier is 0x1000; PASS also needs the stub to refuse the
  function for it, to read no MAC address and to build no package, and to
  set up no remapping unit.
Either way hello1 must still run as without the device.

x64 only, --devmem: for the image DEVMEM_SELFTEST=1 build.sh x64 builds
(.lake/efi/x64-devmem/), whose stub drives the virtio-net function through
device memory before the unit runs (stub/devmem_selftest_x64.h). The
function's network side is a hub port on a hub whose only other port is
unattached (no host network; the run stays inside unshare -rn), with a
filter-dump that
writes what the function sends to a capture file; a qemu-xhci controller on
the root bus is the second device the buffer is mapped for. PASS needs all
DEVMEM_CHECKS of the self-test's lines ok and its last line "failures 0":
frames 1 and 2 sent from mapped memory (the used ring written), the
refusals, the second device's unmap leaving the first's mapping, and after
the buffer's unmap a DMA read fault from the function at the buffer's
address; then, the buffer mapped again read-only, frame 4 sent with no
fault, and a second map of it refused, also through another handle with
the function's domain; then the lendable buffers (slots 18-23): frame 5 sent
from a lent buffer, frame 6 after its take-back faulting at its cells, frame 7
sent from the taken-back buffer mapped read-only; and in the capture frames
1, 2, 4, 5 and 7 with their markers (the device read the buffer's bytes) and
no frame 3 or 6 (QEMU completes the blocked request with other bytes, so a
frame without the marker may appear, as may frames the firmware sent during
boot). The self-test also prints the rows of the lend routines' timing
(DEVMEM_TIMING_ROWS, "devmem timing: ..."), each with its least and median
cycles, and "devmem timing: done, failures 0": PASS needs every row, none
failed; the numbers are not checked (under QEMU they are no measurement).
--lend-mode vouched, for the image of DEVMEM_SELFTEST=1
LEND_MODE=vouched (.lake/efi/x64-devmem-vouched/): the function's device
line must say "lend mode vouched", frame 6 is sent (the taken-back buffer
stays mapped) and the vouched lend, take-back and devmap_o do no IOMMU work. Run with caching-mode=on
and caching-mode=off; hello1 must still run.

x64 only, --irq-test: for the image IRQ_SELFTEST=1 build.sh x64 builds
(.lake/efi/x64-irqtest/), whose stub sends itself interrupts on a vector
that nothing handles before the unit runs (stub_x64.cc, IrqSelfTest). PASS
also needs each of them counted and out of service, a handler that used the
interrupt stack to within a page of its bottom (128 KiB) and returned, a
handler registered on vector 0x40 run once per interrupt sent to it (and
the vector registers it changes restored), the
self-test's last line "failures 0", and the stub's one line for the
unhandled vector; the lines are printed. hello1 must still run.
--irq-test-pf: the same for the image of IRQ_SELFTEST=2 (.lake/efi/x64-irqpf/),
which then reads the unmapped page under the interrupt stack from a
handler: instead of hello1's run, the trap frame of that page fault (vector
14, CR2 the address the self-test printed) must end it, followed by
TrapStub's line that the exception came inside an interrupt handler, whose
rip (the handler's interrupt's frame, kept whole on IST 1 because exceptions
run on IST 5) must differ from the trap's rip. The same holds for
--line-test 3.
--line-env-test (with --gc-marker-image and --colours, no --reclaim*): the
LINE_ENV_SELFTEST=1 image (stub/line_env_selftest_x64.cc), which
must exit 0 after "line env test: done" with the swap in its window
("line env test: G g ... before g 1 0 after g 1 0 held env marked 1", else VOID),
"line heal: recoloured R" and "walk recoloured W" with R, W >= 1, and
"stale fields ... envs 0". With --line-xchg-drill N (1-3; LINE_XCHG_DRILL=N,
-lxdN): "line xchg drill: attempts N+1, old as drilled 1" (N = 3 must PANIC
"line: closure exchange lost 3 times"; read from the serial). With
--line-heal-drill N (LINE_HEAL_DRILL=N, -lhdN): 1, "line heal: ... lost L"
with L >= 1 and "line env test: slot good 1", and R = 0 allowed (the
drill makes the heal's one exchange lose, so it recolours nothing); 2, "heal line env drill:
premarked 0" (else VOID), "heal line env drill: marked 1, pushes +1" and
"line heal: recoloured 1" (the image exits after the mark check); 3,
the named line "heal line env drill: the env is not marked in the current
set" (as required). With --line-env-neg no_walk_recolour|no_heal_entry
(-lenvnegN): the census PANIC is the reading (from the serial). A run without
--line-env-test whose serial has any of these lines FAILs.
--trap-ist1 (with --irq-test-pf or --line-test 3): for the TRAP_IST1=1
image (exceptions on IST 1, a negative control): the handler line's rip must
equal the trap's rip, i.e. the exception's frame overwrote the handler's.
--mtrr-check (x64): the RAM type check's lines (stub/mtrr_ram_x64.cc CheckRamTypes):
"mtrr ram check: skipped (hypervisor)" and "pat ram check: ok, N map ranges
identity-mapped WB", and no "would refuse" line; at the unit's end
(ReportRamTypes) "mtrr ram check: at the end: cpus N/N, mtrr checked C,
refusals R", N the CPUs (--smp), C those whose MTRRs were evaluated (N with
--mtrr-neg force or uc_ram, else 0), R the refusal lines printed (not after
a refusal's PANIC). --mtrr-neg force|uc_ram|
pat_ram (implies --mtrr-check): the MTRR_NEG=NAME image; force: the BSP's
"cpu 0: ok" line and, with --smp 2 or more, an AP's "MTRRs disabled (all UC)"
refusal; uc_ram: the BSP's refusal of the first in-scope map range at or above 1 MiB,
"UC";
pat_ram: the BSP's PAT refusal ("its PAT entry is not WB"). The default
image refuses: the refusal line is followed by the check's PANIC, and the row
is judged by that alone; --mtrr-report (the
MTRR_REFUSE=0 image, -mtrrreport): each refusal line ends ": would refuse
(report only)" and the run must PASS as usual.

x64 only, --snoop-control: intel-iommu with snoop-control=on, so the unit
reports ECAP.SC 1 and the stub sets SNP in every device-memory leaf entry
(QEMU treats SNP as reserved without it, so a wrong SNP faults); PASS also
needs the stub's "snoop control (ECAP.SC 1)" line for each unit it sets up
(none without a function handed out: use it with --nic or --devmem).
Without the flag, a unit it sets up must print "no snoop control (ECAP.SC 0)".

x64 only, --dmar-await-test: for the image DMAR_AWAIT_TEST=1 build.sh x64
builds (.lake/efi/x64-awaittest/), whose remapping-unit waits never see the
unit complete. With a virtio-net function (as --nic), PASS needs the stub's
line "dmar await test: gave up after 0xN ms of TSC time" with N from 900 to
3000, its usual "dmar: the unit never completed" message, no unit output,
and the CPU at one pc (halted). No other check runs.

x64 only, --db-test: for the image DB_SELFTEST=1 build.sh x64 builds
(.lake/efi/x64-dbtest/), whose stub times debug-register breakpoints and
halts before the unit runs (stub/db_selftest_x64.h). Function only: under
TCG the times mean nothing. PASS needs every row line (DB_TEST_ROWS), none
FAILED, "dbt: done, failures 0, ..." within --wait seconds (default 600;
build with a small DB_SELFTEST_ROUNDS, as 10000), no trap frame, no unit
output, and the CPU at one pc (halted). No other check runs.

x64 only, --ir-test: for the image IR_SELFTEST=1 build.sh x64 builds
(.lake/efi/x64-irremap/), with the virtio-net function (as --nic) and a
QEMU edu device on the root bus, in both caching modes. The stub forges
interrupts from edu (stub/ir_selftest_x64.h); PASS needs every line of
the self-test ok and its last line "failures 0": edu's own entry
delivered, each forged message blocked with its fault (26h through the
virtio-net function's entry, 22h through a not-present entry, 21h beyond
the table, 20h for a reserved data bit), edu's entry delivered again; the
fault lines with those reasons and indexes; the --nic lines; and hello1's
run as usual.

x64 only, --ir-table-test (with --ir-test): for the image IR_SELFTEST=1
IR_TABLE_TEST=1 build.sh x64 builds (-irtable). After the self-test's rows,
between "irq remap table test: start" and its done line, the remapping
table's rows (stub/ir_selftest_x64.h) must all be ok: churn, 300 (12c)
entries taken, delivered and returned, none refused; full, 256 less the
entries present before it given, then exactly one "dmar: refused: ... is
full (256 entries present)" line; stale, the returned entry taken again by
the handed-out function, edu's re-target refused and the entry unchanged;
the table test's done line "failures 0". The table region, and the IRTE,
GSTS and full-table refusal lines its takes print, are left out of the
other checks. --ir-table-neg no_reuse|halt|no_sid: the negative controls'
images (-irtableneg-<name>), which must FAIL (halt: by the missing lines).

x64 only, --ir-test-blocking: for the image IR_SELFTEST=3 DMAR_ALL_UNITS=1
build.sh x64 builds (.lake/efi/x64-irblock-allunits/), with QEMU's edu
device and no virtio-net function, in both caching modes. Nothing is
handed out, so the unit blocks every function (as --all-units with
--nic-page-per-vq: interrupt remapping on, no fault when translation goes
on), and edu, with no context entry, gets an entry in that unit's table.
PASS needs every line of the self-test ok and "failures 0": edu's entry
delivered, entry 255 blocked with fault 22h, a DMA write by edu blocked
(the page unchanged, at least one DMA fault line), edu's entry delivered
again; entry 0 the only one given; and hello1's run as usual.
--dmar-neg ir_other or other_unit goes with it as with --ir-test.

x64 only, --reg-inval (with any of the above): for the image
DMAR_FORCE_REGISTER_INVAL=1 build.sh x64 builds (its directory gains
-reginval), a test build in which the unit's invalidation queue is left
off: the version line must say the registers invalidate, and the
interrupt remapping line must be OFF for that reason.

x64 only, --all-units with --nic, --nic-root-port or --nic-page-per-vq:
for the image DMAR_ALL_UNITS=1 build.sh x64 builds
(.lake/efi/x64-allunits/), the same checks plus the line saying every
unit is taken over (with the DMAR table's flags) and each unit's
protected memory line; with --nic-page-per-vq (no function handed out)
the unit blocks every function, with interrupt remapping on and no
fault, instead of being left as found.

x64 only, --no-intremap (with --nic and --all-units, or --nic alone): QEMU's
unit without interrupt remapping (intremap=off), a negative control. The
DMAR_ALL_UNITS=1 image confines interrupts, so it must stop at its unit
with the refusal line (the run FAILs, as required); the default image
(confined: no) goes on with the OFF line, which the run reports.

x64 only, --board-check: for an image built with BOARD_IOMMU_CHECK=1,
BOARD_IOMMU_DEVICE=1af4:1041 and BOARD_COUNTDOWN_S=2 (build.sh), whose
read-outs screen (A1-A18) must come first, with its countdown, and whose
DMA test screen (C1-C17) must come last; it checks the IOMMU setup on
the virtio-net function, shows the summary screen and halts instead of
running the unit. Two machines: (1) q35 as above with the device behind a
pcie-root-port, where QEMU's one remapping unit covers the display too, so
PASS needs the summary to end with the refusal at I6 and translation off;
(2) the root bus bypassing the IOMMU (default-bus-bypass-iommu=on) and the
device behind a root port of a pxb-pcie host bridge, so the display has no
unit: PASS needs the summary's RESULT: PASS, run in both caching modes.
Both machines have a qemu-xhci controller (on the second, behind another
root port of the pxb-pcie, so the same unit covers it): on the first the
DMA test must say it did not run (no unit set up), on the second it must
find a read fault from the controller's source id at one of its rings
(C1-C10); then, with its structures in device memory created and mapped
by the kernel routines (C11-C14), its No Op must complete with no fault,
and after the command ring's unmap its next read must fault at the ring;
then on a fresh run (C15-C17), with the command ring mapped read-only its
No Op must complete with no fault, and with the event ring mapped read-only
the next event's write must fault (reason 05, a write, at the event ring)
and leave the event unwritten.
The summary lines are printed. The mirrored lower half's self-test is not
required: the check halts before it runs.

x64, the unit (every mode but --board-check, which does not run it): what
the unit does reaches the serial port in frames (stub/debug.h, "Serial
frames"), taken out of the text before anything else is matched. PASS needs
the frames well formed (start and end bytes, consecutive sequence numbers,
CRC-32, no byte of 0x80 or more outside a frame), the unit's output (the
payloads of its out frames, joined) to match --unit-out (a Python regex over
the bytes, with backslash escapes; default the diagnostic hello's four lines,
"Hello, world\nhello: checking\nhello: live set ok\nhello: workers joined 2\n";
the print-only hellomin passes --unit-out 'Hello, world\n'), and
exactly one terminal frame, the last, of the kind and first word --unit-end
gives (exit:N, abort:K, fault:SLOT or trap:VECTOR; default exit:0). An abort's
frame is its code then its refusal's cause (stub/stack_x64.h, AbortCause), and a
cause line follows the code line; abort:K:CAUSE also compares the cause, by
name, exactly: `heap.budget+wait` names the allocation wait's final refusal,
which `heap.budget` does not match. The
kernel's line after it says the same; it is matched but never trusted for
the verdict. A K4/K5 negative control (--k4-neg, --k5-neg) exits with its
number of FAILED checks: N must equal that count and its summary's, and be
at least 1; exit:failed takes N from the count, so no caller states it. The unit's frames are printed.
`--self-test` checks the frame reader on made-up captures, without QEMU.
x64, every mode: the counter check's line (stub_x64.cc, CheckTsc, `tsc: rate
...`) between "total CPUs online" and EnterRuntime, printed; with
--tsc-expect REGEX, PASS also needs that line (with the line on the check's
first failure before it, if any) to match REGEX (re.search, re.M),
for the images TSC_CHECK_TEST and TSC_CHECK_SKEW (build.sh) build.

x64, every mode: PASS also needs the summary of the stub's self-check of
the unit's GC tables (stub/gctab_x64.h, SccGcSelfCheck, the "gc tables: "
lines) ending in 0 failures; the summary is printed. It also needs the
stack pool's lines (stub/stack_x64.h, StackPoolInit): its range and its
self-test with 0 failures, printed; the unit's thread's line (AllocThread):
its TCB 256 bytes into a slot of the slot window and its stack, like the pool, in the stack window
(stub/windows_x64.h); the lower-half bump allocator's line, its bound
2^44 - 4096 checked at its edges and its cursor below it; the start
block's address, neither page 0 nor at or above that bound; the unit's line
from the loader: mapped at the unit window's base (stub/windows_x64.h),
and within the window; with --reload-test (an image built with
RAW_UNIT_RELOAD_TEST=1) the loader's refusal of the second load, and
without it no second load; and the lines of the mirrored lower half (stub/x64_mmu.h, MirrorLowerHalf and
MirrorSelfTest): the highest physical address, the table made periodic,
and the self-test's summary with 0 failures; they are printed. And, but
for --board-check (which halts first), the line of the device-memory pool
(stub/devmem_x64.h): 4 MiB, page aligned, below 2^39; it is printed.

x64 only, --gc-dump: for an image built with GC_DUMP=1 (build.sh), whose
"gcdump: " lines (SccDumpSafePoint) are taken out before the output is
matched as above. PASS also needs their shape: a synthetic dump at the
unit's entry and one dump per call of scc_rt_alloc and scc_rt_print, each
ending its walk at fp = 0 with at least one frame, a blocked-in-routine
line and the routine's argument lines for each call, and no refusal. The
lines are printed.

x64 only, --gc-verify, --gc-verify-strict, --gc-verify-neg (and --gc-allcpu 1|2 with --gc-verify: see
GC_ALLCPU): for an image
built with GC_VERIFY=1 or 4 (the first two) or GC_VERIFY=2 or 3 (the last), whose
"gcverify: " lines (stub/gcmark_x64.h) are taken out before the output is
matched as above. PASS also needs at least one collection and no ERROR line
(no root or trace word that is not null or a recorded base, no refused
walk); --gc-verify-strict also needs no candidate (an unmarked base found by
the conservative scan), for a unit whose every stack reference is live at
each allocation; --gc-verify-neg needs at least one candidate (the negative
controls leave out a map entry, or a frame's save words). The summary lines and warnings are printed.

Not part of the Lean build, the merge gates or Scc/Test: a manual check.
Policy: `-accel tcg`
only (with --tcg-insn-tb, `-accel tcg,one-insn-per-tb=on`, for an
RSEQ_SELFTEST image or a raw test unit's (--lvb-raw-test) only; the one exception, --accel kvm, only on a named
DevRez host and only as measurement evidence, never of record: see ACCEL), run inside `unshare -rn` (no network interfaces; macOS has no unshare, so
there only `-nic none` keeps the guest off the network), `-nodefaults -nic
none`, no host directories or files exposed to the guest except our image.

QEMU binaries and firmware: $KRAKEN_QEMU_DIR (required on Linux; the directory
holding qemu-system-x86_64 and qemu-system-aarch64, tested with QEMU 11.0.5); x86-64 firmware from
.lake/efi/fw (edk2-x86_64-code.fd and edk2-i386-vars.fd, decompressed from
QEMU's pc-bios/), aarch64 firmware from $KRAKEN_QEMU_DIR/fw. QEMU's option
ROMs (vgabios-stdvga.bin, kvmvapic.bin, ...) are looked up in
$KRAKEN_QEMU_DIR/fw too (`-L`), for a QEMU that is not installed in its
configured prefix. On macOS, $KRAKEN_QEMU_DIR defaults to where the PATH finds
QEMU (brew install qemu), both firmwares come from share/qemu next to it, and
QEMU finds its ROMs itself.
"""
import codecs
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MACOS = sys.platform == "darwin"
QDIR = os.environ.get("KRAKEN_QEMU_DIR", "")
if MACOS and not QDIR:
    QDIR = os.path.dirname(shutil.which("qemu-system-x86_64") or "")
EFI = os.path.join(ROOT, ".lake", "efi")
FW_X64 = os.path.join(QDIR, "..", "share", "qemu") if MACOS else os.path.join(EFI, "fw")
FW_A64 = os.path.join(QDIR, "..", "share", "qemu") if MACOS else os.path.join(QDIR, "fw")
BANNER = "kraken efi stub: exiting boot services"
# MaskIoApics's line on QEMU's q35 (one I/O APIC, 18h redirection entries).
IOAPIC_LINE = r"^ioapic: id [0-9a-f]+ at [0-9a-f]+: 18 entries masked \([0-9a-f]+ were unmasked\)$"
# --ioapic-test (image IOAPIC_TEST=1): MaskIoApics also writes each of the 18
# entries once more through IoApicWrite; its line must say ok. Without the
# flag no such line may appear.
IOAPIC_TEST = False
IOAPIC_TEST_LINE = r"^ioapic: write test: 18 writes, select kept and entry masked after each: ok$"
# What must end the serial output after the banner, by ISA. x64: the APs
# started, then EnterRuntime (entry.asm) reaches CpuEntryPoint on the BSP,
# which runs RawUnit (scc's raw hello1) on a thread: it prints its line
# through scc_rt_print and ends with scc_rt_exit_process(0), which halts.
X64_CPUS = 4
# --smp N: another CPU count for x64 (1 to 288), for the thread tests, whose threads stay on the
# boot CPU, and for the high -smp rows (the GDT and IDT at 253 CPUs and up; give those --mem 512M).
# Above 254 the firmware hands over in x2APIC mode, whose interrupt remapping needs the IOMMU's
# extended interrupt mode (eim=on, below). Above kMaxCpus (256) the stub skips the rest ("more
# than kMaxCpus CPUs; skipped") and brings up 256. Checks that need the APs (the page self-test's
# multi-CPU step) want 4.
if "--smp" in sys.argv:
    _k = sys.argv.index("--smp")
    X64_CPUS = int(sys.argv[_k + 1])
    if not 1 <= X64_CPUS <= 288:
        sys.exit("qemu_smoke: --smp 1 to 288")
    del sys.argv[_k:_k + 2]
# --cpu-cap N: CPU_CAP=N's image (-cpucapN; build.sh, stub/x64.h): at most N CPUs come up, and each CPU the
# cap skips prints "cpu: above CPU_CAP; skipped: <apic id>" (an xAPIC id above 254 prints its own skip line
# instead; the two together are the CPUs QEMU offers that the stub did not bring up). --cpu-cap-neg:
# CPU_CAP_NEG=ignore's image (-cpucapneg), whose cap is not applied, so the row must FAIL.
CPU_CAP = None
CPU_CAP_NEG = "--cpu-cap-neg" in sys.argv
if "--cpu-cap" in sys.argv:
    _k = sys.argv.index("--cpu-cap")
    CPU_CAP = int(sys.argv[_k + 1])
    if not 1 <= CPU_CAP <= 256:
        sys.exit("qemu_smoke: --cpu-cap 1 to 256")
    del sys.argv[_k:_k + 2]
if CPU_CAP_NEG:
    if CPU_CAP is None:
        sys.exit("qemu_smoke: --cpu-cap-neg goes with --cpu-cap")
    sys.argv.remove("--cpu-cap-neg")
# The CPUs the stub brings up: at most kMaxCpus (stub/x64.h), and at most CPU_CAP.
X64_UP = min(X64_CPUS, 256, CPU_CAP or 256)
# --no-nx: x64 on a CPU without NX (see the docstring).
NO_NX = "--no-nx" in sys.argv
if NO_NX:
    sys.argv.remove("--no-nx")
# --mem SIZE: QEMU's -m for x64 and a64 (default 256M). The frame allocator
# needs RAM above 4 GiB for its "frame above 4 GiB" check: --mem 6G (QEMU's
# PCI hole then splits RAM into a block below 4 GiB and one above).
QEMU_MEM = "256M"
if "--mem" in sys.argv:
    _k = sys.argv.index("--mem")
    QEMU_MEM = sys.argv[_k + 1]
    if not re.fullmatch(r"[1-9][0-9]*[MG]", QEMU_MEM):
        sys.exit("qemu_smoke: --mem N[M|G]")
    del sys.argv[_k:_k + 2]
# --no-early-exit: run() sleeps the whole --wait, as it did before the early exit (end_mark). For
# comparing a row against its early-exit run; no row of record needs it.
NO_EARLY_EXIT = "--no-early-exit" in sys.argv
if NO_EARLY_EXIT:
    sys.argv.remove("--no-early-exit")
# --accel kvm|tcg (default tcg). KVM is for a DevRez host only, as measurement
# evidence, never of record: the line gate, the landing rows and every gate tool run TCG on the workstation.
# --accel kvm is refused unless all three hold: KRAKEN_TCG_ONLY is not in the environment (a guard a gate may
# set); the host is named, by --devrez-host NAME or the environment's KRAKEN_DEVREZ_HOST; and /dev/kvm opens
# read-write. A host name alone never selects KVM: without --accel kvm the run is TCG whatever the environment
# holds, and its QEMU command line is the same as before the option existed. Under KVM (x64 only; not with
# --icount or --tcg-insn-tb): -accel kvm, the machine's kernel-irqchip=split (intel-iommu's interrupt remapping
# needs the split irqchip), -cpu max or, with --kvm-cpu host, the host's model; --kvm-pin LIST runs QEMU under
# `taskset -c LIST` (the vCPU threads inherit it). A KVM run prints a header line before anything else and a
# result line at its end, both naming the accel, the host, its thread count, the pinning and the PLE state
# (KVM_TAG).
ACCEL = "tcg"
DEVREZ_HOST = None
KVM_CPU = "max"
KVM_PIN = None
KVM_TAG = None


def _accel_opt(flag):
    """The value after FLAG in sys.argv, both removed; None if FLAG is absent."""
    if flag not in sys.argv:
        return None
    k = sys.argv.index(flag)
    if k + 1 >= len(sys.argv):
        sys.exit("qemu_smoke: %s needs a value" % flag)
    v = sys.argv[k + 1]
    del sys.argv[k:k + 2]
    return v


def kvm_refusal(accel, host_flag, host_env, kvm_cpu, pin, tcg_only, dev_ok):
    """None if the accel options are acceptable, else the refusal. host_flag: --devrez-host's value or None;
    host_env: KRAKEN_DEVREZ_HOST or None; kvm_cpu, pin: --kvm-cpu's and --kvm-pin's values or None;
    tcg_only: KRAKEN_TCG_ONLY is set; dev_ok: a function telling whether /dev/kvm opens read-write
    (called only when everything else allows KVM)."""
    if accel not in ("tcg", "kvm"):
        return "--accel kvm|tcg"
    if accel == "tcg":
        if host_flag is not None or kvm_cpu is not None or pin is not None:
            return "--devrez-host, --kvm-cpu and --kvm-pin go with --accel kvm"
        return None
    if tcg_only:
        return "--accel kvm refused: KRAKEN_TCG_ONLY is set (a gate or landing run is TCG only)"
    host = host_flag if host_flag is not None else host_env
    if not host:
        return ("--accel kvm refused: not marked as a DevRez host (--devrez-host NAME or KRAKEN_DEVREZ_HOST); "
                "KVM rows are DevRez measurement evidence only")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}", host):
        return "--devrez-host: a host name (letters, digits, . _ -)"
    if kvm_cpu is not None and kvm_cpu not in ("max", "host"):
        return "--kvm-cpu max|host"
    if pin is not None and not re.fullmatch(r"[0-9]+(-[0-9]+)?(,[0-9]+(-[0-9]+)?)*", pin):
        return "--kvm-pin: a taskset CPU list (N, N-M, comma-separated)"
    if not dev_ok():
        return "--accel kvm refused: /dev/kvm is not usable here (absent or not read-write)"
    return None


def _kvm_dev_ok():
    try:
        os.close(os.open("/dev/kvm", os.O_RDWR))
        return True
    except OSError:
        return False


def _ple_state():
    """The host's pause-loop exiting setting, for KVM_TAG."""
    for f, name in (("/sys/module/kvm_intel/parameters/ple_gap", "ple_gap"),
                    ("/sys/module/kvm_amd/parameters/pause_filter_count", "pause_filter_count")):
        try:
            return "%s %s" % (name, open(f).read().strip())
        except OSError:
            pass
    return "ple n/a"


_accel = _accel_opt("--accel")
_host_flag = _accel_opt("--devrez-host")
_kvm_cpu = _accel_opt("--kvm-cpu")
_kvm_pin = _accel_opt("--kvm-pin")
if _accel is not None or _host_flag is not None or _kvm_cpu is not None or _kvm_pin is not None:
    _r = kvm_refusal(_accel or "tcg", _host_flag, os.environ.get("KRAKEN_DEVREZ_HOST"), _kvm_cpu, _kvm_pin,
                     "KRAKEN_TCG_ONLY" in os.environ, _kvm_dev_ok)
    if _r:
        sys.exit("qemu_smoke: " + _r)
    ACCEL = _accel or "tcg"
    if ACCEL == "kvm":
        DEVREZ_HOST = _host_flag if _host_flag is not None else os.environ["KRAKEN_DEVREZ_HOST"]
        KVM_CPU = _kvm_cpu or "max"
        KVM_PIN = _kvm_pin
        KVM_TAG = ("accel kvm (DevRez measurement evidence, not of record): host %s, host threads %d, pin %s, "
                   "%s, cpu %s" % (DEVREZ_HOST, os.cpu_count() or 0, KVM_PIN or "none", _ple_state(), KVM_CPU))
NIC_MAC = "52:54:00:12:34:56"
NIC_DEVICE = ("virtio-net-pci,disable-legacy=on,iommu_platform=on,romfile=,mac=" + NIC_MAC)
# The device-memory self-test (--devmem): the ok lines it prints when
# nothing fails, and the marker its frames carry, then a digit.
# The device-memory self-test's checks, by the function's lend mode
# (--lend-mode; build.sh LEND_MODE), and the marked frames the capture must
# hold: frame 6 goes out only in vouched mode (the taken-back buffer stays
# mapped), frame 3 never.
DEVMEM_CHECKS = {"enforced": 76, "vouched": 77}
# The rows of the lend routines' timing (DevMemTiming) the self-test
# prints, each "devmem timing: <row> ...: min M, median N cycles per ...":
# a functional check only (QEMU's cycles are not the hardware's).
DEVMEM_TIMING_ROWS = ["E0", "E1", "E2", "V1", "N1", "V2", "N2", "V3", "I1", "I2"]
# --k6: the owner gate's read rows after them, in "TSC ticks per" lines.
DEVMEM_TIMING_ROWS_K6 = ["M1", "M2", "M3"]
DEVMEM_FRAMES = {"enforced": [b"1", b"2", b"4", b"5", b"7"],
                 "vouched": [b"1", b"2", b"4", b"5", b"6", b"7"]}
# --d2 (with --devmem; image DEVMEM_SELFTEST=1 D2_SELFTEST=1):
# a second virtio-net function on its own hub, captured into tx2.pcap. The
# second function's checks add D2_CHECKS ok lines; A's capture gains frames p and r (q is
# blocked), B's holds u, w and x (v and y are blocked).
D2 = False
D2_CHECKS = 16
D2_FRAMES_A = [b"p", b"r"]
D2_FRAMES_B = [b"u", b"w", b"x"]
# --k6 (DOMAINS_K6 image): the devmem self-test prints DEVMEM_K6_SKIP in place of the
# exhaustion check (the K6 self-test after it needs the pool), one ok line fewer; with --d2
# the K6 part sends frames k and o from B (t1, t3) and, without a K6_END step (-k6end-),
# p and s (t8 control, t7 after the kill), after the --d2 frames on capture B.
DEVMEM_K6_SKIP = "devmem selftest: exhaustion skipped (DOMAINS_K6: the K6 self-test needs the pool)"
D2_FRAMES_B_K6 = [b"k", b"o"]
D2_FRAMES_B_K6_KILL = [b"p", b"s"]
# The K6 self-test's span of the kernel's text, and its last line.
K6_SPAN = r"^devmem: K6 device owners: .*?^devmem k6: done, failures \d+\n"
K6_DONE = "devmem k6: done, failures 0"
D2_MAC = "52:54:00:12:34:57"
# Set by --lend-mode (default enforced): the image's LEND_MODE.
LEND_MODE = "enforced"
DEVMEM_MARKER = b"kraken devmem selftest frame "
GC_LINE = r"^gc tables: text \[[^\n]*(\ngc tables: [^\n]*)*self-check failures 0$"
# The device-memory pool (stub/devmem_x64.h, DevMemReservePool), reserved on
# every x64 boot but the board check's, 4 MiB by default (DEVMEM_POOL_MB).
DEVMEM_POOL = r"^devmem: pool ([0-9a-fA-F]+) - ([0-9a-fA-F]+), identity-mapped write-back$"
DEVMEM_POOL_BYTES = 4 << 20
# The interrupt self-test (--irq-test, stub_x64.cc IrqSelfTest): its vector
# and the interrupts it sends.
IRQ_TEST_VECTOR = 0x50
IRQ_TEST_SENDS = 3
LOWER_BUMP_LINE = r"^lower half: bump allocator at ([0-9a-f]+), bounded by ffffffff000: ok$"
START_BLOCK_LINE = r"^start block at ([0-9a-f]+): version"
# A THREAD_SELFTEST=4 image's pool self-test line carries two more checks (stack_x64.cc
# StackPoolSelfTest); the NEG images remove only the zeroing, so both still say yes there.
STACK_T4_FIELDS = (r"(, a refused table page changed nothing yes, "
                   r"a failed batch handed out one range and its held pages back yes)?")
STACK_POOL_LINES = (r"^stack pool: [0-9a-f]+ - [0-9a-f]+, windows [0-9a-f]+, tier-1 classes 16 to 128 KiB, "
                    r"class-0 cache [0-9a-f]+ per CPU\n"
                    r"stack pool self-test: reused range zeroed yes" + STACK_T4_FIELDS + r", "
                    r"failures 0$")
# Set by --stack-neg: the STACK_NEG=no_zero image (build.sh), whose self-test must find its
# canary in a range handed out again, and say so, and boot on.
STACK_NEG = False
# Set by --stack-neg-nomem: the STACK_NEG=no_mem image (build.sh), in which every stack pool
# take fails; its self-test must say so and the boot must stop at the self-test's PANIC.
STACK_NEG_NOMEM = False
# --pci-neg ro_bme: the PCI_NEG=ro_bme image (build.sh), whose PCI walk meets a
# function with Bus Master Enable hardwired to 1 (pci_x64.h).
PCI_NEG = None
PCI_NEGS = ["ro_bme", "ro_bme_nic", "ro_bme_all", "nic_no_refuse", "nic_no_record", "ro_bme_end"]
PCI_STUCK_NEGS = ["ro_bme_nic", "ro_bme_all", "nic_no_refuse", "nic_no_record"]
# --pci-neg ro_bme_end (with --nic): the handed-out function's stop at the
# unit's end meets a Bus Master Enable that stays 1 (pci_x64.h,
# KRAKEN_PCI_STOP_AT). The row's usual checks apply, and the stop must say so
# once and go on to the halt: "pci: bus mastering stays on for BB:DD.F at the
# unit's end (command XXXX)", with no "off" line for it.
BM_STAYS_END = r"^pci: bus mastering stays on for %s at the unit's end \(command [0-9a-f]{4}\)$"


def pci_stays_end_ok(serial):
    """The --pci-neg ro_bme_end verdict (above). Returns (ok, lines)."""
    f = re.search(r"^virtio-net: function ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", serial, re.M)
    bdf = re.escape(f.group(1)) if f else "none"
    stays = re.findall(BM_STAYS_END % bdf, serial, re.M)
    off = re.findall(r"^pci: bus mastering off for %s at the unit's end .*$" % bdf, serial, re.M)
    return (f is not None and len(stays) == 1 and not off,
            stays + ["NOT ALLOWED: " + l for l in off] + ([] if stays else ["stays-on line at the unit's end MISSING"]))
# With --nic: ro_bme_nic, nic_no_refuse and nic_no_record fake the network
# function's Bus Master Enable as stuck at 1 in the PCI walk, ro_bme_all every
# function's (with room for 2 in the stuck table). The stub must not hand the
# function out (pci_x64.cc, PciBusMasteringStuck; stub_x64.cc, HandOutFunction):
# the walk's "stays on" line for it (ro_bme_all: the table's overflow line
# instead), the refusal line, no "bus mastering on" line for it, the IOMMU left
# as with no function, and after the banner no PANIC, exception, BAD or FAILED
# line. nic_no_refuse (no refusal) and nic_no_record (the walk does not record
# it) are judged the same way and must FAIL.
PCI_STUCK_REFUSED = ("virtio-net: refused: its bus mastering cannot be turned off "
                     "(the PCI walk found it stuck on)")
PCI_STUCK_FULL = "pci: more stuck functions than recorded: every hand-out refused"


def pci_stuck_ok(serial):
    """The --pci-neg ro_bme_nic/ro_bme_all/nic_no_* verdict (above). Returns (ok, lines)."""
    f = re.search(r"^virtio-net: function ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", serial, re.M)
    bdf = f.group(1) if f else None
    stays = bdf is not None and re.search(r"^pci: bus mastering stays on for %s \(hardwired: " % re.escape(bdf),
                                          serial, re.M) is not None
    full = PCI_STUCK_FULL in serial
    refused = re.search("^" + re.escape(PCI_STUCK_REFUSED) + "$", serial, re.M) is not None
    on = re.findall(r"^pci: bus mastering on for .*$", serial, re.M)
    left = re.search(r"^dmar: no function handed out; every unit left as found$", serial, re.M) is not None
    after = serial[serial.find(BANNER):] if BANNER in serial else ""
    bad = [l for l in after.splitlines()
           if "PANIC" in l or l.startswith("cpu exception:") or ": BAD" in l or "FAILED" in l]
    ok = (bdf is not None and refused and not on and left and BANNER in serial and not bad and
          (full if PCI_NEG == "ro_bme_all" else stays and not full))
    return ok, [f.group(0) if f else "virtio-net function line MISSING",
                ("stays-on line for %s: %s" % (bdf, "yes" if stays else "MISSING")),
                ("stuck table full: %s" % ("yes" if full else "no")),
                (PCI_STUCK_REFUSED if refused else "refusal line MISSING"),
                ("dmar: no function handed out: %s" % ("yes" if left else "MISSING"))] + [
                    "NOT ALLOWED: " + l for l in on + bad] + (["banner MISSING"] if BANNER not in serial else [])
# --k6 SUFFIX (DOMAINS K6a): the image directory's K6 part, as build.sh names it
# (-k6, then -k6neg-<name> and/or -k6end-<name>).
K6_SUFFIX = ""
# -k6end-quarantine: the unit's end is this fault (the owner gate refusing
# the quarantined device), and the step's ln_try must not have returned.
QUARANTINE_FAULT = r"^scc_rt_fault: slot 12 from [0-9a-f]+: the device was not answering at teardown: quarantined$"
QUARANTINE_RG = ["devmem k6: R-g: a device not answering is torn down (no function writes after its first): ok",
                 "devmem k6: R-g: and returned in full (unmap, bump, reclaim, publish): ok",
                 "devmem k6: R-g: a grant of the quarantined device is refused: ok"]
QUARANTINE_END = "devmem k6: END quarantine: ln_try on the quarantined device by HOME root; expected: its unit fault"


def quarantine_ok(serial):
    """-k6end-quarantine: the three R-g lines ok and none FAILED, the END
    step's line, then the owner gate's fault (slot 12, "quarantined") after
    it, and no "END ln_try returned" (the call came back: the gate let it
    through). Since the row's other checks do not apply (the image ends
    before the unit's thread exists), also: after the banner no PANIC, no
    "cpu exception:", no ": BAD" and no "FAILED" line, and exactly one
    scc_rt_fault line. serial is one caching mode's run. Returns (ok, lines)."""
    rg = re.findall(r"^devmem k6: R-g: .*$", serial, re.M)
    end = serial.find(QUARANTINE_END)
    fault = re.search(QUARANTINE_FAULT, serial, re.M)
    after = serial[serial.find(BANNER):] if BANNER in serial else ""
    bad = [l for l in after.splitlines()
           if "PANIC" in l or l.startswith("cpu exception:") or ": BAD" in l or "FAILED" in l]
    faults = re.findall(r"^scc_rt_fault: .*$", serial, re.M)
    ok = (rg == QUARANTINE_RG and end >= 0 and fault is not None and fault.start() > end and
          "END ln_try returned" not in serial and BANNER in serial and not bad and len(faults) == 1)
    return ok, rg + [QUARANTINE_END if end >= 0 else "END quarantine line MISSING",
                     fault.group(0) if fault else "quarantine fault line MISSING"] + (
        ["END ln_try returned (the gate let the call through)"] if "END ln_try returned" in serial else []) + (
        ["banner MISSING"] if BANNER not in serial else []) + ["NOT ALLOWED: " + l for l in bad] + (
        ["scc_rt_fault lines: %d (want 1)" % len(faults)] if len(faults) != 1 else [])
# --acs-topo rp|sw|rp0 (with --devmem and --k6): the function behind a
# pcie-root-port (QEMU's generic port has ACS, control 0000 as the firmware
# leaves it) or behind an xio3130 switch (its downstream port has no ACS).
# The K6 image must refuse it at its unit's setup (pci_x64.cc,
# PciAcsRefused), naming the port, and hand nothing out: PASS needs that
# line, the self-test finding no function, and no bus mastering line for it.
# rp0: behind an ioh3420 root port, which has no ACS: it passes on the
# platform premise, with its line, and the usual devmem self-test PASS.
# rcmf: on bus 0 as function 0 of a multi-function device (00:05.0, with a
# qemu-xhci as 00:05.1): no bridge above it, so it passes on the
# root-complex premise, peers or not, with its line, and the self-test PASS.
ACS_TOPO = None
ACS_TOPOS = {"rp": (["-device", "pcie-root-port,id=rp1,chassis=1,slot=1"], ",bus=rp1"),
             "sw": (["-device", "pcie-root-port,id=rp1,chassis=1,slot=1",
                     "-device", "x3130-upstream,id=up1,bus=rp1",
                     "-device", "xio3130-downstream,id=dn1,bus=up1,chassis=2,slot=0"], ",bus=dn1"),
             "rp0": (["-device", "ioh3420,id=rp1,chassis=1,slot=1"], ",bus=rp1"),
             "rcmf": (["-device", "qemu-xhci,addr=05.1"], ",addr=05.0,multifunction=on")}
ACS_PREMISE_RC = r"^devmem: 00:05\.0: root-complex function: passed on the platform premise \(probe: board facts\)$"
ACS_PREMISE = r"^devmem: 01:00\.0: root port 00:[0-9a-f]{2}\.0 without ACS: passed on the platform premise$"
ACS_REFUSED = {"rp": r"^devmem: 01:00\.0 refused: peer-to-peer not blocked above it \(bridge 00:[0-9a-f]{2}\.0, ACS control 0000\)$",
               "sw": r"^devmem: 03:00\.0 refused: peer-to-peer not blocked above it \(bridge 02:00\.0, ACS control none\)$"}


def acs_check(serial):
    """--acs-topo: the refusal line once, no function handed out: returns (ok, lines)."""
    lines = re.findall(r"^devmem: .* refused: .*$|^devmem selftest: .*$|^dmar: .*handed.*$|"
                       r"^pci: bus mastering on .*$", serial, re.M)
    ok = (len(re.findall(ACS_REFUSED[ACS_TOPO], serial, re.M)) == 1 and
          "devmem selftest: no virtio-net function; done, failures 1" in lines and
          not any(l.startswith("pci: bus mastering on") for l in lines))
    return ok, lines
STACK_NEG_LINES = (r"^stack pool: [0-9a-f]+ - [0-9a-f]+, windows [0-9a-f]+, tier-1 classes 16 to 128 KiB, "
                   r"class-0 cache [0-9a-f]+ per CPU\n"
                   r"stack pool self-test: reused range zeroed NO" + STACK_T4_FIELDS + r", failures 1$")


def stack_pool_check(serial, neg, t4):
    """The stack pool's lines: (found, t4_ok, text). found: the pool line and its self-test line, NEG
    (--stack-neg, --stack-cache-neg no_zero_cached) or not. t4_ok: a THREAD_SELFTEST=4 image's line has
    its two extra checks."""
    m = re.search(STACK_NEG_LINES if neg else STACK_POOL_LINES, serial, re.M)
    if m is None:
        return False, True, "stack pool lines MISSING or failures != 0"
    if t4 and m.group(1) is None:
        return True, False, m.group(0) + "\nWRONG: no refused-table-page check in a THREAD_SELFTEST=4 image"
    return True, True, m.group(0)
# The IDT check (stub_x64.cc, FinishCommonTables): no gate changed between
# SetupCommonTables filling the IDT and the tables' finish, at any CPU count.
IDT_LINE = r"^idt: gates changed since filled 0: ok$"
MIRROR_LINES = (r"^lower half: highest physical address in the memory map [0-9a-f]+\n"
                r"lower half: mirrored with period 2\^44 [^\n]*$(.|\n)*"
                r"^lower-half mirror self-test: [^\n]*failures 0$")
# The counter check's boot line (stub_x64.cc, CheckTsc), after a line on its
# first failure if it fails. --tsc-expect narrows it (TSC_EXPECT).
TSC_EXPECT = None
TSC_LINE = r"(?:tsc: AP [^\n]*\n)?tsc: rate \d+ Hz, invariant (?:yes|no|test), cross-cpu (?:ok|FAIL) \(bound \d+ ticks\)"
# The kernel's text (frames taken out) from the APs' startup to the unit's
# start; then the unit's terminal line (TERMINAL_LINE) must end it.
LAPIC_CAL = r"timer: LAPIC one-shot: count per period [0-9a-f]+ \(median of 5 windows of 1 ms; min [0-9a-f]+, max [0-9a-f]+\)\s+"
LAPIC_CHK = (r"timer: LAPIC one-shot: 1 ms of count, of the least disturbed of three samples in flight, "
             r"took [0-9a-f]+% of 1 ms \(hex\): ")
LAPIC_NONE = r"timer: LAPIC one-shot: no clean sample of three in flight; keeping the count\s+"
AFTER_BANNER = {"x64": r"\b%x total CPUs online\s+" % X64_UP + TSC_LINE +
                r"\s+EnterRuntime\(\) on BSP\s*BSP entry point\s+"
                # The LAPIC one-shot's calibration (stub_x64.cc, TimerSetup; only
                # without TSC-deadline, as under TCG): the count, then 1 ms of
                # count from the least disturbed of three samples within 10% ("ok")
                # or no clean sample (the count kept), after at most one
                # recalibration. A boot whose check is STILL OFF matches nothing
                # here: FAIL.
                r"(?:" + LAPIC_CAL + r"(?:" + LAPIC_NONE + r"|" + LAPIC_CHK +
                r"(?:off by more than 10%, calibrating again\s+" + LAPIC_CAL +
                r"(?:" + LAPIC_NONE + r"|" + LAPIC_CHK + r"ok\s+)|ok\s+)))?"
                # Then the mode line, which every boot prints (TimerSetup).
                r"(?:timer: mode (?:TSC-deadline|LAPIC one-shot|tick \((?:TSC-deadline|LAPIC one-shot)\))\s+)?"
                # FrameAllocInit's lines (stub/frame_alloc_x64.cc): the
                # summary, then one per block.
                r"(?:frames: [^\n]*\s+)*"
                r"(?:stack pool: [^\n]*\s+stack pool self-test: [^\n]*\s+(?:stack window: [^\n]*\s+)?)?"
                r"thread: TCB [0-9a-f]+, stack [0-9a-f]+ - [0-9a-f]+\s+"
                # --region4g: scc_rt_alloc's refusal line, printed while the unit runs, so before every line of
                # the unit's end below (the stack report's among them).
                r"REGION4G_ROWS"
                # The unit-end quiesce (stub_x64.cc, QuiesceHandedOutInterrupts),
                # first on the exit path: one line per handed-out function whose
                # MSI or MSI-X it masked (pci_x64.h, MaskHandedOutMessages), with
                # the control word read back. Its mask bit must read back set
                # (MSI-X Function Mask, bit 14) or its enable clear (MSI Enable,
                # bit 0), as the runtime panics otherwise.
                # Each may follow its pre-line ("masking messages for", printed
                # before the write the runtime waits on).
                r"(?:(?:quiesce: masking messages for [0-9a-f]{2}:[0-9a-f]{2}\.[0-7]\s+)?"
                r"quiesce: messages masked for [0-9a-f]{2}:[0-9a-f]{2}\.[0-7] "
                r"\((?:MSI-X function mask, control [4-7c-f][0-9a-f]{3}|"
                r"MSI off, control [0-9a-f]{3}[02468ace])\)\s+)*"
                # Then the messages the mask holds (pci_x64.h, ReportHeldMessages):
                # one line per MSI-X function left with its Function Mask set.
                r"(?:quiesce: messages held for [0-9a-f]{2}:[0-9a-f]{2}\.[0-7]: "
                r"(?:[0-9a-f]+ of [0-9a-f]+ pending \(entries(?: [0-9a-f]+)*\)|not read \([^()\n]+\))\s+)*"
                # Then the stop's lines (pci_x64.h, StopHandedOutInterrupts).
                r"STOP_ROWS"
                r"(?:stack(?: grow(?: \(tier 2\))?| pool(?: lock)?)?: [^\n]*\s+)*"
                # The zeroers' lines (stub/zero_x64.cc, ZeroReport), judged by zero_lines_check.
                r"(?:zero(?: check)?: [^\n]*\s+)*(?:threads: spawns [^\n]*\s+)?"
                r"(?:colour idle: [^\n]*\s+)?DRIVE_ROWS"  # COLOURS=1 GC_VERIFY: the idle check's count
                r"(?:park: [^\n]*\s+)?",
                "a64": r"^$"}
def zero_lines_check(serial):
    """The zeroers' lines at a unit's exit (stub/zero_x64.cc, ZeroReport): every CPU's zeroer homed on it, and the
    free-zeroed groups equal to the sum of the CPUs' shares (the census), with no group left held for zeroing."""
    cpus = re.search(r"^smp: ([0-9a-f]+) CPUs in the scheduler", serial, re.M)
    zl = re.search(r"^zero: zeroers ([0-9a-f]+) homed 0\.\.([0-9a-f]+): (ok|FAILED)$", serial, re.M)
    pl = re.search(r"^zero: ahead [^\n]*, held ([0-9a-f]+), pool ([0-9a-f]+) = shares ([0-9a-f]+)( \(FAILED\))?$",
                   serial, re.M)
    lines = [zl.group(0) if zl else "zero: the zeroers line MISSING", pl.group(0) if pl else "zero: the pool line MISSING"]
    ok = (zl is not None and zl.group(3) == "ok" and (cpus is None or zl.group(1) == cpus.group(1)) and
          pl is not None and pl.group(4) is None and pl.group(2) == pl.group(3) and int(pl.group(1), 16) == 0)
    lines.append("zero lines (zeroers homed, held 0, pool = shares): " + ("ok" if ok else "FAILED"))
    return ok, lines


def zero_xdom_check(serial):
    """The cross-domain line (stub/zero_xdom_selftest_x64.cc), judged as declared: always
    one heavy and one light thread homed per CPU (else VOID), light objects after the warm-up >= 500 per CPU and
    groups taken above S's groups; then, with --zero-neg no_low_water, light waits after the warm-up >= 1; else, if
    the max quantum is above 2 x the slice, the zero clause VOID; else, with free groups at the warm-up >= N x L,
    light waits after the warm-up = 0; else the zero clause not judged (counts reported)."""
    homes = re.search(r"^zero: cross-domain homes:[^\n]*\((one heavy and one light per CPU|not one per CPU)\)$",
                      serial, re.M)
    m = re.search(r"^zero: cross-domain \((write|nowrite)\): light waits ([0-9a-f]+) \(after warm-up ([0-9a-f]+)\), "
                  r"rewaits ([0-9a-f]+), light objects after warm-up ([0-9a-f]+) \(min per CPU\); heavy waits "
                  r"([0-9a-f]+), rewaits ([0-9a-f]+), groups taken ([0-9a-f]+) of ([0-9a-f]+); free at warm-up "
                  r"([0-9a-f]+) groups, at the end ([0-9a-f]+), N x L = ([0-9a-f]+) groups; max quantum ([0-9a-f]+) us; "
                  r"heavy runs [0-9a-f]+, given back [0-9a-f]+, heap charge at the end [0-9a-f]+; peer unparks during a zero "
                  r"wait ([0-9a-f]+), lost ([0-9a-f]+)$", serial, re.M)
    started = re.search(r"^zero: cross-domain light threads started ([0-9a-f]+) of ([0-9a-f]+)$", serial, re.M)
    lines = [started.group(0) if started else "zero: the cross-domain light threads' start line MISSING",
             homes.group(0) if homes else "zero: the cross-domain homes line MISSING",
             m.group(0) if m else "zero: the cross-domain line MISSING (or the run did not start)"]
    if started is not None and started.group(1) != started.group(2):
        return False, lines + ["zero: cross-domain: VOID (light threads started %d of %d: zxl's threads did not all "
                               "park at their first object within 1 s)" % (int(started.group(1), 16),
                                                                           int(started.group(2), 16))]
    if homes is None or m is None:
        return False, lines
    if homes.group(1) != "one heavy and one light per CPU":
        return False, lines + ["zero: cross-domain: VOID (the homes are not one heavy and one light per CPU)"]
    if m.group(1) != ("write" if ZERO_XDOM == 1 else "nowrite"):
        return False, lines + ["zero: cross-domain: the line's variant is not the image's"]
    v = [int(x, 16) for x in m.groups()[1:]]
    wa, la, gt, groups, free_warm, nl, q = v[1], v[3], v[6], v[7], v[8], v[10], v[11]
    functional = la >= 500 and gt > groups
    lines.append("zero: cross-domain: light objects after the warm-up %d (want >= 500), groups taken %d of %d "
                 "(want more): %s" % (la, gt, groups, "ok" if functional else "FAILED"))
    pu, pl = v[12], v[13]
    if ZERO_NEG == "no_low_water,resume_permit_lost":
        peer = pu >= 1 and pl >= 1
        lines.append("zero: cross-domain (resume_permit_lost): peer unparks during a zero wait %d, lost %d (want both "
                     ">= 1: the unpark lost): %s" % (pu, pl, "ok" if peer else "FAILED"))
        return functional and peer, lines
    if pu == 0:
        peer = ZERO_NEG != "no_low_water"
        lines.append("zero: cross-domain: no peer unpark during a zero wait (no light zero wait): the unpark clause "
                     "%s" % ("not judged (reported, not a pass)" if peer else "FAILED (no tooth)"))
    else:
        peer = pl == 0
        lines.append("zero: cross-domain: peer unparks during a zero wait %d, lost %d (want 0): %s"
                     % (pu, pl, "ok" if peer else "FAILED"))
    functional = functional and peer
    if ZERO_NEG == "no_low_water":
        clause = wa >= 1
        lines.append("zero: cross-domain (no low-water trigger): light waits after the warm-up %d (want >= 1): %s"
                     % (wa, "ok" if clause else "FAILED"))
    elif q > 2 * SLICE_US:
        clause = True
        lines.append("zero: cross-domain: max quantum %d us > 2 x %d us: the zero-wait clause is VOID (not a pass)"
                     % (q, SLICE_US))
    elif free_warm >= nl:
        clause = wa == 0
        lines.append("zero: cross-domain: free at warm-up %d >= N x L %d: light waits after the warm-up %d (want 0): %s"
                     % (free_warm, nl, wa, "ok" if clause else "FAILED"))
    else:
        clause = True
        lines.append("zero: cross-domain: free at warm-up %d < N x L %d: the zero-wait clause not judged; light waits "
                     "after the warm-up %d, rewaits %d (reported, not a pass)" % (free_warm, nl, wa, v[2]))
    return functional and clause, lines


def zero_xdom_kneg_check(serial):
    """(state, lines) for --zero-xdom-kneg (build.sh ZERO_XDOM_KNEG=1, -zxkneg): a kernel-code thread in L allocating
    through slot 0 under no_low_water must end the run at the zero wait's PANIC, with no heap abort (code 2)
    and no cross-domain line; "ok" if so, "VOID" if the homes are not one per CPU or no zero wait came in its bound,
    else "FAILED"."""
    homes = re.search(r"^zero: cross-domain homes:[^\n]*\(one heavy and one light per CPU\)$", serial, re.M)
    void = re.search(r"^zero: cross-domain kneg: no zero wait in [0-9a-f]+ objects \(VOID\)$", serial, re.M)
    exact, panics = panic_row_check(serial, r"^zero: cross-domain homes:[^\n]*\(one heavy and one light per CPU\)$",
                                    ZERO_XDOM_KNEG_PANIC, [], r"^zero: cross-domain \((write|nowrite)\): ")
    abort = re.search(r"^scc_rt_abort: code [^\n]*$", serial, re.M)
    lines = ([homes.group(0) if homes else "zero: the cross-domain homes line MISSING or not one per CPU"] +
             ([void.group(0)] if void else []) + panics[:2] + ([abort.group(0)] if abort else []))
    if homes is None or (void is not None and not panics):
        return "VOID", lines
    return ("ok" if exact and abort is None else "FAILED"), lines


def zero_orphan_check(serial):
    """(state, lines) for --zero-orphan (build.sh ZERO_ORPHAN_TEST=1, -zorph): the self-test's line with every victim
    homed on CPU 1, pending and queued, reaped, and the list drained; and the zero report's reap line with all of them
    on the list at once (reaped = given back = listed = longest list = the victims). "ok" if so; "VOID" if the line
    says VOID (a precondition not met: not a pass); else "FAILED"."""
    t = re.search(r"^zero orphan test:[^\n]*$", serial, re.M)
    m = re.search(r"^zero orphan test: victims ([0-9a-f]+) homed on CPU 1 \(([0-9a-f]+)\), pending and queued "
                  r"([0-9a-f]+), reaped ([0-9a-f]+), drained ok$", serial, re.M)
    r = re.search(r"^zero: groups taken per CPU [^\n]*; waiters reaped ([0-9a-f]+), their runs given back ([0-9a-f]+) "
                  r"\(listed ([0-9a-f]+), longest list ([0-9a-f]+)\)$", serial, re.M)
    lines = [t.group(0) if t else "zero orphan test: the line MISSING",
             r.group(0) if r else "zero: the reap line MISSING"]
    if t is not None and "(VOID" in t.group(0):
        return "VOID", lines
    if m is None or r is None:
        return "FAILED", lines
    n = ZERO_ORPHAN_VICTIMS
    got = [int(x, 16) for x in m.groups() + r.groups()]
    ok = got == [n] * 8
    lines.append("zero orphan test: victims, homed, pending and queued, reaped; waiters reaped, given back, listed, "
                 "longest list %s (want %d each): %s" % (got, n, "ok" if ok else "FAILED"))
    return ("ok" if ok else "FAILED"), lines


def zero_check_check(serial):
    """ZERO_CHECK=1: the check's line, every word zero, and no PANIC; with --zero-check-neg, the check's PANIC; with
    --zero-neg write_past_cur, the tail check's PANIC."""
    line = re.search(r"^zero check: new blocks' groups ([0-9a-f]+), new runs ([0-9a-f]+), block tails ([0-9a-f]+) "
                     r"\(([0-9a-f]+) bytes\), every word zero$", serial, re.M)
    panic = re.search(r"PANIC[^\n]*" + re.escape(ZERO_CHECK_PANIC), serial)
    if ZERO_NEG == "write_past_cur":
        tail = re.search(r"PANIC[^\n]*" + re.escape(ZERO_TAIL_PANIC), serial)
        return tail is not None, [tail.group(0) if tail else "zero check: no tail PANIC (the knob was not caught)"]
    if ZERO_CHECK_NEG:
        return panic is not None, [panic.group(0) if panic else "zero check: no PANIC (the knob was not caught)"]
    # C12's per-CPU count against the report's recount from the heap: equal on every CPU (no FAILED suffix).
    rec = re.search(r"^zero check: in service ([0-9a-f]+) = recount ([0-9a-f]+)$", serial, re.M)
    ok = line is not None and rec is not None and rec.group(1) == rec.group(2) and panic is None
    return ok, [line.group(0) if line else "zero check: the line MISSING",
                rec.group(0) if rec else "zero check: the recount line MISSING or FAILED"]


# The windows of thread memory (stub/windows_x64.h): the unit's thread's
# TCB at kTcbPrefix (256) bytes into a slot of the slot window (lower half), its stack and
# the stack pool in the stack window (upper half).
# The unit window (stub/windows_x64.h): the unit is mapped from its base.
UNIT_WINDOW_LINE = r"^raw unit mapped at a0000000000 - ([0-9a-f]+) \(unit window\)$"
UNIT_WINDOW_END = 0xA0000000000 + (1 << 33)
RELOAD_LINES = (r"^reload test: loading the unit again\n"
                r"raw unit refused: one unit window; a unit is loaded already$")
SLOT_WINDOW = (0xA8000000000, 0xA8000000000 + (1 << 39))
SLOT_STRIDE = 1 << 14
TCB_PREFIX = 256
# The stack pool's window (stub/windows_x64.h, kPoolWindowBase): whole PML4 entries from 257, as many
# as its boot line says (windows N), at most 254 (the stack window after it keeps at least one).
POOL_WINDOW_BASE = 0xFFFF808000000000
POOL_WINDOWS_MAX = 254
# What the unit must do: its output (a regex over the joined payloads of its
# out frames, matched whole) and its terminal frame (kind, value). Set by
# --unit-out / --unit-exit, or by a wrapper (Scc/Test/virtio/run_qemu.py).
# The default is the default unit's (runtime/efi/units/lvb/hello, the collection diagnostic): its four lines, exit 0.
UNIT = {"out": rb"Hello, world\nhello: checking\nhello: live set ok\nhello: workers joined 2\n", "end": ("exit", 0)}
# The print-only unit (runtime/efi/units/lvb/hellomin, Scc/Test/hello1.w): one line, exit 0; frame self-tests use it.
HELLO1_UNIT = {"out": rb"Hello, world\n", "end": ("exit", 0)}

# The serial frames (stub/debug.h, "Serial frames").
FRAME_START, FRAME_END = 0xF5, 0xF6
# 6 "utrap": a CPU exception the unit's own instruction raised (runtime_x64.cc, UnitTrap): the unit ends through
# HaltUnit (the end reports, the bump line), where a kernel trap (5) halts with none.
FRAME_KINDS = {1: "out", 2: "exit", 3: "abort", 4: "fault", 5: "trap", 6: "utrap"}
TERMINAL = ("exit", "abort", "fault", "trap", "utrap")
# A terminal frame's payload length, by kind (stub/debug.h, SerialFrameKind).
TERMINAL_BYTES = {"exit": 8, "abort": 16, "fault": 16, "trap": 32, "utrap": 32}
# An abort's refusal causes (stub/stack_x64.h, AbortCause; runtime_x64.cc, AbortCauseName): the cause line's
# name -> frame word 1. "+wait" (kCauseAfterWait, 0x80) marks the allocation wait's final refusal.
ABORT_CAUSES = {
    "none": 0,
    "heap.count": 0x201, "heap.region_4g": 0x202, "heap.budget": 0x203, "heap.no_group": 0x204,
    "heap.no_run": 0x205, "heap.rescan_capped": 0x206, "heap.dom_short": 0x207, "heap.dom_group": 0x208,
    "heap.dom_retries": 0x209, "heap.l_too_big": 0x20a,
    "stack.cap": 0x301, "stack.pool_window": 0x302, "stack.pool_table": 0x303, "stack.pool_pages": 0x304,
    "stack.window_full": 0x305, "stack.t2_pages": 0x306, "stack.dom_short": 0x308,
    "stack.no_mem_test": 0x309, "stack.no_pool": 0x30a, "stack.dom_retries": 0x30b, "stack.res_table": 0x30c,
    "threads.slot_window": 0x501, "threads.slot_tables": 0x502, "threads.slot_pages": 0x503,
    "threads.dom_short": 0x504, "threads.reserve_cap_test": 0x505, "threads.spawn_check": 0x506,
    "threads.dom_retries": 0x507,
}
ABORT_AFTER_WAIT = 0x80


def abort_cause_id(name):
    """--unit-end abort:K:CAUSE's CAUSE (a name, with an optional "+wait") as frame word 1; None if unknown."""
    base, plus, rest = name.partition("+")
    if base not in ABORT_CAUSES or (plus and rest != "wait"):
        return None
    return ABORT_CAUSES[base] | (ABORT_AFTER_WAIT if plus else 0)


def abort_cause_line(c):
    """The cause line after the abort's code line (runtime_x64.cc, AbortOnKernelStack), as a regex: any cause
    when c is None, else exactly c's id (hex) and name."""
    if c is None:
        return r"\nscc_rt_abort: cause [0-9a-f]+ [a-z0-9_.]+(?:\+wait)?: [^\n]*"
    name = next(n for n, v in ABORT_CAUSES.items() if v == c & ~ABORT_AFTER_WAIT)
    return r"\nscc_rt_abort: cause %x %s: [^\n]*" % (c, re.escape(name + ("+wait" if c & ABORT_AFTER_WAIT else "")))


# The kernel's line after a terminal frame, by kind, as a regex of its value (and, for an abort, its cause:
# UNIT["cause"], None for any).
TERMINAL_LINE = {"exit": lambda v, c=None: r"scc_rt_exit_process: status %x" % v,
                 "abort": lambda v, c=None: r"scc_rt_abort: code %x: [^\n]*" % v + abort_cause_line(c),
                 "fault": lambda v, c=None: r"scc_rt_fault: slot %x from [0-9a-f]+: [^\n]*" % v,
                 "trap": lambda v, c=None: r"cpu exception: vector %x error [0-9a-f]+ rip [0-9a-f]+ "
                                           r"cr2 [0-9a-f]+(?:\ncpu exception: in an interrupt handler "
                                           r"\(IST 1\); it interrupted rip [0-9a-f]+)?"
                                           r"(?:\ncpu exception: the address is [^\n]*)?" % v,
                 "utrap": lambda v, c=None: r"scc_rt_trap: vector %x error [0-9a-f]+ rip [0-9a-f]+ cr2 [0-9a-f]+ "
                                            r"rsp [0-9a-f]+ \((?:thread|line handler|other)\): the unit's instruction "
                                            r"raised a CPU exception(?:\nscc_rt_trap: the address is [^\n]*)?" % v}
# The bump's use at the unit's end (x64_mmu.cc, BumpReport): HaltUnit's last line (runtime_x64.cc).
# The judge's pattern for it and the early exit's mark (end_mark) are this one text.
BUMP_LINE = r"bump: block [0-9a-f]+-[0-9a-f]+, used [0-9a-f]+ pages, left [0-9a-f]+ pages"


# --drive / --drive-never: the image DRIVE_POLICY=always / never build.sh x64
# builds (thread_x64.cc "The drive"): its "drive: ..." lines follow the
# thread counts at the unit's end; with --drive-min-stops N the stops counted
# there must be at least N, and no drive may reach a switch (switch ends 0).
# --drive-no-end: THREAD_NEG=drive_no_end's image (-noend), where a routine
# entry does not end a drive: the switch at a park must end it (switch ends
# above 0), and the run passes otherwise.
# Every always image has the call-target line ("drive: call-target arms A,
# stops S, guard drops G, not-e8 X, refused F"; thread_x64.cc): S at most the
# drive's stops. --drive-ct-check: also X and F are 0. --drive-ct-noguard:
# THREAD_NEG=drive_ct_noguard's image (-ctnoguard), the guard's negative
# control; its run must PANIC in DriveStop (judged by its runner).
# --drive-lookup-refused: THREAD_NEG=drive_lookup_refused's image (-lkrefused), the
# lookup refusal's negative control; its run must PANIC in DriveStops (judged by its runner).
# --drive-ct-guard: DRIVE_CT_GUARD_TEST=1's image (-ctguard, after the negative
# controls' suffix): "drive: ct guard ..." lines after the call-target line
# (judged by its runner against the unit's symbols).
# --drive-in-cycle: DRIVE_POLICY=in-cycle's image (-drivecycle). Every image's
# second line counts the safe-point saves (a unit thread saved anywhere else
# PANICs). --drive-min-mid, --drive-no-mid and --drive-sp-lie are removed
# with the mid-block dispatch (an argument error).
# --drive-step, --drive-min-steps, --drive-tf-leak, --drive-probe,
# --drive-min-handoffs and --drive-min-both are removed with DRIVE_STEP (an
# argument error).
# --sched-drive: SCHED_DRIVE=1's image (-sched; with --drive): two more drive
# lines. The #DB's causes: every breakpoint #DB a stop, no single-step #DB but
# one that came with a breakpoint, every spawned child's entry a safe point,
# at least --drive-min-ms-ret N stops at morestack's ret label (default 0);
# RF may be set there (a block that loops to itself). Then the slices, the
# blocks the drive went on from (at least --sched-min-blocks N, default 1) and
# the watchdog's checks. --sched-no-redrive names
# THREAD_NEG=drive_no_redrive's image (-noredrive), which must trip the
# watchdog ("SCHED_DRIVE watchdog"), so the run fails. --sched-wd-kspin names
# SCHED_WD_KSPIN=1's image (-wdkspin): the watchdog's marks in kernel code must
# be skipped (the sched line's kernel skips at least 1). --sched-wd-kspin2: the
# same for SCHED_WD_KSPIN=2's image (-wdkspin2), whose spin waits for 8 spawns.
SCHED_DRIVE = False
SCHED_MIN_BLOCKS = 1
SCHED_NO_REDRIVE = False
SCHED_WD_KSPIN = 0
# --drive-timing (with --drive, --drive-never or --drive-in-cycle): DRIVE_TIMING=1's image (-dtime, after the
# drive's suffixes; stub/drive_timing_x64.cc): fifteen "dtime: ..." part lines follow the drive's, then the
# no-call-target callee lines. Checked: no sample
# out of order and none without its interrupt's time; the drive totals count every stop on every recorded CPU
# (all CPUs, when no more than 8); with never, no drive part; with
# always, at least one stop; the unit's time ("dtime: unit ticks T (first switch to report)") is not 0; each
# timed stop is in exactly one of run-to-stop ct0 / ct and of drive total ct0 / ct.
DRIVE_TIMING = False
# --dtime-min-wakes N: at least N timer-sourced wakes measured (a wake-to-run row; an image with PARK_TEST_TICKS).
DTIME_MIN_WAKES = 0
# --dtime-line: DTIME_LINE=1's image (-dline, after -dtime; build.sh): the wake comes through a test line's
# handler; one more line, "dtime: line kicks K, handler runs H, line runs R", with H == R and K - H in {0, 1}
# (the kick in flight at the end), and the wakes measured no more than the handler runs.
DTIME_LINE = False
# --dtime-line-neg (with --dtime-line): DTIME_LINE_NEG=no_mark's image (-dlineneg1): no wake is measured, so a
# row with --dtime-min-wakes must FAIL.
DTIME_LINE_NEG = False
# --dtime-nicwake: DTIME_NICWAKE=1's image (-dnic, after -dline's place; build.sh): the wake comes from the unit's
# NIC line (drive_timing_x64.cc DtNicDispatch); one more line, "dtime: nic dispatches N, marked M, already A, not
# blocked B, no unpark U, off home H, cross handler wakes X", with M + A + B + U + H == N, H == 0, X == 0 (every
# NIC dispatch on the driver's home; no handler unpark across CPUs) and the wakes measured == M (each marked
# dispatch is one wake). --dtime-nicwake-neg (with --dtime-nicwake): DTIME_NICWAKE_NEG=no_mark's image (-dnicneg1):
# the dispatches are classed but no wake is marked (wakes 0), so a row with --dtime-min-wakes must FAIL.
DTIME_NICWAKE = False
DTIME_NICWAKE_NEG = False
# --dtime-split (with --drive-timing): DTIME_SPLIT=1's image (-dsplit, after -dline; build.sh), a diagnostic one:
# eleven more parts (DTIME_SPLIT_PARTS) and "KRAKEN DTIME SPLIT SUMMARY: ..." after the dtime lines. Checked: the
# shallow and deep totals add up to drive total and immediate total, the run-to-stop split to the stops and its
# re-driven part to the re-driven count, the stop re-checks to every stop on every CPU (when all are recorded),
# and with always or in-cycle a decision lookup and a control at least; with always, untimed 0 (a lookup with
# no site). --dtime-split-neg (with
# --dtime-split): DTIME_SPLIT_NEG=no_site's image (-dsplitneg1): a re-drive's lookup goes untimed, so an always
# row must FAIL.
DTIME_SPLIT = False
DTIME_SPLIT_NEG = False
# --dtime-depth (with --drive-timing): DTIME_DEPTH=1's image (-ddepth): "dtime: depth frames: ...", "dtime: depth
# bytes: ...", "dtime: depth walks W, at 4096 frames or more C, at the walk's cap H" and "KRAKEN DTIME DEPTH
# SUMMARY: ...". Checked: both parts count W, H <= C <= W, and with always or in-cycle W > 0.
DTIME_DEPTH = False
# --dtime-redrive (with --drive-timing): DTIME_REDRIVE=1's image (-dredrive, after -ddepth): "dtime: redrive first
# stops: ...", "dtime: redrive kinds ...", "dtime: chain lengths ...", one "dtime: cpu N: ..." per recorded CPU and
# "dtime: redrive self-check ..." and "dtime: freq ...". Checked: the first stops' drives are the timed stops plus the re-drive saves, their re-driven are
# the re-driven stops plus the saves, the chain bins sum to the re-driven, the kinds sum to every CPU's re-drives, the
# CPU lines sum to the totals, and on a unit with symbols ("fn yes") the self-check (every byte of the three
# functions looked up as a pc) finds some call's return address; --dtime-redrive-threads: also some thread cold and
# some warm (a thread alone on its CPU takes no interrupt and stays "other", so only rows that share a CPU, e.g.
# dtime_q at --smp 1, ask it);
# --dtime-redrive-min-callret N: at least N stops (first or re-drive) are a call's return address (dtime_q at
# --smp 1 has them: its cold threads share the CPU and are driven). --dtime-redrive-neg (with --dtime-redrive):
# DTIME_REDRIVE_NEG=no_kind's image (-dredriveneg1): every stop counts as a block entry, so the row must FAIL.
DTIME_REDRIVE = False
DTIME_REDRIVE_NEG = False
DTIME_REDRIVE_MIN_CALLRET = 0
DTIME_REDRIVE_THREADS = False
# --dtime-place (with --dtime-redrive): DTIME_PLACE=1's image (-dplace): "dtime: place spawns S, cpu 1 A, cpu 2 B,
# cpu 3 C" with A + B + C = S, A = S // 2, and CPU 1's line has no warm thread and CPU 2's and 3's no cold one.
DTIME_PLACE = False
# --dtime-cause (with --drive-timing): DTIME_CAUSE=1's image (-dcause, after -dredrive's suffixes): "dtime: drive
# total <cause>: ..." and "dtime: re-drive-save total <cause>: ..." for queue, forced and other, one "dtime: cause
# cpu N: ..." per recorded CPU and "dtime: cause: queue Q, forced F, other O". Checked: Q + F + O are the drives,
# each cause's totals' n sum to the drive and re-drive-save totals' n, its re-driven are at most its completions, and
# the CPU lines sum to the totals; --dtime-cause-min-forced N: F >= N. --dtime-cause-neg (with --dtime-cause):
# DTIME_CAUSE_NEG=no_forced's image (-dcauseneg1): every drive counts as queue, so a row asking a forced minimum
# must FAIL.
DTIME_CAUSE = False
DTIME_CAUSE_NEG = False
DTIME_CAUSE_MIN_FORCED = 0
# --dtime-wake: DTIME_WAKE=1's image (-dwake, after -dsplit): one more part, "dtime: wake interrupts: ...", whose
# count is the wakes run, and "dtime: wake switch at once S of tests T, main driver yes|no, weight W, request Q,
# marks M" with S <= T <= the wakes. --dtime-driver: DTIME_DRIVER=1's (-ddriver instead of -dwake): the same, and
# main a driver, marked once. --dtime-driver-neg (with --dtime-driver): DTIME_DRIVER_NEG=no_mark's image
# (-ddriverneg1): main is not marked, so the row must FAIL (its "marks 1" counts the hook's run, mark skipped).
DTIME_WAKE = False
DTIME_DRIVER = False
DTIME_DRIVER_NEG = False
# --drive-timing always reads the drive share's lines (drive_timing_x64.cc DtShareReport): per recorded CPU
# "dtime: share cpu C: ...", "dtime: share check cpu C: ..." and "dtime: share counts cpu C: ...". Checked
# (dtime_share_check): SC1 the CPU's reached-stop parts sum to its drive totals; SC2 totals = counted+excluded;
# SC3 I + K <= R and the live interrupt ends = n_i + n_k + ended in continue; SC4 the CPUs' stops = their drive
# stops (every CPU recorded); SC5 the CPUs' drive
# total sums = the merged line's n x mean, within n; SC6 drive <= run on a judged CPU. --dtime-share-neg NAME (with
# --drive-timing): SHARE_NEG=NAME's image (-dshareneg1 for double, after -ddriverneg1), so the check must FAIL;
# double with "ended in continue 0" on every CPU did not exercise its path: VOID. no_mid and mid_stale are removed
# with the mid-block dispatch (an argument error).
DTIME_SHARE_NEG = None
DTIME_SHARE_NEGS = {"double": 1}
# --slice-us N: SLICE_US=N's image (-slice<N>, before -dtime; build.sh), N one of 50 100 200 250 500.
SLICE_US = 1000
DTIME_PARTS = ("drive entry-lookup", "drive arm", "drive run-to-stop", "drive stop-switch", "drive total",
               "immediate total", "routine-end total", "re-drive-save total",
               "wake via drive", "wake immediate", "wake other",
               "run-to-stop ct0", "run-to-stop ct", "drive total ct0", "drive total ct")
DTIME_SPLIT_PARTS = ("lookup decision", "lookup stop re-check", "lookup save re-check", "lookup re-drive",
                     "lookup pc-only control", "drive total shallow", "drive total deep", "immediate shallow",
                     "immediate deep", "run-to-stop 0 re-drives", "run-to-stop re-driven")


def dtime_recorded(serial):
    """The recorded CPUs of DRIVE_TIMING's head line (0 without it)."""
    head = re.search(r"^dtime: cpus [0-9a-f]+ \(recorded ([0-9a-f]+)\)", serial, re.M)
    return int(head.group(1), 16) if head else 0


def dtime_redrive_check(serial, cpus, rec, c):
    """--dtime-redrive: DTIME_REDRIVE's lines against DRIVE_TIMING's counts c. (ok, lines)."""
    h = r"([0-9a-f]+)"
    first = re.search(r"^dtime: redrive first stops: drives %s \(call-ret %s, ms-ret %s, block %s\), re-driven %s "
                      r"\(call-ret %s, ms-ret %s, block %s\), re-drive saves %s, fn (yes|none)(, neg no_kind)?$"
                      % ((h,) * 9), serial, re.M)
    kinds = re.search(r"^dtime: redrive kinds \(call-ret/ms-ret/block/none\): coldSum %s, warmIn %s, work %s, "
                      r"other %s; re-drives on every CPU %s$" % ((r"%s/%s/%s/%s" % ((h,) * 4),) * 4 + (h,)),
                      serial, re.M)
    chain = re.search(r"^dtime: chain lengths: 1 %s, 2 %s, 3 %s, 4-7 %s, 8-15 %s, 16\+ %s; re-drives in them %s$"
                      % ((h,) * 7), serial, re.M)
    per = re.findall(r"^dtime: cpu %s: threads cold %s, warm %s, other %s, over %s; drives %s, re-driven %s, "
                     r"re-drives %s; (?:aperf %s, mperf %s|aperf no)$" % ((h,) * 10), serial, re.M)
    selfc = re.search(r"^dtime: redrive self-check: pcs %s, call-ret %s, ms-ret %s, block %s, none %s$" % ((h,) * 5),
                      serial, re.M)
    freq = re.search(r"^dtime: freq aperf (yes|no), (?:smi delta [0-9a-f]+|smi no), skipped hooks %s$" % h,
                     serial, re.M)
    if not DTIME_REDRIVE:
        none = first is None and kinds is None and chain is None and not per and freq is None and selfc is None
        return none, [] if none else ["dtime redrive: lines in an image without DTIME_REDRIVE"]
    if first is None or kinds is None or chain is None or freq is None or selfc is None or len(per) != rec:
        return False, ["dtime redrive: lines missing"]
    f = [int(first.group(k), 16) for k in range(1, 10)]
    k = [int(kinds.group(i), 16) for i in range(1, 18)]
    ch = [int(chain.group(i), 16) for i in range(1, 8)]
    pc = [[int(x, 16) if x else 0 for x in row] for row in per]
    drives, redriven = f[0], f[4]
    ok = drives == f[1] + f[2] + f[3] and redriven == f[5] + f[6] + f[7] and redriven <= drives
    ok = ok and drives == c[1] + c[4] and redriven == c[6] + c[4] and f[8] == c[4]
    ok = ok and sum(ch[:6]) == redriven and ch[6] >= redriven
    ok = ok and [r[0] for r in pc] == list(range(rec))
    ok = ok and sum(r[5] for r in pc) == drives and sum(r[6] for r in pc) == redriven and sum(r[7] for r in pc) == ch[6]
    ok = ok and int(freq.group(2), 16) == 0
    if rec == cpus:
        ok = ok and sum(k[:16]) == k[16]
    call_ret = f[1] + sum(k[4 * i] for i in range(4))
    cold, warm = sum(r[1] for r in pc), sum(r[2] for r in pc)
    sck = [int(selfc.group(i), 16) for i in range(1, 6)]
    ok = ok and sck[0] == sum(sck[1:])
    if first.group(10) == "yes":
        ok = ok and sck[0] > 0 and sck[1] > 0
    if DTIME_REDRIVE_THREADS:
        ok = ok and cold > 0 and warm > 0
    place = re.search(r"^dtime: place spawns %s, cpu 1 %s, cpu 2 %s, cpu 3 %s$" % ((h,) * 4), serial, re.M)
    if DTIME_PLACE:
        pl = [int(place.group(i), 16) for i in range(1, 5)] if place else [0, -1, 0, 0]
        ok = (ok and place is not None and pl[0] > 0 and pl[1] + pl[2] + pl[3] == pl[0] and pl[1] == pl[0] // 2 and
              len(pc) >= 4 and pc[1][2] == 0 and pc[2][1] == 0 and pc[3][1] == 0)
    else:
        ok = ok and place is None
    ok = ok and call_ret >= DTIME_REDRIVE_MIN_CALLRET
    return ok, ["dtime redrive: drives %d, re-driven %d, call-ret stops %d, threads cold %d warm %d, self-check pcs %d "
                "call-ret %d, fn %s%s" % (drives, redriven, call_ret, cold, warm, sck[0], sck[1], first.group(10),
                                          "" if ok else " WRONG")]


def dtime_cause_check(serial, rec, c, parts):
    """--dtime-cause: DTIME_CAUSE's lines against DRIVE_TIMING's counts c and parts. (ok, lines)."""
    h = r"([0-9a-f]+)"
    causes = ("queue", "forced", "other")
    tot = {}
    for s in ("drive total", "re-drive-save total"):
        for k in causes:
            m = re.search(r"^dtime: %s %s: n %s, least %s, mean %s, median %s, p99\.9 %s, worst %s$"
                          % (s, k, h, h, h, h, h, h), serial, re.M)
            if m:
                tot[(s, k)] = [int(m.group(i), 16) for i in range(1, 7)]
    per = re.findall(r"^dtime: cause cpu %s: queue drives %s re-driven %s, forced drives %s re-driven %s, "
                     r"other drives %s re-driven %s$" % ((h,) * 7), serial, re.M)
    allc = re.search(r"^dtime: cause: queue %s, forced %s, other %s(, neg no_forced)?$" % ((h,) * 3), serial, re.M)
    if not DTIME_CAUSE:
        none = not tot and not per and allc is None
        return none, [] if none else ["dtime cause: lines in an image without DTIME_CAUSE"]
    if len(tot) != 6 or len(per) != rec or allc is None:
        return False, ["dtime cause: lines missing"]
    q, f, o = (int(allc.group(i), 16) for i in range(1, 4))
    pc = [[int(x, 16) for x in row] for row in per]
    ok = q + f + o == c[0] and (allc.group(4) is not None) == DTIME_CAUSE_NEG
    ok = ok and [r[0] for r in pc] == list(range(rec))
    ok = ok and [sum(r[1 + 2 * k] for r in pc) for k in range(3)] == [q, f, o]
    ok = ok and sum(tot[("drive total", k)][0] for k in causes) == parts["drive total"][0]
    ok = ok and sum(tot[("re-drive-save total", k)][0] for k in causes) == parts["re-drive-save total"][0]
    for i, k in enumerate(causes):
        done = tot[("drive total", k)][0] + tot[("re-drive-save total", k)][0]
        ok = ok and done <= [q, f, o][i] and sum(r[2 + 2 * i] for r in pc) <= done
    for (n, least, mean, med, p999, worst) in tot.values():
        ok = ok and (n == 0 or least <= med <= p999 <= worst and least <= mean <= worst)
    ok = ok and f >= DTIME_CAUSE_MIN_FORCED
    lines = ["dtime cause: queue %d, forced %d, other %d (forced floor %d)%s%s" % (
        q, f, o, DTIME_CAUSE_MIN_FORCED, ", neg no_forced" if allc.group(4) else "", "" if ok else " WRONG")]
    lines += ["dtime cause cpu %d: queue %d/%d, forced %d/%d, other %d/%d (drives/re-driven)" % tuple(r) for r in pc]
    lines += ["dtime: %s %s: n %d median %d p99.9 %d worst %d ticks" % (s, k, v[0], v[3], v[4], v[5])
              for (s, k), v in tot.items() if v[0]]
    return ok, lines


def dtime_share_check(serial, cpus, rec, parts):
    """--drive-timing: the drive share's lines (B6), SC1-SC6. (ok, lines)."""
    h = r"([0-9a-f]+)"
    share = re.findall(r"^dtime: share cpu %s: run %s, drive %s; decision\+arm %s \(n %s\), stop-switch %s \(n %s\), "
                       r"re-drive end %s \(n %s\), routine-end tail %s \(n %s\), "
                       r"re-drive irqs %s \(n %s\), stale re-drive fires %s \(n %s\), continue %s \(n %s\), "
                       r"sample run %s, superseded \(n %s\); judged ([01])$" % ((h,) * 19), serial, re.M)
    check = re.findall(r"^dtime: share check cpu %s: totals %s, counted\+excluded %s, interrupts in runs %s$"
                       % ((h,) * 4), serial, re.M)
    counts = re.findall(r"^dtime: share counts cpu %s: parts sum %s, drive total sum %s, stops %s, order bad %s, "
                        r"drive stops %s, live interrupt ends %s, ended in continue %s, other closes %s, "
                        r"unordered %s$" % ((h,) * 10), serial, re.M)
    sh = [[int(x, 16) for x in r] for r in share]
    ck = [[int(x, 16) for x in r] for r in check]
    ct = [[int(x, 16) for x in r] for r in counts]
    if [r[0] for r in sh] != list(range(rec)) or [r[0] for r in ck] != list(range(rec)) or \
            [r[0] for r in ct] != list(range(rec)):
        return False, ["dtime share: lines missing (%d/%d/%d of %d CPUs)" % (len(sh), len(ck), len(ct), rec)]
    ok, lines, sc = True, [], {k: True for k in ("SC1", "SC2", "SC3", "SC4", "SC5", "SC6")}
    for r, k, t in zip(sh, ck, ct):
        cpu, d1, n = r[0], r[1], r[2]
        a, s_, q, y, i, st, kk = (r[3 + 2 * j] for j in range(7))
        ni, nk = r[12], r[16]
        run = r[17]
        sc["SC1"] = sc["SC1"] and t[1] == t[2]
        sc["SC2"] = sc["SC2"] and k[1] == k[2] and k[2] == a + s_ + q + y + run and k[3] == i + kk
        sc["SC3"] = sc["SC3"] and i + kk <= run and t[6] == ni + nk + t[7]
        sc["SC6"] = sc["SC6"] and (r[19] == 0 or n <= d1)
        ok = ok and n == a + s_ + q + y + i + st + kk
        lines.append("dtime share cpu %d: drive %d of run %d ticks (%s), judged %d; A %d S %d Q %d Y %d I %d "
                     "I_st %d K %d R %d; unordered %d" % (
                         cpu, n, d1, "%.4f%%" % (100.0 * n / d1) if d1 else "-", r[19], a, s_, q, y, i, st, kk, run,
                         t[9]))
    if rec == cpus:
        sc["SC4"] = sc["SC4"] and sum(t[3] for t in ct) == sum(t[5] for t in ct)
    dt = parts.get("drive total")
    tot = sum(t[2] for t in ct)
    # The merged line merges the recorded CPUs' histograms (drive_timing_x64.cc DtReport): mean truncated, within n.
    sc["SC5"] = dt is not None and dt[0] * dt[2] <= tot <= dt[0] * dt[2] + dt[0]
    ok = ok and all(sc.values())
    neg = DTIME_SHARE_NEG
    if neg == "double" and all(t[7] == 0 for t in ct):
        lines.append("dtime share: neg double VOID (ended in continue 0 on every CPU; re-run)")
    lines.insert(0, "dtime share: %s%s%s" % (" ".join("%s %s" % (k, "ok" if v else "FAIL") for k, v in sc.items()),
                                              ", neg " + neg if neg else "", "" if ok else " WRONG"))
    return ok, lines


def dtime_check(serial):
    """--drive-timing: the probes' lines. (ok, lines)."""
    head = re.search(r"^dtime: cpus ([0-9a-f]+) \(recorded ([0-9a-f]+)\), ticks per second ([0-9a-f]+), "
                     r"skipped hooks ([0-9a-f]+)$", serial, re.M)
    parts = {}
    names = (DTIME_PARTS + (DTIME_SPLIT_PARTS if DTIME_SPLIT else ()) + (("wake interrupts",) if DTIME_WAKE else ()) +
             (("depth frames", "depth bytes") if DTIME_DEPTH else ()))
    for name in names:
        m = re.search(r"^dtime: %s: n ([0-9a-f]+), least ([0-9a-f]+), mean ([0-9a-f]+), median ([0-9a-f]+), "
                      r"p99\.9 ([0-9a-f]+), worst ([0-9a-f]+)$" % re.escape(name), serial, re.M)
        if m:
            parts[name] = [int(m.group(k), 16) for k in range(1, 7)]
    cnt = re.search(r"^dtime: drives ([0-9a-f]+), stops ([0-9a-f]+), immediate ([0-9a-f]+), routine ends ([0-9a-f]+), "
                    r"re-drive saves ([0-9a-f]+), trampolines ([0-9a-f]+), re-driven ([0-9a-f]+), abandoned ([0-9a-f]+), "
                    r"other switches ([0-9a-f]+), order bad ([0-9a-f]+), no t0 ([0-9a-f]+), "
                    r"decisions in a cycle ([0-9a-f]+)$", serial, re.M)
    every = re.search(r"^dtime: drive stops on every CPU ([0-9a-f]+)$", serial, re.M)
    wake = re.search(r"^dtime: timer wakes ([0-9a-f]+), not blocked ([0-9a-f]+), in a cycle ([0-9a-f]+), "
                     r"run off the boot CPU ([0-9a-f]+), pending at the end ([0-9a-f]+)$", serial, re.M)
    unit = re.search(r"^dtime: unit ticks ([0-9a-f]+) \(first switch to report\)$", serial, re.M)
    if head is None or cnt is None or every is None or wake is None or unit is None or len(parts) != len(names):
        return False, ["dtime: lines missing (%d of %d parts)" % (len(parts), len(names))]
    cpus, rec = int(head.group(1), 16), int(head.group(2), 16)
    c = [int(cnt.group(k), 16) for k in range(1, 13)]
    stops, order_bad, no_t0 = c[1], c[9], c[10]
    stops_all = int(every.group(1), 16)

    ok = order_bad == 0 and no_t0 == 0 and int(unit.group(1), 16) > 0
    ok = ok and parts["drive total"][0] == stops and all(parts[p][0] == stops for p in DTIME_PARTS[:4])
    ok = ok and parts["immediate total"][0] == c[2] and parts["routine-end total"][0] == c[3]
    ok = ok and parts["re-drive-save total"][0] == c[4]
    # The call-target split (thread_x64.cc): every timed stop in exactly one of each pair.
    ok = ok and parts["run-to-stop ct0"][0] + parts["run-to-stop ct"][0] == stops
    ok = ok and parts["drive total ct0"][0] + parts["drive total ct"][0] == stops
    # Its callee lines end in one "stops past the callee table" line (drive_timing_x64.cc DtReport).
    past = re.findall(r"^dtime: no call-target stop, stops past the callee table [0-9a-f]+$", serial, re.M)
    ok = ok and len(past) == 1
    for name, (n, least, mean, med, p999, worst) in parts.items():
        ok = ok and (n == 0 or least <= med <= p999 <= worst and least <= mean <= worst)
    if rec == cpus:
        ok = ok and stops == stops_all
    # The drive: lines sum every CPU's counts (thread_x64.cc DriveReport, CpuSum), as this line does: equal.
    dl = re.search(DRIVE_LINE, serial, re.M)
    if dl is None or int(dl.group(2), 16) != int(every.group(1), 16):
        return False, ["dtime: the drive: lines' stops are not every CPU's (%s)" % (every.group(0),)]
    wakes, off_cpu, pending = int(wake.group(1), 16), int(wake.group(4), 16), int(wake.group(5), 16)
    woke = sum(parts[p][0] for p in ("wake via drive", "wake immediate", "wake other"))
    ok = ok and woke + off_cpu + pending == wakes and off_cpu == 0 and (DTIME_MIN_WAKES == 0 or woke >= DTIME_MIN_WAKES)
    lk = re.search(r"^dtime: line kicks ([0-9a-f]+), handler runs ([0-9a-f]+), line runs ([0-9a-f]+)$", serial, re.M)
    if DTIME_LINE:
        kicks, hruns, lruns = (int(lk.group(k), 16) for k in (1, 2, 3)) if lk else (0, 0, 0)
        taken = re.search(r"^irq: dtime line, vector [0-9a-f]+: interrupts taken ([0-9a-f]+), pending at exit 0$",
                          serial, re.M)
        ok = (ok and lk is not None and hruns == lruns and kicks - hruns in (0, 1) and wakes <= hruns and
              taken is not None and int(taken.group(1), 16) == lruns)
    else:
        ok = ok and lk is None
    nic = re.search(r"^dtime: nic dispatches ([0-9a-f]+), marked ([0-9a-f]+), already ([0-9a-f]+), not blocked "
                    r"([0-9a-f]+), no unpark ([0-9a-f]+), off home ([0-9a-f]+), cross handler wakes ([0-9a-f]+)$",
                    serial, re.M)
    if DTIME_NICWAKE:
        nv = [int(nic.group(k), 16) for k in range(1, 8)] if nic else [0, 0, 0, 0, 0, 1, 1]
        ok = (ok and nic is not None and sum(nv[1:6]) == nv[0] and nv[5] == 0 and nv[6] == 0 and
              wakes == (0 if DTIME_NICWAKE_NEG else nv[1]))
    else:
        ok = ok and nic is None
    summ = re.search(r"^KRAKEN DTIME SPLIT SUMMARY: lookup p99\.9 decision ([0-9a-f]+) / stop ([0-9a-f]+) / "
                     r"save ([0-9a-f]+) / control ([0-9a-f]+) \(hex ticks\), untimed ([0-9a-f]+)$", serial, re.M)
    if DTIME_SPLIT:
        n = {k: parts[k][0] for k in DTIME_SPLIT_PARTS}
        ok = (ok and summ is not None and n["drive total shallow"] + n["drive total deep"] == stops and
              n["immediate shallow"] + n["immediate deep"] == c[2] and
              n["run-to-stop 0 re-drives"] + n["run-to-stop re-driven"] == stops and
              n["run-to-stop re-driven"] == c[6])
        if rec == cpus:
            ok = ok and n["lookup stop re-check"] == int(every.group(1), 16)
        if DRIVE in ("always", "in-cycle"):
            ok = ok and n["lookup decision"] > 0 and n["lookup pc-only control"] > 0
        if DRIVE == "always":
            ok = ok and summ is not None and int(summ.group(5), 16) == 0
    else:
        ok = ok and summ is None
    dw = re.search(r"^dtime: depth walks ([0-9a-f]+), at 4096 frames or more ([0-9a-f]+), at the walk's cap "
                   r"([0-9a-f]+)$", serial, re.M)
    ds = re.search(r"^KRAKEN DTIME DEPTH SUMMARY: frames p99\.9 ([0-9a-f]+), at-cap share ([0-9a-f]+)/([0-9a-f]+)$",
                   serial, re.M)
    if DTIME_DEPTH:
        w = int(dw.group(1), 16) if dw else -1
        ok = (ok and dw is not None and ds is not None and parts["depth frames"][0] == w and
              parts["depth bytes"][0] == w and int(dw.group(3), 16) <= int(dw.group(2), 16) <= w and
              int(ds.group(2), 16) == int(dw.group(2), 16) and int(ds.group(3), 16) == w)
        if DRIVE in ("always", "in-cycle"):
            ok = ok and w > 0
    else:
        ok = ok and dw is None and ds is None
    rd_ok, rd_lines = dtime_redrive_check(serial, cpus, rec, c)
    ok = ok and rd_ok
    dc_ok, dc_lines = dtime_cause_check(serial, rec, c, parts)
    ok = ok and dc_ok
    rd_lines = rd_lines + dc_lines
    sh_ok, sh_lines = dtime_share_check(serial, cpus, rec, parts)
    ok = ok and sh_ok
    rd_lines = rd_lines + sh_lines
    ws = re.search(r"^dtime: wake switch at once ([0-9a-f]+) of tests ([0-9a-f]+), main driver (yes|no), "
                   r"weight ([0-9a-f]+), request ([0-9a-f]+), marks ([0-9a-f]+)$", serial, re.M)
    if DTIME_WAKE:
        ok = (ok and ws is not None and parts["wake interrupts"][0] == woke and
              int(ws.group(1), 16) <= int(ws.group(2), 16) <= wakes)
        if DTIME_DRIVER:
            ok = ok and ws is not None and ws.group(3) == "yes" and int(ws.group(6), 16) == 1
        else:
            ok = ok and ws is not None and ws.group(3) == "no" and int(ws.group(6), 16) == 0
    else:
        ok = ok and ws is None
    if DRIVE == "never":
        ok = ok and c[0] == 0 and stops == 0 and c[2] > 0
    elif DRIVE == "always":
        ok = ok and stops > 0
    lines = ["dtime: cpus %d recorded %d, stops %d (every CPU %d), immediate %d, order bad %d, no t0 %d, "
             "timer wakes %d (run %d, floor %d): %s" % (cpus, rec, stops, stops_all, c[2], order_bad, no_t0,
                                                       wakes, woke, DTIME_MIN_WAKES, "ok" if ok else "WRONG")]
    lines += ["dtime: %s: n %d least %d median %d p99.9 %d worst %d ticks" % (k, v[0], v[1], v[3], v[4], v[5])
              for k, v in parts.items() if v[0]]
    if ws is not None:
        lines += ["dtime: wake switch at once %d of tests %d, main driver %s, weight %d, request %d, marks %d"
                  % (int(ws.group(1), 16), int(ws.group(2), 16), ws.group(3), int(ws.group(4), 16),
                     int(ws.group(5), 16), int(ws.group(6), 16))]
    lines += rd_lines
    if nic is not None:
        lines += [nic.group(0)]
    if summ is not None:
        lines += [summ.group(0)]
    if dw is not None:
        lines += [dw.group(0)] + ([ds.group(0)] if ds is not None else [])
    return ok, lines
DRIVE_LINE5 = (r"^drive: sched slices ([0-9a-f]+), blocks ([0-9a-f]+), interrupt-end starts ([0-9a-f]+), "
               r"dispatch arms ([0-9a-f]+), return arms ([0-9a-f]+), nothing to arm ([0-9a-f]+), watchdog checks ([0-9a-f]+), "
               r"kernel skips ([0-9a-f]+)$")
DRIVE_MIN_MS_RET = 0
DRIVE_LINE4 = (r"^drive: #DB single-step ([0-9a-f]+), breakpoint ([0-9a-f]+), both ([0-9a-f]+), stale bits ([0-9a-f]+); "
               r"children at a safe point ([0-9a-f]+) \(not ([0-9a-f]+)\), ms_ret stops ([0-9a-f]+), RF ([0-9a-f]+)$")
DRIVE = None
DRIVE_MIN_STOPS = 0
DRIVE_NO_END = False
DRIVE_CT_CHECK = False
DRIVE_CT_NOGUARD = False
DRIVE_LOOKUP_REFUSED = False
DRIVE_CT_GUARD = False
DRIVE_CT_LINE = (r"^drive: call-target arms ([0-9a-f]+), stops ([0-9a-f]+), guard drops ([0-9a-f]+), not-e8 ([0-9a-f]+), "
                 r"refused ([0-9a-f]+)$")
DRIVE_LINE2 = (r"^drive: safe-point saves ([0-9a-f]+), "
               r"off-cycle preemptions ([0-9a-f]+), cycle windows ([0-9a-f]+), re-drive relinks ([0-9a-f]+)$")
DRIVE_LINE = (r"^drive: starts ([0-9a-f]+), stops ([0-9a-f]+), re-drives ([0-9a-f]+) \(at a safe point ([0-9a-f]+)\), routine ends ([0-9a-f]+), "
              r"at a safe point ([0-9a-f]+), trampoline ([0-9a-f]+), refused ([0-9a-f]+), no save area ([0-9a-f]+), switch ends ([0-9a-f]+)$")


# --phase: the PHASE_HS=1 PHASE_SELFTEST=1 image (-phase-phasetest, before -trapist1; build.sh; with --drive): the flipping thread
# beside the unit and the "phase:" lines after the drive's. Complete: running threads resolved (stub/phase_x64.h). Checked: at
# least --phase-min-flips N flips (default 1), flips <= rounds ended <= generation <= flips + 1 (one flip's round may be
# in flight at the unit's end), some thread flipped at its dispatch, some acknowledgement taken in a round, every CPU at
# or past the last ended round's generation, no flip lost; the running line: armed == checkpointed + mid-block + exited
# + pending, pending <= CPUs, complete generation == the last ended round's, armed >= --phase-min-armed N (default 0;
# 0 for a one-thread unit or -smp 1, where no unit thread runs at a flip). --phase-min-residue is removed with the
# residue line (an argument error). A fifth line names the queued-thread mode: --phase-eager
# (the PHASE_QUEUED=eager image, -pheager) wants "queued eager" with some thread checkpointed asleep, otherwise "queued
# lazy". --phase-neg NAME (-phaseneg-NAME): the negative control, which must FAIL with its own PANIC (and the run
# FAILs); o3_midblock goes with --drive-never, the in-cycle controls (PHASE_NEG_IN_CYCLE_ONLY) with --drive-in-cycle,
# ack_skip and no_ack with --drive only (PHASE_NEG_ALWAYS_ONLY), the others with either.
PHASE = False
PHASE_NEG = None
PHASE_MIN_FLIPS = 1
# --phase-flips N / --phase-flip-us N: the PHASE_FLIPS / PHASE_FLIP_US image (-phfN / -phusN; defaults 64 and 1000).
PHASE_FLIPS = 64
PHASE_FLIP_US = 1000
# --phase-flipper-cpu N: the PHASE_FLIPPER_CPU=N image (-phfcpuN; build.sh): the flipper queued on CPU N. PASS also
# needs "phase: flipper on CPU N" with every flip made on N (mask 1 << N) and the unit's end on another CPU. There
# the phase lines' "some thread flipped at its dispatch" may read 0: a running thread resolved instead counts.
PHASE_FLIPPER_CPU = 0
PHASE_FLIPPER_LINE = r"^phase: flipper on CPU ([0-9a-f]+), flips made on CPUs mask ([0-9a-f]+), the unit's end on CPU ([0-9a-f]+)$"


def phase_report_rows():
    """PhaseReport's lines in order, for the after-banner pattern. Under --phase-flipper-cpu the placement line
    comes first (PhaseFlipperReport, before the flips line); without it that line is refused."""
    return ((r"phase: flipper on CPU [^\n]*\s+" if PHASE_FLIPPER_CPU else "") +
            r"phase: flips [^\n]*\s+phase: threads [^\n]*\s+phase: rounds [^\n]*\s+phase: running [^\n]*\s+"
            r"phase: queued [^\n]*\s+" +
            (r"phase: shapes: [^\n]*\s+" if DRIVE == "in-cycle" else "") +
            (r"phase: rf: [^\n]*\s+" if PHASE_RF else "") +
            (r"cpu mask: idle checks [0-9a-f]+, flipper checks [0-9a-f]+; idle by site: [^\n]*\s+"
             if CPU_MASK_PROBE else "") +
            (r"phase: armed running threads left undriven [^\n]*\s+" if PHASE_C3A else "") +
            r"phase: progress bound [^\n]*\s+" + (r"phase: spin test [^\n]*\s+" if PHASE_SPIN else ""))


def phase_flipper_check(serial):
    """--phase-flipper-cpu N: the placement line. (ok, lines)."""
    m = re.search(PHASE_FLIPPER_LINE, serial, re.M)
    if m is None:
        return False, ["phase: the flipper's placement line is missing"]
    cpu, mask, end = (int(m.group(k), 16) for k in (1, 2, 3))
    ok = cpu == PHASE_FLIPPER_CPU and mask == 1 << cpu and end != cpu
    return ok, [m.group(0) + ("" if ok else " (wanted CPU %d alone, the end elsewhere)" % PHASE_FLIPPER_CPU)]
# --phase-eager: the PHASE_QUEUED=eager image (-pheager).
PHASE_EAGER = False
# --phase-scale: the PHASE_SCALE=1 image (-phscale; the handshake's timings under load, stub/phase_scale_x64.cc). PASS also needs its lines:
# every flip timed (as many as the rounds ended, or one more), each histogram's counts summing to its line's count, and
# at least one thread flip timed. The numbers are printed for the row, never judged.
PHASE_SCALE = False
PHASE_SCALE_LINE1 = (r"^phase scale: flips timed ([0-9a-f]+), length max ([0-9a-f]+) sum ([0-9a-f]+), round max ([0-9a-f]+) "
                     r"sum ([0-9a-f]+), wait max ([0-9a-f]+) sum ([0-9a-f]+) \(TSC ticks, publish to complete\)$")
PHASE_SCALE_HIST = r"^phase scale: %s log2((?: [0-9a-f]+:[0-9a-f]+)*)$"
PHASE_SCALE_LINE2 = (r"^phase scale: round function runs ([0-9a-f]+), ticks sum ([0-9a-f]+) max ([0-9a-f]+), queue members "
                     r"at a run, most on one CPU ([0-9a-f]+)$")
PHASE_SCALE_LINE3 = (r"^phase scale: thread flips timed at dispatch ([0-9a-f]+), at a switch-out ([0-9a-f]+), eager ([0-9a-f]+), "
                     r"stale ([0-9a-f]+), skew ([0-9a-f]+), longest delay ([0-9a-f]+), longest behind ([0-9a-f]+), "
                     r"behind stale ([0-9a-f]+) \(TSC ticks, publish to flip\)$")
PHASE_SCALE_LINE4 = r"^phase scale: TSC ticks per second ([0-9a-f]+), first publish ([0-9a-f]+), last complete ([0-9a-f]+), report ([0-9a-f]+) \(TSC\)$"


def phase_scale_check(serial):
    """--phase-scale: the six lines. (ok, lines)."""
    m1, m2, m3, m4 = (re.search(PHASE_SCALE_LINE1, serial, re.M), re.search(PHASE_SCALE_LINE2, serial, re.M),
                      re.search(PHASE_SCALE_LINE3, serial, re.M), re.search(PHASE_SCALE_LINE4, serial, re.M))
    hl, hd = re.search(PHASE_SCALE_HIST % "length", serial, re.M), re.search(PHASE_SCALE_HIST % "delay", serial, re.M)
    r3 = re.search(PHASE_LINE3, serial, re.M)
    if None in (m1, m2, m3, m4, hl, hd, r3):
        return False, ["phase scale: a line is missing"]
    def hsum(m):
        return sum(int(p.split(":")[1], 16) for p in m.group(1).split())
    timed, runs = int(m1.group(1), 16), int(m2.group(1), 16)
    disp, sw, eager = (int(m3.group(k), 16) for k in (1, 2, 3))
    rounds = int(r3.group(1), 16)
    # The unit's end may stop the flipper (interrupts on) between its count, its histogram and rounds; the threads'
    # flips are each counted with interrupts masked, so their histogram is exact.
    ok = (rounds <= timed <= rounds + 1 and timed - 1 <= hsum(hl) <= timed and hsum(hd) == disp + sw + eager and
          disp + sw + eager > 0 and runs >= rounds)
    return ok, [m1.group(0), hl.group(0), m2.group(0), m3.group(0), hd.group(0), m4.group(0)]
PHASE_NEG_PANIC = {"no_lazy": "phase: a thread dispatched with a generation older than the target",
                "ack_skip": "phase: a thread dispatched with a generation newer than its CPU's",
                "frontier_open": "phase: an unflipped thread dispatched while its frontier is open",
                "o3_midblock": "phase: a thread switched out in the middle of a block on the lazy path",
                "no_ack": "phase: a CPU in the scheduler did not acknowledge the round's generation",
                "eager_skip": "phase: a queued thread at a safe point was not checkpointed asleep",
                "eager_miss": "phase: the queue walk missed a queued thread",
                "skip_running": "phase: a running thread switched out behind a complete generation",
                "no_resolve": "phase: a running thread was not resolved within the wait's bound",
                "no_wait": "phase: a flip completed while a running thread was pending",
                "two_flippers": "phase: a second thread flips (gPhaseGen has one writer)",
                "arm_skip": "phase: a CPU's residue was not driven to a stop within the wait's bound",
                "residue_ack_early": "phase: a thread switched out in the middle of a block on the lazy path",
                "residue_skip": "phase: a running thread switched out behind a complete generation",
                "handoff_mid": "phase: a thread switched out mid-block below the target handed to another CPU",
                "late_ack_skip": "phase: a CPU's residue was not driven to a stop within the wait's bound",
                "round_ack_skip": "phase: a CPU in the scheduler did not acknowledge the round's generation",
                "pending_target": "phase: a thread switched out in the middle of a block on the lazy path",
                "c3a_skip": "phase: a thread switched out in the middle of a block on the lazy path",
                "dispatch_ack": "phase: a thread switched out in the middle of a block on the lazy path",
                "dispatch_ack_trip": "phase: a thread switched out in the middle of a block on the lazy path",
                "residue_starve": "phase: a CPU's residue was not driven to a stop within the wait's bound",
                "arm_no_switch": "phase: a running thread was not resolved within the wait's bound"}
PHASE_NEG_IN_CYCLE_ONLY = ("arm_skip", "residue_ack_early", "residue_skip", "handoff_mid", "late_ack_skip",
                           "round_ack_skip", "pending_target", "c3a_skip", "dispatch_ack", "dispatch_ack_trip",
                           "residue_starve")
# The dispatch_ack controls (fix (A), stub/phase_x64.h) only: the FIRST PANIC must be the control's (dispatch_ack_trip: one
# of the self-test's checks of (A), or the lazy path's); after it, only the flipper's bound on the residue may follow (the
# PANICking CPU never acknowledges). Every other control still wants all its PANICs to be its own.
PHASE_NEG_FIRST_ONLY = {"dispatch_ack": ("phase: a thread switched out in the middle of a block on the lazy path",),
                        "dispatch_ack_trip": ("phase: a round found its CPU acknowledged at or past its generation (a dispatch outran it)",
                                              "phase: a round found residue on a CPU not pending",
                                              "phase: a CPU acknowledged a generation with a queued thread mid-block below it",
                                              "phase: a thread switched out mid-block below its CPU's acknowledgement",
                                              "phase: a thread switched out in the middle of a block on the lazy path")}
PHASE_NEG_FOLLOW = "phase: a CPU's residue was not driven to a stop within the wait's bound"
# --phase-round-delay-us N: the PHASE_ROUND_DELAY_US image (-phrdN; in-cycle). --phase-shapes: an in-cycle image's
# "phase: shapes:" line (fix (A)) must show no outrun round (nor one left pending) and no lazy-path PANIC (V1 or pending,
# each counting only the lazy path's mid-block PANIC, by whether its CPU was pending) with at least one
# window (a dispatch, on a CPU whose round had not landed, of a unit thread below the generation; mid-block and at a
# safe point are counted apart, and the packet sums the mid-block ones over its rows).
# With a dispatch_ack control the lines before its PANIC (the shapes, the lazy path's CPU, target and outrun) are shown.
PHASE_ROUND_DELAY_US = 0
PHASE_SHAPES = False
PHASE_LINE_SHAPES = (r"^phase: shapes: windows mid-block ([0-9a-f]+), at a safe point ([0-9a-f]+), rounds outrun ([0-9a-f]+), "
                     r"lazy-path V1 ([0-9a-f]+), lazy-path pending ([0-9a-f]+), outrun then pending ([0-9a-f]+)$")
# Not with --drive-in-cycle: ack_skip and no_ack skip the acknowledgement in the round's always path, which the
# in-cycle round does not take (round_ack_skip and pending_target are their in-cycle controls).
PHASE_NEG_ALWAYS_ONLY = ("ack_skip", "no_ack")
# --phase-c3a: the PHASE_C3A_TEST=1 image (-phc3a; with --drive-in-cycle): its line counts the armed running threads the
# drive declined (at least 1), and the running line's mid-block count is at least --phase-min-mid N (default 1 there).
# Not at --smp 1: no unit thread is running on another CPU at a flip, so there is nothing to decline.
PHASE_C3A = False
PHASE_MIN_MID = 0
PHASE_LINE_C3A = r"^phase: armed running threads left undriven \(test\) ([0-9a-f]+)$"
# The progress bound's line (every self-test image; stub/phase_x64.cc, PhaseProgressReport): shown; judged only in
# that the weight assert saw kernel threads (the flipper is one: kernel > 0).
PHASE_LINE_PROGRESS = (r"^phase: progress bound k ([0-9a-f]+), slice ticks ([0-9a-f]+), largest progress per mille of "
                       r"its budget ([0-9a-f]+), checked dispatches: unit ([0-9a-f]+), kernel ([0-9a-f]+), "
                       r"driver ([0-9a-f]+)$")
# --phase-spin: the PHASE_SPIN_TEST=1 image (-phspin): park's entry spun once, a second, on a CPU other than the
# flipper's, armed during it, with its progress below the armed budget (no PANIC: the rest of --phase as usual).
PHASE_SPIN = False
PHASE_LINE_SPIN = (r"^phase: spin test CPU ([0-9a-f]+), flipper's CPU ([0-9a-f]+), spun ticks ([0-9a-f]+) of ticks per "
                   r"second ([0-9a-f]+), armed during it ([0-9a-f]+), largest progress per mille of the armed budget "
                   r"([0-9a-f]+)$")
# --phase-rf: the PHASE_RESIDUE_FIRST=1 image (-phrf; with --drive-in-cycle); --phase-rf-frac N (-phrff<N>, default 8),
# --phase-rf-burst-us N (-phrfb<N>; default 0: PHASE_FLIP_US) and --phase-rf-neg NAME (-phrfneg-<NAME>, a mutant) pick
# its variant. Its "phase: rf:" line must show at least --phase-rf-min-picks N out-of-turn picks (default 1) and,
# without a mutant, a window excess over the burst no more than the most overrun (E <= eps_obs,
# the fairness bound's fine judgement); a mutant's verdict is its row's: the line is only parsed and shown.
PHASE_RF = False
PHASE_RF_FRAC = 8
PHASE_RF_BURST_US = 0
PHASE_RF_NEG = ""
PHASE_RF_MIN_PICKS = 1
PHASE_LINE_RF = (r"^phase: rf: picks ([0-9a-f]+), refused ([0-9a-f]+), budget hits ([0-9a-f]+), wake cuts ([0-9a-f]+), "
                 r"forced ([0-9a-f]+), out-of-turn ticks ([0-9a-f]+), burst ([0-9a-f]+), rate 1/([0-9a-f]+), "
                 r"most debt ([0-9a-f]+), window excess over the burst ([0-9a-f]+), most overrun ([0-9a-f]+), "
                 r"bound eps ([0-9a-f]+), most runs in a pending period ([0-9a-f]+), longest list ([0-9a-f]+), "
                 r"D max ([0-9a-f]+), D mean ([0-9a-f]+), listed ([0-9a-f]+), relisted ([0-9a-f]+)$")
PHASE_MIN_ARMED = 0
PHASE_LINE1 = (r"^phase: flips ([0-9a-f]+) of ([0-9a-f]+), generation ([0-9a-f]+), CPUs at it ([0-9a-f]+) of ([0-9a-f]+) "
            r"\(complete: running threads resolved\)$")
PHASE_LINE_RUN = (r"^phase: running armed ([0-9a-f]+), checkpointed at a stop ([0-9a-f]+), at a yield or park ([0-9a-f]+), "
                  r"mid-block ([0-9a-f]+), exited ([0-9a-f]+), pending ([0-9a-f]+), complete generation ([0-9a-f]+), "
                  r"longest wait ticks ([0-9a-f]+)$")
PHASE_LINE2 = r"^phase: threads flipped at dispatch ([0-9a-f]+), CPU acknowledgements at dispatch ([0-9a-f]+), lost flips ([0-9a-f]+)$"
PHASE_LINE3 = (r"^phase: rounds ended ([0-9a-f]+), acknowledgements in a round ([0-9a-f]+), CPUs at or past the last ended "
               r"round's generation ([0-9a-f]+) of ([0-9a-f]+)$")
PHASE_LINE4_EAGER = (r"^phase: queued eager: walked ([0-9a-f]+), checkpointed asleep ([0-9a-f]+), at the generation "
                     r"already ([0-9a-f]+), mid-block skipped ([0-9a-f]+), open frontier skipped ([0-9a-f]+), "
                     r"longest walk ticks ([0-9a-f]+)$")
PHASE_LINE4_LAZY = r"^phase: queued lazy: flipped at their dispatch$"
# --phase-colours (with --phase, --colours and --heal-drill): the PHASE_COLOURS=1 image (-phcol), the colour drill
# (stub/phase_colour_x64.cc). PASS also needs its two lines: as many colour flips as phase-word cycles, the cycle still
# open with the last flip's colour (bit 46 at flips mod 4 = 3, else bit 44 + (flips - flips / 4) mod 2), every mutator done, and at least one slow path per flip (at
# least 1 with no flip). --phase-colours-neg NAME (-phcolneg-NAME), or --heal-neg-fs with --phase-colours (-healneg2): a
# negative control, never PASS; it failed as required when the serial has its line.
PHASE_COLOURS = False
PHASE_COLOURS_NEG = ""
PHASE_COLOURS_NEG_LINE = {"colour_end": "heal: no cycle published",
                          "no_mask_flip": "phase colours: a thread dispatched with a mask other than its generation's",
                          "narrow_range": "heal: slot outside the heap",
                          "fs_colour": "phase colours: a heal took a colour other than the phase's",
                          "skip_running": "gcverify: c4 FAIL: a running thread behind its CPU",
                          "ack_late": "phase colours: c4: a dispatch more than one flip behind the phase",
                          "mask_gen": "phase colours: c4: a thread's colour is not its generation's"}
PHASE_COLOURS_LINE1 = r"^phase colours: colour flips ([0-9a-f]+), phase cycle ([0-9a-f]+), good colour ([0-9a-f]+), open ([0-9a-f]+)$"
PHASE_COLOURS_LINE2 = (r"^phase colours: mutators ([0-9a-f]+), done ([0-9a-f]+), loads ([0-9a-f]+), slow paths ([0-9a-f]+), "
                       r"objects ([0-9a-f]+), CPUs ([0-9a-f]+)$")


def phase_colours_check(serial):
    """--phase-colours: the two lines, or a negative control's line. (ok, lines); a negative control is never ok."""
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    neg = PHASE_COLOURS_NEG or ("fs_colour" if HEAL_NEG_RAW == 2 else "")
    if neg:
        want = PHASE_COLOURS_NEG_LINE[neg]
        hit = [l for l in serial.splitlines() if want in l]
        return False, ["phase colours negative control %s: %s" % (neg, "failed as required" if hit else "NOT as required")] + (hit or panics)[:2]
    m1, m2 = re.search(PHASE_COLOURS_LINE1, serial, re.M), re.search(PHASE_COLOURS_LINE2, serial, re.M)
    if m1 is None or m2 is None:
        return False, ["phase colours: no flips line or mutators line"] + panics[:2]
    flips, cycle, good, opened = (int(m1.group(k), 16) for k in range(1, 5))
    muts, done, loads, slow, objs, cpus = (int(m2.group(k), 16) for k in range(1, 7))
    ok = (not panics and flips == cycle and opened == 1 and good == 1 << (44 + (2 if flips % 4 == 3 else (flips - flips // 4) % 2)) and done == muts and
          slow >= max(flips, 1) and loads >= slow and objs >= muts)
    return ok, [m1.group(0), m2.group(0)] + panics[:2]


def dead_branch_check(serial, row):
    """--dead-branch ROW: (verdict, lines), verdict "MET", "NOT MET (why)" or "VOID (why)". Counts are as printed:
    the marker's and the audit's hex, the oracle's decimal."""
    ex = re.findall(r"^scc_rt_exit_process: status ([0-9a-f]+)$", serial, re.M)
    mk = re.findall(r"^marker dom: start [^\n]*; frame pairs live ([0-9a-f]+) dead scoped ([0-9a-f]+) dead ([0-9a-f]+),",
                    serial, re.M)
    orc = re.findall(r"^gcverify:   allthreads: [^\n]*frame pairs live (\d+) dead scoped (\d+) dead (\d+)", serial, re.M)
    au = re.findall(r"^reclaim: audit: audits ([0-9a-f]+) .*?objects [0-9a-f]+ \(in candidate groups ([0-9a-f]+);"
                    r".*?pair-target groups compared ([0-9a-f]+),", serial, re.M)
    strict = re.findall(r"^reclaim: audit: generation [0-9a-f]+, unmarked in a candidate group: strict ([0-9a-f]+),",
                        serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    errors = len(re.findall(r"ERROR", serial))
    exit_ = ex[-1] if ex else None
    m = tuple(int(x, 16) for x in mk[-1]) if mk else None  # live, dead scoped, dead
    o = tuple(int(x) for x in orc[-1]) if orc else None
    a = tuple(int(x, 16) for x in au[-1]) if au else None  # audits, candidate groups, pair-target groups compared
    lines = ["dead branch %s: exit %s; marker frame pairs live/scoped/dead %s; oracle %s; audit A/C/N %s; "
             "strict audit lines %s; ERROR %d" % (row, exit_, m, o, a, strict, errors)] + panics[:2]
    clean = exit_ == "3" and not panics and errors == 0
    if row in ("NL1", "NL2"):
        audit = [p for p in panics if p.endswith(": " + AUDIT_PANIC)]
        if audit and any(int(x, 16) >= 1 for x in strict) and len(audit) == len(panics):
            return "MET", lines
        if any("oracle disagreeing" in p for p in panics):
            return "VOID (the veto PANIC)", lines
        if panics:
            return "NOT MET (a PANIC other than the strict audit's)", lines
        if exit_ is None:
            return "VOID (no end)", lines
        if a is None or min(a) == 0:
            return "VOID (A, C or N is 0)", lines
        return "NOT MET (an audit compared the node's group and did not flag it)", lines
    if row in ("KL0", "KL0s"):
        if exit_ == "8":
            return "NOT MET (exit 8: L's word changed)", lines
        ok = clean and a is not None and min(a) >= 1
        return ("MET" if ok else "NOT MET (exit 3, 0 PANIC, 0 ERROR and A, C, N >= 1 wanted)"), lines
    if m is None or o is None:
        return "NOT MET (no marker or oracle frame-pair line)", lines
    if row == "K1":
        ok = clean and m[1] == 0 and m[2] >= 1 and o[2] >= 1
        return ("MET" if ok else "NOT MET (exit 3, marker dead scoped 0 and dead >= 1, oracle dead >= 1 wanted)"), lines
    if row == "K2":
        ok = clean and m[1] >= 1 and m[2] == 0 and o[1] >= 1 and o[2] == 0
        return ("MET" if ok else "NOT MET (exit 3, marker and oracle dead scoped >= 1 and dead 0 wanted)"), lines
    # "N3": the marker skips the dead test (its dead 0) while the oracle counts dead pairs.
    if o[2] == 0:
        return "VOID (oracle dead 0)", lines
    return ("MET" if m[2] == 0 else "NOT MET (marker dead %d)" % m[2]), lines


def gc_driver_check(serial):
    """--gc-driver-product: the end label and the driver line (gc_driver_x64.cc, GcDriverLine), each exactly once, the
    label right before the line, and the identities; under --gc-driver-neg-refuse the control's PANIC instead (ok on
    exactly one PANIC, the driver's refusal, judged by panic_row_check: with the thread line, and no end line).
    (ok, lines)."""
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    if GC_DRIVER_NEG == "refuse":
        exact, panics = panic_row_check(serial, r"^thread: TCB [0-9a-f]+, stack ", DRIVER_REFUSE_PANIC, [],
                                        r"^(driver: raises pace |scc_rt_exit_process: |scc_rt_abort: )")
        shape = exact and len(panics) == 1
        return shape, ["driver negative control refuse: %s" % ("failed as required" if shape else "NOT as required")] + panics[:2]
    lines = re.findall(DRIVER_LINE, serial, re.M)
    labels = re.findall(DRIVER_LABEL, serial, re.M)
    m1 = re.search(PHASE_LINE1, serial, re.M)
    if len(lines) != 1 or len(labels) != 1 or m1 is None:
        return False, ["driver: %d driver lines, %d end labels, phase flips line %s (wanted one each)" %
                       (len(lines), len(labels), "present" if m1 else "MISSING")] + panics[:2]
    pace, heap, dom, frame, coal, pend, taken, held, cyc, remote = (int(x, 16) for x in lines[0][:10])
    label = "driver: " + labels[0]
    adjacent = re.search(r"^" + re.escape(label) + r"\ndriver: raises ", serial, re.M) is not None
    flips, of_k = int(m1.group(1), 16), int(m1.group(2), 16)
    aborted = re.search(r"^scc_rt_abort: code ", serial, re.M) is not None
    want_label = ("driver: no ack (abort path)" if aborted else
                  "driver: no ack (end masked)" if GC_DRIVER_END_MASKED else "driver: ack")
    ok = (not panics and adjacent and label == want_label and cyc == taken + held and taken + coal + pend == pace + heap + dom + frame and
          remote <= taken + pend and of_k == cyc and (flips == cyc if label == "driver: ack" else flips in (cyc - 1, cyc)))
    want = ("one label (%s) right before the line, cycles = taken + held, taken + coalesced + pending = raises, wakes remote <= "
            "taken + pending, of K = cycles, flips %s" % (want_label, "= cycles" if want_label == "driver: ack" else "cycles or one fewer"))
    if GC_DRIVER_REMOTE_WAKES:
        ok = ok and remote >= 1
        want += ", wakes remote >= 1"
    if GC_DRIVER_NEG == "no_pace":
        mw = re.search(r"^wait: waits ([0-9a-f]+) ", serial, re.M)
        ok = ok and pace == 0 and heap >= 1 and mw is not None and int(mw.group(1), 16) >= 1
        want += ", raises pace 0, heap >= 1, waits >= 1"
    return ok, [label, "driver: raises pace %d, heap %d, domain %d, frame %d; coalesced %d, pending %d, taken %d, held %d, cycles %d, "
                "wakes remote %d; phase flips %d of %d" % (pace, heap, dom, frame, coal, pend, taken, held, cyc, remote, flips, of_k),
                want + ": " + ("ok" if ok else "FAILED")]


def phase_check(serial):
    """--phase: the two lines, or with --phase-neg the control's PANIC. (ok, lines); a negative control is never ok."""
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    if PHASE_NEG:
        want = PHASE_NEG_PANIC[PHASE_NEG]
        if PHASE_NEG in PHASE_NEG_FIRST_ONLY:
            firsts = PHASE_NEG_FIRST_ONLY[PHASE_NEG]
            shape = (len(panics) >= 1 and any(panics[0].endswith(": " + w) for w in firsts) and
                     all(p.endswith(": " + PHASE_NEG_FOLLOW) for p in panics[1:]))
            lazy = re.findall(r"^phase: (?:shapes at the lazy path: |lazy path )[^\n]*", serial, re.M)
            return False, (["phase negative control %s: %s" % (PHASE_NEG, "failed as required" if shape else "NOT as required")] +
                           panics[:2] + lazy[:2])
        shape = len(panics) >= 1 and all(p.endswith(": " + want) for p in panics)
        return False, ["phase negative control %s: %s" % (PHASE_NEG, "failed as required" if shape else "NOT as required")] + panics[:2]
    m1, m2, m3 = (re.search(PHASE_LINE1, serial, re.M), re.search(PHASE_LINE2, serial, re.M),
                  re.search(PHASE_LINE3, serial, re.M))
    if GC_DRIVER_PRODUCT and UNIT["end"][0] == "abort":
        # The abort's end prints the flips line and no other phase line (runtime_x64.cc's abort report); its
        # relation to the driver line is gc_driver_check's. A normal end's line here means the serial is not one.
        if m1 is None or m2 is not None or m3 is not None:
            return False, ["phase: abort end: wanted the flips line alone (flips %s, dispatch %s, rounds %s)" % tuple(
                "absent" if m is None else "present" for m in (m1, m2, m3))] + panics[:2]
        return not panics, [m1.group(0) + " (abort end: the flips line alone)"] + panics[:2]
    if m1 is None or m2 is None or m3 is None:
        return False, ["phase: no flips line, dispatch line or rounds line"] + panics[:2]
    flips, gen, cpus, flipped, lost = (int(m1.group(1), 16), int(m1.group(3), 16), int(m1.group(5), 16),
                                       int(m2.group(1), 16), int(m2.group(3), 16))
    rounds, racks, past, cpus3 = (int(m3.group(k), 16) for k in (1, 2, 3, 4))
    ok = (not panics and flips >= PHASE_MIN_FLIPS and flips <= rounds <= gen <= flips + 1 and (flipped > 0 or PHASE_FLIPPER_CPU != 0) and
          racks > 0 and past == cpus == cpus3 and lost == 0)
    mr = re.search(PHASE_LINE_RUN, serial, re.M)
    if mr is None:
        return False, [m1.group(0), m2.group(0), m3.group(0), "phase: no running line"] + panics[:2]
    armed, at_stop, at_call, mid, exited, pending, complete = (int(mr.group(k), 16) for k in range(1, 8))
    ok = (ok and armed == at_stop + at_call + mid + exited + pending and pending <= cpus and armed >= PHASE_MIN_ARMED and
          complete <= gen and (rounds == 0 or complete > 0) and mid >= PHASE_MIN_MID)
    if PHASE_FLIPPER_CPU and flipped == 0 and not LINE_ENV_TEST:
        # The flipper on another CPU: a one-thread unit runs through every flip and is resolved as a running
        # thread (armed), never flipped at a dispatch. Some thread must still have been brought to a flip.
        # The line env self-test runs in place of the unit as a kernel thread, which no flip brings to
        # one (line_env_selftest_x64.cc): its rows read the heal's lines instead.
        ok = ok and at_stop + at_call + mid + exited > 0
    m4 = re.search(PHASE_LINE4_EAGER if PHASE_EAGER else PHASE_LINE4_LAZY, serial, re.M)
    if m4 is None:
        return False, [m1.group(0), m2.group(0), m3.group(0), "phase: no queued line of the %s form" % (
            "eager" if PHASE_EAGER else "lazy")] + panics[:2]
    if PHASE_EAGER:
        walked, asleep, at, mid, opened = (int(m4.group(k), 16) for k in (1, 2, 3, 4, 5))
        ok = ok and asleep > 0 and walked == asleep + at + mid + opened
    extra = []
    if PHASE_C3A:
        mc = re.search(PHASE_LINE_C3A, serial, re.M)
        if mc is None:
            return False, [m1.group(0), mr.group(0), "phase: no undriven (test) line"] + panics[:2]
        ok = ok and int(mc.group(1), 16) > 0
        extra = [mc.group(0)]
    mp = re.search(PHASE_LINE_PROGRESS, serial, re.M)
    if mp is None:
        return False, [m1.group(0), mr.group(0), "phase: no progress bound line"] + panics[:2]
    ok = ok and int(mp.group(5), 16) > 0
    extra.append(mp.group(0) + " (wanted: kernel > 0)")
    if PHASE_SPIN:
        mq = re.search(PHASE_LINE_SPIN, serial, re.M)
        if mq is None:
            return False, [m1.group(0), mr.group(0), "phase: no spin test line"] + panics[:2]
        scpu, fcpu, spun, tps, sarmed, spm = (int(mq.group(k), 16) for k in range(1, 7))
        ok = ok and scpu != fcpu and spun >= tps and sarmed == 1 and spm < 1000
        extra.append(mq.group(0) + " (wanted: another CPU, spun >= a second, armed 1, below 1000 per mille)")
    if PHASE_RF:
        mf = re.search(PHASE_LINE_RF, serial, re.M)
        if mf is None:
            return False, [m1.group(0), mr.group(0), "phase: no rf line"] + panics[:2]
        picks, excess, overrun = int(mf.group(1), 16), int(mf.group(10), 16), int(mf.group(11), 16)
        if not PHASE_RF_NEG:
            ok = ok and picks >= PHASE_RF_MIN_PICKS and excess <= overrun
        extra.append(mf.group(0) + (" (mutant %s: parsed only)" % PHASE_RF_NEG if PHASE_RF_NEG else
                                    " (wanted: picks >= %d, window excess <= most overrun)" % PHASE_RF_MIN_PICKS))
    if PHASE_SHAPES:
        ms = re.search(PHASE_LINE_SHAPES, serial, re.M)
        if ms is None:
            return False, [m1.group(0), mr.group(0), "phase: no shapes line"] + panics[:2]
        win_mid, win_safe, outrun, v1, pend, outrun_pend = (int(ms.group(k), 16) for k in range(1, 7))
        ok = ok and win_mid + win_safe >= 1 and outrun == v1 == pend == outrun_pend == 0
        extra.append(ms.group(0) + " (wanted: windows >= 1, no outrun, no lazy-path V1 or pending)")
    return ok, [m1.group(0) + " (floor %d)" % PHASE_MIN_FLIPS, m2.group(0), m3.group(0),
                mr.group(0) + " (armed floor %d, mid-block floor %d)" % (PHASE_MIN_ARMED, PHASE_MIN_MID),
                m4.group(0)] + extra + panics[:2]


def drive_check(serial):
    """--drive/--drive-never: the policy line and the counts, and the stops' floor. (ok, lines)."""
    pol = re.search(r"^drive: policy (always|never|in-cycle)$", serial, re.M)
    m = re.search(DRIVE_LINE, serial, re.M)
    m2 = re.search(DRIVE_LINE2, serial, re.M)
    if (GC_DRIVER_PRODUCT and UNIT["end"][0] == "abort") or UNIT["end"][0] == "utrap":
        # The abort's end, and a unit trap's (UnitTrap goes to HaltUnit, not the exit's reports), print no drive
        # report: absent as declared, and a policy or counts line is refused.
        absent = pol is None and m is None and m2 is None
        return absent, ["drive: %s end: no drive report (%s)" % (UNIT["end"][0], "absent, as declared" if absent else
                                                                  "a line present: FAILED")]
    if pol is None or pol.group(1) != DRIVE or m is None or m2 is None:
        return False, ["drive: no policy line for %s or no counts lines" % DRIVE]
    starts, stops, switch_ends = int(m.group(1), 16), int(m.group(2), 16), int(m.group(10), 16)
    sp_saves, off_cycle, windows, relinks = (int(m2.group(k), 16) for k in range(1, 5))
    ok = (stops >= DRIVE_MIN_STOPS and (DRIVE != "never" or starts == 0) and
          (switch_ends > 0 if DRIVE_NO_END else switch_ends == 0))
    if DRIVE == "never":
        ok = ok and windows == 0
    lines = ["drive: %s (stops %d, floor %d)" % (m.group(0)[7:], stops, DRIVE_MIN_STOPS),
             "drive: %s" % (m2.group(0)[7:],)]
    ct = re.search(DRIVE_CT_LINE, serial, re.M)
    if ct is None:
        return False, lines + ["drive: no call-target line"]
    ct_arms, ct_stops, ct_not_e8, ct_refused = (int(ct.group(k), 16) for k in (1, 2, 4, 5))
    ok = ok and ct_stops <= stops and (not DRIVE_CT_CHECK or ct_not_e8 == ct_refused == 0)
    lines.append("drive: %s%s" % (ct.group(0)[7:], " (wanted: not-e8 0, refused 0)" if DRIVE_CT_CHECK else ""))
    if not SCHED_DRIVE:
        return ok, lines
    m4 = re.search(DRIVE_LINE4, serial, re.M)
    if m4 is None:
        return False, lines + ["drive: no #DB line"]
    db_bs, db_bp, db_both, db_stale, child_ok, child_bad, ms_ret_stops, rf = (int(m4.group(k), 16) for k in range(1, 9))
    m_sp = re.search(r"^threads: spawns ([0-9a-f]+),", serial, re.M)  # every spawn made the drive decision once
    ok = (ok and child_bad == 0 and child_ok + child_bad == (int(m_sp.group(1), 16) if m_sp else 0) and
          db_bp == stops and db_bs == db_both and ms_ret_stops >= DRIVE_MIN_MS_RET)
    lines += ["drive: %s (ms_ret floor %d)" % (m4.group(0)[7:], DRIVE_MIN_MS_RET)]
    m5 = re.search(DRIVE_LINE5, serial, re.M)
    if m5 is None:
        return False, lines + ["drive: no sched line"]
    blocks, skips = int(m5.group(2), 16), int(m5.group(8), 16)
    ok = ok and blocks >= SCHED_MIN_BLOCKS and (skips >= 1 or SCHED_WD_KSPIN == 0)
    return ok, lines + ["drive: %s (blocks floor %d, kernel skips floor %d)" %
                        (m5.group(0)[7:], SCHED_MIN_BLOCKS, int(SCHED_WD_KSPIN != 0))]


# --trap-ist1: the image TRAP_IST1=1 build.sh x64 builds (the exceptions on
# IST 1, a negative control).
TRAP_IST1 = False

# --board-no-dma, --board-inv-time (with --board-check): the board check image built with
# BOARD_DMA_TEST=0 (-bnodma: no DMA test screen) or BOARD_INV_TIME=1 (-binv: the four
# invalidation timing lines after RESULT). Each run checks them against the knobs.txt
# build.sh wrote into the image's directory.
BOARD_NO_DMA = False
BOARD_INV_TIME = False

# --mtrr-check, --mtrr-neg NAME, --mtrr-report: the RAM type check (see the
# docstring; build.sh MTRR_NEG, MTRR_REFUSE).
MTRR_CHECK = False
MTRR_NEG = None
MTRR_REFUSE = True
# --sidemap-neg short|norun (SIDEMAP_NEG): the -smneg1/-smneg2 image; its row is read from the serial (sidemap_x64.h).
SIDEMAP_NEG = None
MTRR_REPORT = ": would refuse (report only)"
MTRR_PANICS = {"mtrr": "mtrr ram check: RAM the stub hands out is not WB or WT on this CPU",
               "pat": "pat ram check: a leaf over RAM the stub hands out is not identity WB"}


def mtrr_check(serial):
    """The --mtrr-check/--mtrr-neg verdict. Returns (ok, lines): the check's lines as printed."""
    lines = re.findall(r"^(?:mtrr|pat) ram check: [^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*: ((?:mtrr|pat) ram check: [^\n]*)$", serial, re.M)
    hx = "[0-9a-f]+"
    ap_off = r"mtrr ram check: cpu (?!0:)%s: MTRRs disabled \(all UC\)" % hx  # an AP OVMF left at zero
    skip = r"mtrr ram check: skipped \(hypervisor\)"
    # (lines wanted as printed, the refusal wanted or None, refusals also allowed)
    if MTRR_NEG is None:
        plain, refusal, allowed = [skip, r"pat ram check: ok, %s map ranges identity-mapped WB" % hx], None, []
    elif MTRR_NEG == "force":
        plain, refusal, allowed = [r"mtrr ram check: cpu 0: ok, %s map ranges WB or WT" % hx], (
            ap_off if X64_UP > 1 else None), [ap_off]
    elif MTRR_NEG == "uc_ram":
        plain, refusal, allowed = [], r"mtrr ram check: cpu 0: map range (%s)-%s has \1-%s UC" % (hx, hx, hx), [ap_off]
    else:  # pat_ram
        plain, refusal, allowed = [skip], r"pat ram check: map range %s-%s: va %s its PAT entry is not WB" % (
            hx, hx, hx), []
    out, ok = [], True
    for w in plain:
        hit = [l for l in lines if re.match("^" + w + "$", l)]
        out.append(hit[0] if hit else "MISSING: " + w)
        ok = ok and bool(hit)
    if refusal is not None:
        if MTRR_REFUSE:
            hit = [l for l in lines if re.match("^" + refusal, l) and not l.endswith(MTRR_REPORT)]
        else:
            hit = [l for l in lines if re.match("^" + refusal + ".*" + re.escape(MTRR_REPORT) + "$", l)]
        out.append(hit[0] if hit else "MISSING: " + refusal + ("" if MTRR_REFUSE else MTRR_REPORT))
        ok = ok and bool(hit)
    if MTRR_REFUSE and refusal is not None:
        want_panic = MTRR_PANICS["pat" if MTRR_NEG == "pat_ram" else "mtrr"]
        out.append("PANIC: " + (panics[0] if panics else "MISSING (wanted %r)" % want_panic))
        ok = ok and bool(panics) and panics[0] == want_panic
    elif panics:
        out.append("NOT ALLOWED: PANIC " + panics[0])
        ok = False
    # The summary at the unit's end (ReportRamTypes, HaltUnit); a refusing image PANICs before it.
    if not (MTRR_REFUSE and refusal is not None):
        n = "%x" % X64_UP
        checked = n if MTRR_NEG in ("force", "uc_ram") else "0"
        printed = "%x" % sum(1 for l in lines if l.endswith(MTRR_REPORT))
        w = r"mtrr ram check: at the end: cpus %s/%s, mtrr checked %s, refusals %s" % (n, n, checked, printed)
        hit = [l for l in lines if re.match("^" + w + "$", l)]
        out.append(hit[0] if hit else "MISSING: " + w)
        ok = ok and bool(hit)
    pats = ([refusal] if refusal is not None else []) + allowed
    for l in lines:
        if (l.endswith(MTRR_REPORT) or "would refuse" in l) and not any(re.match("^" + w, l) for w in pats):
            out.append("NOT ALLOWED: " + l)
            ok = False
    return ok, out


def handler_trap_ok(serial):
    """For an exception inside an interrupt handler (--irq-test-pf,
    --line-test 3): TrapStub's handler line must follow the trap line. With
    the exceptions on their own IST the rip it names (the handler's
    interrupt's frame at IST 1's top) is the interrupted thread's, not the
    faulting rip; under --trap-ist1 the exception's frame overwrote it, so it
    is the faulting rip. Returns (ok, the line or what is missing)."""
    m = re.search(r"^cpu exception: vector e error [0-9a-f]+ rip ([0-9a-f]+) cr2 [0-9a-f]+\n"
                  r"(cpu exception: in an interrupt handler \(IST 1\); it interrupted rip "
                  r"([0-9a-f]+))$", serial, re.M)
    if m is None:
        return False, "handler line MISSING"
    same = m.group(1) == m.group(3)
    return same == TRAP_IST1, m.group(2) + (" (= the trap's rip: overwritten)" if same else
                                            " (not the trap's rip: whole)")


def parse_frames(data, skip=None):
    """Splits the serial bytes after the banner into the kernel's text and
    the frames. Returns (text, frames, errors): text is the bytes outside
    frames, as a string; frames a list of (kind, payload) with kind a
    FRAME_KINDS name (or "?"); errors what broke the format. A well-formed
    frame for which skip(kind, payload) holds is checked and then left out
    (it is neither a frame nor a terminal one)."""
    text, frames, errors = bytearray(), [], []
    at, seq = 0, 0
    while at < len(data):
        b = data[at]
        if b != FRAME_START:
            if b >= 0x80:
                errors.append("byte %#x outside a frame at offset %d" % (b, at))
            text.append(b)
            at += 1
            continue
        head = data[at + 1:at + 14]
        if len(head) < 13:
            errors.append("frame at offset %d cut short in its header" % at)
            break
        kind, fseq = head[0], int.from_bytes(head[1:5], "little")
        n = int.from_bytes(head[5:13], "little")
        end = at + 14 + n + 5
        if end > len(data):
            errors.append("frame at offset %d cut short (payload of %d bytes)" % (at, n))
            break
        payload = data[at + 14:at + 14 + n]
        crc = int.from_bytes(data[at + 14 + n:at + 18 + n], "little")
        if data[end - 1] != FRAME_END:
            errors.append("frame at offset %d: no end byte" % at)
        if crc != zlib.crc32(head + payload):
            errors.append("frame at offset %d: bad CRC" % at)
        if fseq != seq:
            errors.append("frame at offset %d: seq %d, expected %d" % (at, fseq, seq))
        seq = fseq + 1
        name = FRAME_KINDS.get(kind, "?")
        if name == "?":
            errors.append("frame at offset %d: unknown kind %d" % (at, kind))
        if skip is not None and skip(name, bytes(payload)):
            at = end
            continue
        if frames and frames[-1][0] in TERMINAL:
            errors.append("frame at offset %d (%s) after the terminal frame" % (at, name))
        frames.append((name, bytes(payload)))
        at = end
    return text.decode("ascii", errors="replace"), frames, errors


def frame_value(payload, i=0):
    """Word i (8 bytes, little-endian) of a payload, or None."""
    w = payload[8 * i:8 * i + 8]
    return int.from_bytes(w, "little") if len(w) == 8 else None


def end_mark(raw):
    """Whether the serial bytes show the x64 unit's end done: after the banner, well-formed frames
    whose last is the one terminal frame, of kind exit, abort or fault, and after that frame a whole
    bump line (BUMP_LINE and its newline). Every exit, abort and fault ends in HaltUnit
    (runtime_x64.cc), whose last print is that line; after it the CPU only marks itself idle on the
    screen and halts with interrupts masked, the other CPUs having acked the stop round first. A trap
    (TrapStub, stub_x64.cc) never reaches HaltUnit, a PANIC sends no frame, and a second end (a fault
    in the end) is a frame error: none of them is a mark, and such a run waits its whole --wait."""
    bi = raw.find(BANNER.encode())
    if bi < 0:
        return False
    tail = raw[bi:]
    _, frames, errors = parse_frames(tail)
    if errors or not frames or frames[-1][0] not in ("exit", "abort", "fault"):
        return False
    # parse_frames found no error, so the frames' lengths walk the bytes: the last frame's end.
    at = end = 0
    while True:
        at = tail.find(bytes([FRAME_START]), end)
        if at < 0:
            break
        end = at + 14 + int.from_bytes(tail[at + 6:at + 14], "little") + 5
    after = re.sub(rb"\r\n?", b"\n", tail[end:])
    return re.search(rb"(?:^|\n)" + BUMP_LINE.encode() + rb"\n", after) is not None


def stop_mark(raw):
    """Whether the serial bytes show a run that can print nothing more of use, other than by the unit's end
    (end_mark): "panic", a PANIC banner after the kernel's banner, followed by a whole line (Panic, debug.cc,
    keeps the serial hold for ever, so no CPU's text or frame can follow it); "trap", the last frame a trap
    frame and after it TrapStub's "cpu exception: vector" line whole (its other lines and the stop round may
    still follow: the caller waits for the serial to go quiet); else None."""
    bi = raw.find(BANNER.encode())
    if bi < 0:
        return None
    tail = raw[bi:]
    at = tail.find(b"*** *** *** PANIC *** *** *** ")
    if at >= 0 and b"\n" in tail[at:]:
        return "panic"
    _, frames, errors = parse_frames(tail)
    if errors or not frames or frames[-1][0] != "trap":
        return None
    at = end = 0
    while True:
        at = tail.find(bytes([FRAME_START]), end)
        if at < 0:
            break
        end = at + 14 + int.from_bytes(tail[at + 6:at + 14], "little") + 5
    after = re.sub(rb"\r\n?", b"\n", tail[end:])
    return "trap" if re.match(rb"cpu exception: vector [0-9a-f]+ error [0-9a-f]+ rip [0-9a-f]+ cr2 [0-9a-f]+\n",
                              after) else None


# A trap's stop waits for the serial to gain nothing for this long: TrapStub's handler and address lines, and
# the other CPUs' stop round (its ack lines, which some rows judge, can lag by seconds on a loaded TCG host).
TRAP_QUIET_S = 10.0


# Set by run(): no terminal frame had arrived when the --wait window ended, and the serial still
# grew in the 3 s after it (the guest was still running: a slow host, not a hang).
_WINDOW = {"grew": False}


def unit_check(frames, errors, unit):
    """The unit's frames against `unit` (UNIT's shape): (ok, lines)."""
    out = b"".join(p for k, p in frames if k == "out")
    ends = [(k, p) for k, p in frames if k in TERMINAL]
    kind, value = unit["end"]
    cause = unit.get("cause") if kind == "abort" else None  # --unit-end abort:K:CAUSE: frame word 1 too
    end_ok = (len(ends) == 1 and frames[-1] == ends[0] and ends[0][0] == kind and
              frame_value(ends[0][1]) == value and len(ends[0][1]) == TERMINAL_BYTES[kind] and
              (cause is None or frame_value(ends[0][1], 1) == cause))
    out_ok = re.fullmatch(unit["out"], out, re.S) is not None
    lines = ["frames: %d (%s)" % (len(frames), ", ".join(k for k, _ in frames)),
             "output: %r %s" % (out[:200], "ok" if out_ok else "!= %r" % unit["out"]),
             "end: %s %s" % (" ".join("%s %s" % (k, p.hex()) for k, p in ends) or
                             ("WINDOW (guest still running)" if _WINDOW["grew"] else "NONE"),
                             "ok" if end_ok else "!= %s %d" % (kind, value) +
                             ("" if cause is None else " cause %x" % cause))]
    lines += ["frame error: " + e for e in errors]
    return out_ok and end_ok and not errors, lines


def frame(kind, payload, seq):
    """A frame as the stub sends it (for --self-test)."""
    head = bytes([kind]) + seq.to_bytes(4, "little") + len(payload).to_bytes(8, "little")
    return (bytes([FRAME_START]) + head + payload +
            zlib.crc32(head + payload).to_bytes(4, "little") + bytes([FRAME_END]))


# The words of TrapStub's "cpu exception: vector V error E rip R cr2 C" line,
# and hex numbers: with --page-test 3 several faulting APs print it at once,
# so their words interleave and a line can break anywhere (a fragment can be
# a bare cr2 value on a line of its own).
PAGE3_EXCEPTION_FRAGMENT = re.compile(r"^(?:(?:cpu|exception:|vector|error|rip|cr2|[0-9a-f]+)[ \t]*)+$")


def page3_drop_exception_text(after):
    """The text after the banner without the faulting APs' exception lines: a
    line that starts "cpu exception: ", and a line made only of that line's
    words and hex numbers when it follows one of those (a piece of an
    interleaved one). Any other line is kept, a bare hex line included."""
    kept, in_exception = [], False
    for l in after.splitlines():
        in_exception = l.startswith("cpu exception: ") or (in_exception and bool(PAGE3_EXCEPTION_FRAGMENT.match(l)))
        if not in_exception:
            kept.append(l)
    return "\n".join(kept)


def self_test():
    """The frame reader on made-up captures: each must be accepted or
    refused as stated."""
    hello = frame(1, b"Hello, world\n", 0)
    exit0 = frame(2, (0).to_bytes(8, "little"), 1)
    forged = frame(2, (0).to_bytes(8, "little"), 0)
    good = b"BSP entry point\r\n" + hello + exit0 + b"scc_rt_exit_process: status 0\r\n"
    bad_crc = bytearray(good)
    bad_crc[good.index(b"Hello") + 1] ^= 1
    cases = [
        ("well formed", good, True),
        ("a printed exit frame is output", frame(1, forged, 0) + frame(2, bytes(8), 1), None),
        ("bad CRC", bytes(bad_crc), False),
        ("seq gap", hello + frame(2, bytes(8), 2), False),
        ("stray byte >= 0x80", b"\x9c" + hello + exit0, False),
        ("frame after the exit", frame(2, bytes(8), 0) + frame(1, b"x", 1), False),
        ("two exits", frame(2, bytes(8), 0) + frame(2, bytes(8), 1), False),
        ("no exit", hello, False),
        ("cut short", good[:len(good) // 2], False),
        ("exit 1 against 0", hello + frame(2, (1).to_bytes(8, "little"), 1), False),
        ("output differs", frame(1, b"Hello, World\n", 0) + frame(2, bytes(8), 1), False),
    ]
    ok = True
    for name, data, want in cases:
        text, frames, errors = parse_frames(data)
        if want is None:  # the forged exit stays the unit's output
            unit = {"out": re.escape(forged), "end": ("exit", 0)}
            got, _ = unit_check(frames, errors, unit)
            want = True
        else:
            got, _ = unit_check(frames, errors, HELLO1_UNIT)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # An abort frame is the code then the cause, 16 bytes (debug.h); abort:K:CAUSE compares the cause too.
    def abort(k, c, n=16):
        return frame(3, (k.to_bytes(8, "little") + c.to_bytes(8, "little"))[:n], 0)
    for name, data, unit, want in [
            ("abort with its cause", abort(3, 0x305), {"out": b"", "end": ("abort", 3)}, True),
            ("an 8-byte abort", abort(3, 0, 8), {"out": b"", "end": ("abort", 3)}, False),
            ("abort cause named", abort(3, 0x305), {"out": b"", "end": ("abort", 3), "cause": 0x305}, True),
            ("abort cause differs", abort(3, 0x301), {"out": b"", "end": ("abort", 3), "cause": 0x305}, False),
            ("abort after a wait", abort(2, 0x283), {"out": b"", "end": ("abort", 2), "cause": 0x283}, True)]:
        _, frames, errors = parse_frames(data)
        got, _ = unit_check(frames, errors, unit)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    for name, line, c, want in [
            ("cause line, any", "scc_rt_abort: cause 305 stack.window_full: the stack window is full", None, True),
            ("cause line, named", "scc_rt_abort: cause 305 stack.window_full: the stack window is full", 0x305, True),
            ("cause line, other id", "scc_rt_abort: cause 301 stack.cap: the stack would pass its cap", 0x305, False),
            ("cause line, after a wait", "scc_rt_abort: cause 283 heap.budget+wait: the heap budget refused, "
             "after a settled wait", 0x283, True),
            ("cause line missing", "", None, False)]:
        text = "scc_rt_abort: code 3: out of stack\n" + line
        got = re.fullmatch(TERMINAL_LINE["abort"](3, c), text) is not None
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # --phase-flipper-cpu: the placement line is taken in PhaseReport's sequence only with the knob, and the
    # knob's own judge refuses a serial without it.
    global PHASE_FLIPPER_CPU
    was = PHASE_FLIPPER_CPU
    place = "phase: flipper on CPU 1, flips made on CPUs mask 2, the unit's end on CPU 0\n"
    rest = ("phase: flips 3 of 3, generation 3, CPUs at it 4 of 4\nphase: threads flipped at dispatch 0\n"
            "phase: rounds ended 3\nphase: running armed 3\nphase: queued lazy\n"
            "phase: progress bound k 8\nEND")
    for name, knob, line, want in (("placement line with the knob", 1, True, True),
                                   ("no placement line with the knob", 1, False, False),
                                   ("a placement line without the knob", 0, True, False),
                                   ("no placement line, no knob", 0, False, True)):
        PHASE_FLIPPER_CPU = knob
        text = "marker clamp: lost 0\n" + (place if line else "") + rest
        got = re.search(r"marker clamp: [^\n]*\s+" + phase_report_rows() + "END$", text) is not None
        if knob:
            got = got and phase_flipper_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    PHASE_FLIPPER_CPU = was
    # The stack pool's lines, positive and NEG, in a plain and a THREAD_SELFTEST=4 image.
    pool = "stack pool: 10000000000 - 20000000000, windows 1, tier-1 classes 16 to 128 KiB, class-0 cache 8 per CPU\n"
    t4f = (", a refused table page changed nothing %s, "
           "a failed batch handed out one range and its held pages back %s")
    st = "stack pool self-test: reused range zeroed "
    for name, line, neg, t4, want in [
            ("stack: NEG, T4 line, failures 1", st + "NO" + t4f % ("yes", "yes") + ", failures 1", True, True, True),
            ("stack: NEG, T4 image without its checks", st + "NO, failures 1", True, True, False),
            ("stack: NEG, T4 table check NO", st + "NO" + t4f % ("NO", "yes") + ", failures 2", True, True, False),
            ("stack: NEG, T4 line, failures 0", st + "NO" + t4f % ("yes", "yes") + ", failures 0", True, True, False),
            ("stack: NEG, plain image", st + "NO, failures 1", True, False, True),
            ("stack: T4 line, failures 0", st + "yes" + t4f % ("yes", "yes") + ", failures 0", False, True, True),
            ("stack: T4 image without its checks", st + "yes, failures 0", False, True, False),
            ("stack: plain image", st + "yes, failures 0", False, False, True),
            ("stack: a NEG line where none is wanted", st + "NO, failures 1", False, False, False)]:
        found, t4_ok, _ = stack_pool_check(pool + line + "\n", neg, t4)
        got = found and t4_ok
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # --page-test 3: an AP's page fault inside the mapping range is left out
    # of the frames; one outside it still ends the run.
    lo, hi = 0xffff800040000000, 0xffff8000c0000000

    def in_range(kind, payload):
        return kind == "trap" and frame_value(payload, 0) == 0xE and lo <= (frame_value(payload, 3) or 0) < hi

    def trap(cr2, seq):
        return frame(5, (0xE).to_bytes(8, "little") + (2).to_bytes(8, "little") + bytes(8) +
                     cr2.to_bytes(8, "little"), seq)
    run = frame(1, b"Hello, world\n", 1) + frame(2, bytes(8), 2)
    for name, data, want in [
            ("page3: a fault in the range is left out", trap(lo + 0x1002000, 0) + run, True),
            ("page3: a fault outside the range ends the run", trap(lo - 0x1000, 0) + run, False),
            ("page3: a fault in the range after the exit", frame(1, b"Hello, world\n", 0) +
             frame(2, bytes(8), 1) + trap(lo, 2), True)]:
        _, frames, errors = parse_frames(data, skip=in_range)
        got, _ = unit_check(frames, errors, HELLO1_UNIT)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # The faulting APs' exception text is left out, also when two of them
    # interleave and a cr2 value lands on a line of its own; other lines stay.
    split = ("cpu exception: vector cpu exception: vector ee error  error 22 rip d8935d2 rip  cr2 "
             "d8935d2ffff800041200000 cr2 \nffff800040001000\nHello, world")
    for name, text, want in [
            ("page3: an interleaved exception line and its fragment are left out", split, "Hello, world"),
            ("page3: a one-line exception is left out", "cpu exception: vector e error 2 rip d8935d2 cr2 "
             "ffff800040001000\nbump: block 1-2", "bump: block 1-2"),
            ("page3: other lines stay", "pages: x\nscc_rt_exit_process: status 0", "pages: x\nscc_rt_exit_process: status 0"),
            ("page3: a hex line not after an exception stays", "pages: x\n1f\ncpu exception: vector e\nab", "pages: x\n1f")]:
        got = page3_drop_exception_text(text)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # page_test_check for the negative control refuses a run in which every
    # check passed (the lock was not taken out).
    global PAGE_TEST, THREAD_TEST
    saved, PAGE_TEST = PAGE_TEST, 3
    all_ok = "\n".join(["pages: %s: ok" % c for c in PAGE_TEST_CHECKS + PAGE_TEST_MP_CHECKS] +
                       ["pages: multi-CPU: mapping range %x - %x" % (lo, hi), "pages: self-test ok"])
    got, _ = page_test_check(all_ok)
    PAGE_TEST = saved
    print("self-test: page3: a run with every check ok is refused: %s" % ("ok" if not got else "WRONG"))
    ok = ok and not got
    # stackw_check: a placement miss (a defect: the caps are one ring modulus) FAILs the row; the negative control
    # bites only on the ring's set (unknown or missing), with both placements made and every take good.
    global STACKW_NEG
    def sw(placed_a="yes", not_from=0, unknown=0, missing=0, bad=0, verdict="ok"):
        return "\n".join([
            "stackw start: made 0 ring 0", "stackw info: A cycles 10", "stackw info: A placed: %s" % placed_a,
            "stackw hold A: CPU 1 held: ok", "stackw info: A trims retired a tag: yes", "stackw info: A given back 10",
            "stackw hold A: released by the test: ok", "stackw doubling: N 200 relocated 10 ticks 5",
            "stackw info: doubling N 200 ring span 10", "stackw doubling: N 400 relocated 0 ticks 5",
            "stackw info: doubling N 400 ring span 0", "stackw doubling: N 800 relocated 0 ticks 5",
            "stackw info: doubling N 800 ring span 0", "stackw info: B cycles 20", "stackw info: B placed: yes",
            "stackw C hold: L 720 head 1100", "stackw hold C: CPU 1 held: ok",
            "stackw info: C trims retired a tag: yes",
            "stackw info: C given back 720", "stackw doubling: N 1000 relocated 720 ticks 5",
            "stackw info: doubling N 1000 ring span 720", "stackw doubling: N 2000 relocated 0 ticks 5",
            "stackw info: doubling N 2000 ring span 0", "stackw hold C: released by the test: ok",
            "stackw info: ring takes while CPU 1 held 0", "stackw info: wall ms 252",
            "stackw take: made 2001 bad takes %x not from the ring %x ring 2001 as given %x unknown %x missing %x: %s"
            % (bad, not_from, 0x2001 - unknown, unknown, missing, verdict)])
    saved_sw = STACKW_NEG
    for name, neg, text, want in [
            ("stackw: all ok", "", sw(), "ok"),
            ("stackw: A not placed: FAILED", "", sw(placed_a="no", verdict="FAILED"), "FAILED"),
            ("stackw: a re-take not from the ring: FAILED", "", sw(not_from=1, verdict="FAILED"), "FAILED"),
            ("stackw: a ring entry missing: FAILED", "", sw(missing=1, verdict="FAILED"), "FAILED"),
            ("stackw NEG: the ring's set differs: as required", "no_relocate", sw(unknown=3, verdict="FAILED"), "ok"),
            ("stackw NEG: A not placed: not the bite", "no_relocate", sw(placed_a="no", unknown=3, verdict="FAILED"),
             "FAILED"),
            ("stackw NEG: only a re-take not from the ring: not the bite", "no_relocate",
             sw(not_from=1, verdict="FAILED"), "FAILED"),
            ("stackw NEG: as booted (re-takes lost with the set)", "no_relocate",
             sw(not_from=0x10, unknown=0x8f0, missing=0x900, verdict="FAILED"), "ok"),
            ("stackw NEG: only a bad take: not the bite", "no_relocate", sw(bad=1, verdict="FAILED"), "FAILED"),
            ("stackw NEG: the take line ok: not the bite", "no_relocate", sw(), "FAILED")]:
        STACKW_NEG = neg
        got = stackw_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG (%s)" % got))
        ok = ok and got == want
    STACKW_NEG = saved_sw
    # The page budget note: shown only for the slot + page self-test's frame PANIC, and the row
    # still FAILs.
    saved_t, saved_p = THREAD_TEST, PAGE_TEST
    starved = "\n".join(["pages: %s: ok" % c for c in PAGE_TEST_CHECKS] +
                         ["*** *** *** PANIC *** *** *** runtime\\efi\\stub\\page_alloc_x64.cc:178: "
                          "PageAlloc: no frame left to split"])
    for name, t, panic, want_hint in [("page budget: slot + page test, frame PANIC: noted", 1, True, True),
                                      ("page budget: page test alone: no note", 0, True, False),
                                      ("page budget: slot + page test, no PANIC: no note", 1, False, False)]:
        THREAD_TEST, PAGE_TEST = t, 1
        got, lines = page_test_check(starved if panic else starved.rsplit("\n", 1)[0])
        hint = any(l.startswith("(the slot self-test keeps its pages") for l in lines)
        good = hint == want_hint and not got
        print("self-test: %s: %s" % (name, "ok" if good else "WRONG"))
        ok = ok and good
    THREAD_TEST, PAGE_TEST = saved_t, saved_p
    # A negative control's count (neg_status_check): FAILED check lines, summary and exit status
    # must agree and be at least 1.
    def neg(fails, summ, status):
        return "".join("domains: K4: check %d: FAILED\n" % i for i in range(fails)) + \
            "domains: K4: other check: ok\n" + \
            ("domains: K4 self-test FAILED (%x)\n" % summ if summ is not None else "domains: K4 self-test ok\n"), \
            ("exit", status)
    neg_cases = [
        ("negative control: count, summary and status agree", neg(6, 6, 6), True),
        ("negative control: one FAILED check, status 1", neg(1, 1, 1), True),
        ("negative control: status 0", neg(6, 6, 0), False),
        ("negative control: status one short of the count", neg(6, 6, 5), False),
        ("negative control: status one past the count", neg(6, 6, 7), False),
        ("negative control: summary disagrees", neg(6, 5, 6), False),
        ("negative control: nothing FAILED, status 0", neg(0, None, 0), False),
        ("negative control: nothing FAILED, a summary of 0, status 0", neg(0, 0, 0), False),
        ("negative control: a count of 16 (hex summary 10)", neg(0x10, 0x10, 0x10), True),
        ("negative control: a fault, not an exit", (neg(6, 6, 6)[0], ("fault", 6)), False),
    ]
    for name, (text, end), want in neg_cases:
        got = neg_status_check(text, "K4", end)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # The K5 control (no_recheck) must FAIL its named checks: the same count FAILing elsewhere is
    # refused.
    global DOM_TEST, K5_NEG, DOMAINS_ON
    saved = DOM_TEST, K5_NEG, DOMAINS_ON, UNIT["end"]
    DOM_TEST, K5_NEG, DOMAINS_ON, UNIT["end"] = 3, 2, True, ("exit", 4)

    def k5(failed):
        return "\n".join(
            ["domains: root record 1000, record space yes",
             "domains: K3 threads: HOME root set 1 (ok 1), spawns 0, HOME inherited 0, ACTING 0 at spawn 0"] +
            ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] +
            ["domains: K5: %s: %s" % (c, "FAILED" if i in failed else "ok") for i, c in enumerate(DOM_K5_CHECKS)] +
            ["domains: K5 self-test FAILED (%x)" % len(failed)]) + "\n"
    for name, failed, want in [("K5 control: its four named checks FAILED", {3, 4, 5, 6}, True),
                               ("K5 control: four FAILED, one of them not named", {0, 4, 5, 6}, False),
                               ("K5 control: three of the named FAILED", {3, 4, 5}, False)]:
        if len(failed) != 4:
            UNIT["end"] = ("exit", len(failed))
        got = domains_check(k5(failed))[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    DOM_TEST, K5_NEG, DOMAINS_ON, UNIT["end"] = saved
    # The fast-colours section on the product driver's abort end: no alloc or clamp line, or it FAILs; an exit
    # still needs the alloc line.
    global GC_DRIVER_PRODUCT
    saved = GC_DRIVER_PRODUCT, UNIT["end"]
    GC_DRIVER_PRODUCT = True
    alloc = "alloc: fast colours, slow calls 1, slow block bytes 40, run bytes 0, block bytes 80\n"
    for name, end, text, want in [("alloc fast colours: abort end, no line", ("abort", 2), "", True),
                                  ("alloc fast colours: abort end, the alloc line", ("abort", 2), alloc, False),
                                  ("alloc fast colours: abort end, a clamp line", ("abort", 2), "marker clamp: lost 0\n",
                                   False),
                                  ("alloc fast colours: exit, no line", ("exit", 0), "", False),
                                  ("alloc fast colours: exit, fast bytes 40", ("exit", 0), alloc, True)]:
        UNIT["end"] = end
        got = alloc_fast_colours_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    GC_DRIVER_PRODUCT, UNIT["end"] = saved
    # Socket paths: 107 bytes fit, 108 are refused with their length named.
    for name, path, want in [("socket path: 107 bytes fit", "/" + "s" * 106, None),
                             ("socket path: 108 bytes refused", "/" + "s" * 107, "socket path 108 > 107 bytes")]:
        got = socket_path_refusal(["/short", path])
        good = got is None if want is None else (got is not None and got.startswith(want))
        print("self-test: %s: %s" % (name, "ok" if good else "WRONG"))
        ok = ok and good
    on = "pci: bus mastering on for 00:04.0 (command 0406)\npci: bus mastering on for 01:00.0 (command 0406)\n"
    q_msi = "quiesce: messages masked for 00:04.0 (MSI off, control 0080)\n"
    q_msix = "quiesce: messages masked for 01:00.0 (MSI-X function mask, control c003)\n"
    quiesce_cases = [
        ("quiesce: none, none required", on, 0, True),
        ("quiesce: one required, missing", on, 1, False),
        ("quiesce: MSI masked", on + q_msi, 1, True),
        ("quiesce: both, in order", on + q_msi + q_msix + "quiesce: messages held for 01:00.0: 0 of 4 pending (entries)\n", 2, True),
        ("quiesce: out of order", on + q_msix + q_msi, 0, False),
        ("quiesce: twice", on + q_msi + q_msi, 0, False),
        ("quiesce: not mastering", q_msi, 0, False),
        ("quiesce: MSI Enable reads back set", on + q_msi.replace("0080", "0081"), 0, False),
        ("quiesce: Function Mask reads back clear", on + q_msix.replace("c003", "8003"), 0, False),
        ("quiesce: malformed", on + "quiesce: messages masked for 00:04.0 (MSI on)\n", 0, False),
        ("quiesce: MSI-X held, none", on + q_msix + "quiesce: messages held for 01:00.0: 0 of 4 pending (entries)\n", 1, True),
        ("quiesce: MSI-X held, entry 0", on + q_msix + "quiesce: messages held for 01:00.0: 1 of 4 pending (entries 0)\n", 1, True),
        ("quiesce: MSI-X held, not read", on + q_msix + "quiesce: messages held for 01:00.0: not read (its BAR is not mapped)\n", 1, True),
        ("quiesce: MSI-X held line missing", on + q_msix, 1, False),
        ("quiesce: held line for an MSI function", on + q_msi + "quiesce: messages held for 00:04.0: 0 of 1 pending (entries)\n", 1, False),
        ("quiesce: held count disagrees", on + q_msix + "quiesce: messages held for 01:00.0: 2 of 4 pending (entries 0)\n", 1, False),
        ("quiesce: held entry past E", on + q_msix + "quiesce: messages held for 01:00.0: 1 of 4 pending (entries 4)\n", 1, False),
        ("quiesce: pre-line then result", on + "quiesce: masking messages for 00:04.0\n" + q_msi, 1, True),
        ("quiesce: pre-line, no result", on + "quiesce: masking messages for 00:04.0\n", 0, False),
        ("quiesce: pre-line, another's result", on + "quiesce: masking messages for 01:00.0\n" + q_msi, 0,
         False),
        ("quiesce: teardown pre-line then result, then the unit's end", on + "quiesce: masking messages for 01:00.0\n" +
         "quiesce: messages masked for 01:00.0 at teardown (control c003)\n" + q_msix +
         "quiesce: messages held for 01:00.0: 0 of 4 pending (entries)\n", 1, True),
        ("quiesce: teardown pre-line, no result", on + "quiesce: masking messages for 01:00.0\n", 0, False),
        ("quiesce: teardown pre-line, the function not answering", on + "quiesce: masking messages for 01:00.0\n" +
         "quiesce: 01:00.0 not answering: messages not masked at the function\n", 0, True),
        ("quiesce: teardown pre-line, another function not answering", on + "quiesce: masking messages for 01:00.0\n" +
         "quiesce: 00:04.0 not answering: messages not masked at the function\n", 0, False),
        ("quiesce: teardown Function Mask reads back clear", on + "quiesce: masking messages for 01:00.0\n" +
         "quiesce: messages masked for 01:00.0 at teardown (control 8003)\n", 0, False),
    ]
    for name, serial, required, want in quiesce_cases:
        got, _ = quiesce_check(serial, required)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    on_pre = "pci: bus mastering to be turned on for 00:04.0 and the bridges above it\n"
    off_pre = "pci: bus mastering to be turned off for 00:04.0\n"
    off_end = "pci: bus mastering off for 00:04.0 at the unit's end (command 0402)\n"
    off_mid = "pci: bus mastering off for 00:04.0 (command 0402)\n"
    bm_cases = [
        ("bus mastering: on pre-line, result", on_pre + on, True),
        ("bus mastering: on pre-line, no result", on_pre, False),
        ("bus mastering: off pre-line, result at the end", off_pre + off_end, True),
        ("bus mastering: off pre-line, mid-run result", off_pre + off_mid, True),
        ("bus mastering: off pre-line, no result", on + off_pre, False),
        ("bus mastering: off pre-line, on result", off_pre + on, False),
        ("bus mastering: off pre-line, the function not answering", off_pre +
         "devmem: teardown: function 00:04.0 not answering (command FFFF)\n", True),
        ("bus mastering: on pre-line, a not-answering line is no result", on_pre +
         "devmem: teardown: function 00:04.0 not answering (command FFFF)\n", False),
        ("bus mastering: off pre-line, another not answering", off_pre +
         "devmem: teardown: function 01:00.0 not answering (command FFFF)\n", False),
        ("bus mastering: off pre-line, another's result", off_pre +
         "pci: bus mastering off for 01:00.0 (command 0402)\n", False),
    ]
    for name, serial, want in bm_cases:
        got, _ = bm_pre_check(serial)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # --accel: the refusal rules (kvm_refusal), with /dev/kvm's answer made up.
    yes, no = (lambda: True), (lambda: False)
    accel_cases = [
        ("accel: tcg, nothing else", ("tcg", None, None, None, None, False, yes), True),
        ("accel: tcg, KRAKEN_DEVREZ_HOST set (ignored)", ("tcg", None, "h1", None, None, False, yes), True),
        ("accel: tcg with --devrez-host", ("tcg", "h1", None, None, None, False, yes), False),
        ("accel: tcg with --kvm-pin", ("tcg", None, None, None, "0-3", False, yes), False),
        ("accel: neither", ("hvf", None, None, None, None, False, yes), False),
        ("accel: kvm, no host named", ("kvm", None, None, None, None, False, yes), False),
        ("accel: kvm, empty host", ("kvm", "", None, None, None, False, yes), False),
        ("accel: kvm, host by flag", ("kvm", "h1", None, None, None, False, yes), True),
        ("accel: kvm, host by environment", ("kvm", None, "h1.devrez", None, None, False, yes), True),
        ("accel: kvm, KRAKEN_TCG_ONLY", ("kvm", "h1", "h1", None, None, True, yes), False),
        ("accel: kvm, no /dev/kvm", ("kvm", "h1", None, None, None, False, no), False),
        ("accel: kvm, bad host name", ("kvm", "h 1", None, None, None, False, yes), False),
        ("accel: kvm, --kvm-cpu host", ("kvm", "h1", None, "host", None, False, yes), True),
        ("accel: kvm, --kvm-cpu other", ("kvm", "h1", None, "Westmere", None, False, yes), False),
        ("accel: kvm, --kvm-pin list", ("kvm", "h1", None, None, "0-3,8,10-11", False, yes), True),
        ("accel: kvm, --kvm-pin bad", ("kvm", "h1", None, None, "0-3;x", False, yes), False),
    ]
    for name, a, want in accel_cases:
        got = kvm_refusal(*a) is None
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    global PHASE_COLOURS, MARKER_NEG
    saved = (PHASE_COLOURS, MARKER_NEG)
    tid_cases = [  # (name, marker image or PHASE_COLOURS drill, MARKER_NEG, the two (G, C), wanted)
        ("tid: G+4, its colour", False, 0, ((0, 1), (4, 2)), True),
        ("tid: G+3, the same colour (period 3)", False, 0, ((0, 1), (3, 1)), True),
        ("tid: G+9, the same colour (period 3)", False, 0, ((0, 1), (9, 1)), True),
        ("tid: G+1, its colour", False, 0, ((0, 1), (1, 2)), True),
        ("tid: G+1, the next generation's colour (read across a flip)", False, 0, ((0, 1), (1, 4)), True),
        ("tid: G+1, the wrong colour (G-1's)", False, 0, ((0, 1), (1, 1)), False),
        ("tid: G+4, the wrong colour", False, 0, ((0, 1), (4, 1)), False),
        ("tid: first line, the wrong colour", False, 0, ((0, 4), (4, 2)), False),
        ("tid: G2 = G1", False, 0, ((4, 2), (4, 2)), False),
        ("tid: G2 < G1", False, 0, ((4, 2), (3, 1)), False),
        ("tid: two colours, G+2, the same colour", False, 12, ((0, 1), (2, 1)), True),
        ("tid: two colours, G+3, colour 4", False, 12, ((0, 1), (3, 4)), False),
        ("tid: PHASE_COLOURS drill, G+3, bit 46", True, 0, ((0, 1), (3, 4)), True),
        ("tid: PHASE_COLOURS drill, G+4, bit 44 + 3 mod 2", True, 0, ((0, 1), (4, 2)), True),
        ("tid: PHASE_COLOURS drill, G+3, the marker's colour", True, 0, ((0, 1), (3, 1)), False),
    ]
    for name, pc, mneg, gc, want in tid_cases:
        PHASE_COLOURS, MARKER_NEG = pc, mneg
        got = tid_test_check("".join("tid test: generation %x good %x\n" % x for x in gc))[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    for name, text in (("tid: one line", "tid test: generation 0 good 1\n"),
                       ("tid: a malformed line", "tid test: generation 0 good 1\ntid test: generation 4\n")):
        PHASE_COLOURS, MARKER_NEG = False, 0
        got = tid_test_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if not got else "WRONG"))
        ok = ok and not got
    PHASE_COLOURS, MARKER_NEG = saved
    # --region4g's refusal line comes before the unit's end (the stack report's lines among them).
    global REGION4G
    saved_r4g = REGION4G
    tcb = "thread: TCB a8000000100, stack ffff828000000000 - ffff828000004000\n"
    r4g = "scc_rt_alloc: an object region of 4 GiB or more is refused\n"
    pool = ("stack pool: cached bytes per CPU max 8000\n"
            "stack pool lock: entries 6, contended 0, spin cycles 0, max 0\n")
    for name, flag, text, want in (
            ("region4g: refusal, then the stack report", True, tcb + r4g + pool, True),
            ("region4g: the stack report, then the refusal", True, tcb + pool + r4g, False),
            ("region4g: no refusal line", True, tcb + pool, False),
            ("region4g: not asked, no refusal line", False, tcb + pool, True),
            ("region4g: not asked, a refusal line", False, tcb + r4g + pool, False)):
        REGION4G = flag
        tail = after_banner_rows("x64", "", "")
        tail = tail[tail.index(r"thread: TCB"):]
        got = re.match(tail + r"scc_rt_abort: ", text + "scc_rt_abort: code 2: x\n") is not None
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    REGION4G = saved_r4g
    # The stop lines' place by the end's kind: before the terminal line for an exit, an abort or a fault.
    for kind, want in (("exit", True), ("abort", True), ("fault", True), ("trap", False)):
        got = stops_before_terminal(kind)
        print("self-test: stops before the terminal line, %s: %s" % (kind, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # The early exit's mark (end_mark): the unit's end done, or not.
    banner = BANNER.encode() + b"\r\nBSP entry point\r\n"
    bump = b"bump: block 1780000-2b80000, used 63c pages, left dc4 pages\r\n"
    exit_line = b"scc_rt_exit_process: status 0\r\n"
    fault = frame(4, bytes(16), 2)
    trap = frame(5, bytes(32), 1)
    for name, data, want in (
            ("mark: exit, then the bump line", banner + hello + exit0 + exit_line + bump, True),
            ("mark: abort, then the bump line",
             banner + hello + frame(3, (2).to_bytes(8, "little"), 1) + b"scc_rt_abort: code 2: x\r\n" + bump, True),
            ("mark: fault, then the bump line",
             banner + hello + frame(4, bytes(16), 1) + b"scc_rt_fault: slot 0 from 0: x\r\n" + bump, True),
            ("mark: the bump line without its newline", banner + hello + exit0 + exit_line + bump[:-2], False),
            ("mark: no bump line yet", banner + hello + exit0 + exit_line + b"sidemap: slot x\r\n", False),
            ("mark: a trap, then bump-shaped text", banner + hello + trap + bump, False),
            ("mark: bump-shaped text before the exit", banner + bump + hello + exit0 + exit_line, False),
            ("mark: a second end before the bump line", banner + hello + exit0 + exit_line + fault + bump, False),
            ("mark: a second end after the bump line", banner + hello + exit0 + exit_line + bump + fault + bump,
             False),
            ("mark: a frame error", banner + hello + frame(2, bytes(8), 2) + exit_line + bump, False),
            ("mark: a PANIC", banner + hello + b"*** *** *** PANIC *** *** *** x", False),
            ("mark: no banner", hello + exit0 + exit_line + bump, False),
            ("mark: a bump line in the unit's output", banner + frame(1, b"\n" + bump, 0) + frame(2, bytes(8), 1) +
             exit_line, False)):
        got = end_mark(data)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # The early stop's mark (stop_mark): a PANIC, or a trap's line, after the banner.
    panic = b"*** *** *** PANIC *** *** *** thread_x64.cc:12: x\r\n"
    trap_line = b"cpu exception: vector 6 error 0 rip a00000001a4 cr2 0\r\n"
    for name, data, want in (
            ("stop: a PANIC line", banner + hello + panic, "panic"),
            ("stop: a PANIC banner without its newline", banner + hello + panic[:-2], None),
            ("stop: a PANIC mid-line", banner + hello + b"heap: x" + panic, "panic"),
            ("stop: a PANIC before the banner", panic + banner + hello, None),
            ("stop: a trap and its line", banner + hello + trap + trap_line, "trap"),
            ("stop: a trap, its line cut short", banner + hello + trap + trap_line[:20], None),
            ("stop: a trap, no line yet", banner + hello + trap, None),
            ("stop: trap-shaped text before the trap", banner + trap_line + hello, None),
            ("stop: an exit", banner + hello + exit0 + exit_line + bump, None),
            ("stop: a frame error, then a trap", banner + hello + frame(5, bytes(32), 3) + trap_line, None),
            ("stop: nothing yet", banner + hello, None)):
        got = stop_mark(data)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # --line-heal-drill 1: the heal loses its one exchange, so R = 0 passes there on lost >= 1 and the slot line;
    # every other line env image still needs R >= 1.
    global LINE_HEAL_DRILL, LINE_XCHG_DRILL
    saved = (LINE_HEAL_DRILL, LINE_XCHG_DRILL)
    def env_serial(r, lost, w, good):
        return ("line env test: G 4 w colour ok 1 before 4 1 0 after 4 1 0 held env marked 1\n" +
                ("line env test: slot good %x\n" % good if good is not None else "") + "line env test: done\n"
                "line heal: recoloured %x, lost %x, no write 2; walk recoloured %x, lost 0\n" % (r, lost, w) +
                "marker heal: generation 9, flips 8; census objects 7 stale fields 0 envs 0 roots 0\n")
    for name, drill, text, want in (
            ("line env: heal drill 1, recoloured 0, lost 1, slot good 1", 1, env_serial(0, 1, 0xc, 1), True),
            ("line env: heal drill 1, lost 0", 1, env_serial(0, 0, 0xc, 1), False),
            ("line env: heal drill 1, slot good 0", 1, env_serial(0, 1, 0xc, 0), False),
            ("line env: heal drill 1, no slot line", 1, env_serial(0, 1, 0xc, None), False),
            ("line env: heal drill 1, walk recoloured 0", 1, env_serial(0, 1, 0, 1), False),
            ("line env: no drill, recoloured 1", 0, env_serial(1, 0, 0xc, None), True),
            ("line env: no drill, recoloured 0", 0, env_serial(0, 1, 0xc, 1), False)):
        LINE_HEAL_DRILL, LINE_XCHG_DRILL = drill, 0
        got = line_env_test_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    LINE_HEAL_DRILL, LINE_XCHG_DRILL = saved
    global LOS_ALLOC, LOS_PARK, LOS_PARK_NEG
    saved = (LOS_ALLOC, LOS_PARK, LOS_PARK_NEG)
    los_l = ("los: allocs %x, releases %x, worst per-CPU stall 1f ticks (class 4, cpu 1), budget charged 0, credited 0\n"
             "los zeroer: tag waits 0, worst spin 0 ticks\nlos wait: waits %x, wakes %x, bumps 5, locked 3, most woken 1\n")
    los_p = "los frames: promise 20 frames\nPANIC *** *** *** stub/los_zero_x64.cc:1: %s\n"
    los_cases = [  # (name, LOS_ALLOC, LOS_PARK, LOS_PARK_NEG, serial, wanted)
        ("los: route, allocs 2 releases 0", 2, False, None, los_l % (2, 0, 0, 0), True),
        ("los: route, allocs 1", 2, False, None, los_l % (1, 0, 0, 0), False),
        ("los: route, a release", 2, False, None, los_l % (2, 1, 0, 0), False),
        ("los: route, no wait line", 2, False, None, (los_l % (2, 0, 0, 0)).splitlines()[0] + "\n", False),
        ("los: route, two report lines", 2, False, None, los_l % (2, 0, 0, 0) * 2, False),
        ("los: park, 0x28/0x27, waits 3 wakes 3", 0x28, True, None, los_l % (0x28, 0x27, 3, 3), True),
        ("los: park, waits 3 wakes 2", 0x28, True, None, los_l % (0x28, 0x27, 3, 2), False),
        ("los: park, no wait (VOID)", 0x28, True, None, los_l % (0x28, 0x27, 0, 0), False),
        ("los: park, releases 0x26", 0x28, True, None, los_l % (0x28, 0x26, 3, 3), False),
        ("los: park neg no_wake, its PANIC", None, True, "no_wake", los_p % "los wait: a parked allocation not woken", True),
        ("los: park neg no_wake, another PANIC", None, True, "no_wake", los_p % "heap: L: something else", False),
        ("los: park neg no_wake, no PANIC", None, True, "no_wake", los_l % (0x28, 0x27, 3, 3), False),
        ("los: park neg no_wake, PANIC then the exit", None, True, "no_wake",
         los_p % "los wait: a parked allocation not woken" + "scc_rt_exit_process: status 334\n", False),
        ("los: park neg words_late, its PANIC", None, True, "words_late",
         los_p % "los: a large object's charging CPU already set at its take", True),
        ("los: park neg words_late, the no_wake PANIC", None, True, "words_late",
         los_p % "los wait: a parked allocation not woken", False),
        ("los: park neg words_late, no PANIC", None, True, "words_late", los_l % (0x28, 0x27, 3, 3), False),
    ]
    for name, la, lp, ln, text, want in los_cases:
        LOS_ALLOC, LOS_PARK, LOS_PARK_NEG = la, lp, ln
        got = los_alloc_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    LOS_ALLOC, LOS_PARK, LOS_PARK_NEG = saved
    global LOS_NEG
    saved_neg = LOS_NEG
    los_b = "los self-test: begin (classes 5)\n"
    los_rows = lambda bad: "".join("los self-test: %s: %s\n" % (c, "FAILED" if c in bad else "ok") for c in LOS_CHECKS)
    los_end = "los self-test ok\n"
    los_rp = los_b + "PANIC *** *** *** stub/los_zero_x64.cc:1: %s\n"
    los_test_cases = [  # (name, LOS_NEG, serial, row verdict wanted)
        ("los test: every line ok", None, los_b + los_rows(()) + los_end, True),
        ("los test: rearm raise FAILED (VOID)", None,
         los_b + los_rows(("rearm raise",)) + "los self-test FAILED\n", False),
        ("los test: rearm served FAILED", None, los_b + los_rows(("rearm served",)) + "los self-test FAILED\n", False),
        ("los test: the rearm PANIC", None, los_rp % LOS_NEG_PANIC["rearm_first"], False),
        ("los test neg rearm_first, its PANIC", "rearm_first", los_rp % LOS_NEG_PANIC["rearm_first"], True),
        ("los test neg rearm_first, another PANIC", "rearm_first", los_rp % "heap: L: something else", False),
        ("los test neg rearm_first, no PANIC", "rearm_first", los_b + los_rows(()) + los_end, False),
        ("los test neg no_zeroer, its lines FAILED", "no_zeroer",
         los_b + los_rows(LOS_NEG_FAILS["no_zeroer"]) + "los self-test FAILED\n", True),
    ]
    for name, neg, text, want in los_test_cases:
        LOS_NEG = neg
        passed, got_lines = los_test_check(text)
        got = passed != bool(neg)
        if "(VOID)" in name:  # VOID by its precondition line, not a NOT MET
            got = got or not any(l.startswith("los self-test: VOID") for l in got_lines)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    LOS_NEG = saved_neg
    global LOS_COLLECT, LOS_COLLECT_NEG, LOS_HEAL_REC
    saved = (LOS_COLLECT, LOS_COLLECT_NEG, LOS_HEAL_REC)
    lc = ("los: allocs 28, releases %x, worst per-CPU stall 1f ticks (class 1, cpu 1), budget charged a000000, "
          "credited %x\nlos zeroer: tag waits 0, worst spin 0 ticks\nlos wait: waits 2, wakes %x, bumps %x, locked 2, most woken 1\n"
          "reclaim: cycles 9 (no snapshot 0), candidates 3, dead 1 (groups 1), refused cycles 0 (mask 0), stale lists 0, "
          "not listed 0, demand collections 0, lists released 2, released 1 (groups 1), oracle vetoes 0; L candidates 30, "
          "L dead %x (young 0), L released %x\nscc_rt_exit_process: status 334\n")
    hr = "marker heal: generation 9, flips 8, heal calls 3; census objects 5 stale fields 0 envs 0; L adopted %x, with a record %x, L grey adopted 1, L objects 2\n"
    lcp = "los wait: parked (class 1, epoch 3)\n"
    fl = "los: neg %s: backstop push at 7f0000408 gen 3\n"
    collect_cases = [  # (name, LOS_COLLECT_NEG, LOS_HEAL_REC, serial, wanted)
        ("los collect: 26 released, credited 26 x 400000", None, False, lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26), True),
        ("los collect: none released", None, False, lc % (0, 0, 2, 2, 0, 0), False),
        ("los collect: releases != L released", None, False, lc % (0x25, 0x26 * 0x400000, 2, 2, 0x26, 0x26), False),
        ("los collect: credited 0", None, False, lc % (0x26, 0, 2, 2, 0x26, 0x26), False),
        ("los collect: no exit", None, False, (lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26)).replace("scc_rt_exit_process: status 334\n", ""), False),
        ("los collect: bumps 0", None, False, lc % (0x26, 0x26 * 0x400000, 2, 0, 0x26, 0x26), True),
        ("los collect: two wait lines", None, False, lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26) +
         "los wait: waits 2, wakes 2, bumps 2, locked 2, most woken 1\n", False),
        ("los collect: no wait line", None, False, re.sub(r"los wait: [^\n]*\n", "", lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26)), False),
        ("los collect neg reclaim_skips_l: credited 0, L released 0", "reclaim_skips_l", False,
         (lc % (0, 0, 2, 2, 0, 0)).replace("scc_rt_exit_process: status 334\n", "scc_rt_abort: kind 3\n"), True),
        ("los collect neg reclaim_skips_l: parked, no exit", "reclaim_skips_l", False, lcp, True),
        ("los collect neg reclaim_skips_l: honest", "reclaim_skips_l", False, lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26), False),
        ("los collect neg backstop_skips_l: honest", "backstop_skips_l", False,
         fl % "backstop_skips_l" + lc % (0x26, 0x26 * 0x400000, 2, 0, 0x26, 0x26), False),
        ("los collect neg backstop_skips_l: no exit", "backstop_skips_l", False,
         fl % "backstop_skips_l" + (lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26)).replace(
             "scc_rt_exit_process: status 334\n", ""), True),
        ("los collect neg backstop_skips_l: no exit, no forced push line", "backstop_skips_l", False,
         (lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26)).replace("scc_rt_exit_process: status 334\n", ""), False),
        ("los collect neg backstop_skips_l: the other NEG's line", "backstop_skips_l", False,
         fl % "l_backstop" + (lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26)).replace(
             "scc_rt_exit_process: status 334\n", ""), False),
        ("los collect l_backstop: honest", "l_backstop", False,
         fl % "l_backstop" + lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26), True),
        ("los collect l_backstop: L released 0", "l_backstop", False,
         fl % "l_backstop" + lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0), False),
        ("los collect l_backstop: no forced push line", "l_backstop", False,
         lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26), False),
        ("los collect l_backstop: two forced push lines", "l_backstop", False,
         2 * (fl % "l_backstop") + lc % (0x26, 0x26 * 0x400000, 2, 2, 0x26, 0x26), False),
        ("los heal rec: 3 adopted, 3 with a record", None, True, hr % (3, 3), True),
        ("los heal rec: 3 adopted, 2 with a record", None, True, hr % (3, 2), False),
        ("los heal rec: none adopted (VOID)", None, True, hr % (0, 0), False),
        ("los heal rec neg l_no_rec: 3 adopted, 0 with a record", "l_no_rec", True, hr % (3, 0), True),
        ("los heal rec neg l_no_rec: honest", "l_no_rec", True, hr % (3, 3), False),
    ]
    for name, cn, hrr, text, want in collect_cases:
        LOS_COLLECT, LOS_COLLECT_NEG, LOS_HEAL_REC = not hrr, cn, hrr
        got = los_collect_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    LOS_COLLECT, LOS_COLLECT_NEG, LOS_HEAL_REC = saved
    global LOS_ORACLE
    saved = (LOS_ORACLE, LOS_COLLECT_NEG)
    gv = ("gcverify: #%d pc +1a frames 3 roots 4 (heap 2, null 0, stack 1, runtime 1) marked 5 objects 4194400 of S's 67108864 "
          "bytes, L objects %d; scan 9 words, hits 2, candidates 0; errors 0; totals: errors 0, candidates 0\n")
    rl = ("reclaim: cycles 9 (no snapshot 0), candidates 3, dead 1 (groups 1), refused cycles 0 (mask 0), stale lists 0, "
          "not listed 0, demand collections 0, lists released 2, released 1 (groups 1), oracle vetoes 0; L candidates 30, "
          "L dead 2 (young 0), L released %x\n")
    ex = "scc_rt_exit_process: status 334\n"
    vp = "*** *** *** PANIC *** *** *** runtime\\efi\\stub\\reclaim_x64.cc:432: " + LOS_ORACLE_VETO + "\n"
    oracle_cases = [  # (name, LOS_COLLECT_NEG, serial, wanted)
        ("los oracle: L objects 1, L released 2", None, gv % (1, 0) + gv % (2, 1) + rl % 2 + ex, True),
        ("los oracle: no L object marked", None, gv % (1, 0) + rl % 2 + ex, False),
        ("los oracle: none released", None, gv % (1, 1) + rl % 0 + ex, False),
        ("los oracle: no exit", None, gv % (1, 1) + rl % 2, False),
        ("los oracle neg l_list_marked: the veto", "l_list_marked", gv % (1, 1) + vp, True),
        ("los oracle neg l_list_marked: honest", "l_list_marked", gv % (1, 1) + rl % 2 + ex, False),
        ("los oracle neg l_list_marked: another PANIC", "l_list_marked", vp.replace(LOS_ORACLE_VETO, "heap: L: x"), False),
    ]
    for name, cn, text, want in oracle_cases:
        LOS_ORACLE, LOS_COLLECT_NEG = True, cn
        got = los_oracle_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    LOS_ORACLE, LOS_COLLECT_NEG = saved
    pe = ("reclaim: cycles 16 (no snapshot 0), candidates 60a, dead 5f4 (groups 5f4), refused cycles 0 (mask 0), "
          "stale lists 0, not listed 0, demand collections 0, lists released a, released 5f4 (groups 5f4), "
          "oracle vetoes 0%s\n"
          "reclaim: released by the driver: lists a, groups 5f4, refused (pair coverage) 0, refused (held victim) 0, "
          "refused (unrun child) 0\nheap: rescans 0, rescan_capped 0, no group 0, run windows refused 0\n"
          "wait: waits 6 (block 6, run 0, capped re-waits 0), wakes 6 (by a settle 6), refused after a wait 0, "
          "reaped while waiting 0, waiting at the report 0\n"
          "reclaim: retakes 40b (by another CPU 0, same generation 0), young 0 of checked 0\n")
    product_cases = [  # (name, the end line's tail, wanted)
        ("reclaim product: no L part", "", True),
        ("reclaim product: the L part (LOS)", "; L candidates 3, L dead 1 (young 0), L released 1", True),
        ("reclaim product: a malformed L part", "; L candidates 3, L released 1", False),
        ("reclaim product: an L part without its young count", "; L candidates 3, L dead 1, L released 1", False),
    ]
    for name, tail, want in product_cases:
        got = reclaim_product_check(pe % tail)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    global RECLAIM_EXPECT
    saved = RECLAIM_EXPECT
    te = ("reclaim: cycles 8 (no snapshot 0), candidates 0, dead 0 (groups %x), refused cycles 0 (mask 0), "
          "stale lists 0, not listed 0, demand collections 0, lists released 6, released 0 (groups %x), "
          "oracle vetoes 0%s\n")
    lt = "; L candidates 36, L dead 20 (young 0), L released %x"
    test_cases = [  # (name, RECLAIM_EXPECT, serial, wanted)
        ("reclaim test s: groups 3, no L part", "s", te % (3, 3, ""), True),
        ("reclaim test s: groups 3, the L part", "s", te % (3, 3, lt % 0x1b), True),
        ("reclaim test s: groups 0, L released 1b", "s", te % (0, 0, lt % 0x1b), False),
        ("reclaim test l: groups 0, L released 1b", "l", te % (0, 0, lt % 0x1b), True),
        ("reclaim test l: L released 0", "l", te % (0, 0, lt % 0), False),
        ("reclaim test l: no L part", "l", te % (3, 3, ""), False),
        ("reclaim test l: a malformed L part", "l", te % (0, 0, "; L candidates 36, L released 1b"), False),
        ("reclaim test both: groups 3, L released 1b", "both", te % (3, 3, lt % 0x1b), True),
        ("reclaim test both: groups 0, L released 1b", "both", te % (0, 0, lt % 0x1b), False),
        ("reclaim test both: groups 3, L released 0", "both", te % (3, 3, lt % 0), False),
    ]
    for name, ex, text, want in test_cases:
        RECLAIM_EXPECT = ex
        got = reclaim_test_check(text)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    RECLAIM_EXPECT = saved
    # The drive share's lines (dtime_share_check), two CPUs, every CPU recorded: made consistent, then one field off.
    def share_text(sh, ck, ct):
        f = ("dtime: share cpu %x: run %x, drive %x; decision+arm %x (n %x), stop-switch %x (n %x), re-drive end %x "
             "(n %x), routine-end tail %x (n %x), re-drive irqs %x (n %x), stale re-drive fires %x "
             "(n %x), continue %x (n %x), sample run %x, superseded (n %x); judged %x\n")
        g = ("dtime: share counts cpu %x: parts sum %x, drive total sum %x, stops %x, order bad %x, drive stops %x, "
             "live interrupt ends %x, ended in continue %x, other closes %x, unordered %x\n")
        e = "dtime: share check cpu %x: totals %x, counted+excluded %x, interrupts in runs %x\n"
        return "".join(f % tuple(a) + e % tuple(b) + g % tuple(c) for a, b, c in zip(sh, ck, ct))
    sh0 = [[j, 900000, 115, 10, 2, 20, 1, 30, 1, 40, 1, 6, 2, 4, 1, 5, 3, 500, 0, 0] for j in range(2)]
    ck0 = [[j, 600, 600, 11] for j in range(2)]
    ct0 = [[j, 70, 70, 2, 0, 2, 6, 1, 0, 0] for j in range(2)]
    share_cases = [  # (name, edits (table 0 share / 1 check / 2 counts, CPU, field, value), wanted)
        ("share: consistent", (), True),
        ("share: SC1 parts sum off", ((2, 0, 1, 71),), False),
        ("share: SC2 totals off", ((1, 0, 1, 651),), False),
        ("share: SC3 an end counted twice", ((2, 0, 6, 7),), False),
        ("share: SC3 irqs past the run", ((0, 1, 11, 600), (0, 1, 2, 709), (1, 1, 3, 605)), False),
        ("share: SC4 a stop missing", ((2, 1, 3, 0),), False),
        ("share: SC5 a CPU's drive total off", ((2, 0, 1, 69), (2, 0, 2, 69)), False),
        ("share: SC6 judged, drive above run", ((0, 0, 1, 100), (0, 0, 19, 1)), False),
        ("share: a CPU's lines missing", None, False),
    ]
    for name, edits, want in share_cases:
        sh, ck, ct = [list(r) for r in sh0], [list(r) for r in ck0], [list(r) for r in ct0]
        if edits is None:
            sh, ck, ct = sh[:1], ck[:1], ct[:1]
        for t, j, k, v in edits or ():
            [sh, ck, ct][t][j][k] = v
        got = dtime_share_check(share_text(sh, ck, ct), 2, 2, {"drive total": [2, 0, 70, 70, 70, 70]})[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    md = ("marker dom: start 5, pairs live 3 dead 2, no target 0, no record 0, nulled 0 lost 0 refused 0%s unaligned 0 "
          "traced 0; charges: exact gens 4 inexact 0\n")
    for name, text, want_some, want in [
            ("pair in L: 0, none wanted", md % " in L 0", False, True),
            ("pair in L: 2, none wanted", md % " in L 2", False, False),
            ("pair in L: 2, --pair-in-l", md % " in L 2", True, True),
            ("pair in L: 0, --pair-in-l", md % " in L 0", True, False),
            ("pair in L: a line without it", md % "", False, False)]:
        got = pair_in_l_check(text, want_some)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    ok = irq_self_test() and ok
    # The carve return's judge on a made-up honest serial: every count in the carve line is hex (DisplayUint64).
    global DOM_RET_NEG
    rows = "".join("dom ret test: %s: x: ok\n" % r for r in sorted(DOM_RET_ROWS))
    carve = "domains: carves returned 4a, bytes 0x0000000000140000, walks 1f3, pages read c2e, returned charged %s\n"
    ret_cases = [("dom ret: hex carve line, charged 0", rows + "dom ret test: done, failures 0\n" + carve % "0", True),
                 ("dom ret: hex carve line, charged 1a", rows + "dom ret test: done, failures 0\n" + carve % "1a", False),
                 ("dom ret: no carve line", rows + "dom ret test: done, failures 0\n", False)]
    saved, DOM_RET_NEG = DOM_RET_NEG, None
    for name, serial, want in ret_cases:
        got, _ = dom_ret_test_check(serial)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    DOM_RET_NEG = saved
    # The record free's judge on made-up serials (hex counts): honest, a missing free line, a NEG's named row.
    global DOM_FREE_NEG
    frows = lambda bad: "".join("dom free test: %s: x: %s\n" % (r, "FAILED" if r in bad else "ok") for r in sorted(DOM_FREE_ROWS))
    fline = "domains: records freed 4c, skips carve 1a, children 0, link 4, pass 0, epoch 3, list steps 0\n"
    fdone = lambda n: "dom free test: done, failures %x\n" % n
    free_cases = [("dom free: honest", None, frows(()) + fdone(0) + fline, True),
                  ("dom free: no free line", None, frows(()) + fdone(0), False),
                  ("dom free: a row FAILED", None, frows(("link",)) + fdone(1) + fline, False),
                  ("dom free: no_epoch_check, epoch FAILED", "no_epoch_check", frows(("epoch",)) + fdone(1) + fline, True),
                  ("dom free: no_epoch_check, epoch ok", "no_epoch_check", frows(()) + fdone(0) + fline, False),
                  ("dom free: overflow_ignored, a row missing", "overflow_ignored",
                   frows(("overflow",)).replace("dom free test: link: x: ok\n", "") + fdone(1) + fline, False)]
    # The veto's line (--dom-free-veto), with and without L's part, and its control (free_reached).
    global DOM_FREE_VETO
    honest = frows(()) + fdone(0) + fline
    vline = "dom free veto: scans %s, words read 2ca27491%s\n"
    vhit = ("dom free veto: a word names a record the walk would free: at 0000000000000000 (kernel charge word) "
            "value 0000000008600a80\n*** *** *** PANIC *** *** *** " + DOM_FREE_VETO_PANIC + "\n")
    veto_cases = [("dom free veto: honest", None, honest + vline % ("53", ""), True),
                  ("dom free veto: honest, L part", None, honest + vline % ("53", ", large pages read 0"), True),
                  ("dom free veto: no scan", None, honest + vline % ("0", ""), False),
                  ("dom free veto: no line", None, honest, False),
                  ("dom free veto: free_reached, the veto PANIC", "free_reached",
                   "dom free test: setup: x: ok\n" + vhit, True),
                  ("dom free veto: free_reached, no hit", "free_reached", honest + vline % ("53", ""), False)]
    saved_veto = DOM_FREE_VETO
    free_cases += veto_cases
    saved = DOM_FREE_NEG
    for name, neg, serial, want in free_cases:
        DOM_FREE_VETO = (name, neg, serial, want) in veto_cases
        DOM_FREE_NEG = neg
        got, _ = dom_free_test_check(serial)
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    DOM_FREE_NEG = saved
    DOM_FREE_VETO = saved_veto
    # --hbr: hbr_check on made-up ends, at HEAP_MB 16 (16 MiB = 0x1000000) and X64_CPUS CPUs.
    def hbr_text(refusals=1, rounds=1, charged=0x1000000 - 0x2000, held=0x1000, takers=None, lines=1, aborts=1,
                 panic=False):
        b = ("heap budget: takes 40, refusals %x, gives 9, rounds %x, round skips 0, round retries 0, charged %x, "
             "held %x, CPUs that took %x, takes after a switch 0 (hex)\n"
             % (refusals, rounds, charged, held, X64_CPUS if takers is None else takers))
        return ("heap: HEAP_MB 10 MiB; an object's scalar and trace regions below 4 GiB each\n" +
                ("PANIC *** *** *** x\n" if panic else "") + "scc_rt_abort: code 2: heap\n" * aborts + b * lines)
    low = 0x1000000 - X64_CPUS * 0x1000 - 0x1000  # bumped below the floor: stranded bytes refused
    hbr_cases = [
        ("hbr: refusal at the floor", {}, "ok"),
        ("hbr: refusal with bytes stranded", {"charged": low + 0x1000, "held": 0x1000}, "FAILED"),
        ("hbr: two rounds for one refusal", {"rounds": 2}, "FAILED"),
        ("hbr: no round, refusal at the floor (a retry)", {"rounds": 0}, "ok"),
        ("hbr: a PANIC", {"panic": True}, "FAILED"),
        ("hbr: a PANIC, no budget line and no abort", {"panic": True, "lines": 0, "aborts": 0}, "FAILED"),
        ("hbr: a worker took on no CPU of its own", {"takers": X64_CPUS - 1}, "VOID"),
        ("hbr: no refusal", {"refusals": 0, "rounds": 0}, "VOID"),
        ("hbr: no budget line", {"lines": 0}, "VOID"),
        ("hbr: two budget lines", {"lines": 2}, "VOID"),
        ("hbr: two aborts", {"aborts": 2}, "VOID"),
    ]
    for name, kw, want in hbr_cases:
        got = hbr_check(hbr_text(**kw))[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # markq_test_check (MARKQ_SELFTEST and its two NEGs): (name, lines, neg, (ok, void)).
    global MARKQ_NEG
    mq = ["markq selftest: %s: ok" % c for c in MARKQ_TEST_CHECKS]
    mq_done = "markq selftest: done, failures %d"
    mq_void = "markq selftest: A's stale CAS lost (tag): VOID (needs 2 CPUs)"
    def mq_fail(c):
        return [("markq selftest: %s: FAILED" % c) if l == "markq selftest: %s: ok" % c else l for l in mq]
    for name, lines, neg, want in [
            ("markq: all ok", mq + [mq_done % 0], None, (True, False)),
            ("markq: a check FAILED", mq_fail("count conserved (pool = lists)") + [mq_done % 1], None, (False, False)),
            ("markq: a check missing", mq[:2] + mq[3:] + [mq_done % 0], None, (False, False)),
            ("markq: out of order", [mq[1], mq[0]] + mq[2:] + [mq_done % 0], None, (False, False)),
            ("markq: no done line", mq, None, (False, False)),
            ("markq: a PANIC", mq + [mq_done % 0, "PANIC *** *** *** markq_pool_x64.cc:1: x"], None, (False, False)),
            ("markq: one CPU, VOID", mq[:4] + [mq_void, mq_done % 0], None, (True, True)),
            ("markq: list_no_tag, tag line FAILED", mq_fail("A's stale CAS lost (tag)") + [mq_done % 1], "list_no_tag",
             (True, False)),
            ("markq: list_no_tag, tag line ok", mq + [mq_done % 0], "list_no_tag", (False, False)),
            ("markq: list_no_tag, another line FAILED too",
             mq_fail("every chunk seen once per pop")[:4] + ["markq selftest: A's stale CAS lost (tag): FAILED", mq_done % 2],
             "list_no_tag", (False, False)),
            ("markq: pool_no_return, growth FAILED", mq_fail("grown 2 frames, returned 2") + [mq_done % 1], "pool_no_return",
             (True, False)),
            ("markq: pool_no_return, growth ok", mq + [mq_done % 0], "pool_no_return", (False, False))]:
        MARKQ_NEG = neg
        r = markq_test_check("\n".join(lines) + "\n")
        got = (r[0], r[1])
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    MARKQ_NEG = None
    ok = markq_self_test() and ok
    print("self-test: %s" % ("PASS" if ok else "FAIL"))
    return ok


def image_dir(isa, nic):
    """The directory of the image a run boots: --devmem's own, else the ISA's."""
    return os.path.join(EFI, isa + ("-dom" if DOMAINS_ON else "") + ("-hneg%d" % HANDLE_NEG if HANDLE_NEG else "") +
                         ("-dwneg%d" % DOM_WAIT_NEG if DOM_WAIT_NEG else "") + ("-sidetest" if DOM_SIDE_TEST else "") +
                         ("-domaudit" if DOM_ALLOC_AUDIT else "") + ("-limneg" if ALLOC_LIM_NEG else "") +
                         ("-limnegr" if ALLOC_LIM_NEG_RUN else "") +
                         ({"": "", "abandon_uncounted": "-danegab", "unrecorded_uncounted": "-danegun"}[DOM_AUDIT_NEG]) +
                        ({0: "", 1: "-domtest", 2: "-domtest2", 3: "-domtest3", 4: "-domtest4", 5: "-domtest5", 6: "-domtest6", 7: "-domtest7"}[DOM_TEST]) +
                        ("-pairneg" if PAIR_NEG else "") + ("-frneg" if FR_NEG else "") +
                        ("-k7neg%d" % K7_NEG if K7_NEG else "") +
                        ("-k5handoff%d" % K5_HANDOFF if K5_HANDOFF else "") +
                        ("-k7b%d" % K7B if K7B else "") +
                        ("-k5neg%d" % K5_NEG if K5_NEG else "") +
                        ("-glive%d" % GLIVE_ROW if GLIVE_ROW else "") +
                        ("-w%d" % GLIVE_W if GLIVE_W else "") +
                        ("-gliveneg%d" % GLIVE_NEG if GLIVE_NEG else "") +
                        ("-k4neg%d" % K4_NEG if K4_NEG else "") + ("-k4strict" if K4_SLAB_STRICT else "") +
                        ("-k7brp" if K7BR_PROBE else "") +
                        ("-domneg%d" % DOM_NEG if DOM_NEG else "") +
                        ("-slotfault%d" % K10_SLOT_FAULT if K10_SLOT_FAULT else "") +
                        ("-healfault%d" % HEAL_FAULT if HEAL_FAULT and not HEAL_TEST else "") +
                        ("-healneg1" if HEAL_NEG else "") + ("-healneg4" if HEAL_NEG_ROUND else "") +
                        ("-healneg6" if HEAL_NEG_CNT else "") +
                        ("-healt20" if HEAL_T20 else "") + ("-healtime" if HEAL_TIMING else "") +
                        ("-healt24" if HEAL_T24 else "") +
                        ("-devmem" if nic == "devmem" else "") +
                        ("-vouched" if LEND_MODE == "vouched" else "") + ("-d2" if D2 and not K6_SUFFIX else "") +
                        {None: "", "plain": "-irqtest", "pf": "-irqpf"}[IRQ_TEST] +
                        ("-irblock" if IR_BLOCKING else "-irremap" if IR_TEST else "") +
                        ("-irap" if IR_TO_AP else "") + ("-irapneg" if IR_TO_AP_NEG else "") +
                        ("-irlmove" if IR_LINE_MOVE else "") + ("-irlmoveneg" if IR_LINE_MOVE_NEG else "") +
                        ("-irltorn" if IR_LINE_TORN else "") + ("-irltornneg" if IR_LINE_TORN_NEG else "") +
                        ("-irtable" if IR_TABLE_TEST else "") + ("-irtbig" if IR_TABLE_BIG else "") +
                        ("-irtableneg-" + IR_TABLE_NEG if IR_TABLE_NEG else "") +
                        ("-dmarneg-" + DMAR_NEG if DMAR_NEG else "") +
                        ("-allunits" if ALL_UNITS else "") +
                        ("-reginval" if REG_INVAL else "") +
                        ("-fwqi%d" % FW_QI_TEST if FW_QI_TEST else "") +
                        ("-line%d" % LINE_TEST if LINE_TEST else "") +
                        ("-awaittest" if AWAIT_TEST else "") +
                        ("-dbtest" if DB_TEST else "") +
                        ("-hedgetest%d" % HEDGE_TEST if HEDGE_TEST else "") +
                        ("-unpark%d" % UNPARK_TEST if UNPARK_TEST else "") +
                        ("-alloctest" if ALLOC_TEST else "") + ("-apc" if ALLOC_PLACE_COUNT else "") +
                        ("-dompubtest" if DOM_PUB_TEST else "") + ("-linerectest" if LINE_REC_TEST else "") + ("-lineheal" if LINE_HEAL_TEST else "") +
                        (("-stackbtest" if STACKB_MODE == 1 else "-stackbtest%d" % STACKB_MODE) if STACKB_TEST else "") +
                        ("-stackbneg%d" % STACKB_NEG_N[STACKB_NEG] if STACKB_NEG else "") + ("-lhchainneg" if LINE_HEAL_CHAIN_NEG else "") +
                        ("-sbhold" if STACKB_HOLD else "") +
                        ("-dompubneg-" + DOM_PUB_NEG if DOM_PUB_NEG else "") +
                        ("-domrettest" if DOM_RET_TEST else "") + ("-domretneg-" + DOM_RET_NEG if DOM_RET_NEG else "") +
                        ("-domfree" if DOM_FREE_TEST else "") + ("-domfreeneg-" + DOM_FREE_NEG if DOM_FREE_NEG else "") +
                        ("-domfreeveto" if DOM_FREE_VETO else "") + ("-domfreetest" if DOM_FREE_TEST else "") +
                        ("-lenvtest" if LINE_ENV_TEST else "") + ("-lxd%d" % LINE_XCHG_DRILL if LINE_XCHG_DRILL else "") +
                        ("-lhd%d" % LINE_HEAL_DRILL if LINE_HEAL_DRILL else "") + ("-lenvl" if LINE_ENV_L else "") +
                        ("-lenvneg%d" % LINE_ENV_NEG if LINE_ENV_NEG else "") +
                        ("-endhold%d" % END_HOLD_TEST if END_HOLD_TEST else "") +
                        ({0: "", 1: "-pagetest", 2: "-pagetest2", 3: "-pagetest3"}[PAGE_TEST]) +
                        ({0: "", 1: "-frametest", 2: "-frametest2", 3: "-frametest3"}[FRAME_TEST]) +
                        ("-los" if LOS else "") + ("-lostest" if LOS_TEST else "") + ("-losparktest" if LOS_PARK else "") +
                        ("-losneg-" + LOS_NEG if LOS_NEG else "") + ("-losneg-" + LOS_PARK_NEG if LOS_PARK_NEG else "") +
                        ("-losneg-" + LOS_COLLECT_NEG if LOS_COLLECT_NEG else "") +
                        ("-r30neg-" + R30_NEG if R30_NEG else "") +
                        ("-heaptest" if HEAP_TEST else "") + ("-heapneg-" + HEAP_NEG if HEAP_NEG else "") + ("-hbr0" if HEAP_ROUNDS0 else "") + ("-hbmix" if HEAP_BUDGET_MIX else "") +
                        ("-hrs" if HEAP_RUN_STORM else "") + ("-hrw" if HEAP_RELEASE_WAIT else "") + ("-htw" if HEAP_TAKE_WAIT else "") + ("-hsh" if HEAP_SAME_HINT else "") + {0: "", 1: "-hmr", 2: "-hmf"}[HEAP_MAXRUN] + ("-hrel" if HEAP_RELEASE else "") + ("-hdz" if HEAP_DIRTY_CHECK else "") + ("-hrace" if HEAP_RACE else "") + ("-bk%d" % BLOCK_KB if BLOCK_KB != 256 else "") +
                        K6_SUFFIX + ("-d2" if D2 and K6_SUFFIX else "") +
                        ("-statneg" if STAT_NEG else "") + ("-carveneg" if CARVE_NEG else "") +
                        ({0: "", 1: "-permneg", 2: "-permneg2", 3: "-permneg3"}[FRAME_PERM_NEG]) +
                        ("-heaptime" if HEAP_TIME else "") +
                        ("-dbgassert" if DEBUG_ASSERT else "") +
                        ("-nozero" if STACK_NEG and not STACK_CACHE_NEG else "") +
                        ("-nomem" if STACK_NEG_NOMEM else "") + ("-tablerefuse" if TABLE_REFUSE else "") +
                        ("-windowone" if STACK_WINDOW_ONE else "") + ("-restablerefuse" if RES_TABLE_REFUSE else "") +
                        ("-bumptables" if STACK_BUMP_TABLES else "") +
                        {"": "", "no_cas": "-nocas", "no_zero_cached": "-nozerocached"}[STACK_CACHE_NEG] +
                        ("-slt%d" % STACK_LOCK_TEST if STACK_LOCK_TEST else "") +
                        ("-slneg-" + STACK_LOCK_NEG if STACK_LOCK_NEG else "") +
                        {0: "", 1: "-threadtest", 2: "-threadtest2", 3: "-threadtest3",
                         4: "-threadtest4", 5: "-threadtest5", 6: "-threadtest6",
                         7: "-threadtest7"}[THREAD_TEST] +
                        ("-compute" if THREAD_COMPUTE else "") +
                        ({4: {"leak_stack": "-leakstack", "lose_range": "-loserange", "lose_res": "-loseres", "no_end_wait": "-noendwait", "slow_exit": "-slowexit",
                              "keep_no_zero": "-keepnozero", "keep_unmap": "-keepunmap", "keep_miscount": "-keepmiscount",
                              "reserve_cap": "-reservecap", "bump_floor": "-bumpfloor", "bump_floor_stack": "-bumpfloorstack"}.get(THREAD_NEG, "-nocommit"),
                          5: {"charge_4x": "-charge4x", "charge_2x": "-charge2x",
                              "spawn_no_slice": "-spawnnoslice"}.get(THREAD_NEG, "-nopreempt"),
                          6: "-nocharge" if THREAD_NEG == "no_charge" else "-lagkept",
                          0: "-allocblkskip"}.get(THREAD_TEST, "-negr12")
                         if THREAD_NEG else "") +
                        {0: "", 1: "-timertest", 2: "-timertest2", 3: "-timertest3", 4: "-timertest4"}[TIMER_TEST] +
                        ("-tlneg" + TIMER_NEG.replace("_", "") if TIMER_NEG else "") +
                        ("-tslack%d" % TIMER_SLACK if TIMER_SLACK else "") +
                        {"": "", "w_doubled": "-ptnegwd", "block_with_permit": "-ptnegbp"}[PARK_TEST_NEG] +
                        ("-alarmtest" if ALARM_TEST else "") +
                        ("-alarmneg%d" % ALARM_NEG_N[ALARM_NEG] if ALARM_NEG else "") +
                        ("-alarmcap" if ALARM_CAP else "") +
                        ("-lapic" if TIMER_LAPIC else "") +
                        ("-cpucap%d" % CPU_CAP if CPU_CAP else "") + ("-cpucapneg" if CPU_CAP_NEG else "") +
                        ("-smptest" if SMP_TEST else "") +
                        ("-smpparkrace" if SMP_PARK_RACE else "") +
                        ("-ustoptest%d" % UNIT_STOP_TEST if UNIT_STOP_TEST else "") +
                        ("-ustop" + UNIT_STOP_NEG.replace("_", "") if UNIT_STOP_NEG else "") +
                        {None: "", "1": "-lplace", "no_moving": "-lplaceneg"}[LINE_PLACE] +
                        ("-lcap" if LINE_CAP else "") + ("-lcapneg-" + LINE_CAP_NEG if LINE_CAP_NEG else "") +
                        {None: "", "no_ipi": "-smpnoipi", "masked_call": "-smpmasked", "locked_round": "-smplocked",
                         "switch_locked": "-smpswitchlocked", "no_answer": "-smpnoanswer"}[SMP_NEG] +
                        {None: "", "idle_noclaim": "-spawnnoclaim", "glive_plain": "-spawnliveplain",
                         "home_skip": "-spawnhomeskip", "hand_as_wake": "-spawnhandwake",
                         "take_order": "-spawntakeorder", "drop_wake": "-spawndropwake"}[SPAWN_NEG] +
                        ("-t7storm" if SPAWN_STORM else "") +
                        {None: "", "1": "-t7lat", "slot_spin": "-t7latspin"}[SPAWN_LAT] +
                        ("-t7slotx" if SLOT_EXHAUST else "") +
                        {None: "", "no_steal": "-slotnosteal", "no_state_test": "-slotnostate"}[SLOT_NEG] +
                        ("-tline" if TIMER_LINE else "") +
                        ("-pbound" if PARK_BOUND else "") +
                        {None: "", "always": "-drive", "never": "-drivenever", "in-cycle": "-drivecycle"}[DRIVE] +
                        ("-noend" if DRIVE_NO_END else
                         "-noredrive" if SCHED_NO_REDRIVE else
                         "-ctnoguard" if DRIVE_CT_NOGUARD else
                         "-lkrefused" if DRIVE_LOOKUP_REFUSED else "") + ("-ctguard" if DRIVE_CT_GUARD else "") +
                        ("-sched" if SCHED_DRIVE else "") + {0: "", 1: "-wdkspin", 2: "-wdkspin2"}[SCHED_WD_KSPIN] +
                        ("-slice%d" % SLICE_US if SLICE_US != 1000 else "") +
                        ("-zeroneg-" + ZERO_NEG.replace(",", "-") if ZERO_NEG else "") +
                        {0: "", 1: "-zxdom", 2: "-zxdomnw"}[ZERO_XDOM] + ("-zxkneg" if ZERO_XDOM_KNEG else "") +
                        ("-zorph" if ZERO_ORPHAN else "") +
                        ("-zchk" if ZERO_CHECK else "") +
                        ("-heapneg-" + ZERO_CHECK_NEG if ZERO_CHECK_NEG else "") + ("-dtime" if DRIVE_TIMING else "") +
                        ("-dline" if DTIME_LINE else "") + ("-dlineneg1" if DTIME_LINE_NEG else "") +
                        ("-dnic" if DTIME_NICWAKE else "") + ("-dnicneg1" if DTIME_NICWAKE_NEG else "") +
                        ("-dsplit" if DTIME_SPLIT else "") + ("-dsplitneg1" if DTIME_SPLIT_NEG else "") +
                        ("-ddepth" if DTIME_DEPTH else "") +
                        ("-dredrive" if DTIME_REDRIVE else "") + ("-dredriveneg1" if DTIME_REDRIVE_NEG else "") + ("-dplace" if DTIME_PLACE else "") +
                        ("-dcause" if DTIME_CAUSE else "") + ("-dcauseneg1" if DTIME_CAUSE_NEG else "") +
                        ("-ddriver" if DTIME_DRIVER else "-dwake" if DTIME_WAKE else "") +
                        ("-ddriverneg1" if DTIME_DRIVER_NEG else "") +
                        ("-dshareneg%d" % DTIME_SHARE_NEGS[DTIME_SHARE_NEG] if DTIME_SHARE_NEG else "") +
                        ("-nouperms" if isa == "x64" and not UNIT_PERMS else "") +
                        ("-upermtest%d" % UNIT_PERM_TEST if UNIT_PERM_TEST else "") +
                        ("-upneg%d" % UNIT_PERMS_NEG if UNIT_PERMS_NEG in (1, 2) else "") +  # 3: the default image
                        ("-pcineg-" + PCI_NEG if PCI_NEG else "") +
                        ("-fn" if XHC else "") +  # build.sh's FNPKG_FUNCTION (-fn), after -pcineg
                        {0: "", 1: "-tlbtest", 2: "-tlbtest2", 3: "-tlbtest3"}[TLB_TEST] + ("-tlbneg-" + TLB_NEG if TLB_NEG else "") + ("-tlbkick" if TLB_KICK else "") +
                        ("-stackwtest" if STACKW else "") + ("-stackwneg-" + STACKW_NEG if STACKW_NEG else "") +
                        ("-rseqtest" if RSEQ_TEST else "") + {0: "", 1: "-rseqstorm", 2: "-rseqmech"}[RSEQ_STORM] + ("-rseqboard" if RSEQ_BOARD else "") +
                        ("-rseqneg-" + RSEQ_NEG if RSEQ_NEG else "") + ("-kwclamp" if RSEQ_KWIN_CLAMP else "") +
                        ("-colours" if COLOURS else "") + ("-colourneg%d" % COLOUR_NEG if COLOUR_NEG else "") + ("-afcslow" if ALLOC_FAST_NEG_SLOW else "") +
                        {"": "", "dom_wide": "-afcdw"}[ALLOC_FAST_DOM_NEG] +
                        ("-healtest" if HEAL_TEST else "") + ("-healdrill" if HEAL_DRILL else "") +
                        ("-healfault%d" % HEAL_FAULT if HEAL_FAULT and HEAL_TEST else "") +
                        ("-healneg%d" % HEAL_NEG_RAW if HEAL_NEG_RAW else "") +
                        ("-kcolourtest%d" % KABI_COLOUR_TEST if KABI_COLOUR_TEST else "") +
                        ("-kcolourneg%d" % KABI_COLOUR_NEG if KABI_COLOUR_NEG else "") +
                        ("-tidt" if TID_TEST else "") + ("-tidneg1" if TID_NEG else "") +
                        ("-irmneg1" if IRM_NEG else "") +
                        ("-bd5neg1" if BD5_NEG else "") + ("-idleneg1" if IDLE_NEG else "") +
                        ("-phtneg-" + PHASE_THREAD_NEG if PHASE_THREAD_NEG else "") +
                        ("-lvbrawtest" if LVB_RAW_TEST else "") +
                        (("-phase" if GC_DRIVER_PRODUCT else "-phase-phasetest") if PHASE else "") + ("-phf%d" % PHASE_FLIPS if PHASE_FLIPS != 64 else "") +
                        ("-phus%d" % PHASE_FLIP_US if PHASE_FLIP_US != 1000 else "") +
                        ("-phfcpu%d" % PHASE_FLIPPER_CPU if PHASE_FLIPPER_CPU else "") +
                        ("-phscale" if PHASE_SCALE else "") +
                        ("-phrd%d" % PHASE_ROUND_DELAY_US if PHASE_ROUND_DELAY_US else "") + ("-pheager" if PHASE_EAGER else "") + ("-phc3a" if PHASE_C3A else "") + ("-phspin" if PHASE_SPIN else "") +
                        ("-phrf" if PHASE_RF else "") + ("-phrff%d" % PHASE_RF_FRAC if PHASE_RF and PHASE_RF_FRAC != 8 else "") +
                        ("-phrfb%d" % PHASE_RF_BURST_US if PHASE_RF_BURST_US and PHASE_RF_BURST_US != PHASE_FLIP_US else "") +
                        ("-phrfneg-" + PHASE_RF_NEG if PHASE_RF_NEG else "") +
                        ("-phaseneg-" + PHASE_NEG if PHASE_NEG else "") + ("-phcol" if PHASE_COLOURS else "") +
                        ("-phcolneg-" + PHASE_COLOURS_NEG if PHASE_COLOURS_NEG else "") +
                        {0: "", 1: "-gcmarker", 2: "-marker" if MARKER_PRODUCT else "-gcmarkert"}[GC_MARKER_TEST] + ("-mkdomneg%d" % MARKER_DOM_NEG if MARKER_DOM_NEG else "") + ("-healneg%d" % HEAL_NEG_MARK if HEAL_NEG_MARK else "") + ("-gvdneg%d" % GC_VERIFY_DOM_NEG if GC_VERIFY_DOM_NEG else "") + ("-linerecneg%d" % LINE_REC_NEG_N[LINE_REC_NEG] if LINE_REC_NEG else "") + ("-mdhold" if MARKER_DOM_HOLD else "") + ("-dcycneg%d" % DOM_CYCLE_NEG if DOM_CYCLE_NEG else "") + ("-nestep" + NE_STEP if NE_STEP else "") + ("-fliplines" if FLIP_LINES else "") + ("-rcl" if RECLAIM else "") + ("-frag" if FRAG_TRACE else "") + {0: "", 1: "-at", 2: "-at2"}[ALLTHREADS] + ("-atneg1" if ALLTHREADS_NEG else "") + ("-rclp" if RECLAIM_PRODUCT else "") + ("-gcdrvneg-" + GC_DRIVER_NEG if GC_DRIVER_NEG else "") + ("-gcdrvt-endmasked" if GC_DRIVER_END_MASKED else "") + ("-gcdrvt-permitheld" if GC_DRIVER_PERMIT_HELD else "") + ("-gcdrvt-emptylist" if GC_DRIVER_EMPTY_LIST else "") + ("-gcdrvt-unruninterior" if GC_DRIVER_UNRUN_INTERIOR else "") + ("-gcdrvt-unrunreal" if GC_DRIVER_UNRUN_REAL else "") + ("-gcdrvt-unrunhold" if GC_DRIVER_UNRUN_HOLD else "") + ("-gcdrvt-yieldhold" if GC_DRIVER_YIELD_HOLD else "") + ("-awfc" if ALLOC_WAIT_FORCE_CAPPED else "") + ("-awsc" if ALLOC_WAIT_SETTLE_CHECK else "") + ("-awew" if ALLOC_WAIT_EARLY_WAKE else "") + ("-mkyoung" if MARKER_NEG == 20 else "-mkneg%d" % MARKER_NEG if MARKER_NEG else "") + ("g%d" % MARKER_NEG18_GEN if MARKER_NEG18_GEN else "") + ("r" if MARKER_NEG18_RUN else "") + ("-mkcen" if MARKER_CENSUS else "") + ("-mqsc" if MARKQ_STATS_CHECK else "") + ("-mqneg-" + MARKQ_NEG.replace("_", "") if MARKQ_NEG else "") + ("-mqtest%d" % MARKQ_TEST if MARKQ_TEST else "") + ("-tamsgap%d" % MARKER_TAMS_GAP if MARKER_TAMS_GAP else "") + ("-tagp%d" % HEAL_TAG_PERIOD if HEAL_TAG_PERIOD else "") + ("-tagpneg1" if HEAL_TAG_NEG else "") + ("-twt" if MARK_TW_TIME else "") + ("-cpumaskneg1" if CPU_MASK_NEG else "") + ("-cpumaskprobe" if CPU_MASK_PROBE else "") + ("-ccheck" if CLOSURE_CHECK else "") + ("-ccheckneg%d" % CLOSURE_CHECK_NEG if CLOSURE_CHECK_NEG else "") + ("-nedgeneg%d" % NAME_EDGE_NEG if NAME_EDGE_NEG else "") + ("-gclpneg" if GC_LOADPASS_NEG else "") +
                        ("-gclmneg" if GC_LOADMAPS_NEG else "") + ("-loadbumpneg" if LOAD_BUMP_NEG else "") + ("-loadbumpidneg" if LOAD_BUMP_ID_NEG else "") + {None: "", "identity": "-uroneg", "window": "-uronegw", "text": "-uronegt"}[UNIT_RO_NEG] + ("-domgcbumpneg" if DOMGC_BUMP_NEG else "") + ("-nodomneg26" if KABI_NODOM_NEG else "") +
                        ("-pairsuse" if GC_PAIRS_USE_TEST else "") +
                        ("-msneg%d" % MS_NEG if MS_NEG else "") + ("-mstest%d" % MS_TEST if MS_TEST else "") +
                        ("-utrap" + UNIT_TRAP_PATCH if UNIT_TRAP_PATCH else "") + {None: "", "no_route": "-utrapneg1", "fs_tcb": "-utrapneg2"}[UNIT_TRAP_NEG] + ("-utraplate" if UNIT_TRAP_LATE else "") + ("-utrapline" if UNIT_TRAP_LINE else "") + ("-utrapstk" if UNIT_TRAP_STK else "") +
                        ({"short": "-smneg1", "norun": "-smneg2"}.get(SIDEMAP_NEG, "")) + ("-trapist1" if TRAP_IST1 else "") +
                        {None: "", "force": "-mtrrforce", "uc_ram": "-mtrrucram", "pat_ram": "-mtrrpatram"}[MTRR_NEG] +
                        ("" if MTRR_REFUSE else "-mtrrreport") +  # last but the board's, as in build.sh
                        ("-bnodma" if BOARD_NO_DMA else "") + ("-binv" if BOARD_INV_TIME else ""))


# --unit-trap-patch KIND / --unit-trap-neg NAME: the UNIT_TRAP_PATCH=KIND / UNIT_TRAP_NEG=NAME image (build.sh; unit_trap_patch.py): hello (spawn4's
# workers for thr) patched to raise a CPU exception in unit code after its line; judge it with --unit-end utrap:V (or trap:V under no_route).
UNIT_TRAP_PATCH = None
UNIT_TRAP_NEG = None
UNIT_TRAP_LATE = False  # --unit-trap-late (with --unit-stop-test 4): the UNIT_TRAP_LATE=1 image
UNIT_TRAP_LINE = False  # --unit-trap-line (with --line-test 1): the UNIT_TRAP_LINE=1 image, which ends at the first bind's handler
UNIT_TRAP_STK = False  # --unit-trap-stk (with --thread-test 4): the UNIT_TRAP_STK=1 image, which ends at the probe thread's first store


# --snoop-control: intel-iommu reports Snoop Control (ECAP.SC), so the stub sets
# SNP in its device-memory leaf entries; PASS also needs its line saying so.
SNOOP_CONTROL = False
SNOOP_LINE = {True: "dmar: snoop control (ECAP.SC 1): device-memory leaf entries set SNP",
              False: "dmar: no snoop control (ECAP.SC 0): SNP stays 0"}


# --dmar-await-test: the image DMAR_AWAIT_TEST=1 build.sh x64 builds.
AWAIT_TEST = False
AWAIT_LINE = rb"dmar await test: gave up after 0x([0-9a-fA-F]+) ms of TSC time"
AWAIT_HALT = b"dmar: the unit never completed: "


def await_test(wait):
    """Boots the DMAR_AWAIT_TEST image with a virtio-net function (so the stub
    hands it out and programs the remapping unit) and checks that the first
    wait gives up after about one second of TSC time (900 to 3000 ms: TCG's
    TSC follows host time loosely), prints the stub's usual message, and that
    the CPU then stays at one pc (halted). The unit must not run."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, "plain", None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        for _ in range(100):
            if os.path.exists(mon) or p.poll() is not None:
                break
            time.sleep(0.1)
        time.sleep(wait)
        if p.poll() is not None:
            print("x64 await test: FAIL (QEMU exited with %d)" % p.returncode)
            return False
        pcs = []
        for _ in range(4):
            pcs.append(pc_of(monitor(mon, ["info registers"])[0], "x64"))
            time.sleep(0.3)
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    m = re.search(AWAIT_LINE, raw)
    ms = int(m.group(1), 16) if m else None
    halted = AWAIT_HALT in raw
    i = raw.find(AWAIT_HALT)
    what = raw[i + len(AWAIT_HALT):].split(b"\n")[0].decode(errors="replace") if halted else ""
    unit_ran = b"scc_rt_exit_process" in raw
    stable = None not in pcs and len(set(pcs)) == 1
    ok = ms is not None and 900 <= ms <= 3000 and halted and not unit_ran and stable
    print("x64 await test: %s (gave up after %s ms; halt message %s%s; unit ran %s; pc samples %s)" %
          ("PASS" if ok else "FAIL", ms, "seen" if halted else "MISSING",
           (" (" + what + ")") if what else "", "yes" if unit_ran else "no",
           ",".join("0x%x" % x if x is not None else "?" for x in pcs)))
    return ok


# W1 (build.sh UNIT_PERMS=1, the default; stub/unit_perms_x64.cc): every x64 boot needs the boot
# line with no page writable and executable, no mismatch, the routine table read-only
# (--unit-perms is accepted and changes nothing; --no-unit-perms boots the UNIT_PERMS=0
# -nouperms image and checks no line); --unit-perm-test N (1: store to read-only data, 2: call
# into it, 3: store to text, 4: store to writable data, which must work, "store done", then call
# into it, 5: store to read-only data through its identity mapping, 6: call into it there, 7: store
# to the text's first page through its identity mapping, 8: call into it there) needs
# that line, the test's line and then a page fault (vector e) with error code
# UNIT_PERM_FAULT[N] and cr2 the address the test named, before any banner of the unit;
# --unit-perms-neg N (1: text_rw, 2: no_ap_nxe) needs the boot check's (1) or an AP's (2) PANIC;
# 3 (a unit with a PT_LOAD both PF_W and PF_X) needs LoadRawUnit's refusal and no boot line.
# Morestack's load-time rules (stub/gctab_x64.cc, MorestackRefusal). Every x64 run needs the
# self-check's morestack line (MS_LINE): the rules passed and tests (a)/(b) gave 1 1 1 0 at
# ms_start, +15, +32 and ms_ret, or the unit has no stack growth. --ms-neg N (the image built
# with RAW_UNIT_MS_PATCH=N, ms_patch.py) needs the refusal naming N's rule (MS_NEG_RULE) and
# the stub's "raw unit refused" line, and no morestack line. --ms-test 1 (MSTEST=1) needs, on
# top of the run's checks, the line "mstest: walks N, found 0, deepest D" and no PANIC;
# --ms-test 2 (MSTEST=2) needs n1's line (the walk finds the synthetic record, (a) and (b) do
# not) and then the cross-check's PANIC.
MS_NEG = 0
MS_TEST = 0
MS_LINE = (r"^gc tables: morestack: (?:the template, calls slots 10 and 9; (\d+) calls checked; "
           r"in body at \+0 \+15 \+32 \+33: 1 1 1 0|none \(no stack growth\))$")
MS_NEG_RULE = {1: "body",
               2: "callers: a call goes to no function, trampoline or morestack",
               3: "callees: the first call is not the slot-10 trampoline",
               4: "callees: the first call is not the slot-10 trampoline",
               5: "callees: the first call is not the slot-10 trampoline",
               6: "bounds",
               7: "callers: a call key not after a direct call",
               8: "body",
               9: "callees: the second call is not the slot-9 trampoline"}
MSTEST_LINE = r"^mstest: walks (\d+), found 0, deepest (\d+)$"
MSTEST_ENDS = (r"^mstest: walk ends: fp 0 (\d+), fp misaligned (\d+), 4096 bound (\d+); "
               r"not walked: \(a\)/\(b\) 1 (\d+), refused (\d+)$")
MSTEST_N1 = "mstest: n1: walk 1, (a)(b) 0"
MSTEST_PANIC = "morestack test (c) found a frame"


def ms_line_check(serial):
    """The morestack line of the GC self-check (ok, the lines)."""
    m = re.search(MS_LINE, serial, re.M)
    return m is not None, [m.group(0) if m else "gc tables: morestack line MISSING or WRONG"]


def mstest_check(serial):
    """MSTEST=1's line (ok, the lines)."""
    m = re.search(MSTEST_LINE, serial, re.M)
    e = re.search(MSTEST_ENDS, serial, re.M)
    ok = (m is not None and e is not None and "PANIC *** *** *** " not in serial and
          MSTEST_PANIC not in serial and
          int(m.group(1)) == sum(int(e.group(k)) for k in (1, 2, 3)))
    return ok, [m.group(0) if m else "mstest line MISSING", e.group(0) if e else "mstest ends line MISSING"]


def ms_fault_check(serial):
    """--ms-neg N or --ms-test 2 (ok, the lines)."""
    lines = [l for l in serial.splitlines()
             if l.startswith(("gc tables: self-check FAILED", "gc tables: morestack", "raw unit refused",
                              "mstest")) or "PANIC" in l]
    if MS_NEG:
        want = "gc tables: self-check FAILED: morestack is not the template (%s)" % MS_NEG_RULE[MS_NEG]
        ok = (re.search("^" + re.escape(want) + "$", serial, re.M) is not None and
              re.search(r"^raw unit refused: its GC tables fail the self-check$", serial, re.M) is not None and
              re.search(MS_LINE, serial, re.M) is None)
        return ok, lines[:4]
    ok = (re.search("^" + re.escape(MSTEST_N1) + "$", serial, re.M) is not None and
          "PANIC *** *** *** " in serial and MSTEST_PANIC in serial and
          serial.find(MSTEST_N1) < serial.find(MSTEST_PANIC))
    return ok, lines[:4]


def ms_fault_test(wait):
    """A --ms-neg or --ms-test 2 run: boot, wait, read the serial. The unit is refused, or the
    stub PANICs in the self-check, so there is no banner or exit check."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        time.sleep(wait)
        if p.poll() is not None:
            print("x64 morestack: FAIL (QEMU exited with %d)" % p.returncode)
            return False
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    copy = os.environ.get("KRAKEN_SERIAL_COPY")
    if copy:
        open(copy, "wb").write(raw)
    ok, lines = ms_fault_check(raw.decode(errors="replace").replace("\r\n", "\n"))
    for l in lines:
        print(l)
    print("x64 morestack %s: %s" % ("neg %d" % MS_NEG if MS_NEG else "test %d" % MS_TEST,
                                    "PASS" if ok else "FAIL"))
    return ok


# The marker and the GC maps reader's test images (build.sh): --marker-image (GC_MARKER=1, -marker: the marker,
# with --domains), --gc-marker-image (GC_MARKER_TEST=2, -gcmarkert: the same marker without DOMAINS, a test image),
# --gc-marker-test (GC_MARKER_TEST=1, the marking-image refusal alone); below, GC_MARKER_TEST == 2 means either
# marker image (the marker's code is built),
# --gc-loadpass-neg (GC_LOADPASS_NEG=skip), --gc-loadmaps-neg (GC_LOADMAPS_NEG=skip),
# --kabi-nodom-neg (KABI_NODOM_NEG=leave26), --gc-pairs-use-test (GC_PAIRS_USE_TEST=1: the image
# only; the rows read its "gc pairs use test:" line). --unit-refused TEXT (x64): a run whose unit must be
# refused before it starts: the serial must have the line "raw unit refused: TEXT", every
# --want-line TEXT as a whole line, and no PANIC; there is no banner or unit check.
GC_MARKER_TEST = 0  # 1 --gc-marker-test, 2 --gc-marker-image or --marker-image
MARKER_PRODUCT = False  # --marker-image: GC_MARKER=1
# --marker-neg N (with --gc-marker-image): MARKER_NEG's image (build.sh, -mknegN: 1 no_scan_check,
# 2 scan_check_cas_only, 3 walker_unmasked, 4 no_place_tolerance, 5 no_reclamp, 6 term_one_round,
# 7 grey_push_unmasked, 9 no_yield_results (8, term_flag_late, is removed); with --colours 10 no_field_recolour,
# 11 no_root_recolour, 12 two_colours, 13 no_source_map; with --marker-census 19 skip_tams_if_pending; 20
# young_marked, -mkyoung: young objects marked, its term prints `mterm: term rounds now R, ...`); the row
# reads its PANIC line, if any.
MARKER_NEG = 0
# --marker-dom-neg N (with --gc-marker-image, --domains and --colours; -mkdomnegN): the marker's
# domain-side negative controls (build.sh MARKER_DOM_NEG: 1 stale_start, 2 interior, 3 no_zero, 4 skip_live, 5 null_live, 6 start_ahead,
# 7 no_frame_pairs, 8 plain_begin, 9 fp_skip_dead, 10 fp_scoped_as_dead, 11 no_dead_recolour, 12 vo_cap64).
MARKER_DOM_NEG = 0
# --gc-verify-dom-neg 1 (the same image with --allthreads; -gvdneg1): build.sh GC_VERIFY_DOM_NEG=fp_skip_dead.
GC_VERIFY_DOM_NEG = 0
# --dead-branch ROW (with --gc-marker-image, --domains, --colours, --reclaim and --allthreads 2): the frame-pair
# dead-branch rows on the units of runtime/efi/units/dom (rows.sh builds each image). Prints
# "dead branch ROW: MET", "NOT MET (why)" or "VOID (why)"; the run passes only on MET. NL1 and NL2 end in the audit's
# PANIC, so for them the row's verdict is the run's.
DEAD_BRANCH = None
DEAD_BRANCH_ROWS = ("K1", "K2", "N3", "KL0", "KL0s", "NL1", "NL2")
AUDIT_PANIC = "reclaim: audit: an object the oracle reached is unmarked in a candidate group"
# --heal-neg-mark N (with --gc-marker-image, --domains and --colours; -healnegN, N 9-14): build.sh HEAL_NEG's
# marker-image values (9 name_uncounted, 10 names_never_close, 11 names_every_attempt, 12 dead_no_name,
# 13 dead_stale_return, 14 heal_no_record_edge). With --ne-step, 13 is rc's negative image and 14 rk's
# (ne_step_check).
HEAL_NEG_MARK = 0
# --marker-dom-hold (with --gc-marker-image, --domains and --colours; -mdhold): build.sh MARKER_DOM_HOLD=1.
MARKER_DOM_HOLD = 0
# --dom-cycle-neg N (the same image with --allthreads; -dcycnegN): build.sh DOM_CYCLE_NEG (1 overlap, 2 drive).
DOM_CYCLE_NEG = 0
# --ne-step NAME (with --gc-marker-image, --domains and --colours; -nestepNAME): build.sh NE_STEP=rh|rc|rk, the
# name-edge step driver (stub/ne_step_x64.cc) and its unit (runtime/efi/units/dom/dl11h, dl11c, dl11k). Its lines start "ne step:",
# judged by ne_step_check. It needs --smp 2 or more: the actor is placed off CPU 0, the flipper's.
NE_STEP = ""
# The actor's gate calls in each script (ne_step_x64.cc kRows): rh's gate 4 and rc's and rk's gate 5 hold the loaded
# copy.
NE_STEP_GATES = {"rh": 4, "rc": 5, "rk": 5}
# Set by run when the driver stopped its script (a "the row reads VOID" line) and nothing else failed: the verdict is
# VOID (exit 3), to be run again, not FAIL.
NE_STEP_VOID = False
# --markq-test N (with a marker image): the MARKQ_SELFTEST=N image (build.sh, -mqtestN; markq_selftest_x64.cc); N 1,
# the chunk-pool self-test, is read by markq_test_check, and the drills 2-5 by --markq ROW. --markq-neg NAME (with a
# marker image): the MARKQ_NEG=NAME image (-mqneg-NAME, underscores dropped); with --markq-test 1, list_no_tag or
# pool_no_return, whose named line must read FAILED and every other line ok. --markq-stats-check (with a marker
# image): the MARKQ_STATS_CHECK=1 image (-mqsc).
MARKQ_TEST = 0
MARKQ_NEG = None
MARKQ_STATS_CHECK = False
MARKQ_VOID = False
MARKQ_TEST_CHECKS = [
    "reserve on the empty list (2 chunks per CPU)",
    "every chunk seen once per pop",
    "count conserved (pool = lists)",
    "grown 2 frames, returned 2",
    "A's stale CAS lost (tag)",
]
MARKQ_NEG_LINE = {"list_no_tag": "A's stale CAS lost (tag)", "pool_no_return": "grown 2 frames, returned 2"}


def markq_test_check(serial):
    """The MARKQ_SELFTEST image's lines (and its two NEGs'): every check once, in order, `ok`, then
    `done, failures 0`; with MARKQ_NEG the named check `FAILED`, the others `ok`, and `done, failures 1`. The stale-CAS
    check reads VOID (the run is VOID, not FAIL) on one CPU. Any PANIC is a failure. (ok, void, the lines)."""
    lines = re.findall(r"^markq selftest: [^\n]*$", serial, re.M)
    panic = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    if panic:
        return False, False, lines + panic[:1]
    void = "markq selftest: A's stale CAS lost (tag): VOID (needs 2 CPUs)" in lines
    bad = MARKQ_NEG_LINE.get(MARKQ_NEG)
    want = []
    for c in MARKQ_TEST_CHECKS:
        if void and c == "A's stale CAS lost (tag)":
            want.append("markq selftest: %s: VOID (needs 2 CPUs)" % c)
        else:
            want.append("markq selftest: %s: %s" % (c, "FAILED" if c == bad else "ok"))
    want.append("markq selftest: done, failures %d" % (1 if bad and not (void and bad == "A's stale CAS lost (tag)") else 0))
    return lines == want, void, lines


# --marker-census (with --gc-marker-image and --colours): MARKER_CENSUS=1's image (build.sh, -mkcen; mark_x64.h):
# checked: the colour line's `young window not grey 0` and the heal line's census `stale live 0` (with
# --marker-neg 19 the row reads them instead: the check is not applied).
MARKER_CENSUS = False
# --marker-tams-gap N (with --gc-marker-image and --colours): MARKER_TAMS_GAP_US=N's image (build.sh,
# -tamsgapN); the marker line adds the spins and the black arm's count (mark_x64.h).
MARKER_TAMS_GAP = 0
# --heal-tag-period N (with --gc-marker-image and --colours): HEAL_TAG_PERIOD=N's image (build.sh, -tagpN);
# --heal-tag-neg (with it): HEAL_TAG_NEG=no_sweep's (-tagpneg1). The marker heal line adds the tag census.
HEAL_TAG_PERIOD = 0
HEAL_TAG_NEG = False
# --mark-tw-time (with --gc-marker-image and --colours): MARK_TW_TIME=1's image (build.sh, -twt; mark_x64.h);
# one "marker tw time" line follows the marker heal line (its place is checked; its numbers are read by the row).
MARK_TW_TIME = False
# --cpu-mask-neg (with --gc-marker-image, --colours and --phase): CPU_MASK_NEG=no_write's image (build.sh,
# -cpumaskneg1), which must PANIC at a dispatch (the row reads it). --cpu-mask-probe (the same; not with
# --cpu-mask-neg): CPU_MASK_PROBE=1's image (-cpumaskprobe); its "cpu mask:" line follows the phase rf line.
CPU_MASK_NEG = False
CPU_MASK_PROBE = False
# --marker-neg18-gen K (with --marker-neg 18): MARKER_NEG18_GEN=K's image (build.sh, -mkneg18gK).
MARKER_NEG18_GEN = 0
# --marker-neg18-run (with --marker-neg18-gen): MARKER_NEG18_RUN=1's image (build.sh, -mkneg18gKr).
MARKER_NEG18_RUN = False
# --closure-check (with --gc-marker-image and --colours): GC_CLOSURE_CHECK=1's image (build.sh, -ccheck;
# stub/closure_check_x64.h); its "closure:" line follows the marker heal line. --closure-check-neg:
# GC_CLOSURE_CHECK_NEG=drop_root's image (-ccheckneg1), which must PANIC at a term (the row reads it).
# --closure-check-neg-pair (with --domains): GC_CLOSURE_CHECK_NEG=drop_pair's image (-ccheckneg2), the same.
# --closure-check-neg-name (with --domains): GC_CLOSURE_CHECK_NEG=drop_name's image (-ccheckneg3), the same.
# --closure-check-neg-l (with --los): GC_CLOSURE_CHECK_NEG=drop_l's image (-ccheckneg6), the same.
# --closure-check-neg-heap-pair (with --domains): GC_CLOSURE_CHECK_NEG=drop_heap_pair's image (-ccheckneg5), the same.
# The "closure:" line carries the record arm's "; records checked C missing M"; with --domains it ends with the
# pair arm's counts ("; pairs read R followed F ...").
CLOSURE_CHECK = False
CLOSURE_CHECK_NEG = 0  # 1 drop_root, 2 drop_pair, 3 drop_name, 5 drop_heap_pair, 6 drop_l
# --name-edge-neg N (with --closure-check and --domains; -nedgenegN): build.sh NAME_EDGE_NEG's image (1 spawn_plain,
# 2 yield_plain, 3 adopt_no_edge), one marker name edge reverted; the closure check's record arm must PANIC naming the
# record (the row reads it).
NAME_EDGE_NEG = 0
# --handle-neg N (with --domains; -hnegN): build.sh HANDLE_NEG's image (1 mint_colour0, 2 walk_no_record_arm,
# 3 field_no_record_recolour, 4 tcb_no_record_arm), one arm of a domain handle's trace-word treatment reverted; the
# row reads which check fails (colour1 for 1, the closure check's record arm for 2-4).
HANDLE_NEG = 0
# --allthreads N (with --reclaim): GC_VERIFY_ALLTHREADS=N's image (-at, -at2; build.sh). With 2 (the audit,
# nothing released) the reclaim line must show groups released 0 and the "reclaim: audit:" line follows it.
# --allthreads-neg: ALLTHREADS_NEG=self_only's image (-atneg1).
ALLTHREADS = 0
ALLTHREADS_NEG = False
# --reclaim (with --gc-marker-image and --gc-verify): GC_RECLAIM_TEST=1's image (-rcl; build.sh,
# stub/reclaim_x64.h): its "reclaim:" report line must show the release the row expects and no oracle veto.
RECLAIM = False
# --reclaim-expect s|l|both (with --reclaim, not --allthreads): the release the row's unit makes, which the end line
# must show. s (the default): released groups of S > 0. l: the line's L part (a LOS image's, ReclaimReport) with
# L released > 0, for a unit whose only garbage is large objects (runtime/efi/units/los/lqr). both: each of them.
RECLAIM_EXPECT = "s"
# --reclaim-product (with --phase, --gc-marker-image and --colours, not --gc-verify or --reclaim): GC_RECLAIM=1's
# image (-rclp; build.sh, stub/reclaim_x64.h): the flipper releases the armed lists. Its lines follow
# "reclaim: cycles": "reclaim: released by the driver:" and "heap: rescans". The driver must release
# (lists and groups > 0, the groups equal to the end line's, nothing refused) and no search may be refused
# at the rescan cap, with DOMAINS as without; under --marker-dom-hold it must release nothing and count
# each armed list refused (held victim). No "release: rounds" line may appear.
# --reclaim-product-quiet (with --reclaim-product): a unit whose live set is constant (lvbloop): also no refused
# cycle, no search that found no group or window, and no refused run window.
RECLAIM_PRODUCT = False
RECLAIM_PRODUCT_QUIET = False
# --alloc-waits (with --reclaim-product): a unit whose allocations are refused: its "wait:" line must show waits > 0,
# every wake by a settle, and no thread still waiting.
ALLOC_WAITS = False
# --alloc-wait-force-capped (with --reclaim-product): ALLOC_WAIT_FORCE_CAPPED=1's image (-awfc; build.sh): the first retry's
# refusal reads as refused at the rescan cap.
ALLOC_WAIT_FORCE_CAPPED = False
# --alloc-wait-settle-check (with --reclaim-product): ALLOC_WAIT_SETTLE_CHECK=1's image (-awsc; build.sh): a settle wake whose
# generation is not settled under reclaim's lock PANICs, so the row fails on that PANIC.
ALLOC_WAIT_SETTLE_CHECK = False
# --alloc-wait-early-wake (with --reclaim-product): ALLOC_WAIT_EARLY_WAKE=1's image (-awew; build.sh): each wait is woken
# once before its generation settles, so its "wait:" line must show waits > 0 and more wakes than settle wakes.
ALLOC_WAIT_EARLY_WAKE = False
# --alloc-retakes (with --reclaim-product): a unit in which another CPU's block take gets a group the flipper released:
# its "reclaim: retakes" line must show retakes and retakes by another CPU each >= 1, and every take in the release's
# generation checked (the heal's TAMS armed, as the release follows it) and young from the group's start. Whether a
# same-generation take happened at all (same generation >= 1) is printed, not judged.
ALLOC_RETAKES = False
# --gc-driver-product (with --reclaim-product, which needs it): GC_RECLAIM's collection driver (stub/gc_driver_x64.cc), the
# image's one flipper, so the image has no -phasetest. After the wait line, ReclaimReport prints exactly one end label
# ("driver: ack" at an exit, "driver: no ack (abort path)" at an abort; "driver: no ack (end masked)" under
# --gc-driver-end-masked) and right after it the driver line. Checked on every end: cycles == taken + held, taken + coalesced +
# pending == the raises (pace + heap + domain + frame), wakes remote <= taken + pending (the request's 0 -> 1 edges), the phase
# line's "of K" == cycles, and its flips == cycles after the ack, cycles or one fewer otherwise (a cycle counted before its flip).
# --gc-driver-remote-wakes adds wakes remote >= 1. --gc-driver-neg-no-pace: GC_DRIVER_NEG=no_pace's image (-gcdrvneg-no_pace):
# raises pace 0, raises heap >= 1 and waits >= 1 (the backstop alone carried the unit). --gc-driver-neg-refuse:
# GC_DRIVER_NEG=refuse's image (-gcdrvneg-refuse): exactly one PANIC, the driver's refusal. The row never reaches the unit's
# end, so it is judged by that PANIC alone, and PASSes on exactly it.
# --gc-driver-end-masked: GC_DRIVER_TEST=end_masked's image (-gcdrvt-endmasked). --gc-driver-permit-held:
# GC_DRIVER_TEST=permit_held's image (-gcdrvt-permitheld; the blocks entered holding a permit), judged as the image P.
# --gc-driver-empty-list: GC_DRIVER_TEST=empty_list's image (-gcdrvt-emptylist; every mark end keeps a list pending),
# judged as the image P, except that without DOMAINS the released groups may be 0 (empty lists can fill every slot).
# --gc-driver-neg-unrun-child: GC_DRIVER_NEG=unrun_child's image (-gcdrvneg-unrun_child; each mark end with a dead candidate
# group tests one more word, an unmarked old object's base, as a never-run child's): no list released, refused (unrun child)
# >= 1, and its "reclaim: unrun-child test words" line >= 1. --gc-driver-unrun-interior: GC_DRIVER_TEST=unrun_interior's
# image (-gcdrvt-unruninterior; that object's header address instead, a word in S that is no base): judged as the image P,
# plus refused (unrun child) 0 and test words >= 1 (with --reclaim-product-quiet, refused cycles 0: no gate word moved).
# --gc-driver-unrun-real: GC_DRIVER_TEST=unrun_real's image (-gcdrvt-unrunreal; the first program spawn is held unqueued, a
# never-run child, its saved r9 an unmarked old object's base at each mark end until one decides): judged as the image P
# (groups may be 0), plus refused (unrun child) >= 1, test words >= 1, a decided cycle on path 4 (refused for the child)
# and the hold released at least two generations later; no decided cycle is a FAIL marked VOID.
# --gc-driver-unrun-hold: GC_DRIVER_TEST=unrun_hold's image (-gcdrvt-unrunhold; the first program spawn is held unqueued,
# its words as spawned): judged as the image P (groups may be 0), plus exactly one "reclaim: unrun-hold:" line, which
# the check prints (held at, released at, mark ends held, lists while held, unrun refusals while held); whether a
# generation began while it was held is the row's. --gc-driver-yield-hold: GC_DRIVER_TEST=yield_hold's image
# (-gcdrvt-yieldhold; the first build_exit returning a name yields there and is held): judged as the image P (groups
# may be 0), plus exactly one "reclaim: yield-hold:" line, which the check prints (forced, missed, early, held at,
# released at, mark ends held); whether the yield was forced at build_exit's return and a generation began while it
# was held is the row's. --unrun-data: refused
# (unrun child) is data on this row. Otherwise every row FAILs on refused (unrun child) > 0.
GC_DRIVER_PRODUCT = False
GC_DRIVER_REMOTE_WAKES = False
GC_DRIVER_NEG = None
GC_DRIVER_END_MASKED = False
GC_DRIVER_PERMIT_HELD = False
GC_DRIVER_EMPTY_LIST = False
GC_DRIVER_UNRUN_INTERIOR = False
GC_DRIVER_UNRUN_REAL = False
GC_DRIVER_UNRUN_HOLD = False
GC_DRIVER_YIELD_HOLD = False
UNRUN_DATA = False
DRIVER_LINE = (r"^driver: raises pace ([0-9a-f]+), heap ([0-9a-f]+), domain ([0-9a-f]+), frame ([0-9a-f]+); coalesced ([0-9a-f]+), "
               r"pending ([0-9a-f]+), taken ([0-9a-f]+), held ([0-9a-f]+), cycles ([0-9a-f]+), wakes remote ([0-9a-f]+); "
               r"rate ([0-9a-f]+) B/ms, release ([0-9a-f]+) ms, live ([0-9a-f]+), room min ([0-9a-f]+), waiters dropped ([0-9a-f]+)$")
DRIVER_LABEL = r"^driver: (ack|no ack \(end masked\)|no ack \(abort path\))$"
DRIVER_REFUSE_PANIC = "driver: a refusal on the driver thread (it never waits)"
# --flip-lines (with either marker image, or the default one): FLIP_LINES=1's image (-fliplines; build.sh,
# stub/marker_roots_x64.cc): a "marker: flip to generation G" line at each flip, for a unit's own lines to be
# placed against; read by the rows that use it, not judged here (the check drops them). Not a class flag.
FLIP_LINES = False
# --frag-trace (with --reclaim): FRAG_TRACE=1's image (-frag; build.sh, stub/reclaim_x64.cc): report-only "frag:"
# lines on S's free groups for runs.
FRAG_TRACE = False
# Set from --colours (not with --gc-verify*, --drive-step, --sched-drive or --alloc-test): slot 0 is SccRtAllocFast
# (build.sh); with --phase its counts line (and in the marker's image its lost-clamp line) is judged.
# --alloc-fast-neg slow (with --phase): ALLOC_FAST_NEG=slow (-afcslow); dom_wide (with --domains):
# the asm's window widened (-afcdw); its TSC length is printed at boot (`alloc fast: wide window N ticks, …`).
# --dom-alloc-audit (with --domains): DOM_ALLOC_AUDIT=1 (-domaudit): DomAllocReport's `over-bumps N`, judged 0,
# or > 0 under --rseq-neg no_kernel_window (the asm's window not sent to its exit: its NEG). --alloc-lim-neg (with it): ALLOC_LIM_NEG=tams_raw
# (-limneg), whose audit PANIC (`lim above soft_end`) ends the run; the runner judges it.
# --alloc-lim-neg-run (with --dom-alloc-audit): ALLOC_LIM_NEG=run_raw (-limnegr): the same PANIC, its raw store made
# right after each run's refill.
# --dom-audit-neg abandon_uncounted|unrecorded_uncounted (with --dom-alloc-audit): DOM_AUDIT_NEG (-danegab/-danegun):
# an abandoned allowance, or a refill with no record, left out of the audit's counts, so its conservation PANIC
# (`allowance bytes not conserved`) at a publication's drop round ends the run; the runner judges it.
# --no-unit-alloc (with --colours and --phase): the image's main is a self-test that replaces the unit and allocates
# through SccRtAlloc only (DOM_PUB_SELFTEST, the domain self-tests), so slot 0 is never called: the counts line is
# still required and printed, and its fast bytes are judged 0, not > 0.
COLOUR_ALLOC_FAST = False
ALLOC_FAST_NEG_SLOW = False
NO_UNIT_ALLOC = False
ALLOC_FAST_DOM_NEG = ""
DOM_ALLOC_AUDIT = False
# --dom-side-test (with --dom-test 3): DOM_SIDE_TEST=1 (-sidetest): the domain wait's side table row, `domains: side:
# frames F parts P pages N zero Z` with F >= 1, P = the side frames F needs (6 record frames each), N >= 1 and Z = N.
# --dom-wait-neg N (with --domains): DOM_WAIT_NEG=N (-dwneg<N>); with --dom-test 3, N = 2 (side_keep) must FAIL the
# side-entry check alone, the self-test FAILED (1).; N = 16 (side_nozero, with --dom-side-test) must show Z < N.
DOM_SIDE_TEST = False
DOM_WAIT_NEG = 0
DOM_SIDE_CHECK = "side: a freed record's entry reads 0 when its slot is taken again"
ALLOC_LIM_NEG = False
ALLOC_LIM_NEG_RUN = False
DOM_AUDIT_NEG = ""
GC_LOADPASS_NEG = False
GC_LOADMAPS_NEG = False
LOAD_BUMP_NEG = False  # --load-bump-neg (LOAD_BUMP_NEG=refuse): the -loadbumpneg image, with --unit-refused
LOAD_BUMP_ID_NEG = False  # --load-bump-id-neg (LOAD_BUMP_NEG=identity): the -loadbumpidneg image, with --unit-refused
UNIT_RO_NEG = None  # --unit-ro-neg identity|window|text (UNIT_RO_NEG): the -uroneg/-uronegw/-uronegt image, with --unit-refused
DOMGC_BUMP_NEG = False  # --domgc-bump-neg (DOMGC_BUMP_NEG=refuse, with --dom-test 6): the K7a cycles FAIL closed, no PANIC
KABI_NODOM_NEG = False
GC_PAIRS_USE_TEST = False
UNIT_REFUSED = None
WANT_LINES = []


def unit_refused_check(serial):
    """--unit-refused's lines (ok, the lines)."""
    want = ["raw unit refused: " + UNIT_REFUSED] + WANT_LINES
    lines, ok = [], True
    for w in want:
        found = re.search("^" + re.escape(w) + "$", serial, re.M) is not None
        ok = ok and found
        lines.append(w if found else "MISSING: " + w)
    panic = [l for l in serial.splitlines() if "PANIC" in l]
    ok = ok and not panic
    return ok, lines + panic[:2]


def unit_refused_test(wait):
    """A --unit-refused run: boot, wait, read the serial. The unit never starts."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        time.sleep(wait)
        if p.poll() is not None:
            print("x64 unit refused: FAIL (QEMU exited with %d)" % p.returncode)
            return False
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    copy = os.environ.get("KRAKEN_SERIAL_COPY")
    if copy:
        open(copy, "wb").write(raw)
    ok, lines = unit_refused_check(raw.decode(errors="replace").replace("\r\n", "\n"))
    for l in lines:
        print(l)
    print("x64 unit refused: %s" % ("PASS" if ok else "FAIL"))
    return ok


UNIT_PERMS = True
UNIT_PERM_TEST = 0
UNIT_PERMS_NEG = 0
UNIT_PERMS_LINE = (r"^unit perms: rx ([0-9a-f]+), r ([0-9a-f]+), rw ([0-9a-f]+), kabi ro 1, wx 0, "
                   r"mismatches 0, alias mismatches 0, nx %d$" % (0 if NO_NX else 1))
UNIT_PERM_FAULT = {1: 0x3, 2: 0x11, 3: 0x3, 4: 0x11, 5: 0x3, 6: 0x11, 7: 0x3, 8: 0x11}
UNIT_PERMS_PANIC = {1: "unit perms: a unit page is writable and executable",
                    2: "unit perms: an AP's EFER.NXE is clear",
                    3: "raw unit refused: a PT_LOAD segment is writable and executable"}


def unit_perms_check(serial):
    """The -uperms image's lines (ok, the lines)."""
    m = re.search(UNIT_PERMS_LINE, serial, re.M)
    if UNIT_PERMS_NEG:
        want = UNIT_PERMS_PANIC[UNIT_PERMS_NEG]
        if UNIT_PERMS_NEG == 3:  # a refusal at load, before any mapping: no PANIC, no perms line
            ok = re.search("^" + re.escape(want) + "$", serial, re.M) is not None and m is None
            return ok, [l for l in serial.splitlines() if l.startswith(("raw unit", "unit perms"))][:3]
        ok = ("PANIC *** *** *** " in serial and want in serial and
              (m is not None) == (UNIT_PERMS_NEG == 2))
        return ok, [l for l in serial.splitlines() if l.startswith("unit perms") or "PANIC" in l][:3]
    if m is None:
        return False, ["unit perms line MISSING or not clean"]
    lines = [m.group(0)]
    if not UNIT_PERM_TEST:
        return int(m.group(1), 16) >= 1, lines
    t = re.search(r"^unit perms: test %d: [a-z -]+ at ([0-9a-f]+)$" % UNIT_PERM_TEST, serial, re.M)
    # The handler's raw frame dump precedes the line on the same row, so no ^.
    trap = re.search(r"cpu exception: vector e error ([0-9a-f]+) rip ([0-9a-f]+) cr2 ([0-9a-f]+)$",
                     serial, re.M)
    if t is None or trap is None:
        return False, lines + ["test or trap line MISSING"]
    lines += [t.group(0), trap.group(0)]
    ok = (int(trap.group(1), 16) == UNIT_PERM_FAULT[UNIT_PERM_TEST] and
          trap.group(3) == t.group(1) and "unit perms: test: NOT refused" not in serial and
          t.start() < trap.start())
    if UNIT_PERM_TEST == 4:
        done = re.search(r"^unit perms: test 4: store done$", serial, re.M)
        ok = ok and done is not None and t.start() < done.start() < trap.start()
        lines.append(done.group(0) if done else "store done line MISSING")
    return ok, lines


def unit_perms_fault_test(wait):
    """A --unit-perm-test or --unit-perms-neg run: boot, wait, read the serial; the stub halts
    or spins in a PANIC, so there is no banner check."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        time.sleep(wait)
        if p.poll() is not None:
            print("x64 unit perms: FAIL (QEMU exited with %d)" % p.returncode)
            return False
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    copy = os.environ.get("KRAKEN_SERIAL_COPY")
    if copy:
        open(copy, "wb").write(raw)
    ok, lines = unit_perms_check(raw.decode(errors="replace").replace("\r\n", "\n"))
    for l in lines:
        print(l)
    print("x64 unit perms %s: %s" % ("test %d" % UNIT_PERM_TEST if UNIT_PERM_TEST else
                                     "neg %d" % UNIT_PERMS_NEG, "PASS" if ok else "FAIL"))
    return ok


# The x64 CPU model; --w16-neg swaps in one without AVX, --no-nx one without NX.
X64_CPU = "max,-nx" if NO_NX else "max"

# --w16-neg: the default x64 image on a CPU without AVX or XSAVE (Westmere).
# W16 (stub_x64.cc, CheckW16) must refuse the machine with its one line
# before boot services are exited, and the stub then halts (InitPlatform
# failed, kraken_stub_state 3): no banner, no unit, the CPU at one pc.
W16_NEG_CPU, W16_REFUSED = "Westmere", b"W16: machine refused (no AVX)"


STACK_NOMEM_LINES = (r"^stack pool: [0-9a-f]+ - [0-9a-f]+, windows [0-9a-f]+, tier-1 classes 16 to 128 KiB, "
                     r"class-0 cache [0-9a-f]+ per CPU\n"
                     r"stack pool self-test: no memory for the test ranges\n"
                     r"[^\n]*\*\*\* PANIC \*\*\* \*\*\* \*\*\* \S*stack_x64\.cc:\d+: the stack pool's self-test failed$")


def stack_nomem_test(wait):
    """--stack-neg-nomem: the STACK_NEG=no_mem image. The self-test's no-memory line, then its
    PANIC, and nothing of the test that writes through a range: no "reused range" line, no
    exception, no banner of a later step."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        for _ in range(100):
            if os.path.exists(mon) or p.poll() is not None:
                break
            time.sleep(0.1)
        time.sleep(wait)
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    serial = raw.decode(errors="replace").replace("\r", "")
    if os.environ.get("KRAKEN_SERIAL_COPY"):
        with open(os.environ["KRAKEN_SERIAL_COPY"], "w", errors="replace") as f:
            f.write(serial)
    m = re.search(STACK_NOMEM_LINES, serial, re.M)
    reused = "stack pool self-test: reused range" in serial
    trap = "cpu exception" in serial
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    # Every PANIC line is the self-test's (the console may repeat it).
    ok = (m is not None and not reused and not trap and bool(panics) and
          all(x.endswith("the stack pool's self-test failed") for x in panics))
    print("x64 stack pool no-memory negative: %s (lines %s; reused-range line %s; exception %s; "
          "PANICs %d)" % ("PASS" if ok else "FAIL", "seen" if m else "MISSING",
                          "SEEN" if reused else "none", "SEEN" if trap else "none", len(panics)))
    if m:
        print(m.group(0))
    return ok


def w16_neg_test(wait):
    global X64_CPU
    X64_CPU = W16_NEG_CPU
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        for _ in range(100):
            if os.path.exists(mon) or p.poll() is not None:
                break
            time.sleep(0.1)
        time.sleep(wait)
        if p.poll() is not None:
            print("x64 w16 negative: FAIL (QEMU exited with %d)\n%s" %
                  (p.returncode, p.stdout.read().decode(errors="replace")))
            return False
        pcs = []
        for _ in range(4):
            pcs.append(pc_of(monitor(mon, ["info registers"])[0], "x64"))
            time.sleep(0.3)
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    refused = W16_REFUSED in raw
    failed = b"InitPlatform failed" in raw
    banner = BANNER.encode() in raw
    trap = b"cpu exception" in raw
    stable = None not in pcs and len(set(pcs)) == 1
    ok = refused and not banner and not trap and stable
    print("x64 w16 negative (-cpu %s): %s (refusal line %s; InitPlatform failed %s; banner %s; "
          "trap %s; pc samples %s)" %
          (W16_NEG_CPU, "PASS" if ok else "FAIL", "seen" if refused else "MISSING",
           "seen" if failed else "not seen", "SEEN" if banner else "none",
           "SEEN" if trap else "none",
           ",".join("0x%x" % x if x is not None else "?" for x in pcs)))
    return ok


# --db-test: the image DB_SELFTEST=1 build.sh x64 builds; its row labels, in
# order (stub/db_selftest_x64.cc, DbSelfTest).
DB_TEST = False
DB_TEST_ROWS = ["trap N=0", "trap N=16", "trap N=256", "trap mem256", "cold N=0", "cold N=256",
                "cold rnd", "cold min", "warm lk", "dram 1", "dram chase20",
                "irq-arm N=16", "irq-arm N=256", "dr7 write", "int rt", "ipi rt"]
DB_TEST_DONE = "dbt: done, failures 0, "


def db_test(wait):
    """Boots the DB_SELFTEST image (no devices handed out) and waits up to
    `wait` seconds for its last line; then checks every row (present, in
    order, not FAILED), "failures 0", no trap frame, no unit output and the
    CPU at one pc (halted). The times are printed, not checked."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, None, None)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    serial_path = os.path.join(tmp, "serial.txt")
    raw = b""
    try:
        deadline = time.time() + wait
        while time.time() < deadline and p.poll() is None:
            time.sleep(1.0)
            if os.path.exists(serial_path):
                raw = open(serial_path, "rb").read()
                if b"dbt: done, failures " in raw:  # pass or fail, the test is over
                    time.sleep(1.0)
                    break
        if p.poll() is not None:
            print("x64 db test: FAIL (QEMU exited with %d)" % p.returncode)
            return False
        pcs = []
        for _ in range(4):
            pcs.append(pc_of(monitor(mon, ["info registers"])[0], "x64"))
            time.sleep(0.3)
        raw = open(serial_path, "rb").read()
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    serial = re.sub(r"\r\n?", "\n", raw.decode(errors="replace"))
    lines = re.findall(r"^dbt: [^\n]*$", serial, re.M)
    for l in lines:
        print(l)
    rows = [l[len("dbt: "):] for l in lines]
    got = [r for r in rows if any(r.startswith(n + " ") for n in DB_TEST_ROWS)]
    order_ok = [next(n for n in DB_TEST_ROWS if r.startswith(n + " ")) for r in got] == DB_TEST_ROWS
    none_failed = all("FAILED" not in l for l in lines)
    done = any(l.startswith(DB_TEST_DONE) for l in lines)
    trap = re.search(r"^cpu exception: [^\n]*$", serial, re.M)
    unit_ran = "scc_rt_exit_process" in serial
    stable = None not in pcs and len(set(pcs)) == 1
    # Each line ends " ck=N": the sum of its digit runs before that, mod 9973;
    # the last line's "ck sum S" is the sum of the other lines' N. Within 100
    # columns, so that the screen does not wrap.
    def ck_of(l):
        body, _, ck = l.rpartition(" ck=")
        return body, int(ck) if ck.isdigit() else None
    cks = [ck_of(l) for l in lines]
    ck_ok = bool(lines) and all(
        c is not None and sum(int(x) for x in re.findall(r"\d+", b[len("dbt: "):])) % 9973 == c
        for b, c in cks)
    m = re.search(r", ck sum (\d+)$", cks[-1][0]) if lines else None
    ck_ok = ck_ok and m is not None and int(m.group(1)) == sum(c for _, c in cks[:-1])
    width_ok = all(len(l) <= 100 for l in lines)
    ok = (order_ok and none_failed and done and trap is None and not unit_ran and stable and
          ck_ok and width_ok)
    print("x64 db test: %s (rows %d of %d%s; done %s; check values %s; width %s; trap %s; "
          "unit ran %s; pc samples %s)" %
          ("PASS" if ok else "FAIL", len(got), len(DB_TEST_ROWS), "" if order_ok else ", WRONG",
           "yes" if done else "NO", "ok" if ck_ok else "WRONG",
           "ok" if width_ok else "OVER 100", trap.group(0) if trap else "none",
           "yes" if unit_ran else "no",
           ",".join("0x%x" % x if x is not None else "?" for x in pcs)))
    return ok


# --xhc [evro] --nocollect-test | --domains [--wait S]: the xHCI driver unit (runtime/efi/units/xhc, README.md) on
# q35 + intel-iommu (caching mode on, interrupt remapping, snoop control) + one qemu-xhci at 00:05.0
# (MSI, no MSI-X, 12 USB2 and 4 USB3 ports) with a keyboard, a mouse and a tablet attached. The image (the xhc
# units are --gc none, so the image that collects nothing, --nocollect-test):
# NOCOLLECT_TEST=1 RAW_UNIT=runtime/efi/units/xhc/xhc_q3 RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000
# FNPKG_FUNCTION=00:05.0 (-tline-fn); --domains: DOMAINS=1 DOMAINS_K6=1 DOMAINS_OPASS=1 in place of NOCOLLECT_TEST
# (-dom-k6-opass). LEND_MODE stays enforced. evro: the unit xhc_q3_evro (the unit's own IOMMU negative
# q8() = 3: the event ring segment mapped read-only for the controller), which must end with the
# controller's write refused by the IOMMU at the "q8ev" page and the unit's error XHC_EVRO_ERR.
XHC = False
XHC_PORTS = [9, 10, 11]  # the xHCI port numbers of the three devices (USB2 ports 5-7 after the 4 USB3)
XHC_ARGV = ["-device", "qemu-xhci,id=xa,msi=on,msix=off,p2=12,p3=4,addr=05.0",
            "-device", "usb-kbd,usb_version=1,bus=xa.0,port=5",
            "-device", "usb-mouse,bus=xa.0,port=6", "-device", "usb-tablet,bus=xa.0,port=7"]
XHC_EVRO_ERR = 0x14  # "a completion did not come" (xhc_q3.u, the result codes), as the first dry run showed
XHC_STOP = b"dmar: faults at the unit's end: "
# --xhc fat32 [wneg] | fat12 | fat16 | exfat | fsinfo | fewclus | uas: the unit xhc_q3_fat (mass storage, large step
# and FAT step on) with a usb-storage device on root port 8 (xHCI port 12) holding a GPT disk that units/xhc/mkfat.py
# makes (partition 1 at LBA 2048). fat32: the boot volume the unit takes; all its files are read. The others are
# the refusals of the decided boot-volume rule (BOT + FAT32 only; units/xhc/README.md): fat12 and fat16 (refused at
# the type line, "fbad 09"), exfat ("fbad 0a"), fsinfo, fsinfo_struct, fsinfo_trail, fsinfo_none and bpb16 (a
# FAT32 disk with FSInfo's lead, struct or trail signature cleared, no FSInfo sector, or a root entry count:
# "fbad 0b"), mbr (the FAT32 volume in partition 1 of an MBR table, type 0Ch, as a stock stick ships: today's
# unit refuses an MBR table, "fbad 03", before any type line), fewclus (formatted FAT32 with fewer than 65525 clusters, so FAT16 by the count, "fbad 09"): each must end
# its port with error 50 ("perr 0c32") and the summary "unit FAIL err 32", after the same storage lines and SCSI
# rules as fat32 and before any file line. uas: the fat32 disk behind QEMU's usb-uas device (no bulk-only
# interface): the unit must refuse it ("mnob 0c<subclass><protocol>", error 52) and the trace holds no SCSI
# command. bare: the FAT32 volume from sector 0 with no partition table ("superfloppy"), which today's unit
# accepts ("fpt n 0") and reads like fat32. mbr_eb: mbr's disk with sector 0 starting EBh 63h 90h (as common MBR
# boot code does): today's unit takes it for a bare volume ("fpt n 0") and refuses its sector 0 as a BPB it does
# not read ("fbad 04"). mbr, mbr_eb and bare record today's behaviour for the layout decision.
# The disk is attached read-only (readonly=on): its sha256 must equal
# the pinned one before and after the run. QEMU traces the device's SCSI commands; the run may show no
# write-type opcode, no command with a to-device data phase and no bulk OUT data, and the unit's own commands
# (every command after the firmware's reset-separated block) must be in XHC_SCSI_ALLOW. wneg: the unit xhc_q3_fat_wneg (a hand-edited
# text: the FAT step's READ(10) opcode 28h made 2Ah, WRITE(10)), which PASSes when the trace catches that
# write-type opcode from the unit, the disk is unchanged and the FAT step does not finish.
XHC_DISK = None
XHC_WNEG = False
XHC_MSC_PORT = 12
XHC_DISK_SHA = {"fat32": "3bb9ec5127e9962e52eb3182ecf485687197a068506bfab37d363efd91ec6796",
                "fat12": "1281a63b6559cac935c9b60d5e689d498832fddf1564fd628eafd860ad1828f3",
                "fat16": "a2b2196a9b2e75295a50278ca0f5c6a8762b81e1b22cde1c39dfa38b75ffa0d8",
                "exfat": "66022328f4bfb633a7583d120f4fe3f6fcd6d92d13f4b519e9503edcd7a0bfe7",
                "fsinfo": "71031d23b728ffa214646dfd45eac6f232ad1216570fd9c6a8b69d596d4d3cd4",
                "fsinfo_struct": "13ece909c9c0197fb708a77962fd67d67c2a54badd76b88a751faa8be9e41821",
                "fsinfo_trail": "09d6c601b69efe136b05a89869cafed3a6f20238922b0e6b89b7dfa589b20a50",
                "fsinfo_none": "0fda617cbe0740619f24979991a86916fe1477dfe24443e52c04fb984b351857",
                "bpb16": "af212c0f5b1674a16016575092ad192c81d5741b38d9acc9754a02ab31f03e35",
                "fewclus": "cd9e391d28c21a55e3ab8d5c27bdf90588d706c465c3183cbdb34ed4416302f3",
                "mbr": "e05e87676cada980c81fbf3ab6b0d03e7d701d5a50d1e20523f1d1adbce8ca86",
                "bare": "3ae2a586f5d5ce46ae4cdfbe48b16a021289b81933682785b283523982e66ac7",
                "mbr_eb": "f2b0a82628bc290dc8ffc9c09c82b07256e0f34d31388cdce3afb2cfaa4a93f4"}
XHC_DISK_SHA["uas"] = XHC_DISK_SHA["fat32"]
# mkfat.py's arguments per mode, and the refusals' "fbad" codes (the unit's FAT step, xhc_q3.u's fatOn comment).
XHC_DISK_MK = {"fat32": ["gpt", "32"], "fat12": ["gpt", "12"], "fat16": ["gpt", "16"], "exfat": ["gpt", "exfat"],
               "uas": ["gpt", "32"], "mbr": ["mbr", "32"], "bare": ["none", "32"],
               "mbr_eb": ["mbr", "32", "--neg", "mbr_eb"]}
XHC_DISK_MK.update({n: ["gpt", "32", "--neg", n] for n in ("fsinfo", "fsinfo_struct", "fsinfo_trail", "fsinfo_none",
                                                           "bpb16", "fewclus")})
XHC_REFUSE = {"fat12": "09", "fat16": "09", "exfat": "0a", "fsinfo": "0b", "fsinfo_struct": "0b", "fsinfo_trail": "0b",
              "fsinfo_none": "0b", "bpb16": "0b", "fewclus": "09", "mbr": "03", "mbr_eb": "04"}
XHC_REFUSE_ERR = 0x32  # the FAT step's refusals end the port with error 50
XHC_UAS_ERR = 0x34  # a class-08h interface that is not bulk-only: error 52 ("mnob")
XHC_SCSI_ALLOW = {0x00, 0x03, 0x12, 0x25, 0x28}  # TEST UNIT READY, REQUEST SENSE, INQUIRY, READ CAPACITY, READ(10)
XHC_SCSI_WRITES = {0x04: "FORMAT UNIT", 0x0a: "WRITE(6)", 0x15: "MODE SELECT(6)", 0x2a: "WRITE(10)",
                   0x2e: "WRITE AND VERIFY(10)", 0x35: "SYNCHRONIZE CACHE(10)", 0x3b: "WRITE BUFFER",
                   0x3f: "WRITE LONG(10)", 0x41: "WRITE SAME(10)", 0x42: "UNMAP", 0x55: "MODE SELECT(10)",
                   0x89: "COMPARE AND WRITE", 0x8a: "WRITE(16)", 0x8e: "WRITE AND VERIFY(16)",
                   0x91: "SYNCHRONIZE CACHE(16)", 0x93: "WRITE SAME(16)", 0xaa: "WRITE(12)", 0xae: "WRITE AND VERIFY(12)"}
XHC_SCSI_EVENTS = ("scsi_req_parsed", "scsi_req_build_sense", "usb_msd_reset", "usb_msd_maxlun", "usb_msd_data_out")
# Per disk: its blocks, and the unit lines it must print (mkfat.py's .want values and the disk's own bytes: the
# reads of block 0 and blocks 2-7 with their checksums, the large step's two reads, the FAT step's lines).
XHC_FAT_WANT = {
    "fat32": (98304, [
        "mrd 0001000200\nmsum 4943061b99365b95",
        "mrd 0206000c00\nmsum 4c90503cd7b8668a",
        "mdone 0c",
        "mbig 00100080010000\nmsum 0000000000000000\nmpat 00000000",
        "mbig 00a00801100200\nmsum 474535a19eab3548\nmpat 00000000",
        "mbdone 0c",
        "fpt g 00000800",
        "ftyp 200171d8",
        "fdir 02",
        "ffil 0000006401\nmsum 1a130cf99931eef5",
        "ffil 0103200001\nmsum ffff9c0050848e00",
        "ffil 0201000080\nmsum ffffe0007466f000",
        "ffil 0318000002\nmsum fffd000043be8000",
        "ffil 0400000000\nmsum 0000000000000000",
        "fdone 0c",
    ]),
    "fat12": (65536, [
        "mrd 0001000200\nmsum bf430412f9363d10",
        "mrd 0206000c00\nmsum 4c8fd03cd63d668a",
        "mbig 00100080010000\nmsum 0000000000000000\nmpat 00000000",
        "mbig 00a00801100200\nmsum 8966f3c8ee85d10d\nmpat 00000000",
        "mbdone 0c",
        "fpt g 00000800\nftyp 0c0007ba\nfbad 09\nperr 0c32",
    ]),
    "fat16": (65536, [
        "mrd 0001000200\nmsum bf430412f9363d10",
        "mrd 0206000c00\nmsum 4c8fd03cd63d668a",
        "mbdone 0c",
        "fpt g 00000800\nftyp 10003dc7\nfbad 09\nperr 0c32",
    ]),
    "exfat": (65536, [
        "mrd 0001000200\nmsum bf430412f9363d10",
        "mrd 0206000c00\nmsum 4c8fd03cd63d668a",
        "mbdone 0c",
        "fpt g 00000800\nfbad 0a\nperr 0c32",
    ]),
    "mbr": (98304, [
        "mrd 0001000200\nmsum 71b5414abcfc9734",
        "mrd 0206000c00\nmsum 0000000000000000",
        "mbdone 0c",
        "fbad 03\nperr 0c32",
    ]),
    "mbr_eb": (98304, [
        "mrd 0001000200\nmsum 7245a535052e8cb4",
        "mrd 0206000c00\nmsum 0000000000000000",
        "mbdone 0c",
        "fpt n 0\nfbad 04\nperr 0c32",
    ]),
    "bare": (98304, [
        "mrd 0001000200\nmsum 4e74432930ad7f83",
        "mrd 0206000c00\nmsum 9b6d81e66ea039f5",
        "mbdone 0c",
        "fpt n 0\nftyp 200179f8\nfdir 02",
        "ffil 0000006401\nmsum 1a130cf99931eef5",
        "ffil 0103200001\nmsum ffff9c0050848e00",
        "ffil 0201000080\nmsum ffffe0007466f000",
        "ffil 0318000002\nmsum fffd000043be8000",
        "ffil 0400000000\nmsum 0000000000000000",
        "fdone 0c",
    ]),
    "fewclus": (32768, [
        "mrd 0001000200\nmsum 3543020a59361e98",
        "mrd 0206000c00\nmsum 4c8f503cd4c2668a",
        "mbdone 0c",
        "fpt g 00000800\nftyp 100075c8\nfbad 09\nperr 0c32",
    ]),
}
# The FAT32 disks with one BPB or FSInfo field changed (mkfat.py's BPB/FSInfo negatives): fat32's storage lines,
# then the type line (bpb16's root entry count takes one sector from the data region) and the refusal.
XHC_FAT_WANT.update({n: (98304, XHC_FAT_WANT["fat32"][1][:2] + [
    "mbdone 0c", "fpt g 00000800\nftyp %s\nfbad 0b\nperr 0c32" % ("200171d7" if n == "bpb16" else "200171d8")])
    for n in ("fsinfo", "fsinfo_struct", "fsinfo_trail", "fsinfo_none", "bpb16")})


def xhc_scsi(trace):
    """The SCSI trace's events: (all commands [(opcode, dir)], unit commands, senses, bulk OUT data count, unit
    Get Max LUN count, the trace's shape is the one wanted). The commands fall in blocks separated by device
    resets: the firmware's block (before the boot), then the unit's (it resets the port before it addresses the
    device). Exactly these two blocks are wanted, so every command after the firmware's block is the unit's: a
    unit command before a later reset of its own would make a third block, and fails."""
    ev = []
    for l in trace.splitlines():
        m = re.search(r"scsi_req_parsed target \d+ lun \d+ tag \d+ command (\d+) dir (\d+)", l)
        if m:
            ev.append(("cmd", int(m.group(1)), int(m.group(2))))
            continue
        m = re.search(r"scsi_req_build_sense target \d+ lun \d+ tag \d+ key 0x([0-9a-f]+) asc 0x([0-9a-f]+) "
                      r"ascq 0x([0-9a-f]+)", l)
        if m:
            ev.append(("sense", "%s/%s/%s" % m.groups(), 0))
        elif "usb_msd_reset" in l:
            ev.append(("reset", 0, 0))
        elif "usb_msd_maxlun" in l:
            ev.append(("maxlun", 0, 0))
        elif "usb_msd_data_out" in l:
            ev.append(("dataout", 0, 0))
    blocks, cur, after_reset = [], None, True
    for e in ev:
        if e[0] == "reset":
            after_reset = True
        elif e[0] in ("cmd", "maxlun"):
            if after_reset:
                cur = []
                blocks.append(cur)
                after_reset = False
            cur.append(e)
    shape = len(blocks) == 2 and ev[0][0] == "reset"
    unit = blocks[-1] if shape else [e for b in blocks[1:] for e in b]
    cmds = [(c, d) for k, c, d in ev if k == "cmd"]
    ucmds = [(c, d) for k, c, d in unit if k == "cmd"]
    return (cmds, ucmds, [c for k, c, _ in ev if k == "sense"], sum(1 for e in ev if e[0] == "dataout"),
            sum(1 for e in unit if e[0] == "maxlun"), shape)


def xhc_msc_check(out, text, trace, sha_before, sha_after, bad, info):
    """The storage checks common to every disk mode: the pinned disk, unchanged, and the SCSI trace."""
    want = XHC_DISK_SHA[XHC_DISK]
    if sha_before != want or sha_after != want:
        bad.append("disk sha256 before %s after %s (want both %s)" % (sha_before, sha_after, want))
    cmds, ucmds, senses, dout, umax, reset = xhc_scsi(trace)
    ops = sorted({c for c, _ in cmds})
    uops = sorted({c for c, _ in ucmds})
    info.append("scsi all %d opcodes %s todev %d dataout %d sense %s; unit %d opcodes %s maxlun %d" % (
        len(cmds), ",".join("%02x" % c for c in ops), sum(1 for _, d in cmds if d == 2), dout,
        ",".join(senses) or "-", len(ucmds), ",".join("%02x" % c for c in uops), umax))
    writes = sorted(set(ops) & set(XHC_SCSI_WRITES))
    return cmds, ucmds, writes, dout, umax, reset, uops


XHC_WNEG_ERR = 0x32  # the write negative's unit error (the FAT step's failed read ends the port), as the first dry run showed


def xhc_fat_check(out, text, bad):
    """The unit's mass storage, large-step and FAT-step lines against the disk mkfat.py made (its .want values
    are the XHC_FAT_WANT entries below, from the pinned disk)."""
    pn = XHC_MSC_PORT
    disk_blocks, want = XHC_FAT_WANT[XHC_DISK]
    if not re.search(r"^mscgo %02x[0-9a-f]{4}$" % pn, out, re.M):
        bad.append("no 'mscgo %02x'" % pn)
    mi = re.search(r"^minq ([0-9a-f]{8})$", out, re.M)
    if not mi or int(mi.group(1), 16) & 31 != 0:
        bad.append("minq %s (want a direct-access device)" % (mi.group(1) if mi else None))
    mv = re.search(r"^mven ([0-9a-f]{8})([0-9a-f]{8})$", out, re.M)
    ven = (int(mv.group(1), 16).to_bytes(4, "little") + int(mv.group(2), 16).to_bytes(4, "little")) if mv else b""
    if not ven.startswith(b"QEMU"):
        bad.append("vendor %r (want QEMU)" % ven)
    if "mcap %08x00000200\n" % (disk_blocks - 1) not in out:
        bad.append("no 'mcap' of %d blocks of 512" % disk_blocks)
    for w in want:
        if w + "\n" not in out:
            bad.append("no %r" % w)
    if XHC_DISK in XHC_REFUSE:
        # A refused volume: its fbad line once, no file line, the FAT step not done.
        if out.count("fbad ") != 1 or "fbad %s\n" % XHC_REFUSE[XHC_DISK] not in out:
            bad.append("fbad lines %s (want one, 'fbad %s')" % (re.findall(r"^fbad \S+$", out, re.M), XHC_REFUSE[XHC_DISK]))
        if re.search(r"^(ffil|fdir|fdone) ", out, re.M):
            bad.append("a file, directory or fdone line on a refused volume")
        if XHC_DISK == "exfat" and re.search(r"^ftyp ", out, re.M):
            bad.append("an ftyp line on exFAT (want the refusal before the BPB)")
        if XHC_DISK == "mbr" and re.search(r"^(fpt|ftyp) ", out, re.M):
            bad.append("an fpt or ftyp line on an MBR table (want the refusal before them)")
    ml = re.search(r"devmem: lendable buffers at the unit's end: (\S+), lent (\S+) \(vouched (\S+)\), "
                   r"handed out (\S+), free (\S+)", text)
    if not ml or [int(x, 16) for x in ml.groups()] != [1, 0, 0, 0, 1]:
        bad.append("lendable buffers at the end: %s (want 1, lent 0, free 1)" % (ml.groups() if ml else None))


def xhc_unit_lines(frames, bad):
    """The unit's own lines (its "out" frames): (raw lines, summary match, body without "usb: ")."""
    raw = b"".join(p for k, p in frames if k == "out").decode("ascii", "replace")
    rl = raw.strip("\n").split("\n") if raw.strip("\n") else []
    if not rl or rl[0] != "usb: all numbers are hex":
        bad.append("first unit line %r (want 'usb: all numbers are hex')" % (rl[0] if rl else None))
    ms = re.match(r"^KRAKEN USB SUMMARY: hid ([0-9a-f]{2}) storage ([01])([01])([01]) unit "
                  r"(ok|FAIL err ([0-9a-f]{2}))$", rl[-1]) if rl else None
    if not ms:
        bad.append("last unit line %r (want 'KRAKEN USB SUMMARY: ...')" % (rl[-1] if rl else None))
    body = rl[1:-1] if len(rl) >= 2 else []
    nopfx = [l for l in body if not l.startswith("usb: ")]
    if nopfx:
        bad.append("%d unit lines without 'usb: ' (first %r)" % (len(nopfx), nopfx[0]))
    return rl, ms, [l[5:] if l.startswith("usb: ") else l for l in body]


def xhc_check(raw, neg, dom, msc=None):
    """The --xhc checks over the serial bytes: (ok, lines). msc: (SCSI trace text, disk sha256 before, after)
    for a disk mode (XHC_DISK)."""
    bad, info = [], []
    bi = raw.find(BANNER.encode())
    if bi < 0:
        return False, ["no banner"]
    head = re.sub(r"\r\n?", "\n", raw[:bi].decode(errors="replace"))
    text, frames, errors = parse_frames(raw[bi:])
    text = re.sub(r"\r\n?", "\n", text)
    serial = head + text
    bad += ["frame error: " + e for e in errors]
    rl, ms, body = xhc_unit_lines(frames, bad)
    out = "".join(l + "\n" for l in body)
    ends = [(k, p) for k, p in frames if k in TERMINAL]
    status = frame_value(ends[0][1]) if len(ends) == 1 and ends[0][0] == "exit" else None
    if status is None:
        bad.append("terminal frames %s (want one exit frame)" % [k for k, _ in ends])
    m = re.search(r"^scc_rt_exit_process: status ([0-9a-f]+)$", serial, re.M)
    if not m or status is None or int(m.group(1), 16) != status:
        bad.append("exit line %s, exit frame %s" % (m.group(1) if m else "none", status))
    # Enforced lending, once (devmem_x64.cc); a vouched image fails.
    nlend = len(re.findall(r"^devmem: device [0-9a-f]+: lend mode enforced$", serial, re.M))
    if nlend != 1:
        bad.append("'lend mode enforced' lines %d (want 1)" % nlend)
    if re.search(r"lend mode vouched", serial):
        bad.append("a 'lend mode vouched' line")
    for w in ("translation on", "bus mastering on", "before the unit runs"):
        if not re.search(r"^dmar: faults %s: 0$" % w, serial, re.M):
            bad.append("no 'dmar: faults %s: 0'" % w)
    if not re.search(r"^dmar: faults at the unit's end: [0-9a-f]+$", serial, re.M):
        bad.append("no 'dmar: faults at the unit's end' line")
    mi = re.search(r"^irq: fn MSI, vector [0-9a-f]+: interrupts taken ([0-9a-f]+), pending at exit ([0-9a-f]+)$",
                   serial, re.M)
    taken = int(mi.group(1), 16) if mi else 0
    if not mi or mi.group(2) != "0":
        bad.append("fn MSI line %s (want pending at exit 0)" % (mi.group(0) if mi else "none"))
    # The kernel threads' exits (the threads line only, not any "exits 0").
    if not re.search(r"^threads: [^\n]*, exits 0, ", serial, re.M):
        bad.append("no 'threads: ..., exits 0, ...' line")
    if re.search(r"PANIC|^cpu exception", serial, re.M):
        bad.append("a PANIC or cpu exception line")
    if dom:
        if len(re.findall(r"^devmem: K6 device owners: the root \(start package\), 1 devices$", serial, re.M)) != 1:
            bad.append("K6 owners line not once")
        if not re.search(r"^domains: K3 threads: HOME root set 2 \(ok 2\), ", serial, re.M):
            bad.append("no 'domains: K3 threads: HOME root set 2 (ok 2)' line")
    faults = re.findall(r"^dmar: fault: source (\S+) reason (\S+) (read|write) (\S+)", serial, re.M)
    if neg:
        # The unit's IOMMU negative: the event ring segment read-only, so the controller's first event
        # write is refused at the "q8ev" page, and the No Op's completion never arrives.
        mw = re.search(r"^q8ev ([0-9a-f]{8})$", out, re.M)
        if not mw:
            bad.append("no 'q8ev' line")
        else:
            w = int(mw.group(1), 16)
            if w & 4095:
                bad.append("q8ev %08x not 4 KiB aligned" % w)
            # The fault line names the source as bus:device.function without leading zeros ("0:5.0").
            # Any write in the q8ev page counts (the page base, not the exact address).
            hits = [f for f in faults if f[0] in ("0:5.0", "00:05.0") and f[2] == "write" and
                    int(f[3], 16) & 0xffffffff & ~0xfff == w]
            if hits:
                info.append("IOMMU: wanted fault: %d at %08x, first reason %s" % (len(hits), w, hits[0][1]))
            else:
                bad.append("IOMMU: no write fault from 00:05.0 at %08x (faults %s)" % (w, faults[:3]))
        if "done 0\n" in out:
            bad.append("a 'done 0' line")
        mf = re.search(r"^dmar: faults at the unit's end: ([0-9a-f]+)$", serial, re.M)
        if not mf or int(mf.group(1), 16) == 0:
            bad.append("dmar faults at the unit's end %s (want at least 1)" % (mf.group(1) if mf else "none"))
        if status != XHC_EVRO_ERR:
            bad.append("exit status %s (want %#x)" % (status, XHC_EVRO_ERR))
        if not ms or ms.group(6) is None or int(ms.group(6), 16) != XHC_EVRO_ERR:
            bad.append("summary %r (want unit FAIL err %02x)" % (rl[-1] if rl else None, XHC_EVRO_ERR))
        if not body or body[-1] != "err %02x" % XHC_EVRO_ERR:
            bad.append("last body line %r (want 'err %02x')" % (body[-1] if body else None, XHC_EVRO_ERR))
    elif XHC_WNEG:
        # The hand-edited write negative: the FAT step's first READ(10) goes out as WRITE(10). The trace
        # must show it (a write-type opcode among the unit's commands), the read-only disk stays unchanged,
        # and the FAT step does not finish.
        cmds, ucmds, writes, dout, umax, reset, uops = xhc_msc_check(out, text, *msc, bad, info)
        if not reset:
            bad.append("SCSI trace not one firmware block and one unit block, each after device resets")
        uw = sorted(set(uops) & set(XHC_SCSI_WRITES))
        if uw != [0x2a]:
            bad.append("the unit's write-type opcodes %s (want exactly WRITE(10), 2a)" % ["%02x" % c for c in uw])
        else:
            info.append("SCSI: wanted write-type opcode from the unit: 2a WRITE(10)")
        # No data reached the device: the only to-device commands are the refused WRITE(10)s, with no bulk OUT data.
        todev = sorted({c for c, d in cmds if d == 2})
        if todev not in ([], [0x2a]):
            bad.append("to-device commands %s (want only WRITE(10))" % ["%02x" % c for c in todev])
        if dout:
            bad.append("%d bulk OUT data packet(s)" % dout)
        if re.search(r"^fdone ", out, re.M):
            bad.append("an 'fdone' line")
        if faults:
            bad.append("dmar fault lines %d (first %s)" % (len(faults), faults[0]))
        # QEMU's device refuses the write on the read-only drive: DATA PROTECT, WRITE PROTECTED (07/27/00).
        if "07/27/00" not in xhc_scsi(msc[0])[2]:
            bad.append("no DATA PROTECT sense (07/27/00) in the trace")
        if status != XHC_WNEG_ERR:
            bad.append("exit status %s (want %#x)" % (status, XHC_WNEG_ERR))
        if not ms or ms.group(6) is None or int(ms.group(6), 16) != XHC_WNEG_ERR:
            bad.append("summary %r (want unit FAIL err %02x)" % (rl[-1] if rl else None, XHC_WNEG_ERR))
        if "sum %02x " % XHC_MSC_PORT not in out or not re.search(r"^sum %02x .* cls 08 perr %02x$" % (XHC_MSC_PORT, XHC_WNEG_ERR), out, re.M):
            bad.append("no 'sum %02x ... cls 08 perr %02x' line" % (XHC_MSC_PORT, XHC_WNEG_ERR))
    elif XHC_DISK == "uas":
        # The fat32 disk behind usb-uas: the unit finds a class-08h interface that is not bulk-only, refuses it
        # ("mnob"), and the trace holds no SCSI command at all (nor did the firmware send one); the disk unchanged.
        # The port-level checks of the other modes (the controller's halt/reset/run lines, the HID ports' sum
        # lines) are not repeated here: this row is about the refusal.
        cmds, ucmds, writes, dout, umax, reset, uops = xhc_msc_check(out, text, *msc, bad, info)
        if cmds or dout:
            bad.append("%d SCSI command(s) and %d bulk OUT data packet(s) in the trace (want none)" % (len(cmds), dout))
        mn = re.findall(r"^mnob (%02x)([0-9a-f]{2})([0-9a-f]{2})$" % XHC_MSC_PORT, out, re.M)
        if len(mn) != 1 or mn[0][1] == "06" and mn[0][2] == "50":
            bad.append("mnob lines %s (want one, not subclass 06 protocol 50)" % mn)
        else:
            info.append("USB: wanted refusal: mnob subclass %s protocol %s" % mn[0][1:])
        if re.search(r"^(mscgo|minq|mrd|fpt|ftyp|fbad) ", out, re.M):
            bad.append("a storage line (the unit must not use the interface)")
        if "perr %02x%02x\n" % (XHC_MSC_PORT, XHC_UAS_ERR) not in out:
            bad.append("no 'perr %02x%02x'" % (XHC_MSC_PORT, XHC_UAS_ERR))
        if status != XHC_UAS_ERR:
            bad.append("exit status %s (want %#x)" % (status, XHC_UAS_ERR))
        wsum = "KRAKEN USB SUMMARY: hid 00 storage 111 unit FAIL err %02x" % XHC_UAS_ERR
        if not ms or ms.group(0) != wsum:
            bad.append("summary %r (want %r)" % (rl[-1] if rl else None, wsum))
        if not re.search(r"^sum %02x .* cls 08 perr %02x$" % (XHC_MSC_PORT, XHC_UAS_ERR), out, re.M):
            bad.append("no 'sum %02x ... cls 08 perr %02x' line" % (XHC_MSC_PORT, XHC_UAS_ERR))
        if faults:
            bad.append("dmar fault lines %d (first %s)" % (len(faults), faults[0]))
    else:
        uerr = XHC_REFUSE_ERR if XHC_DISK in XHC_REFUSE else 0
        if XHC_DISK:
            cmds, ucmds, writes, dout, umax, reset, uops = xhc_msc_check(out, text, *msc, bad, info)
            if writes:
                bad.append("SCSI write-type opcode(s) %s" % ", ".join("%02x %s" % (c, XHC_SCSI_WRITES[c]) for c in writes))
            if any(d == 2 for _, d in cmds):
                bad.append("SCSI command(s) with a to-device data phase")
            if dout:
                bad.append("%d bulk OUT data packet(s)" % dout)
            if not reset or not ucmds:
                bad.append("SCSI trace not one firmware block and one unit block, each after device resets")
            if set(uops) - XHC_SCSI_ALLOW:
                bad.append("the unit's opcodes %s outside the allowlist" % ["%02x" % c for c in sorted(set(uops) - XHC_SCSI_ALLOW)])
            if umax:
                bad.append("the unit sent %d Get Max LUN" % umax)
            xhc_fat_check(out, text, bad)
        if faults:
            bad.append("dmar fault lines %d (first %s)" % (len(faults), faults[0]))
        if not re.search(r"^dmar: faults at the unit's end: 0$", serial, re.M):
            bad.append("dmar faults at the unit's end not 0")
        if status != uerr:
            bad.append("exit status %s (want %#x)" % (status, uerr))
        wsum = "KRAKEN USB SUMMARY: hid 00 storage %s unit %s" % ("111" if XHC_DISK else "000",
                                                                 "FAIL err %02x" % uerr if uerr else "ok")
        if not ms or ms.group(0) != wsum:
            bad.append("summary %r (want %r)" % (rl[-1] if rl else None, wsum))
        wlast = "err %02x" % uerr if uerr else "done 0"
        if not body or body[-1] != wlast:
            bad.append("last body line %r (want %r)" % (body[-1] if body else None, wlast))
        for w in ("halt 1", "reset 1", "run 1", "noop 0014", "cwrap 0002", "ewrap 0001") + (() if uerr else ("done 0",)):
            if w + "\n" not in out:
                bad.append("no '%s'" % w)
        if out.count("reset 1\n") != 2:
            bad.append("reset lines %d (want 2)" % out.count("reset 1\n"))
        hw = [int(x, 16) for x in re.findall(r"^hwait ([0-9a-f]{4})$", out, re.M)]
        if len(hw) != 2 or min(hw) < 5:
            bad.append("hwait runs %s (want two, each >= 5)" % hw)
        if taken < 20:
            bad.append("interrupts taken %d (want >= 20)" % taken)
        # Each attached device's port: "port <nn><PORTSC>" with PED (bit 1), a slot, a configured device.
        ports = XHC_PORTS + ([XHC_MSC_PORT] if XHC_DISK else [])
        got = {int(x[:2], 16): int(x[2:], 16) for x in re.findall(r"^port ([0-9a-f]{10})$", out, re.M)}
        if sorted(got) != ports:
            bad.append("port lines for %s (want %s)" % (sorted(got), ports))
        bad += ["port %d not enabled (PORTSC %08x)" % (n, v) for n, v in got.items() if not v & 2]
        slots = {int(x[:2], 16): int(x[2:4], 16) for x in re.findall(r"^slot ([0-9a-f]{6})$", out, re.M)}
        if sorted(slots) != ports or len(set(slots.values())) != len(slots):
            bad.append("slot lines %s (want one distinct slot per port of %s)" % (slots, ports))
        devs = sorted(int(x[:2], 16) for x in re.findall(r"^dev ([0-9a-f]{14})$", out, re.M))
        if devs != ports:
            bad.append("dev lines for %s (want %s)" % (devs, ports))
        if re.search(r"^(refhub|evalctx) ", out, re.M):
            bad.append("a refhub or evalctx line")
        sums = {int(x[0], 16): x for x in re.findall(
            r"^sum ([0-9a-f]{2}) sp ([0-9a-f]) slot ([0-9a-f]{2}) ([0-9a-f]{4}):([0-9a-f]{4}) mps0 ([0-9a-f]{3}) "
            r"cls ([0-9a-f]{2}) (ok|skipE0|refhub|perr [0-9a-f]{2})$", out, re.M)}
        if sorted(sums) != ports:
            bad.append("sum lines for %s (want %s)" % (sorted(sums), ports))
        for pn, x in sums.items():
            cls = "08" if pn == XHC_MSC_PORT and XHC_DISK else "03"  # mass storage, else HID
            pend = "perr %02x" % uerr if uerr and pn == XHC_MSC_PORT else "ok"
            if x[7] != pend or x[6] != cls or x[3] + x[4] == "00000000" or slots.get(pn) != int(x[2], 16):
                bad.append("sum line for port %d: %s" % (pn, " ".join(x)))
        mq = re.search(r"^irq ([0-9a-f]{8}) events ([0-9a-f]{4}) evskip ([0-9a-f]{4})$", out, re.M)
        if not mq or int(mq.group(1), 16) < 20:
            bad.append("irq/events/evskip line %s (want irq >= 20)" % (mq.group(0) if mq else "none"))
        tail = out.strip().split("\n")
        if not re.search(r"^legnone [0-9a-f]{8}$", out, re.M) or len(tail) < 2 or tail[-2] != "legnone 0":
            bad.append("no legnone line from the walk, or 'legnone 0' not before the last line")
    info.append("unit: %d lines, last %r; exit status %s; fn MSI interrupts taken %d; dmar fault lines %d" %
                (len(rl), rl[-1] if rl else None, status, taken, len(faults)))
    return not bad, info + ["FAIL: " + b for b in bad]


def xhc_setup(dom, disk=None, wneg=False):
    """The --xhc image's knobs (image_dir, cmdline): -tline-fn, snoop control; -dom-k6-opass with dom; the
    disk mode and the write negative."""
    global XHC, TIMER_LINE, SNOOP_CONTROL, DOMAINS_ON, K6_SUFFIX, XHC_DISK, XHC_WNEG
    XHC, TIMER_LINE, SNOOP_CONTROL = True, True, True
    XHC_DISK, XHC_WNEG = disk, wneg
    if dom:
        DOMAINS_ON, K6_SUFFIX = True, "-k6-opass"


def xhc_sha(path):
    """A file's sha256 (None for no file)."""
    if path is None:
        return None
    import hashlib
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def xhc_test(wait, neg, dom):
    """Boots the --xhc image, waits up to `wait` seconds for the unit's end (its fault poll line after
    the exit line), then checks (xhc_check). The run ends at that line or at the wait, never later."""
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    img = image_dir("x64", "xhc")
    if not os.path.isfile(os.path.join(img, "esp.img")):
        print("x64: FAIL (no image %s: build it with the --xhc environment)" % img)
        return False
    extra, disk, trace_path = [], None, os.path.join(tmp, "trace.log")
    if XHC_DISK:
        # The disk, made fresh (mkfat.py is deterministic) and attached read-only, with the SCSI trace.
        disk = os.path.join(tmp, "disk.img")
        r = subprocess.run([sys.executable, os.path.join(ROOT, "runtime", "efi", "units", "xhc", "mkfat.py"), disk] +
                           XHC_DISK_MK[XHC_DISK], stdin=subprocess.DEVNULL, capture_output=True, text=True,
                           env=dict(os.environ, PATH=os.environ.get("PATH", "") + ":/usr/sbin:/sbin"))
        if r.returncode != 0:
            # No verdict line: a host without the disk tools (rc 2) or a disk that fails its own checks is not a
            # result of the unit (the stage counts a run with no verdict line as INFRA).
            print("x64 xhc: no disk (mkfat.py rc %d: %s)" % (r.returncode, (r.stdout + r.stderr).strip()[-300:]))
            sys.exit(2)
        extra = ["-drive", "if=none,id=st,format=raw,readonly=on,file=" + disk]
        if XHC_DISK == "uas":
            extra += ["-device", "usb-uas,bus=xa.0,port=8,id=uas", "-device", "scsi-hd,bus=uas.0,scsi-id=0,lun=0,drive=st"]
        else:
            extra += ["-device", "usb-storage,bus=xa.0,port=8,drive=st"]
        for e in XHC_SCSI_EVENTS:
            extra += ["-trace", e]
        extra += ["-D", trace_path]
    sha_before = xhc_sha(disk)
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline("x64", tmp, mon, "xhc", "on") + extra
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    serial_path = os.path.join(tmp, "serial.txt")
    raw, t0, ended = b"", time.time(), False
    try:
        while time.time() - t0 < wait and p.poll() is None:
            time.sleep(1.0)
            if os.path.exists(serial_path):
                raw = open(serial_path, "rb").read()
                if XHC_STOP in raw:
                    time.sleep(2.0)
                    ended = True
                    break
        exited = p.poll()
        raw = open(serial_path, "rb").read() if os.path.exists(serial_path) else b""
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    trace = open(trace_path, errors="replace").read() if disk and os.path.exists(trace_path) else ""
    msc = (trace, sha_before, xhc_sha(disk)) if disk else None
    if os.environ.get("KRAKEN_SERIAL_COPY"):  # the bytes as received, frames included (xhc_check rereads them)
        with open(os.environ["KRAKEN_SERIAL_COPY"], "wb") as f:
            f.write(raw)
        if disk:
            with open(os.environ["KRAKEN_SERIAL_COPY"] + ".scsi_trace", "w") as f:
                f.write(trace)
    if exited is not None:
        print("x64: FAIL (QEMU exited with %d)\n%s" % (exited, p.stdout.read().decode(errors="replace")))
        return False
    ok, lines = xhc_check(raw, neg, dom, msc)
    ok = ok and ended
    print("x64 xhc%s%s%s%s: unit end %s after %.0f s" % (" evro" if neg else "", " domains" if dom else "",
                                                        " " + XHC_DISK if XHC_DISK else "", " wneg" if XHC_WNEG else "",
                                                    "seen" if ended else "NOT seen (wait over)", time.time() - t0))
    for l in lines:
        print(l)
    print("x64: %s" % ("PASS" if ok else "FAIL"))
    return ok


def cmdline(isa, tmp, mon, nic=None, cm=None):
    """nic: None, "plain", "page-per-vq", "root-port", "devmem", "edu" (no NIC), or for
    --board-check "board-shared" or "board-separate"."""
    img = os.path.join(image_dir(isa, nic), "esp.img")
    # Linux: QEMU's data directory for option ROMs (macOS: QEMU's own default).
    roms = [] if MACOS else ["-L", os.path.join(QDIR, "fw")]
    if ACCEL == "kvm" and (isa != "x64" or ICOUNT or TCG_INSN_TB):
        sys.exit("qemu_smoke: --accel kvm is x64 only, and not with --icount or --tcg-insn-tb")
    common = roms + ["-nodefaults", "-nic", "none", "-accel",
              "kvm" if ACCEL == "kvm" else
              "tcg" + (",thread=single" if ICOUNT else "") + (",one-insn-per-tb=on" if TCG_INSN_TB else ""),
              "-display", "none"] + (["-icount", "shift=0,sleep=off"] if ICOUNT else []) + [
              "-serial", "file:" + os.path.join(tmp, "serial.txt"), "-m", QEMU_MEM,
              "-no-user-config", "-monitor", "unix:%s,server,nowait" % mon,
              "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + img,
              "-device", "virtio-blk-pci,drive=esp"]
    if isa == "x64":
        vars_copy = os.path.join(tmp, "vars.fd")
        shutil.copy(os.path.join(FW_X64, "edk2-i386-vars.fd"), vars_copy)
        machine = "q35,default-bus-bypass-iommu=on" if nic == "board-separate" else "q35"
        cpu = X64_CPU
        if ACCEL == "kvm":
            machine += ",kernel-irqchip=split"
            if KVM_CPU == "host" and cpu.startswith("max"):
                cpu = "host" + cpu[len("max"):]
        return (["taskset", "-c", KVM_PIN] if ACCEL == "kvm" and KVM_PIN else []) + [
                os.path.join(QDIR, "qemu-system-x86_64"), "-M", machine, "-cpu", cpu,
                "-smp", str(X64_CPUS),
                # Before the other PCI devices, as QEMU wants.
                # Interrupt remapping on explicitly (QEMU's default depends on
                # the accelerator); extended interrupt mode off (xAPIC) up
                # to 254 CPUs, on above (x2APIC, --smp).
                "-device", "intel-iommu,intremap=%s,eim=%s" % ("off" if NO_INTREMAP else "on", "on" if X64_CPUS > 254 else "off") +
                ("" if cm is None else ",caching-mode=" + cm) +
                (",snoop-control=on" if SNOOP_CONTROL else ""),
                "-device", "VGA",
                "-drive", "if=pflash,format=raw,readonly=on,file=" +
                os.path.join(FW_X64, "edk2-x86_64-code.fd"),
                "-drive", "if=pflash,format=raw,file=" + vars_copy] + common + (
                    [] if nic is None else XHC_ARGV if nic == "xhc" else
                    ["-device", "pcie-root-port,id=rp1,chassis=1,slot=1",
                     "-device", NIC_DEVICE + ",bus=rp1"] if nic == "root-port" else
                    ["-device", "pcie-root-port,id=rp1,chassis=1,slot=1",
                     "-device", NIC_DEVICE + ",bus=rp1", "-device", "qemu-xhci"]
                    if nic == "board-shared" else
                    ["-device", "pxb-pcie,id=pxb1,bus_nr=128,bus=pcie.0",
                     "-device", "pcie-root-port,id=rp1,bus=pxb1,chassis=1,slot=1",
                     "-device", NIC_DEVICE + ",bus=rp1",
                     "-device", "pcie-root-port,id=rp2,bus=pxb1,chassis=2,slot=2",
                     "-device", "qemu-xhci,bus=rp2"] if nic == "board-separate" else
                    # A second, unattached port: a hub accepts a frame only if
                    # some other port can take it (net/hub.c), and one with
                    # no peer drops it.
                    ["-netdev", "hubport,id=h0,hubid=0", "-netdev", "hubport,id=h1,hubid=0",
                     "-object", "filter-dump,id=d0,netdev=h0,file=" +
                     os.path.join(tmp, "tx.pcap"),
                     ] + ACS_TOPOS.get(ACS_TOPO, ([], ""))[0] +
                    ["-device", NIC_DEVICE + ",netdev=h0" + ACS_TOPOS.get(ACS_TOPO, ([], ""))[1],
                     "-device", "qemu-xhci"] + (
                        ["-netdev", "hubport,id=h2,hubid=1", "-netdev", "hubport,id=h3,hubid=1",
                         "-object", "filter-dump,id=d1,netdev=h2,file=" +
                         os.path.join(tmp, "tx2.pcap"),
                         "-device", NIC_DEVICE.replace(NIC_MAC, D2_MAC) + ",netdev=h2"]
                        if D2 else [])
                    if nic == "devmem" else
                    ([] if nic == "edu" else
                     ["-device", NIC_DEVICE + (",page-per-vq=on" if nic == "page-per-vq" else "")]) +
                    # --ir-test: the forger; its DMA reaches 64-bit addresses.
                    (["-device", "edu,dma_mask=0xffffffffffffffff"] if IR_TEST else []))
    return [os.path.join(QDIR, "qemu-system-aarch64"), "-M", "virt", "-cpu", "max",
            "-bios", os.path.join(FW_A64, "edk2-aarch64-code.fd"), "-device", "ramfb"] + common


# A Unix socket's path (QEMU's monitor, a vfio-user server's) must fit
# sun_path: 107 bytes and the NUL (unix(7)). A longer one fails only when the
# socket is made, after the build, as a run that never boots; so the drivers
# compute their paths first and refuse.
SUN_PATH_MAX = 107


def socket_path_refusal(paths):
    """None if every path fits sun_path, else the refusal naming the first that does not."""
    for p in paths:
        n = len(os.fsencode(p))
        if n > SUN_PATH_MAX:
            return "socket path %d > %d bytes: use a shorter OUT or TMPDIR (%s)" % (n, SUN_PATH_MAX, p)
    return None


def smoke_socket_paths():
    """The monitor socket a run makes: mon.sock in mkdtemp(prefix="kraken-efi-")'s directory
    (8 more characters) under the temporary directory."""
    return [os.path.join(tempfile.gettempdir(), "kraken-efi-" + "x" * 8, "mon.sock")]


def monitor(path, cmds):
    """Runs HMP commands; returns their outputs (echo stripped)."""
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.connect(path)
    s.settimeout(10)
    buf = b""
    def read_prompt():
        nonlocal buf
        while b"(qemu) " not in buf:
            buf += s.recv(65536)
        out, buf = buf.split(b"(qemu) ", 1)
        return re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", out.decode(errors="replace"))
    read_prompt()
    outs = []
    for cmd in cmds:
        s.sendall(cmd.encode() + b"\n")
        out = read_prompt()
        outs.append(out.split("\n", 1)[1] if "\n" in out else out)
    s.close()
    return outs


def pc_of(regs, isa):
    m = re.search(r"RIP=([0-9a-f]+)" if isa == "x64" else r"PC=([0-9a-f]+)", regs)
    return int(m.group(1), 16) if m else None


def image_range(serial, nic=None):
    """The x64 stub's [base, end) at run time: the load address it prints
    (CheckLoadedBelow4G) and SizeOfImage from its PE optional header."""
    m = re.search(r"the stub is loaded at ([0-9a-fA-F]+)", serial)
    if not m:
        return None
    pe = open(os.path.join(image_dir("x64", nic), "stub.efi"), "rb").read()
    e = int.from_bytes(pe[0x3C:0x40], "little")
    size = int.from_bytes(pe[e + 24 + 56:e + 24 + 60], "little")
    base = int(m.group(1), 16)
    return base, base + size


def nic_check(serial, nic, cm):
    """The stub's virtio-net and IOMMU lines (pci_x64.cc, dmar_x64.cc) for
    --nic, --nic-root-port or --nic-page-per-vq: returns (ok, lines)."""
    if IR_TEST:
        # The faults the interrupt remapping self-test provokes, between its
        # start and done lines, are ir_test_check's; none may come elsewhere.
        serial = re.sub(r"^irq remap selftest: start$.*?^irq remap selftest: done, [^\n]*$", "",
                        serial, flags=re.M | re.S)
        serial = ir_table_strip(serial)
        if IR_TO_AP:
            # Entry 2's lines (its own rows, after the banner); ir_test_check's.
            serial = re.sub(r"^dmar: GSTS [^\n]*\ndmar: IRTE 2: [^\n]*\n", "", serial, flags=re.M)
    lines = re.findall(r"^(?:virtio-net|pci|pcie|dmar|irq remap|ioapic): .*$", serial, re.M)
    text = "\n".join(lines)
    if nic == "edu":
        # --ir-test-blocking: no virtio-net function (its one line says none
        # was found), nothing handed out, and the unit blocking every
        # function, with interrupt remapping on.
        remap = re.search(IRQ_REMAP_LINE, text, re.M)
        ok = (re.findall(r"^virtio-net: .*$", text, re.M) == ["virtio-net: no function 1af4:1041 found"] and
              "refused" not in text and
              re.search(r"^dmar: no function handed out$", text, re.M) is not None and
              re.search(r"^dmar: unit at [0-9a-f]+ blocks every function it does not list$",
                        text, re.M) is not None and
              remap is not None and remap.group(1) is not None and
              re.search(r"^dmar: faults translation on: 0$", text, re.M) is not None and
              all_units_ok(text))
        return ok, lines
    caps = re.findall(r"^virtio-net: cap (common|notify|isr|device) bar 4 offset [0-9a-f]+ "
                      r"length [0-9a-f]+", text, re.M)
    ok = (re.search(r"^virtio-net: function [0-9a-f]{2}:[0-9a-f]{2}\.[0-7] \(1af4:1041\)$",
                    text, re.M) is not None and
          re.search(r"^virtio-net: BAR 4 at [0-9a-f]+ size [0-9a-f]+$", text, re.M) is not None)
    if nic == "page-per-vq":
        ok = ok and re.search(r"^virtio-net: function refused: notify_off_multiplier 1000 is not "
                              r"the notify stride 4$", text, re.M) is not None
        ok = ok and "virtio-net: mac" not in text and "virtio-net: package" not in text
        if ALL_UNITS:
            ok = ok and re.search(r"^dmar: no function handed out$", text, re.M) is not None
            ok = ok and re.search(r"^dmar: unit at [0-9a-f]+ blocks every function it does not "
                                  r"list$", text, re.M) is not None
            remap = re.search(IRQ_REMAP_LINE, text, re.M)
            ok = ok and remap is not None and remap.group(1) is not None
            ok = ok and re.search(r"^dmar: faults translation on: 0$", text, re.M) is not None
        else:
            ok = ok and re.search(r"^dmar: no function handed out; every unit left as found$",
                                  text, re.M) is not None
    else:
        ok = ok and sorted(caps) == ["common", "device", "isr", "notify"]
        ok = ok and re.search(r"^virtio-net: mac %s$" % NIC_MAC, text, re.M) is not None
        ok = ok and "refused" not in text
        ok = ok and package_ok(text)
        ok = ok and iommu_ok(text, nic, cm)
    if ALL_UNITS:
        ok = ok and all_units_ok(text)
    return ok, lines


# Set by --all-units: the DMAR_ALL_UNITS=1 image (build.sh).
ALL_UNITS = False
# Set by --no-intremap: QEMU's unit has no interrupt remapping (a negative
# control; see the usage). CONFINED_STOP is the stub's line (dmar_x64.cc
# ConfinedStop) in an image that confines interrupts.
NO_INTREMAP = False
CONFINED_STOP = (r"^dmar: interrupt remapping is OFF \([^()\n]+\) in the unit at [0-9a-f]+, and this "
                 r"image confines interrupts: stopped$")
# Set by --fw-qi-test N: the DMAR_FW_QI_TEST=N image (build.sh). N=1: the
# stub turns the unit's queue on as a firmware would, with one wait in it,
# then quiesces it: its line, then the drain's line (empty, and a wait
# completed last, VT-d 6.5.2) before the version line. N=2, the negative
# control that turns the queue off the old way first, must FAIL. N=3: the
# queue is in memory the stub allocated, so the drain must not write it:
# the test's line, then the refusal line, no drain line. N=4, the negative
# control of 3 without the check, must FAIL.
FW_QI_TEST = 0
FW_QI_REFUSED = (r"^dmar: the firmware's invalidation queue at [0-9a-f]+ is not firmware memory mapped "
                 r"writable: emptied, turned off without a last wait$")
FW_QI_LINES = [r"^dmar: firmware queue test: queued invalidation on as a firmware leaves it, one wait submitted$",
               r"^dmar: the firmware's invalidation queue: empty, and a wait completed last \(6\.5\.2\)$",
               r"^dmar: version \d+\.\d+, invalidation: queued \(ECAP\.QI 1\)$"]


def fw_qi_ok(text):
    """--fw-qi-test: the test's line, the drain's line and the version line, once each, in that order."""
    lines = FW_QI_LINES if FW_QI_TEST in (1, 2) else [FW_QI_LINES[0], FW_QI_REFUSED, FW_QI_LINES[2]]
    at = [[m.start() for m in re.finditer(p, text, re.M)] for p in lines]
    other = FW_QI_LINES[1] if FW_QI_TEST in (3, 4) else FW_QI_REFUSED
    return (all(len(a) == 1 for a in at) and at[0][0] < at[1][0] < at[2][0] and
            re.search(other, text, re.M) is None)


# Set by --reg-inval: the DMAR_FORCE_REGISTER_INVAL=1 image (build.sh), a
# test build in which the unit's queue is left off, so that the registers
# invalidate (VT-d 6.5.1), and interrupt remapping is refused.
REG_INVAL = False
REG_INVAL_VERSION = (r"^dmar: version \d+\.\d+, invalidation: register-based \(ECAP\.QI 1, queue "
                     r"not used: DMAR_FORCE_REGISTER_INVAL=1, a test build\)$")
REG_INVAL_REMAP = (r"^irq remap: OFF \(queued invalidation not used, DMAR_FORCE_REGISTER_INVAL=1, "
                   r"a test build\): interrupts NOT confined$")


def all_units_ok(text):
    """--all-units: the line saying every unit is taken over, with the DMAR
    table's flags, and for each unit set up its protected memory line
    (QEMU's units have none). QEMU's DMAR table has one unit and no
    reserved memory, so there is no other unit to block beside the one
    covering a function handed out, and no identity map."""
    units = len(re.findall(r"^dmar: setting up the unit at ", text, re.M))
    pmen = len(re.findall(r"^dmar: (?:no protected memory regions \(CAP\.PLMR 0, CAP\.PHMR 0\)|"
                          r"protected memory regions (?:were off \(PMEN\.PRS 0\)|turned off "
                          r"\(PMEN\.EPM 0\)))$", text, re.M))
    return (re.search(r"^dmar: confined: yes$", text, re.M) is not None and
            re.search(r"^dmar: every unit taken over \(DMAR_ALL_UNITS=1\); DMAR flags [0-9a-f]+ "
                      r"\(DMA_CTRL_PLATFORM_OPT_IN [01]\)$", text, re.M) is not None and
            units >= 1 and pmen == units and "left as found" not in text and
            "identity-mapped" not in text and "dmar: fault in RMRR" not in text)


# The stub's one line on interrupt remapping (dmar_x64.h): on, or OFF with
# the reason, saying that interrupts are not confined. Group 1 is set when
# it is on.
IRQ_REMAP_LINE = (r"^irq remap: (?:(on): table at [0-9a-f]+, [0-9a-f]+ entries, none present; "
                  r"compatibility format blocked \(CFIS 0\); xAPIC destinations \(EIME 0\)|"
                  r"OFF \([^()\n]+\): interrupts NOT confined)$")


def iommu_ok(text, nic, cm):
    """The IOMMU lines for the function handed out: bus mastering off
    everywhere, then the function's context entry with translation on, the
    unit's caching mode as QEMU was told, its version line with queued
    invalidation (QEMU's intel-iommu has ECAP.QI), interrupt remapping on
    (QEMU is given intremap=on), bus mastering on for the function
    and the bridges above it (one behind the root port, none on the root
    bus), three fault polls with no fault, and the PCI Express device
    control line (behind the root port) or its absence."""
    f = re.search(r"^virtio-net: function ([0-9a-f]{2}):([0-9a-f]{2})\.([0-7]) ", text, re.M)
    c = re.search(r"^dmar: translation on; context entry for ([0-9a-f]+):([0-9a-f]+)\.([0-7]) "
                  r"in domain 1, nothing mapped$", text, re.M)
    unit = re.search(r"^dmar: setting up the unit at [0-9a-f]+: cap [0-9a-f]+ ecap [0-9a-f]+"
                     r"( \(caching mode\))?$", text, re.M)
    queued = re.search(REG_INVAL_VERSION if REG_INVAL else
                       r"^dmar: version \d+\.\d+, invalidation: queued \(ECAP\.QI 1\)$", text, re.M)
    remap = re.search(IRQ_REMAP_LINE, text, re.M)
    bridges = "1" if nic == "root-port" else "0"
    on = re.search(r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) \(command "
                   r"[0-9a-f]{4}\) and %s bridges above it$" % bridges, text, re.M)
    polls = re.findall(r"^dmar: faults (translation on|bus mastering on|before the unit runs): "
                       r"(\d+)$", text, re.M)
    pcie = (r"^pcie: device control [0-9a-f]{4} -> [0-9a-f]{4} \(relaxed ordering off, "
            r"no snoop off\)$" if nic == "root-port" else
            r"^pcie: no PCI Express capability: device control untouched$")
    return (re.search(r"^pci: bus mastering off on \d+ functions "
                      r"\(\d+ had it on, \d+ stay on\)$", text, re.M) is not None and
            f is not None and c is not None and
            [int(x, 16) for x in f.groups()] == [int(x, 16) for x in c.groups()] and
            (int(f.group(1), 16) != 0) == (nic == "root-port") and
            unit is not None and (unit.group(1) is not None) == (cm == "on") and
            queued is not None and
            # QEMU is given intremap=on: remapping must be on here; the OFF
            # line is the accepted form only where the hardware refuses it.
            remap is not None and (remap.group(1) is not None) != REG_INVAL and
            (not REG_INVAL or re.search(REG_INVAL_REMAP, text, re.M) is not None) and
            on is not None and on.group(1) == "%s:%s.%s" % f.groups() and
            sorted(p for p, _ in polls) == ["before the unit runs", "bus mastering on",
                                            "translation on"] and
            all(n == "0" for _, n in polls) and "dmar: fault:" not in text and
            re.search(pcie, text, re.M) is not None and
            (not FW_QI_TEST or fw_qi_ok(text)))


def package_ok(text):
    """The carved package's words (stub_x64.cc, BuildVirtioNetPkg) against
    BAR 4's upper-half mapping (bit 47 set, page offset kept) and the
    structures' offsets the stub printed: the
    common configuration fields' addresses (virtio 1.2, 4.1.4.3), the ISR
    byte, device configuration (the MAC) and the notify structure; the
    device handle non-zero and outside the BAR."""
    m = re.search(r"^virtio-net: BAR 4 at ([0-9a-f]+) size ([0-9a-f]+)$", text, re.M)
    off = dict((k, int(v, 16)) for k, v in re.findall(
        r"^virtio-net: cap (common|notify|isr|device) bar 4 offset ([0-9a-f]+) ", text, re.M))
    words = re.findall(r"^virtio-net: package word ([0-9a-f]+) (\w+) ([0-9a-f]+)$", text, re.M)
    u = re.search(r"^virtio-net: BAR 4 mapped for the unit at ([0-9a-f]+)$", text, re.M)
    if m is None or u is None or len(off) != 4 or len(words) != 9:
        return False
    bar, size = int(m.group(1), 16), int(m.group(2), 16)
    ubar = int(u.group(1), 16)
    if ubar < 0xFFFF800000000000 or ubar % 4096 != bar % 4096:
        return False
    common = ubar + off["common"]
    want = [("features", common), ("msix_num", common + 0x10), ("status_gen", common + 0x14),
            ("queue", common + 0x16), ("queue_addr", common + 0x20), ("isr", ubar + off["isr"]),
            ("mac", ubar + off["device"]), ("notify", ubar + off["notify"])]
    dev = int(words[0][2], 16)
    return (words[0][:2] == ("0", "dev") and dev != 0 and not bar <= dev < bar + size and
            [(n, int(v, 16)) for _, n, v in words[1:]] == want and
            [int(i, 16) for i, _, _ in words] == list(range(9)))


def board_knobs(img_dir):
    """The image's board check knobs (build.sh writes knobs.txt as it builds the image):
    {"KRAKEN_BOARD_DMA_TEST": "0", ...}, or None if the file is missing, says none, or
    lacks BOARD_DMA_TEST or BOARD_INV_TIME."""
    try:
        lines = open(os.path.join(img_dir, "knobs.txt")).read().split()
    except OSError:
        return None
    knobs = dict(l.split("=", 1) for l in lines if "=" in l)
    if "KRAKEN_BOARD_DMA_TEST" not in knobs or "KRAKEN_BOARD_INV_TIME" not in knobs:
        return None
    return knobs


def board_smp_verdict(serial, smp_ok):
    """The smp verdict of a board check run: the check halts on the boot CPU before
    the others join, so no join line is wanted, but only if the summary reached its
    RESULT line (exactly once); a run that never got there still FAILs."""
    return smp_ok or len(re.findall(r"^I18 RESULT: ", serial, re.M)) == 1


def inv_time_check(serial, nic):
    """BOARD_INV_TIME=1's lines (board_check_x64.cc, TimeInvalidations): (ok, lines).
    After a PASS, T1-T4 once each, in order, the medians above 0 and the report
    deltas those of 2 x 1024 invalidations (the queue counts what was asked for: 1024
    each; the registers count what the unit did: 2048 in all, at least 1024 coarser);
    after the refusal (board-shared), only "T0 not run: RESULT not PASS"."""
    lines = [l.rstrip() for l in re.findall(r"^T\d+ .*$", serial, re.M)]
    if nic == "board-shared":
        return lines == ["T0  not run: RESULT not PASS"], lines
    if [l.split()[0] for l in lines] != ["T1", "T2", "T3", "T4"]:
        return False, lines
    m1 = re.match(r"^T1  unit / path / CAP\.PSI / MAMV / invariant TSC: [0-9a-f]{8} / (QI|register) / [01] / \d+ / [01]$",
                  lines[0])
    meds = [re.match(r"^T[23]  [PD] n=1024 ticks med/p99/max: (\d+) / (\d+) / (\d+)  ns: \d+ / \d+ / \d+$", l)
            for l in lines[1:3]]
    m4 = re.match(r"^T4  report deltas page / coarser: (\d+) / (\d+)$", lines[3])
    if m1 is None or None in meds or m4 is None:
        return False, lines
    dp, dc = int(m4.group(1)), int(m4.group(2))
    arm = (dp, dc) == (1024, 1024) if m1.group(1) == "QI" else (dp + dc == 2048 and dc >= 1024)
    ordered = all(0 < int(m.group(1)) <= int(m.group(2)) <= int(m.group(3)) for m in meds)
    return arm and ordered, lines


def board_check(serial, nic, knobs=None):
    """The board check's summary (stub/board_check_x64.cc): (ok, its lines).
    Every line I1-I18 once, in order; then for "board-shared" the refusal
    at I6 with translation off, for "board-separate" PASS with translation
    on, bus mastering on for the function and one bridge, and no fault."""
    lines = re.findall(r"^(?:KRAKEN BOARD (?:IOMMU CHECK|READ-OUTS|DMA TEST).*|[IAC]\d+ .*)$",
                       serial, re.M)
    dma = [int(l.split()[0][1:]) for l in lines if l.startswith("C")]
    codes = [int(l.split()[0][1:]) for l in lines if l.startswith("I")]
    reads = [int(l.split()[0][1:]) for l in lines if l.startswith("A")]
    text = "\n".join(lines)
    # The read-outs screen (A1-A18), then the IOMMU summary (I1-I18). Under
    # QEMU the function is virtio-net and the display is not Intel's, so
    # the Realtek and display registers are skipped; the screen, the
    # configuration-space read-outs and the countdown are what is checked.
    # A15-A18 come between A13 and A14, which stays the screen's last line.
    ok = (codes == list(range(1, 19)) and reads == list(range(1, 14)) + [15, 16, 17, 18, 14] and
          # Counts are decimal (the machine has more than 9 functions).
          re.search(r"^I1  PCI functions / bus master was on: \d+ / \d+$", text, re.M) is not None and
          re.search(r"^A1  function / command: 1af4:1041 at [0-9a-f:.]+ / [0-9a-f]{4}$",
                    text, re.M) is not None and
          re.search(r"^A2  MAC: not a 10ec:8168: skipped$", text, re.M) is not None and
          re.search(r"^A6  MSI-X ctl / table / PBA: [0-9a-f]{4} \(size \d+", text, re.M) is not None and
          re.search(r"^A8  display: 1234:1111 at [0-9a-f:.]+ \(not Intel: A9-A13, A15-A18 skipped\)$",
                    text, re.M) is not None and
          re.search(r"^A14 phase A: done, nothing written$", text, re.M) is not None and
          re.search(r"^KRAKEN BOARD IOMMU CHECK  firmware IA32_PAT [0-9a-f]{16}$", text, re.M) is not None and
          re.search(r"next screen in 01 s", serial) is not None and
          (dma == list(range(1, 18)) if knobs is None or knobs["KRAKEN_BOARD_DMA_TEST"] == "1" else
           # BOARD_DMA_TEST=0: no DMA test screen, and no countdown before it (the
           # read-outs' countdown, A14, is the only one).
           dma == [] and serial.count("next screen in 01 s") == 1))
    # The DMA test screen's lines are wanted only if the image runs it.
    dma_on = knobs is None or knobs["KRAKEN_BOARD_DMA_TEST"] == "1"
    if knobs is not None and knobs["KRAKEN_BOARD_INV_TIME"] == "1":
        inv_ok, inv_lines = inv_time_check(serial, nic)
        ok = ok and inv_ok
        lines = lines + inv_lines
    elif re.search(r"^T\d+ ", serial, re.M):
        ok = False  # T lines from an image whose knobs say BOARD_INV_TIME=0
    if nic == "board-shared":
        ok = ok and "SAME AS DISPLAY: not enabled" in text and \
            re.search(r"^I12 .* translation off$", text, re.M) is not None and \
            re.search(r"^I18 RESULT: FAIL at I6: the function shares the display's unit$",
                      text, re.M) is not None and (not dma_on or \
            re.search(r"^C10 C-RESULT: NOT RUN at C2: the IOMMU check set up no unit$",
                      text, re.M) is not None and \
            re.search(r"^C14 M-RESULT: NOT RUN: the first part did not run$", text, re.M) is not None and \
            re.search(r"^C17 R-RESULT: NOT RUN: the parts before did not run$", text, re.M) is not None)
    else:
        # C12's numbers are decimal: type 33, a Command Completion Event
        # (xHCI 6.4.2.2), code 1 success.
        ok = ok and re.search(r"^I12 .* translation ON$", text, re.M) is not None and \
            re.search(r"^I13 .*: 0007 / 1$", text, re.M) is not None and \
            re.search(r"^I16 faults / first \(hi lo\): 0$", text, re.M) is not None and \
            re.search(r"^I18 RESULT: PASS$", text, re.M) is not None and (not dma_on or \
            re.search(r"^C2  context entry \(domain 2, empty\): made$", text, re.M) is not None and \
            re.search(r"^C9  first xHCI fault: [0-9a-f]{12} read reason [0-9a-f]{2} \((?:segment table|"
                      r"command ring|context array|event ring)\)$", text, re.M) is not None and \
            re.search(r"^C10 C-RESULT: PASS: the unmapped read was blocked$", text, re.M) is not None and \
            re.search(r"^C11 device memory: ring / events / scratchpads: [0-9a-f]{12} / [0-9a-f]{12} / \d+$",
                      text, re.M) is not None and \
            re.search(r"^C12 mapped No Op: event type / code / faults: 33 / 1 / 0 \(completed\)$",
                      text, re.M) is not None and \
            re.search(r"^C13 after the ring's unmap, first xHCI fault: [0-9a-f]{12} read \(command ring\)$",
                      text, re.M) is not None and \
            re.search(r"^C14 M-RESULT: PASS: mapped DMA worked, and the unmap blocked it$",
                      text, re.M) is not None and \
            re.search(r"^C15 command ring read-only: event type / code / faults: 33 / 1 / 0 "
                      r"\(completed\)$", text, re.M) is not None and \
            re.search(r"^C16 event ring read-only: first xHCI fault / event: [0-9a-f]{12} write "
                      r"reason 05 \(event ring\) / not written$", text, re.M) is not None and \
            re.search(r"^C17 R-RESULT: PASS: read-only DMA worked, and a write to it was blocked$",
                      text, re.M) is not None)
    return ok, lines


def pcap_frames(path):
    """The frames of a classic pcap file (24-byte header, then a 16-byte
    header before each frame, its captured length at byte 8)."""
    try:
        data = open(path, "rb").read()
    except OSError:
        return []
    frames, at = [], 24
    while at + 16 <= len(data):
        n = int.from_bytes(data[at + 8:at + 12], "little")
        frames.append(data[at + 16:at + 16 + n])
        at += 16 + n
    return frames


def k6_frames_b():
    """The marked frames capture B holds after the D2 ones in a --k6 --d2 run."""
    if not K6_SUFFIX:
        return []
    return D2_FRAMES_B_K6 + ([] if "-k6end-" in K6_SUFFIX else D2_FRAMES_B_K6_KILL)


def devmem_check(serial, pcap):
    """--devmem: the self-test's lines and the frames captured: returns
    (ok, lines)."""
    lines = re.findall(r"^devmem selftest: .*$", serial, re.M)
    oks = [l for l in lines if l.endswith(": ok")]
    timing = re.findall(r"^devmem timing: .*$", serial, re.M)
    rows = [m.group(1) for m in (re.match(r"^devmem timing: (\w\d) .*: min \d+, median \d+ "
                                          r"(?:cycles|TSC ticks) per \w+$", l) for l in timing) if m]
    marked = [f[f.find(DEVMEM_MARKER) + len(DEVMEM_MARKER):][:1] for f in pcap_frames(pcap)
              if DEVMEM_MARKER in f]
    # The function's device line, the first the stub prints, gives its mode.
    mode = re.search(r"^devmem: device [0-9a-f]+: lend mode (\w+)$", serial, re.M)
    lines.append(mode.group(0) if mode else "lend mode line MISSING")
    want_frames = DEVMEM_FRAMES[LEND_MODE] + (D2_FRAMES_A if D2 else [])
    k6_lines = re.findall(r"^devmem k6: .*$", serial, re.M)
    k6_skip = (DEVMEM_K6_SKIP in lines and K6_DONE in k6_lines and
               not any(l.endswith("FAILED") for l in k6_lines)) if K6_SUFFIX else True
    ok = (len(oks) == DEVMEM_CHECKS[LEND_MODE] + (D2_CHECKS if D2 else 0) - (1 if K6_SUFFIX else 0) and
          k6_skip and not any(l.endswith("FAILED") for l in lines) and
          "devmem selftest: done, failures 0" in lines and
          rows == DEVMEM_TIMING_ROWS + (DEVMEM_TIMING_ROWS_K6 if K6_SUFFIX else []) and
          "devmem timing: done, failures 0" in timing and
          marked == want_frames and mode is not None and mode.group(1) == LEND_MODE)
    frames = pcap_frames(pcap)
    if D2:
        pcap2 = os.path.join(os.path.dirname(pcap), "tx2.pcap")
        marked2 = [f[f.find(DEVMEM_MARKER) + len(DEVMEM_MARKER):][:1] for f in pcap_frames(pcap2)
                   if DEVMEM_MARKER in f]
        d2_lines = re.findall(r"^devmem selftest: d2.*$|^dmar: fault: .*\(domain \d+\).*$", serial, re.M)
        want_b = D2_FRAMES_B + k6_frames_b()
        ok = ok and marked2 == want_b
        lines += [l for l in d2_lines if l not in lines] + ["capture B: marked %s (want %s)" % (
            ",".join(m.decode(errors="replace") for m in marked2),
            ",".join(m.decode() for m in want_b))]
    lines += timing
    return ok, lines + ["capture: %d frames, %d with the marker, numbered %s" % (
        len(frames), len(marked), ",".join(m.decode(errors="replace") for m in marked)),
        "capture: (length, source, EtherType): " + ", ".join(
            "(%d, %s, %s)" % (len(f), f[6:12].hex(":"), f[12:14].hex()) for f in frames)]


def gc_dump_check(serial):
    """The GC_DUMP=1 image's dumps: (ok, the gcdump lines)."""
    lines = [l for l in serial.splitlines() if l.startswith("gcdump: ")]
    # One dump per header line: the synthetic one, then one per routine call.
    heads = [i for i, l in enumerate(lines)
             if l.startswith("gcdump: synthetic:") or l.startswith("gcdump: the unit called ")]
    calls = [lines[i][len("gcdump: the unit called "):] for i in heads
             if lines[i].startswith("gcdump: the unit called ")]
    ok = (len(heads) >= 2 and lines[heads[0]].startswith("gcdump: synthetic:") and
          sorted(set(calls)) == ["scc_rt_alloc", "scc_rt_print"] and
          not any("REFUSED" in l for l in lines))
    for k, i in enumerate(heads):
        dump = lines[i:heads[k + 1] if k + 1 < len(heads) else len(lines)]
        ends = [re.match(r"^gcdump: end of chain \(fp = 0\): frames (\d+), roots (\d+)$", l)
                for l in dump]
        ends = [m for m in ends if m]
        frames = [l for l in dump if l.startswith("gcdump: frame ")]
        call = dump[0].startswith("gcdump: the unit called ")
        ok = (ok and len(ends) == 1 and int(ends[0].group(1)) == len(frames) >= 1 and
              (not call or (any(l.startswith("gcdump: blocked in routine ") for l in dump) and
                            any("routine argument 0 " in l for l in dump))))
    return ok, lines


# Set by --gc-verify*: "any", "strict" or "neg" (gc_verify_check).
GC_VERIFY = None
# --gc-allcpu 1|2 (with --gc-verify): the GC_VERIFY_ALLCPU=1 or 2 image (build.sh). 1: the unit's first
# collection marks the chains every AP allocated (X64_UP - 1 test roots), each a recorded base, and every
# chain object (64 per root) marked, no ERROR. 2, the negative control (only the BSP's allocations
# recorded): every test root is an ERROR and these are the only ERRORs; with no AP (--smp 1) there is no
# test root and it reads as 1.
GC_ALLCPU = None
GC_ALLCPU_CHAIN = 64


def gc_verify_check(serial, mode):
    """The GC_VERIFY image's lines: (ok, the gcverify lines)."""
    lines = [l for l in serial.splitlines() if l.startswith("gcverify: ")]
    sums = [re.match(r"^gcverify: #\d+ .*candidates (\d+); errors (\d+); totals: "
                     r"errors (\d+), candidates (\d+)$", l) for l in lines
            if l.startswith("gcverify: #")]
    # The record line after each collection (stub/gcmark_x64.cc, step 4): every recorded base's header in an
    # object region of the heap.
    recs = [re.match(r"^gcverify: record: bases (\d+) \(by CPU((?: \d+:\d+)*)\), outside the heap's object "
                     r"regions (\d+)$", l) for l in lines if l.startswith("gcverify: record: ")]
    rec_ok = len(recs) == len(sums) and None not in recs and all(m.group(3) == "0" for m in recs)
    errs = [l for l in lines if " ERROR " in l]
    allcpu_neg = GC_ALLCPU == 2 and X64_UP > 1
    if allcpu_neg:
        # Only the test roots' ERRORs, one per AP.
        root_errs = [l for l in errs if " ERROR test root (a chain an AP allocated) is not a recorded base: " in l]
        ok = (len(sums) >= 1 and None not in sums and rec_ok and len(root_errs) == len(errs) and
              int(sums[-1].group(3)) == X64_UP - 1 and len(errs) == min(X64_UP - 1, 6))  # at most 6 lines a collection
    else:
        ok = (len(sums) >= 1 and None not in sums and not errs and int(sums[-1].group(3)) == 0 and rec_ok)
    if GC_ALLCPU:
        al = [re.match(r"^gcverify: allcpu: collection #(\d+) test roots (\d+), chain objects marked (\d+) of "
                       r"(\d+), test root errors (\d+)$", l) for l in lines if l.startswith("gcverify: allcpu: ")]
        roots = X64_UP - 1
        # One allcpu line, for the unit's first collection (with no AP: test roots 0, 0 of 0).
        ok = ok and len(al) == 1 and al[0] is not None
        if roots > 0:
            if ok:
                _, r, marked, of, e = (int(g) for g in al[0].groups())
                ok = r == roots and of == roots * GC_ALLCPU_CHAIN and (
                    marked == 0 and e == roots if allcpu_neg else marked == of and e == 0)
            # Every AP's allocations are in the record (1), or none of them (2).
            last = recs[-1].group(2).split() if recs and recs[-1] else []
            cpus = {int(x.split(":")[0]) for x in last}
            ok = ok and (cpus == {0} if allcpu_neg else len(cpus) == X64_UP)
        elif ok:
            ok = [int(g) for g in al[0].groups()[1:]] == [0, 0, 0, 0]
    # GC_VERIFY_BP: every site hit has its byte read back as restored, at a planted site.
    planted = set(re.findall(r"^gcverify: breakpoint planted at text\+(\S+)$", serial, re.M))
    hits = re.findall(r"^gcverify: breakpoint at text\+(\S+) sp ", serial, re.M)
    restored = re.findall(r"^gcverify: breakpoint restored at text\+(\S+)$", serial, re.M)
    ok = ok and sorted(hits) == sorted(restored) and set(hits) <= planted
    if ok:
        total = int(sums[-1].group(4))
        ok = total == 0 if mode == "strict" else total > 0 if mode == "neg" else True
    if COLOURS:
        # colour1 (gcmark_x64.cc): a line after each collection's; its counts run on.
        # Counts per class: heap bases, ThreadIds, and words that must carry none.
        c1 = [re.match(r"^gcverify: colour1: checked (\d+) \(heap (\d+), tid (\d+), none (\d+)\), bad (\d+)$", l)
              for l in lines if l.startswith("gcverify: colour1: ")]
        ok = ok and len(c1) == len(sums) and None not in c1 and int(c1[-1].group(1)) > 0
        if ok:
            checked, heap, tid, none, bad = (int(g) for g in c1[-1].groups())
            ok = checked == heap + tid + none and (
                bad == heap and heap > 0 if COLOUR_NEG == 1 else  # alloc0: every heap word uncoloured
                bad == 2 if COLOUR_NEG == 2 else                  # handle: the bare one and the two-bit one
                bad == 0) and checked >= COLOUR1_FLOOR
        if COLOUR_NEG == 2:
            ok = ok and sum(l.startswith("gcverify: colour1 FAIL: a domain handle without exactly one colour bit: ")
                            for l in lines) == 2
        # The phase line, one per collection, each with bad 0 (colours_x64.cc PhaseThreadsCount: its thread rule),
        # and threads checked > 0 on the last.
        ph = [re.match(r"^gcverify: colour phase: threads checked (\d+), bad (\d+), dispatches checked (\d+)$", l)
              for l in lines if l.startswith("gcverify: colour phase: ")]
        ok = (ok and len(ph) == len(sums) and None not in ph and int(ph[-1].group(1)) > 0 and
              all(int(m.group(2)) == 0 for m in ph))
        if PHASE_COLOURS:
            # c4 (colours_x64.cc, B2r-6b P2b): per collection, no running thread behind its CPU, no mask off its generation.
            c4 = [re.match(r"^gcverify: c4: running behind ([0-9a-f]+), running armed ([0-9a-f]+), mask-gen mismatches "
                           r"([0-9a-f]+), lagging ([0-9a-f]+)$", l) for l in lines if l.startswith("gcverify: c4: ")]
            ok = (ok and len(c4) == len(sums) and None not in c4 and all(m.group(1) == "0" and m.group(3) == "0" for m in c4)
                  and not any(l.startswith("gcverify: c4 FAIL") for l in lines))
    return ok, lines


# Set by --park-calls.
PARK_CALLS = None
# Set by --kernel-exits: an int, or "+" (at least 1).
KERNEL_EXITS = None

# Set by --irq-test ("plain") and --irq-test-pf ("pf").
IRQ_TEST = None


def irq_test_check(serial):
    """The IRQ_SELFTEST image's lines: (ok, the lines)."""
    lines = re.findall(r"^irq(?: selftest)?: [^\n]*$", serial, re.M)
    want = ["irq selftest: sent %x, counted %x, not in service" % (i, i)
            for i in range(1, IRQ_TEST_SENDS + 1)]
    want += [r"irq selftest: deep handler used [0-9a-f]+ of 20000 bytes of the interrupt stack "
             r"in [0-9a-f]+ frames and returned"]
    want += ["irq selftest: registered vector 40: sent %x, ran %x, counted %x, its word and vector "
             "given, xmm6 and xmm15 kept" % (i, i, i) for i in range(1, IRQ_TEST_SENDS + 1)]
    want.append("irq selftest: done, failures 0")
    if IRQ_TEST == "pf":
        want.append(r"irq selftest: reading ([0-9a-f]+), under the interrupt stack, from a handler")
    # Every image's line from the split into a vector space per CPU (irq_x64.cc, IrqSpacesSplit), once;
    # the self-test's unhandled vector's line (stub_x64.cc), once.
    spaces = [l for l in lines if l.startswith("irq: a vector space per CPU: ")]
    once = [l for l in lines if l.startswith("irq: ") and l not in spaces]
    tests = [l for l in lines if l.startswith("irq selftest: ")]
    ok = (len(tests) == len(want) and
          all(re.fullmatch(w if "[" in w else re.escape(w), l) for w, l in zip(want, tests)) and
          spaces == ["irq: a vector space per CPU: %x spaces, registries set %x" % (X64_UP, X64_UP)] and
          len(once) == 1 and once[0].startswith("irq: vector %x on lapic " % IRQ_TEST_VECTOR))
    if ok and IRQ_TEST == "pf":
        address = re.fullmatch(want[-1], tests[-1]).group(1)
        trap = re.search(r"^cpu exception: vector e error [0-9a-f]+ rip [0-9a-f]+ cr2 ([0-9a-f]+)$",
                         serial, re.M)
        ok = trap is not None and trap.group(1) == address
        lines.append(trap.group(0) if trap else "trap line MISSING")
        hok, hline = handler_trap_ok(serial)
        ok = ok and hok
        lines.append(hline)
    return ok, lines


def irq_self_test():
    """The interrupt self-test's judge (irq_test_check, irq_trap_before_join) on made-up serials: each
    accepted or refused as stated. Returns whether all were."""
    global IRQ_TEST
    was = IRQ_TEST
    space = "irq: a vector space per CPU: %x spaces, registries set %x\n" % (X64_UP, X64_UP)
    vec = "irq: vector %x on lapic 0 has no handler: counted and ended (said once)\n" % IRQ_TEST_VECTOR
    body = "".join("irq selftest: sent %x, counted %x, not in service\n" % (i, i)
                   for i in range(1, IRQ_TEST_SENDS + 1))
    body += "irq selftest: deep handler used 1eb00 of 20000 bytes of the interrupt stack in 7a7 frames and returned\n"
    body += "".join("irq selftest: registered vector 40: sent %x, ran %x, counted %x, its word and vector given, "
                    "xmm6 and xmm15 kept\n" % (i, i, i) for i in range(1, IRQ_TEST_SENDS + 1))
    body += "irq selftest: done, failures 0\n"
    pf = ("irq selftest: reading b0000004ff8, under the interrupt stack, from a handler\n"
          "cpu exception: vector e error 0 rip d7d954b cr2 b0000004ff8\n"
          "cpu exception: in an interrupt handler (IST 1); it interrupted rip d7dc030\n")
    join = "smp: %x CPUs in the scheduler, vectors 30/31\n" % X64_UP
    other = "irq: a vector space per CPU: %x spaces, registries set %x\n" % (X64_UP + 1, X64_UP + 1)
    cases = [
        ("irq: the plain image's lines", "plain", space + vec + body, True),
        ("irq: no vector space line", "plain", vec + body, False),
        ("irq: the vector space line twice", "plain", space + space + vec + body, False),
        ("irq: another CPU count in the vector space line", "plain", other + vec + body, False),
        ("irq: no unhandled vector line", "plain", space + body, False),
        ("irq: a second unhandled vector line", "plain", space + vec + vec + body, False),
        ("irq: the pf image's lines and trap", "pf", space + vec + body + pf, True),
    ]
    ok = True
    for name, mode, serial, want in cases:
        IRQ_TEST = mode
        got = irq_test_check(serial)[0]
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    # The smp verdict's exemption: only the pf image, only with no smp line, only when its judge passes.
    pfs = space + vec + body + pf
    for name, mode, serial, want in (
            ("smp: the pf image's trap before the join", "pf", pfs, True),
            ("smp: the pf image with a join line", "pf", join + pfs, False),
            ("smp: the pf image whose judge fails", "pf", vec + body + pf, False),
            ("smp: the pf image with a PANIC", "pf", "PANIC *** *** *** x.cc:1: y\n" + pfs, False),
            ("smp: the plain image with no join line", "plain", space + vec + body, False)):
        IRQ_TEST = mode
        got = irq_trap_before_join(serial, smp_check(serial)[1])
        print("self-test: %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    IRQ_TEST = was
    return ok


def irq_trap_before_join(serial, smp_lines):
    """--irq-test-pf: the self-test runs before the CPUs join the scheduler (stub_x64.cc, IrqSelfTest
    ahead of KRAKEN_SMP_BARRIER) and its trap ends the run there, so the serial has no smp line. True
    when that is the run: smp_check found no smp line and no PANIC, and the interrupt self-test's lines
    and trap are all as wanted."""
    return IRQ_TEST == "pf" and not smp_lines and irq_test_check(serial)[0]


# Set by --ir-test: the IR_SELFTEST=1 image (build.sh).
IR_TEST = False
# --ir-to-ap (with --ir-test): the IR_TO_AP=1 image (-irap): entry 2 aimed at
# the last CPU must be taken there, then re-targeted to the
# BSP and back (DevMemRetargetIrte), each taken on its new destination.
IR_TO_AP = False
# --ir-to-ap-neg keep_dst (with --ir-to-ap): IR_TO_AP_NEG's image,
# whose re-target keeps the old destination; it must FAIL.
IR_TO_AP_NEG = None
IR_TO_AP_CHECKS = ["edu through entry 2 to the last CPU: taken there once, no fault"]
IR_TO_AP_SMP_CHECKS = ["edu through entry 2 moved to CPU 1: taken there once, no fault",
                       "edu through entry 2 moved back to the last CPU: taken there once, no fault"]
# --ir-line-move (with --ir-to-ap): the IR_LINE_MOVE=1 image (-irlmove): a
# line on edu's entry moved from the last CPU to CPU 1 (stub/ir_selftest_x64.h).
# --ir-line-move-neg free_before_drain: IR_LINE_MOVE_NEG's image
# (-irlmoveneg), which must FAIL that row (not VOID) with a stray interrupt.
IR_LINE_MOVE = False
IR_LINE_MOVE_NEG = None
IR_LINE_MOVE_CHECKS = ["line full: the bind from a full CPU 1 kept on the last CPU, counted on CPU 1, the line taken "
                       "there, the fill returned",
                       "line move: moved from the last CPU to CPU 1 on its own vector, the entry re-aimed, taken on "
                       "CPU 1, the old vector freed after the drain, no stray interrupt",
                       "line race: two binders, retries and spins waiting on another binder's move, the used counts "
                       "one vector for the line, none kept"]
# --ir-line-torn (with --ir-line-move): the IR_LINE_TORN=1 image (-irltorn):
# the unit's main thread binds the line with edu's entries cleared in the
# move-out; its row, then the unit's end with slot 11h's fault.
# --ir-line-torn-neg keep_vector: IR_LINE_TORN=keep_vector's image
# (-irltorn-irltornneg), which must FAIL the torn row (not VOID), the fault
# line and every other row as without it.
IR_LINE_TORN = False
IR_LINE_TORN_NEG = None
IR_LINE_TORN_CHECK = ("line torn: edu's entries cleared in the move-out, the bind refused as torn, the binder's "
                      "vector returned, the line kept on its owner")
IR_LINE_TORN_FAULT = r"^scc_rt_fault: slot 11 from [0-9a-f]+: the device was torn down during the rebind$"
IR_LINE_MOVE_STRAY = r"^irq: vector [0-9a-f]+ on lapic [0-9a-f]+ has no handler: counted and ended \(said once\)$"
# --dmar-neg ir_other|other_unit (with --ir-test): DMAR_NEG's image (-dmarneg-<name>), a negative
# control that must FAIL with the stub's refusal line: interrupt remapping off in one of several
# units (ir_other), or the covering unit not set up (other_unit).
DMAR_NEG = None
DMAR_NEG_LINE = {
    "ir_other": r"^dmar: refused: interrupt remapping is off in the unit covering [0-9a-f]+:[0-9a-f]+\.[0-7], "
                r"one of several: no interrupt given$",
    "other_unit": r"^dmar: refused: the remapping unit at [0-9a-f]+ that covers it is not set up "
                  r"\(DMAR_ALL_UNITS=0 leaves it as found\)$",
}
# The interrupt remapping self-test's checks (stub/ir_selftest_x64.cc), in
# order, and the faults it provokes: (reason, interrupt index).
IR_TEST_CHECKS = [
    "edu through entry 1: delivered, no fault",
    "edu through entry 0 (another function's): blocked, fault 26h",
    "edu through entry 255 (not present): blocked, fault 22h",
    "edu through entry 256 (beyond the table): blocked, fault 21h",
    "edu's DMA transfers completed",
    "edu writes entry 0's address with data bit 16 set (reserved): blocked, fault 20h",
    "edu through entry 1 again: delivered, no fault",
]
IR_TEST_FAULTS = [(0x26, 0), (0x22, 0xFF), (0x21, 0x100), (0x20, 0)]
# --ir-table-test (with --ir-test): the IR_TABLE_TEST=1 image (-irtable), the
# remapping table's rows after the self-test's (stub/ir_selftest_x64.h).
IR_TABLE_TEST = False
# --ir-table-neg no_reuse|halt|no_sid (with --ir-table-test): IR_TABLE_NEG's
# image (-irtableneg-<name>), a negative control that must FAIL.
IR_TABLE_NEG = None
# --ir-table-big (with --ir-table-test): the IR_TABLE_TEST=2 image
# (-irtable-irtbig): the table sized at 512 entries (IRTA.S 8), "irq remap:
# on: ... 200 entries", and full fills 512 less the entries present.
IR_TABLE_BIG = False
IR_TABLE_NEGS = ("no_reuse", "halt", "no_sid")
IR_TABLE_CHECKS = ["churn: every cycle given, delivered, no fault",
                   "full: every free entry given once, then one refusal",
                   "stale: entry taken again, edu's re-target refused, the entry unchanged"]
# The table rows' region, and the lines their takes print (DmarRemapInterrupt's
# GSTS and IRTE lines, and the full table's refusal): ir_table_check's.
IR_TABLE_REGION = r"^irq remap table test: start$.*?^irq remap table test: done, [^\n]*$"
IR_TABLE_FULL = (r"^dmar: refused: the interrupt remapping table of the unit covering "
                 r"[0-9a-f]+:[0-9a-f]+\.[0-7] is full \((?:100|200) entries present\): no interrupt given$")


def ir_table_strip(serial):
    """The serial without the table rows' region (IR_TABLE_TEST)."""
    return re.sub(IR_TABLE_REGION, "", serial, flags=re.M | re.S) if IR_TABLE_TEST else serial


def ir_table_check(serial):
    """The IR_TABLE_TEST rows: (ok, the lines). Counts are hex (DisplayUint64)."""
    m = re.search(IR_TABLE_REGION, serial, re.M | re.S)
    region = m.group(0) if m else ""
    lines = re.findall(r"^irq remap table test: [^\n]*$", region, re.M)
    tests = [l[len("irq remap table test: "):] for l in lines if l.endswith((": ok", ": BAD"))]
    pre = [int(x, 16) for x in re.findall(r"^irq remap table test: (?:churn|full|stale): entries present "
                                          r"before: ([0-9a-f]+)$", region, re.M)]
    churn = re.findall(r"^irq remap table test: churn ([0-9a-f]+): given ([0-9a-f]+), delivered "
                       r"([0-9a-f]+), refused ([0-9a-f]+)$", region, re.M)
    full = re.findall(r"^irq remap table test: full: given ([0-9a-f]+), refused ([0-9a-f]+)$", region, re.M)
    refusals = re.findall(IR_TABLE_FULL, region, re.M)
    stale = re.findall(r"^irq remap table test: stale: edu's entry ([0-9a-f]+)$", region, re.M)
    taken = re.findall(r"^irq remap table test: stale: the handed-out function's entry ([0-9a-f]+)$",
                       region, re.M)
    bad = []
    if not m:
        bad.append("no table region (start and done lines)")
    if tests != [c + ": ok" for c in IR_TABLE_CHECKS]:
        bad.append("rows not all ok, in order")
    if len(pre) != 3 or pre[:2] != [2, 1]:
        bad.append("entries present before the rows %s, expected 2 (churn), 1 (full), then stale's" % pre)
    if churn != [("12c", "12c", "12c", "0")]:
        bad.append("churn line %s" % churn)
    size = 512 if IR_TABLE_BIG else 256
    if len(pre) >= 2 and [(int(g, 16), int(r, 16)) for g, r in full] != [(size - pre[1], 1)]:
        bad.append("full line %s, expected given %x, refused 1" % (full, size - pre[1]))
    sizes = re.findall(r"^irq remap table test: full: table entries ([0-9a-f]+)$", region, re.M)
    if [int(x, 16) for x in sizes] != [size]:
        bad.append("full: table entries %s, expected %x" % (sizes, size))
    on = re.findall(r"^irq remap: on: table at [0-9a-f]+, ([0-9a-f]+) entries, ", serial, re.M)
    if not on or any(int(x, 16) != size for x in on):
        bad.append("irq remap on lines' entries %s, expected %x" % (on, size))
    if len(refusals) != 1 or ("(%x entries present)" % size) not in refusals[0]:
        bad.append("full-table refusal lines %d, expected 1" % len(refusals))
    if len(stale) != 1 or stale != taken:
        bad.append("stale: edu's entry %s, the handed-out function's %s" % (stale, taken))
    if "irq remap table test: done, failures 0" not in lines:
        bad.append("table test done line not failures 0")
    out = lines + refusals + ["WRONG: " + b for b in bad]
    if IR_TABLE_NEG:
        out.append("table negative control %s: %s" % (IR_TABLE_NEG, "failed as required" if bad else
                                                       "NOT as required"))
    return not bad, out
# Set by --ir-test-blocking: the IR_SELFTEST=3 image (with DMAR_ALL_UNITS=1).
IR_BLOCKING = False
# Its checks, in order, and its interrupt faults; its DMA faults (one or
# more, QEMU's reason and source) are counted apart.
IR_BLOCKING_CHECKS = [
    "edu through its entry under a blocking unit: delivered, no fault",
    "edu through entry 255 (not present): blocked, fault 22h",
    "edu's DMA under a blocking unit: blocked, fault (no context entry)",
    "edu through its entry again: delivered, no fault",
]
IR_BLOCKING_FAULTS = [(0x22, 0xFF)]


QUIESCE_LINE = (r"^quiesce: messages masked for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) "
                r"\((MSI-X function mask|MSI off), control ([0-9a-f]{4})\)$")
HELD_LINE = (r"^quiesce: messages held for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]): "
             r"(?:([0-9a-f]+) of ([0-9a-f]+) pending \(entries((?: [0-9a-f]+)*)\)|not read \([^()\n]+\))$")
QUIESCE_PRE_LINE = r"^quiesce: masking messages for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7])$"
# A K6 teardown's MSI-X Function Mask (pci_x64.cc, MaskMsix), mid-run: its
# own result form, so that the unit-end mask of the same function later is
# not read as a second one.
QUIESCE_TEARDOWN_LINE = (r"^quiesce: messages masked for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) "
                         r"at teardown \(control ([0-9a-f]{4})\)$")
# A line printed before a bus mastering write the runtime waits on; its
# result is a later line naming the function.
# A DOMAINS K6 teardown's function that stopped answering (devmem_x64.cc,
# DevMemTeardown): the result of its masking pre-line, and of its "to be turned
# off" pre-line ("devmem: teardown: function BB:DD.F not answering (command
# FFFF)").
QUIESCE_GONE_LINE = (r"^quiesce: ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) not answering: "
                     r"messages not masked at the function$")
BM_GONE_LINE = r"^devmem: teardown: function %s not answering \(command FFFF\)$"
# A stop's result for a function that did not take the write: at the unit's
# end, or at a DOMAINS K6 teardown (pci_x64.cc).
BM_STUCK_LINE = (r"^(?:pci: bus mastering stays on for %s at the unit's end |"
                 r"devmem: teardown: function %s stuck \(command [0-9a-f]{4}\): marked gone$)")
BM_PRE_LINE = (r"^pci: bus mastering to be turned (on|off) for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7])"
               r"(?: and the bridges above it)?$")


def bm_pre_check(serial):
    """Every bus mastering pre-line has its result: a later line naming the
    same function and saying bus mastering is on (after "to be turned on")
    or off (after "to be turned off": at the unit's end, or a mid-run
    teardown's "(command ...)"), before the next pre-line for that
    function. A pre-line without it is where the wait did not end. (ok,
    the lines that fail)."""
    text = serial.splitlines()
    bad = []
    for k, l in enumerate(text):
        m = re.match(BM_PRE_LINE, l)
        if not m:
            continue
        way, f = m.group(1), m.group(2)
        done = False
        for l2 in text[k + 1:]:
            if re.match(BM_PRE_LINE, l2) and m.group(2) == re.match(BM_PRE_LINE, l2).group(2):
                break
            if re.match(r"^pci: bus mastering %s for %s " % (way, re.escape(f)), l2) or (
                    way == "off" and (re.match(BM_GONE_LINE % re.escape(f), l2) or
                                      re.match(BM_STUCK_LINE % (re.escape(f), re.escape(f)), l2))):
                done = True
                break
        if not done:
            bad.append("WRONG: %s: bus mastering to be turned %s, no result line (the wait did not "
                       "end)" % (f, way))
    return not bad, bad


def quiesce_check(serial, required=0):
    """The unit-end quiesce's lines (stub_x64.cc, QuiesceHandedOutInterrupts;
    pci_x64.h, MaskHandedOutMessages): (ok, the lines). Each names a
    function bus mastering was turned on for, at most once, in first
    turn-on order (the runtime walks its record of them in that order), and
    its control word reads back masked: the MSI-X Function Mask (bit 14)
    set, or MSI Enable (bit 0) clear. required: how many functions the
    image is known to leave sending messages at its end (the IR_SELFTEST
    image: edu, MSI on), each of which must have a line."""
    mastering = list(dict.fromkeys(re.findall(
        r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", serial, re.M)))
    found = re.findall(QUIESCE_LINE, serial, re.M)
    held = re.findall(HELD_LINE, serial, re.M)
    raw = re.findall(r"^quiesce: [^\n]*$", serial, re.M)
    lines, bad = list(raw), []
    pre = [l for l in raw if re.match(QUIESCE_PRE_LINE, l)]
    torn = re.findall(QUIESCE_TEARDOWN_LINE, serial, re.M)
    gone = re.findall(QUIESCE_GONE_LINE, serial, re.M)
    if len(raw) != len(found) + len(held) + len(pre) + len(torn) + len(gone):
        bad.append("a quiesce line not in the expected form")
    # A pre-line is printed before a write the runtime waits on: the next
    # quiesce line must be that function's result. A pre-line without it is
    # where the wait did not end.
    for k, l in enumerate(raw):
        m = re.match(QUIESCE_PRE_LINE, l)
        if not m:
            continue
        nxt = None
        if k + 1 < len(raw):
            nxt = (re.match(QUIESCE_LINE, raw[k + 1]) or re.match(QUIESCE_TEARDOWN_LINE, raw[k + 1]) or
                   re.match(QUIESCE_GONE_LINE, raw[k + 1]))
        if nxt is None or nxt.group(1) != m.group(1):
            bad.append("%s: masking begun, no result line (the wait did not end)" % m.group(1))
    # The held lines: one per function masked by its MSI-X Function Mask, in
    # the same order; a count that is its entries' count and at most E.
    fm = [f for f, how, _ in found if how == "MSI-X function mask"]
    if [h[0] for h in held] != fm:
        bad.append("held lines are not one per Function-Mask-masked function, in order")
    for f, n, e, ents in held:
        if n and (int(n, 16) != len(ents.split()) or int(n, 16) > int(e, 16) or
                  any(int(x, 16) >= int(e, 16) for x in ents.split())):
            bad.append("%s: the held line's count and entries do not agree" % f)
    names = [f for f, _, _ in found]
    if len(set(names)) != len(names):
        bad.append("a function masked twice")
    if any(f not in mastering for f in names):
        bad.append("a function masked that bus mastering was not turned on for")
    elif [f for f in mastering if f in names] != names:
        bad.append("functions masked out of first turn-on order")
    for f, control in torn:
        if not int(control, 16) & 0x4000:
            bad.append("%s: the teardown control word read back does not show the mask" % f)
    for f, how, control in found:
        c = int(control, 16)
        if (how == "MSI-X function mask" and not c & 0x4000) or (how == "MSI off" and c & 1):
            bad.append("%s: the control word read back does not show the mask" % f)
    if len(found) < required:
        bad.append("quiesce lines %d, expected at least %d (a function left sending messages "
                   "was not masked)" % (len(found), required))
    if not raw:
        lines.append("no quiesce line")
    lines += ["WRONG: " + b for b in bad]
    return not bad, lines


def ir_test_check(serial):
    """The IR_SELFTEST image's lines: (ok, the lines)."""
    serial = ir_table_strip(serial)
    lines = re.findall(r"^(?:irq remap selftest: [^\n]*|dmar: fault: [^\n]*|"
                       r"dmar: IRTE [^\n]*)$", serial, re.M)
    tests = [l[len("irq remap selftest: "):] for l in lines
             if l.startswith("irq remap selftest: ") and l.endswith((": ok", ": BAD"))]
    # DisplayUint64 prints hex.
    faults = [(int(r, 16), int(x, 16)) for r, x in re.findall(
        r"^dmar: fault: source [0-9a-f]+:[0-9a-f]+\.[0-7] reason ([0-9a-f]+) interrupt index "
        r"([0-9a-f]+)$", serial, re.M)]
    irtes = re.findall(r"^dmar: IRTE ([012]): vector [0-9a-f]+, fixed, edge, physical, to APIC id "
                       r"[0-9a-f]+, source [0-9a-f]{2}:[0-9a-f]{2}\.[0-7] verified "
                       r"\(SVT 01b, SQ 00b\)$", serial, re.M)
    checks, want, entries = ((IR_BLOCKING_CHECKS, IR_BLOCKING_FAULTS, ["0"]) if IR_BLOCKING else
                             (IR_TEST_CHECKS, IR_TEST_FAULTS, ["0", "1"]))
    if IR_TABLE_BIG:  # the table is 512 entries: the entry beyond it is 512
        checks = [c.replace("entry 256 (beyond", "entry 512 (beyond") for c in checks]
        want = [(r, 0x200 if (r, x) == (0x21, 0x100) else x) for r, x in want]
    if IR_TO_AP:
        checks = checks + IR_TO_AP_CHECKS + IR_TO_AP_SMP_CHECKS
        entries = entries + ["2"]
    move_bad = None
    if IR_LINE_MOVE:
        checks = checks + IR_LINE_MOVE_CHECKS + ([IR_LINE_TORN_CHECK] if IR_LINE_TORN else [])
        if IR_LINE_MOVE_NEG:  # the move row must FAIL, not VOID, with the stray line; the other rows ok
            move_bad = (tests == [c + ": ok" for c in checks[:-2]] + [IR_LINE_MOVE_CHECKS[1] + ": BAD",
                                                                       IR_LINE_MOVE_CHECKS[2] + ": ok"] and
                        not any(l.startswith("irq remap selftest: line move: VOID") for l in lines) and
                        re.search(IR_LINE_MOVE_STRAY, serial, re.M) is not None)
    dma = len(re.findall(r"^dmar: fault: source [0-9a-f]+:[0-9a-f]+\.[0-7] reason [0-9a-f]+ "
                         r"(?:read|write) [0-9a-f]+$", serial, re.M)) if IR_BLOCKING else 0
    ok = (tests == [c + ": ok" for c in checks] and
          "irq remap selftest: done, failures 0" in lines and
          (not IR_TO_AP or "irq remap selftest: entry 2 rows done, failures 0" in lines) and
          faults == want and irtes == entries and (dma >= 1 or not IR_BLOCKING) and
          len(re.findall(r"^dmar: fault: ", serial, re.M)) == len(want) + dma)
    if IR_LINE_TORN:
        torn = re.findall(IR_LINE_TORN_FAULT, serial, re.M)
        lines = lines + (torn or ["line torn: the torn fault line MISSING"])
        ok = ok and len(torn) == 1
        if IR_LINE_TORN_NEG:  # the torn row must FAIL, not VOID; the rest as without the control
            torn_bad = (tests == [c + ": ok" for c in checks[:-1]] + [IR_LINE_TORN_CHECK + ": BAD"] and
                        not any(l.startswith("irq remap selftest: line torn: VOID") for l in lines) and
                        len(torn) == 1)
            lines = lines + ["line torn negative control %s: %s" % (
                IR_LINE_TORN_NEG, "failed as required" if torn_bad else "NOT as required")]
            ok = False
    if IR_LINE_MOVE_NEG:
        lines = lines + ["line move negative control %s: %s" % (
            IR_LINE_MOVE_NEG, "failed as required" if move_bad else "NOT as required")]
        ok = False
    if DMAR_NEG:
        refused = re.findall(DMAR_NEG_LINE[DMAR_NEG], serial, re.M)
        lines = lines + refused + ["dmar negative control %s: %s" % (
            DMAR_NEG, "failed as required" if refused and not ok else "NOT as required")]
    return ok, lines


# Set by --line-test N (1-4): the LINE_SELFTEST=N image (build.sh).
LINE_TEST = None
# How each line self-test image ends (stub/line_selftest_x64.h).
LINE_TEST_END = {1: ("exit", 0), 2: ("fault", 2), 3: ("trap", 14), 4: ("fault", 17)}
# Set by --line-env-test: the LINE_ENV_SELFTEST=1 image (build.sh, -lenvtest), with --line-xchg-drill N
# (-lxdN), --line-heal-drill N (-lhdN) and --line-env-neg (-lenvnegN: 1 no_walk_recolour, 2 no_heal_entry).
LINE_ENV_TEST = False
LINE_XCHG_DRILL = 0
LINE_HEAL_DRILL = 0
LINE_ENV_NEG = 0
LINE_ENV_L = False  # --line-env-l (with --line-heal-drill 2 or 3 and --los): LINE_ENV_L=1's image, -lenvl
LINE_ENV_NEG_NAMES = {"no_walk_recolour": 1, "no_heal_entry": 2}
# The env self-test's own lines (line_env_selftest_x64.cc), its lines' creation lines, its bind lines,
# and its lines' counts at the unit's end (irq_x64.cc). The first three are the rows' own.
LINE_ENV_PREFIXES = ("line env test: ", "line xchg drill: ", "heal line env drill: ", "line: line env test ",
                     "line env bind: ", "irq: line env test ")
# Set by --unpark-test N: the UNPARK_SELFTEST=N image (build.sh).
UNPARK_TEST = None
# Set by --hedge-test N (1-4): the HEDGE_SELFTEST=N image (build.sh), and how
# it ends: 1 and 2 slot 1's fault (alloc_tcb), 3 slot 12's (thread_init), 4 exit 0.
HEDGE_TEST = None
HEDGE_TEST_END = {1: ("fault", 1), 2: ("fault", 1), 3: ("fault", 12), 4: ("exit", 0)}
HEDGE_TEST_FAULT = {1: "a TCB is one object (k = 1)", 2: "the TCB object does not fit its slot",
                    3: "not a fresh TCB"}
HEDGE_TEST_SAY = {1: "alloc_tcb with k = 2", 2: "alloc_tcb with a header too big for the slot",
                  3: "thread_init on a TCB already initialised"}
HEDGE_TEST_CHECKS = ["spawn of a heap address returns -1", "spawn with a wrong stack top returns -1",
                     "spawn with its own stack top succeeds",
                     "spawn of a TCB already spawned returns -1"]
# Set by --alloc-test: the ALLOC_SELFTEST=1 image (build.sh).
ALLOC_TEST = False
# Set by --alloc-place-count: the ALLOC_PLACE_COUNT=1 image (-apc, build.sh), whose PhaseReport prints
# `alloc place: objects N, bytes placed B, units U`; a report, not a check.
ALLOC_PLACE_COUNT = False
ALLOC_TEST_CHECKS = [
    "start",
    "differential: every case run: ok",
    "differential: fast and C++ paths: same offset, slab advance (the 16-rounded bytes) and words: ok",
    "differential: zeroed bytes, the header after the k m trace words, nothing past: ok",
    "differential: the fast path took no fallback: ok",
    "fallback: k = 2^28: ok",
    "fallback: u = 2^59: ok",
    "fallback: 16 bytes for 0 units: ok",
    "fallback: 48 bytes for 2 units: ok",
    "fallback: the slab 16 bytes short: ok",
    "fast path: an object that fills the slab exactly: ok",
    "fallback: the budget 16 bytes short of the object: ok",
    "fast path: an object whose bytes reach the budget exactly: ok",
    "fallback: the budget used up: ok",
    "fallback: the slab above its limit: ok",
    "no probe sent to the window's exit by an interrupt: ok",
    "done, failures 0",
]
# Set by --end-hold-test N: the END_HOLD_TEST=N image (build.sh). N=1: the
# unit's exit takes the IOMMU's lock and sends its CPU a vector whose
# handler aborts (code 1): the end's stop must say "IRTEs not cleared
# (IOMMU lock held here)" for each handed-out function (with --nic, one).
# N=2, the negative control without the check, must FAIL: its end waits
# forever. N=3: CPU 1 holds the lock across the unit's exit (0): the end
# must wait for it, say it took the lock after the release, and take the
# IOMMU step ("IRTEs cleared N"; N is 0 for a function without MSI, as
# --nic's; with --ir-test, whose self-test leaves entries for the function,
# some stop must clear at least one). N=4, the negative control that takes
# any hold for its own CPU's, must FAIL: its stop says "IRTEs not cleared
# (IOMMU lock held here)".
END_HOLD_TEST = 0


def end_hold_check(serial):
    """The END_HOLD_TEST image's lines: (ok, the lines)."""
    lines = re.findall(r"^end hold test: [^\n]*$", serial, re.M)
    if END_HOLD_TEST in (1, 2):
        held = re.findall(r"^stop: [^\n]*IRTEs not cleared \(IOMMU lock held here\)[^\n]*$", serial, re.M)
        ok = (len(lines) == 1 and re.fullmatch(r"end hold test: the IOMMU's lock held, vector [0-9a-f]+ "
                                               r"sent to this CPU", lines[0]) is not None and len(held) >= 1)
        return ok, lines + (held or ["no stop line with the lock held here"])
    cleared = re.findall(r"^stop: [^\n]*IRTEs cleared [0-9]+[^\n]*$", serial, re.M)
    if IR_TEST:
        cleared = [l for l in cleared if re.search(r"IRTEs cleared [1-9]", l)]
    ok = (lines == ["end hold test: the IOMMU's lock held by CPU 1 across the unit's end",
                    "end hold test: the end found the IOMMU's lock held by CPU 1 and took it after its "
                    "release: ok"] and len(cleared) >= 1)
    return ok, lines + (cleared or ["no stop line with the entries cleared"])


def alloc_test_check(serial):
    """The ALLOC_SELFTEST image's lines, each ok, in order: (ok, the lines)."""
    lines = re.findall(r"^alloc selftest: [^\n]*$", serial, re.M)
    return lines == ["alloc selftest: " + c for c in ALLOC_TEST_CHECKS], lines
# --colours: a COLOURS=1 image (build.sh; -colours, before -trapist1). With it:
# --colour-neg (COLOUR_NEG=alloc0, -colourneg1: GC_VERIFY's colour1 check must
# count bad words), --colour-neg-handle (COLOUR_NEG=handle, -colourneg2, a
# DOMAINS image: colour1 must count a bare and a two-bit handle bad), --irm-neg
# (IRM_NEG=gcmark_scan, -irmneg1: the run must end in the strip-before-compare
# PANIC), --kabi-colour-test N (KABI_COLOUR_SELFTEST=N,
# -kcolourtest<N>; 3 needs --nic: RAW_UNIT_START=virtio-net) and --kabi-colour-neg N (KABI_COLOUR_NEG=N,
# -kcolourneg<N>; 16 only with --kabi-colour-test 3).
# --colour-neg-bad (COLOUR_NEG=alloc_bad, -colourneg3; no GC_VERIFY): scc_rt_alloc's result carries a
# bad colour, for scc's loaded-value barrier rows (the unit must end in slot 38's fault: --unit-end fault:38).
COLOURS = False
COLOUR_NEG = 0  # 1: alloc0, 2: handle, 3: alloc_bad
IRM_NEG = False
KABI_COLOUR_TEST = 0
KABI_COLOUR_NEG = 0
# --kabi-colour-test 3 with --kabi-colour-neg 16: slot 16 keeps the base's colour, so the unmap is refused and the
# re-map finds the mapping still live (devmem_x64.cc, the refusals' Say lines), each exactly once and in this order;
# without the NEG neither line appears.
KABI_COLOUR3_REFUSALS = ("devmem: unmap refused: no live mapping of that word for the device; nothing changed",
                         "devmem: map refused: mapped for this device already")
# --tid-test (with --colours and --phase: TID_TEST=1, -tidt): exactly two "tid test: generation G good C"
# lines (one per scc_rt_alloc_tcb; runtime/efi/units/lvb/tideq spawns once before its rounds and once after), the
# second at a later generation, so a flip lies between them, each at its generation's good colour (tid_colour_of;
# or the next generation's, read across a flip). --tid-neg (with --colours: TID_NEG=unwritten, -tidneg1): the id
# word is never written, so `current` reads 0 while main's id and alloc_tcb's are right: a unit that compares
# `current ()` with its main's id sees them differ (judged by the unit's own exit, --unit-end).
TID_TEST = False
TID_NEG = False
# --colour1-floor N: the least colour1 count a run must reach (default 1).
COLOUR1_FLOOR = 1
# --bd5-neg (BD5_NEG=stale, -bd5neg1) and --idle-neg (IDLE_NEG=fs, -idleneg1):
# the run must end in the dispatch or the idle PANIC.
BD5_NEG = False
IDLE_NEG = False
# --phase-thread-neg NAME (PHASE_THREAD_NEG=running_mask or old_rule, -phtneg-NAME): names the image; its phase
# line must fail the gcverify judgement.
PHASE_THREAD_NEG = ""
# --lvb-raw-test: the LVB_RAW_TEST=1 image (-lvbrawtest, x64 only; build.sh), whose kernel also accepts a raw
# unit with the test routine-table magic (scc --gc lvb --host raw --lvb-raw-test). It names the image only.
LVB_RAW_TEST = False
BD5_PANIC = r"\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*: a thread's colour is not its CPU's phase"
IDLE_PANIC = r"\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*: idle: fs base moved while idle"
IRM_PANIC = r"\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*: a coloured word reached a heap compare"


def kabi_colour_check(serial):
    """The KABI_COLOUR_SELFTEST image's lines: every check ok and no failure; with
    --kabi-colour-neg N, a check of slot N FAILED and the failures not 0; test 2 also
    lends a coloured device address, which ends the unit with slot 20's fault
    "coloured device address" before the lend returns; test 3 also prints the refused-unmap
    count line, exactly once: (ok, the lines)."""
    lines = re.findall(r"^kabi colour selftest: [^\n]*$", serial, re.M)
    failed = [l for l in lines if l.endswith(": FAILED")]
    done = [l for l in lines if l.startswith("kabi colour selftest: done, failures ")]
    if KABI_COLOUR_NEG:
        ok = (len(done) == 1 and not done[0].endswith(" 0") and failed != [] and
              all(("slot %d " % KABI_COLOUR_NEG) in l for l in failed))
    else:
        ok = len(done) == 1 and done[0].endswith(" 0") and failed == [] and len(lines) >= 13
    if KABI_COLOUR_TEST == 2:
        fault = re.search(r"^scc_rt_fault: slot %x from [0-9a-f]+: coloured device address$" % 20,
                          serial, re.M)
        lines.append(fault.group(0) if fault else "fault line MISSING")
        ok = (ok and fault is not None and
              "kabi colour selftest: lend a coloured device address" in lines and
              "kabi colour selftest: the coloured lend returned" not in lines)
    if KABI_COLOUR_TEST == 3:
        counts = [l for l in lines if l.startswith("kabi colour selftest: colour3: refused unmaps ")]
        refusals = [l for l in re.findall(r"^devmem: [^\n]*$", serial, re.M) if l in KABI_COLOUR3_REFUSALS]
        lines += refusals
        ok = (ok and len(counts) == 1 and
              refusals == (list(KABI_COLOUR3_REFUSALS) if KABI_COLOUR_NEG == 16 else []))
    return ok, lines


def hedge_test_check(serial):
    """The HEDGE_SELFTEST image's lines (stub/hedge_selftest_x64.cc): (ok, the lines). 1-3: the line
    before the refused call, its slot's fault with the check's text, and no line after it; 4: each
    spawn check ok, then done with no failure."""
    lines = re.findall(r"^hedge selftest: [^\n]*$", serial, re.M)
    if HEDGE_TEST == 4:
        want = ["hedge selftest: %s: ok" % c for c in HEDGE_TEST_CHECKS] + ["hedge selftest: done, failures 0"]
        return lines == want, lines
    fault = re.search(r"^scc_rt_fault: slot %x from [0-9a-f]+: %s$" % (
        HEDGE_TEST_END[HEDGE_TEST][1], re.escape(HEDGE_TEST_FAULT[HEDGE_TEST])), serial, re.M)
    ok = lines == ["hedge selftest: " + HEDGE_TEST_SAY[HEDGE_TEST]] and fault is not None
    return ok, lines + [fault.group(0) if fault else "fault line MISSING"]


def tid_colour_of(gen):
    """Generation gen's good colour as the tid line prints it (the colour bit >> 44). The marker's image
    (GC_MARKER_TEST=2): bit 44 + gen mod 3 (marker_heal_x64.cc, MarkHealColourOf; mod 2 under
    MARKER_NEG=two_colours); the PHASE_COLOURS drill: bit 46 at gen mod 4 = 3, else bit 44 + (gen - gen / 4)
    mod 2 (phase_colour_x64.cc, PhaseColourOf). Generation 0's is the boot colour, bit 44, in both."""
    if PHASE_COLOURS:
        return 1 << (2 if gen % 4 == 3 else (gen - gen // 4) % 2)
    return 1 << (gen % (2 if MARKER_NEG == 12 else 3))


def tid_test_check(serial):
    """The TID_TEST image's lines (stub/thread_x64.cc, SccRtAllocTcb): exactly two, the second at a
    later generation than the first, and each line's good colour its generation's (tid_colour_of) or,
    since the line reads the generation before the colour and a flip publishes the next colour before
    it stores the next generation, the next generation's. The colours have period 3 (or 4, 2), so two
    lines a multiple of it apart carry one colour: equal colours are not a failure. (ok, the lines)."""
    lines = re.findall(r"^tid test: [^\n]*$", serial, re.M)
    m = [re.match(r"^tid test: generation ([0-9a-f]+) good ([0-9a-f]+)$", l) for l in lines]
    if len(m) != 2 or None in m:
        return False, lines
    gc = [(int(x.group(1), 16), int(x.group(2), 16)) for x in m]
    ok = gc[1][0] > gc[0][0] and all(c in (tid_colour_of(g), tid_colour_of(g + 1)) for g, c in gc)
    return ok, lines + ["tid test: generation %x good %x, %s (wanted %x or %x)" % (
        g, c, "ok" if c in (tid_colour_of(g), tid_colour_of(g + 1)) else "WRONG", tid_colour_of(g),
        tid_colour_of(g + 1)) for g, c in gc]


# --cas-unit casx2|casflip (x64, with --phase; the units in units/lvb, README.md): the unit's own rows, judged from the
# serial. casx2 (with --unit-end exit:7): FAILED on status 4, 5 or 6 (a cas failed) or any PANIC; VOID (exit 3, to be
# run again) on a status below 4 (no worker ran), on fewer than 0x10 flips, on "CPUs at it K of K" other than --smp, or
# on other than one exit line; else ok. casflip (with --marker-neg 10, --tid-test and --unit-end exit:3): VOID unless
# its preconditions hold: flips, raises and cycles >= 1 ("flips"); two tid lines, the first at generation 0 and the
# second at the phase line's ("tid lines"); that generation not a multiple of 3, else the second spawn's colour is the
# first's ("generation"); recoloured fields 0 ("recoloured"); heal calls >= 1 ("heal"). Then ok on one exit line with
# status 3 and no PANIC, else FAILED. A VOID run is never
# a PASS: its other checks are printed, and the run exits 3 whatever they say.
CAS_UNIT = None
CAS_UNIT_VOID = False


def cas_unit_check(serial):
    """--cas-unit's verdict: (state "ok", "VOID" or "FAILED", the lines)."""
    def last(rx, grp=1):
        v = None
        for m in re.finditer(rx, serial, re.M):
            v = int(m.group(grp), 16)
        return v
    st = [int(x, 16) for x in re.findall(r"^scc_rt_exit_process: status ([0-9a-f]+)$", serial, re.M)]
    panic = len(re.findall(r"PANIC", serial))
    flips = last(PHASE_LINE1)
    gen = last(PHASE_LINE1, 3)
    if CAS_UNIT == "casx2":
        cpus = [(int(m.group(4), 16), int(m.group(5), 16)) for m in re.finditer(PHASE_LINE1, serial, re.M)][-1:]
        status = st[-1] if st else None
        if (status is not None and 4 <= status <= 6) or panic:
            state = "FAILED"
        elif (status is None or status < 4 or len(st) != 1 or flips is None or flips < 0x10 or
              cpus != [(X64_CPUS, X64_CPUS)]):
            state = "VOID"
        else:
            state = "ok"
        return state, ["casx2: status %s (7: no cas failed; 4-6: a cas failed; below 4: no worker ran), exits %d, "
                       "PANICs %d, flips %s (floor 10), CPUs at it %s (--smp %d)"
                       % ("-" if status is None else "%x" % status, len(st), panic, "-" if flips is None else "%x" % flips,
                          " of ".join("%x" % c for c in cpus[0]) if cpus else "-", X64_CPUS)]
    raises = last(r"^driver: raises pace ([0-9a-f]+),")
    cycles = last(r"^reclaim: cycles ([0-9a-f]+) ")
    tid = [(int(a, 16), int(b, 16)) for a, b in
           re.findall(r"^tid test: generation ([0-9a-f]+) good ([0-9a-f]+)$", serial, re.M)]
    heal = last(r"^marker heal:.*\bheal calls ([0-9a-f]+)")
    recol = last(r"^marker heal:.*\brecoloured fields ([0-9a-f]+)")
    pre = {"flips": all(v is not None and v >= 1 for v in (flips, raises, cycles)),
           "tid lines": len(tid) == 2 and tid[0][0] == 0 and gen is not None and tid[1][0] == gen,
           "generation": gen is not None and gen % 3 != 0,
           "recoloured": recol == 0,
           "heal": heal is not None and heal >= 1}
    missed = [k for k, v in pre.items() if not v]
    if missed:
        state = "VOID"
    elif len(st) == 1 and st[0] == 3 and panic == 0:
        state = "ok"
    else:
        state = "FAILED"
    h = lambda v: "-" if v is None else "%x" % v
    return state, ["casflip: status %s (3: both cas succeeded), exits %d, PANICs %d; flips %s, raises %s, cycles %s, "
                   "generation %s, tid [%s], heal calls %s, recoloured fields %s; preconditions missed: %s"
                   % (",".join("%x" % v for v in st) or "-", len(st), panic, h(flips), h(raises), h(cycles), h(gen),
                      "; ".join("%x %x" % t for t in tid), h(heal), h(recol), ", ".join(missed) or "none")]


def unpark_test_check(serial):
    """The UNPARK_SELFTEST image's lines: the birth colour ok, each colour ok (the permit set,
    self colour-free), the slot test ok, no failure, and
    slot 4's fault for the refused unpark: (ok, the lines)."""
    lines = re.findall(r"^unpark selftest: [^\n]*$", serial, re.M)
    want = (["unpark selftest: birth colour: ok"] +
            ["unpark selftest: colour %x: ok" % c for c in range(8)] +
            ["unpark selftest: slot test: ok", "unpark selftest: done, failures 0",
             "unpark selftest: unpark a heap address" if UNPARK_TEST == 1 else
             "unpark selftest: unpark an address inside a slot"])
    fault = re.search(r"^scc_rt_fault: slot 4 from [0-9a-f]+: the thread is not a TCB$", serial,
                      re.M)
    lines.append(fault.group(0) if fault else "fault line MISSING")
    return lines[:-1] == want and fault is not None, lines


# Set by --page-test [2|3]: the PAGE_SELFTEST=1 (or 2 or 3, the negative controls) image (build.sh).
PAGE_TEST = 0
# The page allocator self-test's checks, in order (stub/page_alloc_x64.cc).
PAGE_TEST_CHECKS = [
    "200 allocated, aligned, zeroed, distinct",
    "200 freed, cache at most its maximum, the rest on the global list",
    "200 reallocated from free pages, zeroed again, none from the bump",
    "refuses a double free, an unaligned, a foreign and a bump page",
    "refuses a unit window page and a device-memory pool page",
    "counts: allocs - frees unchanged over the test",
    "reserve: 1/32 of the page block, at least 2 MiB, at most half",
    "reserve: unit requests stop at it, the kernel may enter it",
    "reserve: the drained pages are back",
]
# The multi-CPU step's checks (qemu_smoke runs 4 CPUs, so 3 APs).
PAGE_TEST_MP_CHECKS = [
    "multi-CPU: each raced page freed exactly once",
    "multi-CPU: no page handed to two CPUs at once",
    "multi-CPU: concurrent mappings into fresh page tables all kept",
]


def page_budget_hint(serial):
    """A note, never a verdict: the slot self-test (THREAD_SELFTEST=1) keeps its slots' pages, and
    since the page source became the 2 MiB frames the page self-test after it runs out of frames
    at qemu_smoke's default 256M ("PageAlloc: no frame left to split"). The row still FAILs; this
    only names the cause. The combination needs about 1 GiB of guest RAM (--mem 1G)."""
    if THREAD_TEST == 1 and PAGE_TEST and re.search(
            r"PANIC \*\*\* \*\*\* \*\*\* \S*page_alloc_x64\.cc:\d+: PageAlloc: no frame left to split", serial):
        return ["(the slot self-test keeps its pages and the page self-test then runs out of frames: "
                "this combination needs about 1 GiB of guest RAM, e.g. --mem 1G)"]
    return []


def page_test_check(serial):
    """The PAGE_SELFTEST image's lines: each check ok, in order, then the self-test ok, and
    nothing FAILED: (ok, the lines)."""
    lines = re.findall(r"^pages: [^\n]*$", serial, re.M)
    results = [l for l in lines if l.endswith((": ok", ": FAILED")) or "self-test" in l]
    want = ["pages: %s: ok" % c for c in PAGE_TEST_CHECKS]
    skip = "pages: multi-CPU step skipped (fewer than 2 APs)"
    if STAT_NEG:
        # STAT_NEG=1, the per-CPU counts' negative control: the readers sum CPU 0's block only, so with
        # APs allocating the single-CPU checks pass and a multi-CPU step's count check must FAIL.
        n = len(want)
        mp = results[n:n + len(PAGE_TEST_MP_CHECKS)]
        failed = (X64_CPUS >= 3 and any(l.endswith(": FAILED") for l in mp) and
                  results[n + len(mp):] == ["pages: self-test FAILED"])
        return results[:n] == want and failed, lines
    if PAGE_TEST == 1 and X64_CPUS < 3:
        want += ["pages: self-test ok"]
        return results == want and skip in lines, lines + page_budget_hint(serial)
    if PAGE_TEST == 1:
        want += ["pages: %s: ok" % c for c in PAGE_TEST_MP_CHECKS] + ["pages: self-test ok"]
        return results == want and skip not in lines, lines + page_budget_hint(serial)
    n = len(want)
    if PAGE_TEST == 3:
        # 3, the page-table lock's negative control: everything passes but the mapping check,
        # which fails (a lost table), or the run ends in a PANIC of the page-table code, or in a
        # page fault in the step's upper-half window (an AP's tag store through a mapping whose
        # table another AP's table replaced; the lines of several CPUs may interleave).
        mp = results[n:n + len(PAGE_TEST_MP_CHECKS)]
        panic = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* \S*x64_mmu\.cc:\d+: [^\n]*", serial)
        # A page fault counts only inside the step's own range, which the image prints first.
        rng = re.search(r"^pages: multi-CPU: mapping range ([0-9a-f]+) - ([0-9a-f]+)$", serial, re.M)
        for m in re.finditer(r"cr2\s+((?:[0-9a-f]{16})+)", serial):
            # Lines of several CPUs may interleave: cr2 values can run together, 16 digits each.
            for k in range(0, len(m.group(1)), 16):
                cr2 = int(m.group(1)[k:k + 16], 16)
                if rng and int(rng.group(1), 16) <= cr2 < int(rng.group(2), 16):
                    panic.append("page fault in the mapping range: cr2 %x" % cr2)
        want_mp = ["pages: %s: ok" % c for c in PAGE_TEST_MP_CHECKS[:-1]]
        failed = (mp[:-1] == want_mp and mp[-1:] == ["pages: %s: FAILED" % PAGE_TEST_MP_CHECKS[-1]] and
                  results[n + len(mp):] == ["pages: self-test FAILED"])
        return results[:n] == want and (failed or bool(panic)), lines + panic[:1]
    # 2, the negative control: the single-CPU checks pass, and the multi-CPU step fails, by
    # its lines or by the allocator's own PANIC (a lost bitmap update makes a later alloc or
    # free refuse; the whole run then fails, as it must).
    n = len(want)
    mp = results[n:n + len(PAGE_TEST_MP_CHECKS)]
    panic = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* \S*page_alloc_x64\.cc:\d+: [^\n]*", serial)
    failed = (len(mp) == len(PAGE_TEST_MP_CHECKS) and any(l.endswith(": FAILED") for l in mp) and
              results[n + len(mp):] == ["pages: self-test FAILED"])
    return results[:n] == want and (failed or (bool(panic) and not mp)), lines + panic[:1]


# Set by --frame-test [2]: the FRAME_SELFTEST=1 (or 2, the negative control) image (build.sh).
FRAME_TEST = 0
# The frame allocator self-test's checks, in order (stub/frame_alloc_x64.cc).
FRAME_TEST_CHECKS = [
    "alloc: distinct, aligned, inside a block, writable",
    "alloc: the free count dropped by the frames taken",
    "free: every frame accepted, the count restored",
    "realloc: taken and freed again",
    "refuses a double free",
    "refuses an unaligned address",
    "refuses a bump page",
    "refuses a device-memory pool address",
    "refuses page 0's frame and a reserved range",
    "refuses a split frame",
    "refusals: counted, nothing freed twice",
    "refuses a permanent frame",
]
# Set by --frame-run (with --frame-test, on a side-map image: GC_VERIFY, GC_MARKER_TEST=2 or HEAL_MARK):
# the run step's checks (FrameAllocRunPermanent, stub/frame_alloc_x64.cc) after "refuses a permanent frame".
FRAME_RUN = False
FRAME_RUN_CHECKS = [
    "run: 3 frames, contiguous inside one block, not the frame taken before",
    "run: each frame permanent (refused by a free), counted",
    "run: one longer than any block refused, the free count unchanged",
    "run: one past the free count refused, the free count unchanged",
    "run: the frame taken before freed",
]
FRAME_TEST_MP_CHECKS = [
    "multi-CPU: each raced frame freed exactly once",
    "multi-CPU: no frame handed to two CPUs at once",
]
FRAME_TEST_TAIL_CHECKS = [
    "reserve edge: unit takes stop exactly at the reserve",
    "reserve edge: the kernel may enter the reserve",
    "reserve edge: every frame back",
    "coverage: every conventional 2 MiB range outside the bump is a frame",
    "one owner per byte: no frame overlaps the bump, the image, the pool, this stack or a page table",
]


def frame_test_check(serial):
    """The FRAME_SELFTEST image's lines. 1: every check ok, in order, then the self-test ok.
    2 (the negative control): the single-CPU checks pass and the run fails after them, by a
    FAILED line or by a PANIC of the frame or page allocator (a lost bitmap or count update):
    (ok, the lines). 3 (FRAME_SELFTEST=3, no free frame for the refusals step): the checks
    before that take pass, then "frame self-test: no free frame", the self-test FAILED, and no
    PANIC of any kind."""
    lines = re.findall(r"^frames: [^\n]*$", serial, re.M)
    results = [l for l in lines if l.endswith((": ok", ": FAILED")) or "self-test" in l]
    want = ["frames: %s: ok" % c for c in FRAME_TEST_CHECKS + (FRAME_RUN_CHECKS if FRAME_RUN else [])]
    full = want + ["frames: %s: ok" % c for c in FRAME_TEST_MP_CHECKS + FRAME_TEST_TAIL_CHECKS]
    if FRAME_TEST == 1:
        return results == full + ["frames: self-test ok"], lines
    if FRAME_TEST == 3:
        k = FRAME_TEST_CHECKS.index("refuses an unaligned address")
        nofree = re.findall(r"^frame self-test: no free frame$", serial, re.M)
        anypanic = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
        ok = (results[:k] == want[:k] and len(nofree) == 1 and not anypanic and
              "frames: self-test FAILED" in results and
              not any("refuses a split frame" in l for l in results))
        return ok, lines + nofree + anypanic[:1]
    n = len(want)
    panic = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* \S*(?:frame|page)_alloc_x64\.cc:\d+: [^\n]*", serial)
    failed = any(l.endswith(": FAILED") for l in results[n:]) and "frames: self-test FAILED" in results[n:]
    return results[:n] == want and (failed or bool(panic)), lines + panic[:1]


# Set by --domains (a DOMAINS=1 image, build.sh) and --dom-test [2|3|5] (DOM_SELFTEST=1, or 2: the
# negative control, or 3: the boot self-test, then the K5 kill self-test in place of the unit's
# main, run with --unit-out '' --unit-end exit:0, or 5: the boot self-test, then the K10a
# handle-routine self-test, run the same way); --dom-test implies --domains.
DOMAINS_ON = False
DOM_TEST = 0
# --table-refuse: the image built with STACK_NEG=table_refuse (build.sh), whose stack pool refuses every
# table page past each table's first (stub/stack_x64.cc); run with a unit's --unit-end abort:3.
TABLE_REFUSE = False
# --stack-window-one: STACK_NEG=window_one (build.sh), the stack window one PML4 entry whatever the pool's (its line
# entries 1, reservations 1fff). --res-table-refuse: STACK_NEG=res_table_refuse, the reservation ring's pages past
# its first 1024 entries refused. --stack-bump-tables: STACK_NEG=bump_tables, the stack window's page tables from the
# boot bump, refused at its kernel floor. Each runs with a unit's --unit-end abort:3 (window_one's cause
# stack.window_full, res_table_refuse's stack.res_table).
STACK_WINDOW_ONE = False
RES_TABLE_REFUSE = False
STACK_BUMP_TABLES = False
# Every x64 boot's stack window line (StackPoolInit), after the pool's: one line, LO = POOL_WINDOW_BASE + w x 2^39 with
# w the pool line's windows, S = 255 - w entries (1 with --stack-window-one), C = floor(S x 2^39 / (2^26 + 2^12))
# reservations. A boot that stops before it (the pool self-test's PANIC) has none: not judged here.
STACK_WINDOW_LINE = r"^stack window: ([0-9a-f]+), entries ([0-9a-f]+), reservations ([0-9a-f]+)$"
# --stack-cache-neg no_cas|no_zero_cached: the image built with that STACK_NEG (build.sh). no_cas: THREAD_SELFTEST=4's
# double-release check FAILs, every other check ok. no_zero_cached: the pool self-test's NEG line, as --stack-neg.
STACK_CACHE_NEG = ""
K7BR_PROBE = False  # --k7br-probe (with --dom-test 4): the K7BR_PROBE=1 image (-k7brp), whose K4 self-test adds the probe's 3 checks
DOM_K7BR_CHECKS = [
    "T2 driver: a thread on a tier-2 reservation charged to its HOME exited and its exit refunded the reservation",
    "every pool-range refund saw its charge word still naming the record (at least one)",
    "every tier-2 refund saw its charge word still naming the record (at least one)",
]
K4_SLAB_STRICT = False  # --k4-slab-strict: the K4_SLAB_STRICT=1 image (-k4strict), whose storm adds the no-slab-stop check
CARVE_NEG = False  # --carve-neg: the CARVE_NEG=1 image (-carveneg), whose boot carve takes no frame
STAT_NEG = False  # --stat-neg (with --page-test): the STAT_NEG=1 image (-statneg), whose count readers see CPU 0 only
HEAP_TIME = False  # --heap-time: the HEAP_TIME=1 image (-heaptime): the heap setup's TSC lines (heapz: and its summary)
DEBUG_ASSERT = False  # --debug-assert: the DEBUG_ASSERT=1 test image (-dbgassert): bounded kernel waits (smp_x64.cc)
FRAME_PERM_NEG = 0  # --frame-perm-neg [2|3]: the FRAME_PERM_NEG=1 image (-permneg): a stray free of a carve frame, refused; 2 (-permneg2): of an S frame; 3 (-permneg3): the same on an S of frames and bump pages
K4_NEG = 0  # --k4-neg 1: the DOM_SELFTEST=4 image built with K4_NEG=no_room_test (its room tests must FAIL)
K5_NEG = 0  # --k5-neg 1|2: the DOM_SELFTEST=3 image built with K5_NEG=no_reap_pick|no_recheck (must fail)
# --k5-handoff 1|2|3: the DOM_SELFTEST=3 image built with K5_HANDOFF=on|no_handoff|reap_off_home
# (-k5handoffN): 1 adds DOM_K5_HANDOFF_CHECK after the trace check; 2 must FAIL DOM_K5_HANDOFF_FAILS
# (run with --unit-end exit:failed); 3 ends in Reap's PANIC (a reap off the thread's home).
K5_HANDOFF = 0
# --glive-row 1|2|3 (with --dom-test 3): the GLIVE_ROW=a|b|ctl image (-gliveN, build.sh): in place of
# the K5 self-test, main leaves by exit_thread and K kills V's domain (1: V parked, 2: V queued, run
# at --smp 1) or, 3, kills nothing (V leaves by exit_thread); then K leaves by exit_thread. Wants the
# row's lines and the unit's end (run with --unit-out '' --unit-end exit:0).
GLIVE_ROW = 0
GLIVE_W = 0  # --glive-w N (with --glive-row 5): the GLIVE_W_SLOTS=N image (-wN)
GLIVE_NEG = 0  # --glive-neg 1|2|3 (with --glive-row): the GLIVE_NEG=reap_untested|end_unforced|no_kill_handoff image (-gliveneg1..3); the row then hangs
# Row 2 prints no check (K kills and exits with no line between); its kill is read from the unit's-end
# K5 lines, as every row's: kills 1 and reaped 1 (rows 1, 2), kills 0 and reaped 0 (row 3).
GLIVE_ROW_CHECKS = {1: "V parked in D, main gone; K kills D (kDomOk)",
                    3: "V parked in D, main gone; K unparks V, V exits by exit_thread (no kill)",
                    4: "V parked in D, main gone; K kills D (kDomOk)",
                    6: "V spins then parks in D, main gone; K kills D (kDomOk)",
                    7: "V spins in D, main gone; K kills D (kDomOk)",
                    8: "V parked in E (D's child), main gone; K kills E, K2 kills D"}
# --k7b N: the DOM_SELFTEST=3 image built with K7B (-k7bN; build.sh: 1 on, 2 reaped, 3 skip_t2,
# 4 skip_killed, 5 phase1_victims, 6 no_handoff, 7 short_walk, 8 handoff_live, 9 handoff_killed,
# 10 nested, 11 cap1): the K7B checks after the trace check and after the deferred free (DOM_K7B_*).
K7B = 0
DOM_SPAWNS = 0  # --dom-spawns N: the K3 threads line must count N or more unit spawns
# The K1 self-test's checks, in order (stub/domain_x64.cc).
DOM_TEST_CHECKS = [
    "root: 32-aligned base, record space, its own creator",
    "handle: bit 3 set, accepted, names the root",
    "handle: accepted with any niche bits 2:0 (bit 3 read alone)",
    "handle: accepted in every colour",
    "name: bit 3 clear, accepted as a name, names the root",
    "refuses a name word as a handle",
    "refuses a handle as a name word",
    "refuses 0 and a word outside record space",
    "refuses the page header (offset < 64)",
    "refuses an interior offset (32-aligned, not a record base)",
    "300 records under the root: distinct, aligned, ALIVE, in the root's pages",
    "they fill whole pages first: 15 pages for root + 300",
    "a child's children go to the child's own page",
    "a freed slot: its handle is refused, a second free is refused",
    "the freed slot is the next one handed out",
    "a reused slot: every word zero but hdr (ALIVE)",
    "side: a freed record's entry reads 0 when its slot is taken again",
    "slot numbers: page x 21 + slot, and back, for the first and last slot of 3 pages",
    "hdr: bits 9 and 63:32 zero in the root and the 300 records",
    # K2 (carving, newDomain/grow/give).
    "K2: newDomain T under the root (strict, 8 MiB)",
    "K2: 10^4 random newDomain/grow/give keep the sum invariant, each child visited once",
    "K3 fold: kills mixed into the random ops; ops under a killed domain take else (dying)",
    "K2 give: M re-parented to B, carve moved, P keeps its other children",
    "K2 give back to the creator: visited exactly once, no link on P, B's link stale",
    "K2 give loop: 20 round trips and a second domain reuse B's one link",
    "K2 g3: give with no room in B -> else, nothing moved",
    "K2 g1: P DYING -> give, newDomain and grow under P take else",
    "K2 g4: after a give, B's walk reaches M and M's children",
    "K2 g5: the creator dead, a given M stays valid and on B's walk",
    "K2 g6: a lax M given across groups -> else",
    "K2 F0: grow refused without the parent's authority, OK with an ancestor's",
    "K2 link slots are refused as handles and names",
    "K2 give vs kill(B): mid-give stamp, kill after, kill before: M's subtree dies with B exactly when moved",
    "K2 creation bomb: budget 12 KiB -> 3 pages, 63 records, then else",
    "K2 g2: give M into its own subtree (or to itself) refused",
    # K3 (TCB v2, HOME/ACTING).
    "K3: TCB v2: ACTING 152 = scc prefix's last word (160), HOME 448, drive_flags 456, 512 B",
    "K3: HOME root for a kernel thread; ACTING 0 reads as HOME, a set ACTING overrides, HOME unchanged",
]
# The K5 kill self-test's checks (DOM_SELFTEST=3, stub/dom_kill_selftest_x64.cc), in order.
# The K7a self-test's checks (stub/dom_gc_selftest_x64.cc), in order; with FR_NEG the ones in
# DOM_K7A_FRNEG_FAILS fail.
DOM_K7A_CHECKS = [
    "live pair: the holder graph under HOME, the target graph under the named record (S2 order)",
    "record edges: the name's slab page charged whole to its creator once per cycle",
    "touched list: each charged record once (A, B, the root)",
    "collisions: none",
    "kill C: kDomOk",
    "dead_at_start: C dead at the first cycle starting after its kill; A alive",
    "DOM_RELEASE=0, the read-only oracle: dead pairs' targets unmarked, cells untouched",
    "dead pair: the target never followed, no packet under the dead record (S3, S6)",
    "record release (4c): both heap cells nulled by cmpxchg16b ({0, 0})",
    "a pair whose name changes between the classifying read and the 16-byte load: FAIL, not followed (negative)",
    "a dead pair whose cell is not 16-byte aligned: FAIL, never skipped (negative)",
    "a pair's name as the object's last trace word: FAIL (M1', negative)",
    "mid-build: frames charged to ACTING; with ACTING dead_at_start, to HOME (no packet under it)",
    "HOME dead_at_start: the thread and an r5 env of its domain are skipped (S1)",
    "TCB slot and stack class: charged once per cycle; not for a thread spawned this cycle",
    "ThreadId of a dead domain's thread: the committed slot charged to the holder (E2)",
    "frame pairs: dead + scoped -> the target under the dead record (S6 exception); dead + "
    "unscoped -> name only; live -> the target under its record",
    "100 cycles x 3 domains: |charge(D) - admitted(D)| <= A_cyc(D) = 0 (W = 1, B_pkt = 0, no "
    "allocation during a cycle)",
    "lazy reset: a record charged earlier but untouched this cycle reads 0",
    "collision counter: 1 for an object reached under two records (its positive control)",
    "liveness: a domain reached only by its thread: its record edge taken, its creator's page "
    "charged once (X1, audit A1)",
    "liveness: a child keeps its parent alive: G -> F -> the root, each page once",
    "liveness: r4, a line's owner record lives (strong), no heap charge to it",
    "liveness: a dead_at_start record's edge stops at it (no parent edge)",
    "edge walk: 100 pairs into the leaf of a depth-48 chain: each record visited once (49)",
    "device memory: a pool word in each of the 8 colours, heap trace word and root word: counted, "
    "never followed, no FAIL",
    "device memory: the word just past the pool is not device memory: FAIL (negative)",
    "record-only victim root: a killed record held only by a victim's HOME lives and is listed as "
    "held only by victims; the victim's words are not traced, nothing is charged to it",
    "record-only stack-charge root: a record named only by a charge word lives and is listed; one "
    "reached in the first phase is not; a cleared word names none",
    "record-only parent walk: a charge word on W, whose parent P nothing reached in the first "
    "phase, lists W and P",
    "phase contract: a victim or stack-charge root before the second phase is refused (a FAIL), "
    "not taken",
    "phase contract: an ordinary root in the second phase is refused (a FAIL), its record not "
    "reached",
]
# With --k7-neg N (K7_NEG, build.sh) the checks of DOM_K7A_K7NEG_FAILS[N] fail: 1 no_home_edge,
# 2 no_victim_edge, 3 victim_words, 4 victims_in_phase1, 5 early_record_only, 6 late_ordinary.
_K7A_VICTIM = DOM_K7A_CHECKS[-5]
_K7A_CHARGE = DOM_K7A_CHECKS[-4]
_K7A_PARENT = DOM_K7A_CHECKS[-3]
_K7A_EARLY = DOM_K7A_CHECKS[-2]
_K7A_LATE = DOM_K7A_CHECKS[-1]
DOM_K7A_K7NEG_FAILS = {
    1: ["liveness: a domain reached only by its thread: its record edge taken, its creator's page "
        "charged once (X1, audit A1)"],
    2: [_K7A_VICTIM, _K7A_CHARGE, _K7A_PARENT],
    3: [_K7A_VICTIM],
    4: [_K7A_VICTIM, _K7A_CHARGE, _K7A_PARENT],
    5: [_K7A_EARLY],
    6: [_K7A_LATE],
}
K7_NEG = 0
DOM_K7A_FRNEG_FAILS = [
    "DOM_RELEASE=0, the read-only oracle: dead pairs' targets unmarked, cells untouched",
    "dead pair: the target never followed, no packet under the dead record (S3, S6)",
    "mid-build: frames charged to ACTING; with ACTING dead_at_start, to HOME (no packet under it)",
    "frame pairs: dead + scoped -> the target under the dead record (S6 exception); dead + "
    "unscoped -> name only; live -> the target under its record",
]
FR_NEG = False
# With --pair-name-neg (PAIR_NEG=name_unchecked) the name-changed check fails.
DOM_K7A_PAIRNEG_FAILS = [
    "a pair whose name changes between the classifying read and the 16-byte load: FAIL, not followed (negative)",
]
PAIR_NEG = False
DOM_K5_CHECKS = [
    "setup: threads spinning, parked, yielding, spawning (24 children), nested (VC) and a survivor (S) all ran",
    "at the kill: the spinner preempted mid-instruction, the parker blocked inside scc_rt_park (k4)",
    "kill V: kDomOk; V and VC DEAD with death epochs; T and S ALIVE; the root refused",
    "after DEAD no victim runs (spinning, parked then unparked, yielding, spawning, children, nested); "
    "the survivor runs on",
    "LK: the five victims and every spawned child KILLED by a dispatch or queue site; the survivor not",
    "trace: no dispatch of a victim after its kill (victim dispatches 0)",
    "deferred free (Z1): every reaped thread's stack freed at a later dispatch after an ack round",
    "spawn guard (k3): alloc_tcb and thread_init for a dying new-thread domain park the caller as killed; "
    "no slot (alloc) and no stack (init) taken",
    "self-kill and a killer inside the killed subtree: steps 1-4 done (DEAD), then the caller parks as killed",
    "k1: two CPUs kill D and its descendant C at once (16 rounds, chain 48 with fans and a give-link): every "
    "descendant DYING before either step 3; all DEAD after, the given M with them",
]
# The remote kill's kick cases follow (stub/dom_kill_selftest_x64.cc, at its end).
DOM_K5_KICK_CHECKS = [
    "kr1 a lone victim spinning on an AP, killed from CPU 0: the kill returns, the victim KILLED and "
    "stopped, the AP idle with its save areas back, after a forced preemption and the idle entry",
    "kr2 a lone victim inside a counted section, then a routine, on an AP (at most 4 rounds): the kill "
    "returns, the victim KILLED and stopped, the AP idle with its save areas back, after a forced yield "
    "at the routine's return (no preemption, no park) and the idle entry",
    "kr3 16 victims on one AP, killed from CPU 0 (at most 4 rounds; whether the dead-pick cap left "
    "the switched-from victim on the queue is information): all KILLED and stopped, the AP idle with its "
    "save areas back",
    "kr3-det 16 victims on one AP with its one-shot zero dead-pick cap armed, killed from CPU 0: the cap "
    "survives a pick among its live victims, fires once at the kick and leaves the switched-from "
    "victim on the queue; the idle loop's picks reap all 16; all KILLED and stopped, the AP idle with its "
    "save areas back, the cap disarmed",
    "kr4 a victim beside a survivor on an AP, killed while the victim runs (at most 6 rounds, until "
    "the kick is marked): the victim KILLED and stopped; the survivor, alone on the AP, runs on and is "
    "preempted at most twice over 20 wake IPIs",
]
# The K4 allocation self-test's checks (DOM_SELFTEST=4, stub/dom_alloc_selftest_x64.cc), in order.
DOM_K4_CHECKS = [
    "the charge domain of main (no build) is its HOME (the root)",
    "spawn: each thread's slot and stack charged to its HOME (2 x (slot + 16 KiB) per domain), the stacks recorded",
    'storm (3 domains, 6 preemptible threads, 2 yielding at each object): admitted never past the budget (brake sum + reserved <= budget in each domain once the storm joined, the final used within it)',
    "storm: every thread stopped by its domain's brake within one object of the budget, rc set on each domain, SHORT_BUDGET to the hook",
    'storm: after the exits alloc = the bytes used + the slots + the allowances abandoned to it or still held for it, exactly (interleaved domains charged only their own, stacks refunded to their records)',
    'M2: a 64 KiB+ object admitted as exactly its size (no allowance), counted large',
    'M2: an object larger than the allowance admitted as exactly its size',
    "scc_rt_alloc charges ACTING's domain: 10 objects of 64 B, alloc + 640 once the allowance is given back",
    'brake: 4 KiB objects stop at the budget (16 of 64 KiB), rc set, SHORT_BUDGET, the brake counted',
    'brake: the refused object admitted nothing (n1), alloc = the bytes used',
    'brake: a 64 KiB+ object refused at budget',
    "devmem: a pool take (create, ln_try) takes pool memory only, never charging ACTING's domain (at budget or with room)",
    'a carve (DomNew) from a domain whose budget the brake sum fills is refused, reserved unchanged',
    'stack_take charges its class to HOME and records the range; the release refunds the record',
    'stack growth with ACTING another (full) domain charges HOME, not ACTING',
    'a thread slot past the budget: SHORT_BUDGET, no record, alloc and reserved unchanged',
    'a refill by a thread whose HOME is DYING goes to the kill path (parked killed by itself, nothing admitted)',
    'spawn guard: alloc_tcb for a dying new-thread domain parks the caller, with nothing charged',
    "slot charge: SlotPages() x 4 KiB (at most the stride); the spawn's charge, alloc_tcb's give-back and every storm thread's slot record are that many bytes",
    "spawn fill: in a 1 MiB domain, threads that exit at once fill it to exactly (budget - one stack) / slot spawns, each leaving its slot charged; the next spawn's charges are refused, nothing left charged",
]
# K4_SLAB_STRICT=1 (--k4-slab-strict): after the storm's checks, no thread stopped at its CPU's slab.
DOM_K4_STRICT_CHECK = "storm: no thread stopped by its CPU's slab (K4_SLAB_STRICT: per-CPU slabs)"
# Its negative controls must FAIL at least these: K4_NEG=no_room_test (1) the room tests;
# K4_NEG=pool_charge (2) exactly the pool check.
DOM_K4_NEG_FAILS = {1: {DOM_K4_CHECKS[2], DOM_K4_CHECKS[8]}, 2: {DOM_K4_CHECKS[11]}}
# The K5 negative control K5_NEG=no_recheck (2) must FAIL at least these: after DEAD a victim runs,
# a victim is not KILLED, a victim is dispatched after its kill, and a reaped stack is not freed.
# (K5_NEG=no_reap_pick (1) ends in the dispatch assert's PANIC, not in an exit.)
DOM_K5_NEG_FAILS = {2: {DOM_K5_CHECKS[3], DOM_K5_CHECKS[4], DOM_K5_CHECKS[5], DOM_K5_CHECKS[6]}}
# K5_HANDOFF (--k5-handoff): its check, after the trace check; no_handoff (2) leaves the parker
# blocked, so it and the LK check must FAIL.
DOM_K5_HANDOFF_CHECK = "k5: the blocked victim handed to its home and reaped (one hand-off, a reap at the wake site)"
DOM_K5_HANDOFF_FAILS = {2: {DOM_K5_CHECKS[4], DOM_K5_HANDOFF_CHECK}}
# K7B (--k7b): four checks after the trace check (the walk's hand-off, or with reaped/handoff_killed
# a victim reaped first; live roots; the slot count; nested cycles refused) and one after the
# deferred free (a reaped thread's TCB charge word). Each negative control FAILs at least its
# own; handoff_live (8) ends in the hand-off's PANIC instead.
DOM_K7B_W1 = "k7b: the walk found the stranded victim, handed it to its home, reaped (its domain V listed, a reap at the wake site)"
DOM_K7B_W7 = "k7b: a victim reaped before its hand-off: skipped (reaped) or handed off without effect (handoff_killed)"
DOM_K7B_W3 = "k7b: live threads are roots, not victims (T and S not listed, the survivor not handed off)"
DOM_K7B_W4 = "k7b: walked every slot below the mark (before <= walked <= after; no spawner, so equal)"
DOM_K7B_NEST = "k7b: a nested cycle and a nested DomGcBegin refused while a cycle runs"
DOM_K7B_W2 = "k7b: a reaped thread's TCB stack-charge word holds its record (listed) until the word is 0 (not reached)"
DOM_K7B_FAILS = {3: {DOM_K7B_W2}, 4: {DOM_K7B_W2}, 5: {DOM_K7B_W1}, 6: {DOM_K7B_W1, DOM_K5_CHECKS[4]},
                 7: {DOM_K7B_W4}, 10: {DOM_K7B_NEST}, 11: {DOM_K7B_W1}}


def k5_checks():
    """The K5 checks a run expects, in order: with --k5-handoff the hand-off check after the trace check;
    with --k7b its four checks there and its fifth after the deferred-free check."""
    k7b = [DOM_K7B_W7 if K7B in (2, 9) else DOM_K7B_W1, DOM_K7B_W3, DOM_K7B_W4, DOM_K7B_NEST] if K7B else []
    return DOM_K5_CHECKS[:6] + ([DOM_K5_HANDOFF_CHECK] if K5_HANDOFF else []) + k7b + DOM_K5_CHECKS[6:7] + \
        ([DOM_K7B_W2] if K7B else []) + DOM_K5_CHECKS[7:]
# The K10a handle-routine self-test's checks (DOM_SELFTEST=5, stub/dom_k10_selftest_x64.cc), in order.
DOM_K10_CHECKS = [
    "t1 placement: a holder X of h_P makes newDomain h_P: the child's record is in a slab page of P (creator P, not X), parent P; the bare form makes a child of X (HOME = ACTING); strict with budget 0 refused (D3)",
    't2 a name word (bit 3 clear) passed as a handle: refused (else) by newDomain, grow (as D and as auth), give, spawn, isDead and kill; nothing changes',
    't2 an interior address (record + 32, bit 3 set) passed as a handle: refused by every routine',
    't2 a give-link slot passed as a handle: refused by every routine',
    't3 give h_M with B as a name word: else, M stays; with h_B: ok, parent(M) = B',
    "t3b give by a thread of X (HOME not an ancestor of M's parent Q): else; with h_Q passed as auth: ok",
    "t4 grow C by a thread of X: else; with h_C alone as auth: else; with h_P: ok; by a thread of P (HOME = the parent): ok; C's budget grew by exactly the two oks",
    "t4b HOME X with ACTING = P (inside build h_P): grow of P's child C is else (authority is HOME); mine wraps {P, p}; the bare newDomain makes a child of P",
    "t5 spawn h_D by a thread of X: the new thread's HOME = D, ACTING 0; kill h_D: D DEAD, the thread KILLED and stopped; the spawner (HOME X, which conferred it) runs on",
    't5 p3 spawn h_D on a DEAD D: else (no thread)',
    "t5b D killed between spawn h_D's ALIVE test and alloc_tcb: the guard does not park the live spawner (HOME X); spawn takes else; D DEAD; no thread_reserve count taken, one slot (never reused) and no stack",
    'isDead h / isDead r: 0 while ALIVE and while DYING (L7), 1 at DEAD; the name form refuses a handle word',
    'mine p outside a build: {HOME, p}',
    "t7 kill h_E by a thread of E's child E2: E and E2 DEAD, the caller parked as killed (kill never returned)",
]
# K10b-1's build checks, appended (stub/dom_k10_selftest_x64.cc, t6).
DOM_K10_CHECKS += [
    't6a enter into a DEAD domain: else, nothing changes (depth 0, ACTING 0)',
    't6b a spawn inside build h_B makes a B thread (HOME = B, ACTING 0); K4 charges its slot to B',
    't6c nested build h_D inside build h_E: ACTING D, depth 2; exit(D) restores E, exit(E) restores 0',
    "t6d new inside f is admitted to D: 10 objects of 64 B, alloc(D) + 640 once the allowance is given back",
    't6e mine inside f gives {D, p}',
    't6f D killed while an allocation-free f runs: f completes, exit gives else {0, 0}, the caller (HOME X) runs on',
    "t6g the builder's HOME killed during f: the builder is reaped (KILLED), D stays ALIVE",
    't6h exit at depth 0, and exit with h not the chain top (a forged frame word naming E): else {0, 0}, then ACTING 0 and depth 0, never ACTING = E',
    't6i thread exit inside f at depth 2: the chain and ACTING reset at exit, counted (unbalanced builds +1)',
    't6k (B2) f kills D, then a plain spawn: the builder is not parked, the new thread (HOME = D) never runs, exit gives else',
    't6l builds nest at most kDomBuildMax (16): the 17th enter gives else, the 16 exits restore ACTING 0',
    't6m enter(h, n) with n = 1 and n = 2^63: else before any side effect; enter(h, 0) then works; exit with p = 0 gives else {0, 0} (E8)',
    't6n NO-BUILD: refused inside an open build; set on the thread, its builds give else; its child inherits it and its build gives else',
]
# K10b-2a's refused refills inside a build (stub/dom_k10_selftest_x64.cc, t7; D [BUILD-EXIT] B (d), (b)).
DOM_K10_CHECKS += [
    "t7a (d) build h_D, D ALIVE with a 64 KiB budget: 4 KiB objects stop at 16, the refusal is a build brake (+1, HOME's 0), rc set on D, HOME's alloc unchanged; exit gives {D, p}",
    't7b (b) D killed inside build h_D: the next refill (64 KiB + 16) is admitted to HOME (+65552), D gets nothing, no brake counted; exit gives else {0, 0}',
    "t7c a brake outside any build (HOME's own budget, depth 0) counts no build brake",
]
# The domain kabi slots 24-38 through gKabi (stub/dom_k10_selftest_x64.cc, t8; S4b-3 paired ABI event).
# t8n: a non-domain unit's table (FillUnitKabiFor); --kabi-nodom-neg (KABI_NODOM_NEG=leave26) must fail it.
DOM_K10_T8N = "t8n a non-domain unit's table (FillUnitKabiFor, dom false): 0-23 and 38 from gKabi, 24-37 fault entries"
DOM_K10_CHECKS += [
    "t8a routine tables of 39, 24 and 17 slots are accepted and filled from gKabi; slot 26's entry calls SccRtDomNew, 24 and 38 their fault stubs",
    DOM_K10_T8N,
    't8b slots 26/27/33/31/32: new h_P gives {1, handle} (parent P), a name word {0, refused}; new_here {1, handle} (parent X); mine {HOME, p}; isdead 0 while ALIVE; isdeadp {name, p} 0, the null dptr 1',
    't8c slots 29/30 (status 0 ok, 1 else; auth HOME): grow C by HOME X 1, grow B8 0 (+4096); give with B a name word 1, with h_B 0 (parent M = B8)',
    't8d slots 35/36: enter(h, 1) 1; enter(h, 0) 0, mine inside {D, p}; exit {D, p}; ACTING 0 after',
    't8e slot 34: spawn(h_D, f, w0, w1, w2) 0, the thread gets rdi/rsi/rdx = the words and nothing past them, HOME = D, ACTING 0; on a DEAD D 1',
    't8f slot 28: kill h_D gives 0, then isdead 1',
]
# --dom-neg 1|2|3: the DOM_SELFTEST=5 image built with DOM_NEG=handle_no_bit3|spawn_home_self|
# guard_no_target; the checks that must FAIL (by their prefix), exactly (1 and 2 include the
# gKabi wrapper checks t8b/t8c and t8e, which see the same mutant through slots 26-34).
# 4|5|6 (K10b-1: build_no_restore|build_no_retest|build_trust_frame) and 7 (K10b-2a: build_brake_home):
# at least these must FAIL.
DOM_NEG = 0
# --k10-slot-fault N: the DOM_SELFTEST=5 image built with K10_SLOT_FAULT=N (build.sh), run with
# --unit-end fault:N: every check ok, then the probe's line and slot N's fault.
K10_SLOT_FAULT = 0
# --dom-test 7: the heal self-test (stub/heal_selftest_x64.cc), in place of the unit's main,
# run with --unit-out '' --unit-end exit:0; --heal-fault N (the HEAL_FAULT=N image, run with
# --unit-end fault:38): every check ok, the probe's line, and slot 38's fault frame from the call
# site the probe printed; --heal-neg (HEAL_NEG=pair_push_before_dead_test): t5 FAILS, alone.
# --heal-fault 10 (with --colours): no fault frame, the begin probe's line and HealCycleBegin's PANIC
# (begun while open) end the run. --heal-fault 11 (with --colours): no fault frame and no PANIC; the
# begin probe's line, then its refusal line (a colour not the phase's: refused, counted, nothing
# published), and the unit goes on to exit 0.
HEAL_FAULT = 0
HEAL_NEG = False
# --heal-t20 (with --dom-test 7 and --smp-test): the HEAL_T20=1 image (-healt20), whose checks end
# with t20, the quiescence row; --heal-neg-round (HEAL_NEG=no_round, -healneg4, with --heal-t20):
# the round is left out, so t20 FAILS, alone.
HEAL_T20 = False
# --heal-timing (with --dom-test 7, --colours and --smp-test): the HEAL_TIMING=1 image (-healtime), whose checks add t23's two
# after t14 (the timing record in the last frame; every timed heal right), and its time lines, one per form.
HEAL_TIMING = False
DOM_HEAL_T23 = ["t23 the timing record is in the record space's last frame (kDomMaxFrames)",
                "t23 every timed heal healed and wrote its slot and marked its object (no log room: its grey bit)"]
HEAL_NEG_ROUND = False
# --heal-t24 (with --dom-test 7 and --smp-test): the HEAL_T24=1 image (-healt24), whose checks end with
# t24, the per-CPU counts row; --heal-neg-cnt (HEAL_NEG=cnt_row0, -healneg6, with --heal-t24): t24 FAILs.
HEAL_T24 = False
HEAL_NEG_CNT = False
DOM_HEAL_T24 = "t24 two CPUs heal at once: the summed counts are exact and each CPU's row holds its own heals"
DOM_HEAL_T20 = "t20 across CPUs: End, a round, then Begin; no heal body saw the descriptor change under it"
HEAL_BEGIN_PANIC = {10: "heal: cycle begun while open or with no round since the last end"}
HEAL_BEGIN_REFUSED = 11
# --heal-test (with --colours): the HEAL_SELFTEST=1 image (-healtest), the heal self-test without
# DOMAINS (stub/heal_raw_selftest_x64.cc) in place of the unit's main, run with --unit-out ''
# --unit-end exit:0; --heal-fault N (1, 5-9: --unit-end fault:38, slot 38's fault frame from the
# call site the probe printed; 10, 11: the begin PANIC); --heal-neg-fs (HEAL_NEG=fs_colour,
# -healneg2): t18 and t19 FAIL, alone; --heal-neg-open (HEAL_NEG=open_ignored, -healneg3, with
# --heal-fault 5, run with --unit-end exit:0): every check ok, the probe's line, then the slot
# returns, no fault frame, and the unit exits 0; any fault, crash or hang FAILs.
HEAL_TEST = False
# --heal-drill (with --colours): the HEAL_DRILL=1 image (-healdrill), the E11 bridge's count-mode
# producer (stub/heal_drill_x64.cc). PASS also needs the "heal drill: count cycle open" line, then
# "heal drill: calls n, ..." with n >= 1 (the unit's slot-38 calls returned), and no PANIC. Its
# lines are taken out before the output is matched. --heal-drill-counts C,P,O,W,L (hex, with
# --heal-drill): the counts line must be exactly calls C, pushes P, outside O, writes W, cas lost L.
HEAL_DRILL = False
HEAL_DRILL_COUNTS = None
HEAL_NEG_RAW = 0


def heal_drill_check(serial):
    """The HEAL_DRILL=1 image's lines: (ok, the lines)."""
    opened = re.findall(r"^heal drill: count cycle open, heap \[[0-9a-f]+, [0-9a-f]+\), colour [0-9a-f]+$", serial, re.M)
    counts = re.findall(r"^heal drill: calls ([0-9a-f]+), pushes ([0-9a-f]+), outside ([0-9a-f]+), "
                        r"writes ([0-9a-f]+), cas lost ([0-9a-f]+)$", serial, re.M)
    ok = (len(opened) == 1 and len(counts) == 1 and int(counts[0][0], 16) >= 1 and
          "PANIC *** *** *** " not in serial)
    lines = [l for l in serial.splitlines() if l.startswith("heal drill: ")]
    if HEAL_DRILL_COUNTS is not None:
        want = tuple(int(x, 16) for x in HEAL_DRILL_COUNTS.split(","))
        got = tuple(int(x, 16) for x in counts[0]) if len(counts) == 1 else None
        ok = ok and got == want
        if got != want:
            lines.append("WRONG: expected counts %s" % HEAL_DRILL_COUNTS)
    return ok, lines or ["heal drill lines MISSING"]
HEAL_RAW_CHECKS = [
    "t0 before the first begin the phase word is closed with a nonzero colour (rule C0)",
    "t0b after begin the phase word is open, its colour unchanged",
    "t1 kind 0 rec 0: v' = a | PhaseGood(), the slot written, one count push",
    "t11 the call wrote at most 8 + 256 bytes below the caller's rsp, and rsp came back unchanged",
    "t6 a lost cmpxchg returns the slot's word; nothing written",
    "t7 a misaligned word and a word outside the heap: healed, written, counted outside; a null word stays 0",
    "t13 on the interrupt stack a heal is served: healed, written",
    "t12 with the reschedule flag set the heal returns with it still set, no park, the slot healed",
    "t17 the heap's first and last slots are healed and written",
    "t18 with the thread's good colour not the phase's the heal colours with PhaseGood()",
    "t19 a flip while open: the open bit kept, the previous colour recorded, the heal colours with the new phase",
    "t20 count mode: the slot healed, one push counted, the 15 words around it unchanged",
    "t21 count mode with no logs: begun, the slot healed and written, one push counted",
    "t0c after end the phase word is closed, its colour unchanged (rule C0)",
]
# With --gc-marker-image (GC_MARKER_TEST=2 with COLOURS=1: build.sh's HEAL_MARK, the heal's mark mode,
# heal_mark_x64.cc): the mark checks, printed after t21 in this order, before t0c.
HEAL_RAW_MARK_CHECKS = [
    "m0 the mark cycle over S is begun (HealMarkBegin) with a block carved",
    "m1 a white old object: healed, its bit set, one log entry, one push",
    "m2 the same object again: healed, a dup, no second entry",
    "m3 a word outside S: healed, counted outside, no push",
    "m4 armed: a white object counts one late mark, its second heal none; disarmed: none",
    "m5 the TAMS record at the first Place: an object past it is young (no bit, no push), one before it marks",
    "m6 a group taken after HealMarkTams (HeapTakeBlock's stamp) is young from its start",
    "m8 a run taken after HealMarkTams is young in each of its groups",
    "r1 a rollover before its publish: the heal uses the published colour's set (a dup there), the new set untouched",
    "r2 after the publish the heal pushes into the new set (bit, log), the old set unchanged; young there by its own gen",
    "r3 the second rollover zeroed the reused set: an object marked two generations ago is white and pushes, the rows at 0",
    "r3b HealMarkTams after the publish resets nothing: the appended entry and its bit stay",
    "r4 an object young in the previous generation is old in this one and pushes",
    "r5 a one-group run taken before HealMarkTams is not the CPU's block: an object bumped in the open block after the TAMS record is young",
    "r6 a Place while the CPU holds no block stamps nothing on its stale record: that group taken after HealMarkTams is young from its start",
    "m7 a mark descriptor that is not heal_mark's own is refused, counted, nothing published",
]
# With --los (LOS=1, the large-object space): the count cycle's L checks after t21, and with --gc-marker-image
# the mark-mode L checks after r6, before m7.
HEAL_RAW_LOS_CHECKS = [
    "hl1 a slot inside a Live L object heals (write-back, one push of an L base)",
    "hl2 an L base that is not a Live slot's pushes nothing (outside)",
]
HEAL_RAW_LOS_MARK_CHECKS = [
    "ml1 an L object's base: its slot bit set, one log entry, one push",
    "ml2 the same base again: a dup, no second entry",
    "ml3 an interior word of a Live L object (a page above its header): outside, the slot bit clear",
    "ml4 the header's push after an interior word's: the bit set by the header's push, one log entry",
    "ml5 an L object published after HealMarkTams: young (no bit, no push)",
    "ml6 a Retired slot's old base: outside",
    "ml7 HealMarkRollover zeroes the reused set's L bits",
]
# --heal-neg-outside (HEAL_NEG=heal_outside, -healneg7, with --los --heal-test, run with --unit-end fault:38):
# every check through t21 ok, the L probe's call site line, then slot 38's fault frame from that site with
# HEAL_RAW_OUTSIDE_WHY, and no hl1 line. --heal-neg-nohdr (HEAL_NEG=no_hdr_test, -healneg8, with --los
# --gc-marker-image --heal-test): ml3 and ml4 FAIL, alone.
HEAL_RAW_OUTSIDE_WHY = "heal: slot outside the heap"
# --heal-fault 12-14 with --gc-marker-image --heal-test: the mark probe after r6 and heal_mark_x64.cc's PANIC
# (the checks through r6 all ok, then the probe's line, the PANIC, and never the probe's return).
HEAL_MARK_PANIC = {12: "heal mark: HealMarkTams for a generation that is not the published colour's set's",
                   13: "heal mark: a heal under a colour with no set",
                   14: "heal mark: the drained count is not the set's pushes (a termination miss)"}
HEAL_RAW_NEG_FAILS = {2: {"t18 with the thread's good colour not the phase's the heal colours with PhaseGood()",
                          "t19 a flip while open: the open bit kept, the previous colour recorded, the heal colours with the new phase"},
                      8: {"ml3 an interior word of a Live L object (a page above its header): outside, the slot bit clear",
                          "ml4 the header's push after an interior word's: the bit set by the header's push, one log entry"}}
HEAL_RAW_FAULT_WHY = {1: "heal: bad kind", 5: "heal: no cycle published", 6: "heal: slot outside the heap",
                      7: "heal: dom heal kind without DOMAINS", 8: "heal: dom heal kind without DOMAINS",
                      9: "heal: record argument without DOMAINS", 15: "heal: slot outside the heap",
                      16: "heal: slot outside the heap"}


def heal_begin_panic(serial, prefix):
    """HEAL_FAULT 10 or 11: the begin probe's line, then HealCycleBegin's PANIC, and the begin never
    returns: (ok, the PANIC line or a note)."""
    panic = re.search(r"^[^\n]*\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*heal_x64\.cc:\d+: %s$" %
                      re.escape(HEAL_BEGIN_PANIC[HEAL_FAULT]), serial, re.M)
    probe = re.search(r"^%s: begin probe: case %x$" % (re.escape(prefix), HEAL_FAULT), serial, re.M)
    ok = panic is not None and probe is not None and \
        ("%s: begin probe: the begin returned" % prefix) not in serial
    return ok, panic.group(0) if panic else "(no begin PANIC)"


def heal_begin_refused(serial, prefix):
    """HEAL_FAULT 11: the begin probe's line, then its refusal line, no begin PANIC and no return of a
    begun cycle: (ok, the refusal line or a note)."""
    probe = re.search(r"^%s: begin probe: case %x$" % (re.escape(prefix), HEAL_FAULT), serial, re.M)
    refused = "%s: begin probe: refused, counted, nothing published" % prefix
    panic = re.search(r"\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*heal_x64\.cc", serial)
    ok = probe is not None and refused in serial.splitlines() and panic is None and \
        ("%s: begin probe: the begin returned" % prefix) not in serial
    return ok, refused if ok else "(no begin refusal, or a heal PANIC)"


def heal_raw_check(serial):
    """The HEAL_SELFTEST=1 image's lines: every check ok in order (--heal-neg-fs: t18 and t19 FAILED), the
    self-test line; with --heal-fault N the probe's line and slot 38's fault frame from its call site
    (10, 11: the begin PANIC): (ok, the lines)."""
    lines = re.findall(r"^heal raw[: ][^\n]*$", serial, re.M)
    fails = HEAL_RAW_NEG_FAILS.get(HEAL_NEG_RAW, set())
    results = [l for l in lines if l.endswith((": ok", ": FAILED")) or l.startswith("heal raw self-test")]
    los = HEAL_RAW_LOS_CHECKS if LOS else []
    mark = (HEAL_RAW_MARK_CHECKS[:-1] + (HEAL_RAW_LOS_MARK_CHECKS if LOS else []) + HEAL_RAW_MARK_CHECKS[-1:]
            if GC_MARKER_TEST == 2 else [])
    checks = HEAL_RAW_CHECKS[:-1] + los + mark + HEAL_RAW_CHECKS[-1:]
    if HEAL_NEG_RAW == 7:  # heal_outside: hl1's heal ends the unit in slot 38's fault from the L probe's site
        ok = results == ["heal raw: %s: ok" % c for c in HEAL_RAW_CHECKS[:-1]]
        site = [re.match(r"heal raw: L probe: call site ([0-9a-f]+)$", l)
                for l in lines if l.startswith("heal raw: L probe: ")]
        fault = re.search(r"^scc_rt_fault: slot 26 from ([0-9a-f]+): ([^\n]*)$", serial, re.M)
        ok = ok and len(site) == 1 and site[0] is not None and fault is not None and \
            fault.group(1) == site[0].group(1) and fault.group(2) == HEAL_RAW_OUTSIDE_WHY and \
            not any(l.startswith("heal raw: hl1 ") for l in lines)
        return ok, lines + ([fault.group(0)] if fault else ["(no slot 38 fault line)"])
    if GC_MARKER_TEST == 2 and HEAL_FAULT in HEAL_MARK_PANIC:
        upto = HEAL_RAW_CHECKS[:-1] + los + HEAL_RAW_MARK_CHECKS[:-1]  # through r6: the PANIC ends the run before m7
        ok = results == ["heal raw: %s: ok" % c for c in upto]
        probe = re.search(r"^heal raw: mark probe: case %x$" % HEAL_FAULT, serial, re.M)
        panic = re.search(r"^[^\n]*\*\*\* PANIC \*\*\* \*\*\* \*\*\* [^\n]*heal_mark_x64\.cc:\d+: %s$" %
                          re.escape(HEAL_MARK_PANIC[HEAL_FAULT]), serial, re.M)
        ok = ok and probe is not None and panic is not None and "heal raw: mark probe: returned" not in serial
        return ok, lines + [panic.group(0) if panic else "(no heal mark PANIC)"]
    want = ["heal raw: %s: %s" % (c, "FAILED" if c in fails else "ok") for c in checks] + \
        (["heal raw self-test FAILED (%d)" % len(fails)] if fails else ["heal raw self-test ok"])
    ok = results == want
    if HEAL_FAULT in HEAL_BEGIN_PANIC:
        p_ok, note = heal_begin_panic(serial, "heal raw")
        return ok and p_ok, lines + [note]
    if HEAL_FAULT == HEAL_BEGIN_REFUSED:
        r_ok, note = heal_begin_refused(serial, "heal raw")
        return ok and r_ok, lines + [note]
    if HEAL_FAULT:
        site = [re.match(r"heal raw: fault probe: case %x, call site ([0-9a-f]+)$" % HEAL_FAULT, l)
                for l in lines if l.startswith("heal raw: fault probe: case ")]
        fault = re.search(r"^scc_rt_fault: slot 26 from ([0-9a-f]+): ([^\n]*)$", serial, re.M)
        if HEAL_NEG_RAW == 3:  # open_ignored: the closed-cycle heal is served, so the probe returns
            r_ok = len(site) == 1 and site[0] is not None and fault is None and \
                lines.count("heal raw: fault probe: the slot returned") == 1
            return ok and r_ok, lines + ([fault.group(0)] if fault else ["(no slot 38 fault line, as wanted)"])
        f_ok = len(site) == 1 and site[0] is not None and fault is not None and \
            fault.group(1) == site[0].group(1) and fault.group(2) == HEAL_RAW_FAULT_WHY[HEAL_FAULT] and \
            "heal raw: fault probe: the slot returned" not in lines
        return ok and f_ok, lines + ([fault.group(0)] if fault else ["(no slot 38 fault line)"])
    return ok, lines
DOM_HEAL_CHECKS = [
    "kill C: kDomOk",
    "dead_at_start: C dead in this cycle, A and the root alive",
    "t15 the leaf's copies of DomRecordOfName and DomDeadAtStart agree with the originals",
    "t1 kind 0 rec 0: v' = a | good, the slot written, (a, HOME) logged, its mark bit set",
    "t11 the call wrote at most 8 + 256 bytes below the caller's rsp, and rsp came back unchanged",
    "t2 kind 0 rec A (live): healed and written, pushed under A",
    "t3 kind 1 rec C (dead_at_start): {C, a | good}, the field unchanged, pushed under C",
    "t4 kind 0 rec 0 with ACTING dead_at_start: pushed under HOME, written",
    "t5 kind 2 with a dead name: {name, tgt in the phase colour}, the cell byte-identical, no push, the name logged once",
    "t5b kind 2 with a live name: {name, a | good}, the cell's target healed, the name kept, under the name",
    "t6 a lost cmpxchg returns the slot's word, a lost cmpxchg16b the cell's pair; nothing written",
    "t7 an object already marked: healed, no push; a word that is no recorded base: healed, not pushed",
    "t7b a misaligned word inside an object: healed, not pushed (no base bit read for it)",
    "t13a on the interrupt stack a scoped heal (rec A) is served: healed, written, under A",
    "t12 with the reschedule flag set the heal returns with it still set, no park, the slot already good",
    "t17 the heap's first slot, its last slot and a pair at its end are healed and written",
    "t21 the record space's frame list is full (kDomMaxFrames)",
    "t21 every timed heal healed and wrote its slot and marked its object; the record test agrees",
    "t14 a full log: the 5th push sets the object's grey bit, counted; the first 4 logged, all marked",
    "t22 count mode with no logs: begun, the slot healed and written, one push counted",
]
DOM_HEAL_NEG_FAILS = {"t5 kind 2 with a dead name: {name, tgt in the phase colour}, the cell byte-identical, no push, the name logged once"}
# DOMAINS has the heal's mark mode only (heal_mark_x64), which needs COLOURS: with --colours the mark
# checks run on it, with t7/t14/t17 restated (no bases test: an interior word is logged with its own
# bit; the log full at kHealLogEntries; the published heap is S); without, count mode only.
DOM_HEAL_MARK_FIRST = "t1 kind 0 rec 0: v' = a | good, the slot written, (a, HOME) logged, its mark bit set"
DOM_HEAL_MARK_LAST = "t14 a full log: the 5th push sets the object's grey bit, counted; the first 4 logged, all marked"
DOM_HEAL_MARK_RESTATED = {
    "t7 an object already marked: healed, no push; a word that is no recorded base: healed, not pushed":
        "t7 an object already marked: healed, no push; an interior word of an object: healed, logged {a, rec} with its own bit",
    "t17 the heap's first slot, its last slot and a pair at its end are healed and written":
        "t17 the test region's first slot, S's last slot and a pair at S's end are healed and written",
    DOM_HEAL_MARK_LAST:
        "t14 a full log: the push past kHealLogEntries sets the object's grey bit, counted; the log full, all marked",
}
DOM_HEAL_COUNT_ONLY = "the mark-mode checks need COLOURS=1 (the heal's mark mode); count mode only"


def dom_heal_checks():
    """The heal self-test's check lines for this image (DOM_HEAL_CHECKS, by COLOURS)."""
    i, j = DOM_HEAL_CHECKS.index(DOM_HEAL_MARK_FIRST), DOM_HEAL_CHECKS.index(DOM_HEAL_MARK_LAST)
    if COLOURS:
        return [DOM_HEAL_MARK_RESTATED.get(c, c) for c in DOM_HEAL_CHECKS]
    return DOM_HEAL_CHECKS[:i] + DOM_HEAL_CHECKS[j + 1:]


def dom_heal_checks_t23():
    """dom_heal_checks(), with t23's two lines (HEAL_TIMING, COLOURS=1) after t14, where the mark-mode checks print them."""
    c = dom_heal_checks()
    if not HEAL_TIMING:
        return c
    k = c.index(DOM_HEAL_MARK_RESTATED[DOM_HEAL_MARK_LAST]) + 1
    return c[:k] + DOM_HEAL_T23 + c[k:]
HEAL_FAULT_WHY = {1: "heal: bad kind", 2: "heal: rec=0 in handler", 3: "heal: pair misaligned",
                  4: "heal: bad record argument", 5: "heal: no cycle published",
                  6: "heal: slot outside the heap"}
DOM_K10_NEG_FAILS = {n: {c for c in DOM_K10_CHECKS for p in ps if c.startswith(p)}
                     for n, ps in {1: ["t2 a name word", "t3 give", "t8b ", "t8c "], 2: ["t5 spawn", "t8e "], 3: ["t5b ", "t6k "],
                                  4: ["t6c ", "t6l "], 5: ["t6f ", "t6k "], 6: ["t6h "],
                                  7: ["t7b "]}.items()}
# The negative control (DOM_SELFTEST=2) skips the K1 base check and K2's subtree test in give.
DOM_NEG_FAILS = {"refuses an interior offset (32-aligned, not a record base)",
                 "K2 g2: give M into its own subtree (or to itself) refused"}


def neg_status_check(serial, part, end):
    """A negative control's own count: the self-test named `part` (K4, K5) exits with its number
    of FAILED checks. The FAILED check lines "domains: <part>: ...: FAILED", the summary
    "domains: <part> self-test FAILED (n)" and the unit's end `end` (UNIT's shape; its exit frame
    is held to it by unit_check) must agree: n = the line count, end = exit:n, and n >= 1:
    (ok, n, a line saying why)."""
    n = len(re.findall(r"^domains: %s: [^\n]*: FAILED$" % part, serial, re.M))
    summ = re.findall(r"^domains: %s self-test FAILED \(([0-9a-f]+)\)$" % part, serial, re.M)
    ok = n >= 1 and len(summ) == 1 and int(summ[0], 16) == n and end == ("exit", n)
    return ok, n, "%s negative control: FAILED checks %x, summary %s, unit end %s:%s: %s" % (
        part, n, "/".join(summ) or "none", end[0], end[1],
        "ok" if ok else "!= (they must agree, exit:N, N at least 1)")


def neg_part():
    """The self-test whose negative control this run boots and ends in an exit (K4_NEG, K5_NEG 2),
    or None."""
    return "K4" if K4_NEG else "K5" if K5_NEG in DOM_K5_NEG_FAILS or K5_HANDOFF in DOM_K5_HANDOFF_FAILS or \
        K7B in DOM_K7B_FAILS else None


def domains_check(serial):
    """A DOMAINS image's lines: the root line with "record space yes"; with --dom-test 1 every
    check ok in order, then the self-test ok; with 2 (the negative control) every check ok except
    the interior-offset refusal, which must FAIL, then the self-test FAILED (1): (ok, the lines)."""
    lines = re.findall(r"^domains: [^\n]*$", serial, re.M)
    root_ok = any(l.startswith("domains: root record ") and l.endswith("record space yes")
                  for l in lines)
    if not DOM_TEST:
        return root_ok, lines
    # K10a skipped (DOM_SELFTEST=5 with a root budget too small for its domain T): never a pass.
    if DOM_TEST == 5 and any(l.startswith("domains: K10 self-test SKIP (") for l in lines):
        return False, lines + ["(K10 self-test SKIPPED: the root budget is below what it needs; give the guest "
                               "more memory, e.g. --mem 1G)"]
    # K3: the unit's-end line "domains: K3 threads: HOME root set R (ok O), spawns S, HOME
    # inherited H, ACTING 0 at spawn A": R = O >= 1 and A = S always; H = S, except under the
    # negative control (DOM_TEST 2: spawn does not set HOME), where H = 0 when S > 0;
    # --dom-spawns N asks S >= N.
    k3 = [re.match(r"domains: K3 threads: HOME root set ([0-9a-f]+) \(ok ([0-9a-f]+)\), spawns "
                   r"([0-9a-f]+), HOME inherited ([0-9a-f]+), ACTING 0 at spawn ([0-9a-f]+)$", l)
          for l in lines if l.startswith("domains: K3 threads: ")]
    if (K10_SLOT_FAULT or HEAL_FAULT) and not k3:  # a fault ends the unit without the unit's-end report lines
        k3 = [re.match(r"(1) (1) (0) (0) (0)", "1 1 0 0 0")]
    if len(k3) != 1 or k3[0] is None:
        return False, lines + ["(K3 threads line missing or malformed)"]
    r, o, sp, hi, a0 = (int(x, 16) for x in k3[0].groups())
    k3_ok = r == o and r >= 1 and a0 == sp and sp >= DOM_SPAWNS and \
        (hi == sp if DOM_TEST != 2 else (hi == 0 if sp > 0 else True))
    if not k3_ok:
        return False, lines + ["(K3 threads line fails its rule)"]
    results = [l for l in lines if l.endswith((": ok", ": FAILED")) or "self-test" in l]
    if DOM_SIDE_TEST:
        sm = [re.match(r"domains: side: frames ([0-9a-f]+) parts ([0-9a-f]+) pages ([0-9a-f]+) zero ([0-9a-f]+)$", l)
              for l in lines if l.startswith("domains: side: frames ")]
        if len(sm) != 1 or sm[0] is None:
            return False, lines + ["(side table line missing or malformed)"]
        f, p, n, z = (int(x, 16) for x in sm[0].groups())
        if DOM_WAIT_NEG == 16:  # side_nozero: some handed-out page's entries still poisoned
            return (f >= 1 and p == (f + 5) // 6 and n >= 1 and z < n), lines + ["(side_nozero: want Z < N)"]
        if DOM_WAIT_NEG == 2:  # side_keep: the freed-and-retaken slot's page keeps its entry (Z = N - 1)
            z = z + 1 if z + 1 == n else z
        if not (f >= 1 and p == (f + 5) // 6 and n >= 1 and z == n):
            return False, lines + ["(side table line fails its rule: F >= 1, P = ceil(F / 6), N >= 1, Z = N)"]
    if DOM_TEST == 3 and DOM_WAIT_NEG == 2:  # side_keep: the side-entry check alone FAILs
        want = ["domains: %s: %s" % (c, "FAILED" if c == DOM_SIDE_CHECK else "ok") for c in DOM_TEST_CHECKS] + \
            ["domains: self-test FAILED (1)"]
        got = results[:len(want)]
        why = [] if got == want else ["(side_keep: want the side check alone FAILED)"]
        return root_ok and got == want, lines + why
    if DOM_TEST == 3 and (K5_NEG in DOM_K5_NEG_FAILS or K5_HANDOFF in DOM_K5_HANDOFF_FAILS or K7B in DOM_K7B_FAILS):
        # The kill self-test's negative control: the boot self-test ok, then K5 checks of which at
        # least DOM_K5_NEG_FAILS's FAIL, its summary and the exit status agreeing with the count.
        base = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"]
        fails = {l[len("domains: K5: "):-len(": FAILED")] for l in results[len(base):]
                 if l.startswith("domains: K5: ") and l.endswith(": FAILED")}
        neg_ok, _, why = neg_status_check(serial, "K5", UNIT["end"])
        named = DOM_K5_NEG_FAILS.get(K5_NEG, set()) | DOM_K5_HANDOFF_FAILS.get(K5_HANDOFF, set()) | \
            DOM_K7B_FAILS.get(K7B, set())
        return root_ok and results[:len(base)] == base and named <= fails and neg_ok, \
            lines + [why]
    if DOM_TEST == 3 and GLIVE_ROW:
        if GLIVE_ROW == 5:  # w: the walk's cost lines, no FAILED
            ok = sum(l.startswith("domains: glive row w: walk ") for l in lines) == 3 and \
                any(l.startswith("domains: glive row w: kill of an empty domain") for l in lines) and \
                not any("FAILED" in l for l in lines if "glive row" in l)
            return ok, lines + ([] if ok else ["(glive row w lines missing, or a FAILED line)"])
        r = {1: "a", 2: "b", 3: "ctl", 4: "s", 6: "p", 7: "q", 8: "o"}[GLIVE_ROW]
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] + \
            ["domains: glive row %s: %s: ok" % (r, GLIVE_ROW_CHECKS[GLIVE_ROW]) for _ in [0] if GLIVE_ROW != 2]
        need = ["domains: glive row %s: D made, V and K spawned; main exits by exit_thread" % r] + \
            (["domains: glive row b: V queued in D, main gone; K kills D and exits by exit_thread at once"]
             if GLIVE_ROW == 2 else ["domains: glive row %s: K exits by exit_thread" % r])
        n = 0 if GLIVE_ROW == 3 else 1
        nk = 2 if GLIVE_ROW == 8 else n  # o: K kills E, K2 kills D; V (in E) is reaped once
        k5 = [l for l in lines if l.startswith("domains: K5 kills %d, " % nk)]
        k5t = [l for l in lines if l.startswith("domains: K5 threads: reaped %d (" % n)]
        if any(l not in lines for l in need) or any("FAILED" in l for l in lines if "glive row" in l):
            return False, lines + ["(glive row progress lines missing, or a FAILED line)"]
        if GLIVE_ROW == 3:  # no kill: the unit's end prints no K5 kill lines
            if any(l.startswith("domains: K5 ") for l in lines):
                return False, lines + ["(K5 lines with no kill)"]
        elif len(k5) != 1 or len(k5t) != 1 or not k5t[0].endswith(", victim dispatches 0"):
            return False, lines + ["(K5 kills %d / reaped %d lines missing, or victim dispatches not 0)" % (nk, n)]
    elif DOM_TEST == 3:
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] + \
            ["domains: K5: %s: ok" % c for c in k5_checks()] + \
            ["domains: K5 kick: %s: ok" % c for c in DOM_K5_KICK_CHECKS] + \
            ["domains: K5 self-test ok"]
        k5 = [l for l in lines if l.startswith("domains: K5 kills ")]
        k5t = [l for l in lines if l.startswith("domains: K5 threads: ")]
        if len(k5) != 1 or len(k5t) != 1 or not k5t[0].endswith(", victim dispatches 0"):
            return False, lines + ["(K5 kills/threads lines missing, or victim dispatches not 0)"]
    elif DOM_TEST == 4:
        base = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"]
        k4 = [l for l in lines if l.startswith("domains: K4 alloc: ")]
        if len(k4) != 1:
            return False, lines + ["(K4 alloc line missing)"]
        if K4_NEG:
            got = results[len(base):]
            fails = {l[len("domains: K4: "):-len(": FAILED")] for l in got if l.endswith(": FAILED")}
            exact = K4_NEG != 2 or fails == DOM_K4_NEG_FAILS[2]
            neg_ok, _, why = neg_status_check(serial, "K4", UNIT["end"])
            return root_ok and results[:len(base)] == base and DOM_K4_NEG_FAILS[K4_NEG] <= fails and exact and \
                any(l.startswith("domains: K4 self-test FAILED (") for l in got) and neg_ok, lines + [why]
        want = base + ["domains: K4: %s: ok" % c for c in DOM_K4_CHECKS[:5]] + \
            (["domains: K4: %s: ok" % DOM_K4_STRICT_CHECK] if K4_SLAB_STRICT else []) + \
            ["domains: K4: %s: ok" % c for c in DOM_K4_CHECKS[5:]] + \
            ["domains: K4: k7br probe: %s: ok" % c for c in (DOM_K7BR_CHECKS if K7BR_PROBE else [])] + \
            ["domains: K4 self-test ok"]
    elif DOM_TEST == 5:
        # K10a: the K10 calls line, "...; target spawns S (HOME = target, ACTING 0: O)": S >= 1,
        # O = S (O = 0 under DOM_NEG 2, spawn_home_self).
        fails = DOM_K10_NEG_FAILS.get(DOM_NEG, set()) | ({DOM_K10_T8N} if KABI_NODOM_NEG else set())
        if DOM_NEG >= 4:  # K10b-1/K10b-2a negatives: the named checks FAIL (others may), the test FAILS
            base = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"]
            got = results[len(base):]
            failed = {l[len("domains: K10: "):-len(": FAILED")] for l in got if l.endswith(": FAILED")}
            return root_ok and results[:len(base)] == base and fails <= failed and \
                any(l.startswith("domains: K10 self-test FAILED (") for l in got), lines
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] + \
            ["domains: K10: %s: %s" % (c, "FAILED" if c in fails else "ok") for c in DOM_K10_CHECKS] + \
            (["domains: K10 self-test FAILED (%d)" % len(fails)] if fails else ["domains: K10 self-test ok"])
        if K10_SLOT_FAULT:  # the unit ends at the probe's fault (--unit-end), before the count lines
            probe = "domains: K10 slot fault probe: slot %x" % K10_SLOT_FAULT
            return root_ok and results == want and probe in lines and \
                "domains: K10 slot fault probe: the slot returned" not in lines, lines
        k10 = [re.search(r"; target spawns ([0-9a-f]+) \(HOME = target, ACTING 0: ([0-9a-f]+)\)$", l)
               for l in lines if l.startswith("domains: K10 calls: ")]
        if len(k10) != 1 or k10[0] is None:
            return False, lines + ["(K10 calls line missing or malformed)"]
        ts, tok = (int(x, 16) for x in k10[0].groups())
        if ts < 1 or tok != (0 if DOM_NEG == 2 else ts):
            return False, lines + ["(K10 calls line fails its rule)"]
        # K10b-2a: the K10 builds line ends "; build brakes B (HOME's H), build waits 0": t7a's one
        # build brake, none of HOME's, and no build waits (none exist before K10b-2b).
        kb = [re.search(r"; build brakes ([0-9a-f]+) \(HOME's ([0-9a-f]+)\), build waits ([0-9a-f]+)$", l)
              for l in lines if l.startswith("domains: K10 builds: ")]
        if len(kb) != 1 or kb[0] is None or tuple(int(x, 16) for x in kb[0].groups()) != (1, 0, 0):
            return False, lines + ["(K10 builds line missing, or its build brakes/waits are not 1 (HOME's 0), 0)"]
    elif DOM_TEST == 6 and DOMGC_BUMP_NEG:
        # The bump refusal's control: every packet take refused, so the cycles FAIL closed on the
        # packet pool, never a PANIC: the boot self-test ok, the K7a self-test FAILED, and the mark
        # stack's fail-closed line seen.
        ok = (root_ok and "domains: self-test ok" in lines and "PANIC" not in serial and
              any(l.startswith("domains: K7a self-test FAILED") for l in lines) and
              "domgc: FAIL mark stack: the packet pool is at its cap (fail closed)" in serial)
        return ok, lines
    elif DOM_TEST == 6:
        # K7a: the boot self-test, then the marker core's checks; under --fr-neg the checks that
        # see a dead pair's target followed before the name test fail: the trap pattern read as a
        # header (the two dead-cell checks), a packet opened under the dead C (the mid-build
        # check's cycle) and the unscoped dead frame pair's target marked.
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] + \
            ["domains: K7a: %s: %s" % (c, "FAILED" if (FR_NEG and c in DOM_K7A_FRNEG_FAILS) or
                                       (K7_NEG and c in DOM_K7A_K7NEG_FAILS[K7_NEG]) or
                                       (PAIR_NEG and c in DOM_K7A_PAIRNEG_FAILS) else "ok")
             for c in DOM_K7A_CHECKS] + \
            (["domains: K7a self-test FAILED (%d)" % len(DOM_K7A_FRNEG_FAILS)] if FR_NEG
             else ["domains: K7a self-test FAILED (%d)" % len(DOM_K7A_K7NEG_FAILS[K7_NEG])] if K7_NEG
             else ["domains: K7a self-test FAILED (%d)" % len(DOM_K7A_PAIRNEG_FAILS)] if PAIR_NEG
             else ["domains: K7a self-test ok"])
    elif DOM_TEST == 7:
        fails = DOM_HEAL_NEG_FAILS if HEAL_NEG else {DOM_HEAL_T20} if HEAL_NEG_ROUND else \
            {DOM_HEAL_T24} if HEAL_NEG_CNT else set()
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"] + \
            ["domains: heal: %s: %s" % (c, "FAILED" if c in fails else "ok")
             for c in dom_heal_checks_t23() + ([DOM_HEAL_T20] if HEAL_T20 else []) +
             ([DOM_HEAL_T24] if HEAL_T24 else [])] + \
            (["domains: heal self-test FAILED (%d)" % len(fails)] if fails else ["domains: heal self-test ok"])
        if HEAL_FAULT in HEAL_BEGIN_PANIC:  # COLOURS=1: the begin PANICs, no fault frame
            p_ok, note = heal_begin_panic(serial, "domains: heal")
            return root_ok and results == want and p_ok, lines + [note]
        if HEAL_FAULT == HEAL_BEGIN_REFUSED:  # COLOURS=1: the begin is refused, no fault frame
            r_ok, note = heal_begin_refused(serial, "domains: heal")
            return root_ok and results == want and r_ok, lines + [note]
        if HEAL_FAULT:  # the probe's call site is the fault frame's return address (read by the leaf's head)
            site = [re.match(r"domains: heal fault probe: case %x, call site ([0-9a-f]+)$" % HEAL_FAULT, l)
                    for l in lines if l.startswith("domains: heal fault probe: case ")]
            fault = re.search(r"^scc_rt_fault: slot 26 from ([0-9a-f]+): ([^\n]*)$", serial, re.M)
            ok = len(site) == 1 and site[0] is not None and fault is not None and \
                fault.group(1) == site[0].group(1) and fault.group(2) == HEAL_FAULT_WHY[HEAL_FAULT] and \
                "domains: heal fault probe: the slot returned" not in lines
            return root_ok and results == want and ok, lines + ([fault.group(0)] if fault else ["(no slot 38 fault line)"])
    elif DOM_TEST == 1:
        want = ["domains: %s: ok" % c for c in DOM_TEST_CHECKS] + ["domains: self-test ok"]
    else:
        want = ["domains: %s: %s" % (c, "FAILED" if c in DOM_NEG_FAILS else "ok")
                for c in DOM_TEST_CHECKS] + ["domains: self-test FAILED (%d)" % len(DOM_NEG_FAILS)]
    return root_ok and results == want, lines


# Set by --thread-test [2|3|4|5|6|7]: the THREAD_SELFTEST=1 (or 2 to 7) image (build.sh);
# --thread-neg: its THREAD_NEG variant (2: skip_r12, which must fail; 4: no_commit,
# which must end in the trap line THREAD_NEG4_LINES and so passes, or 4 leak_stack /
# lose_range / lose_res / no_end_wait, which must FAIL exactly the stack check; 5: no_preempt, which must fail:
# the spinner keeps the CPU; or 5 charge_4x / charge_2x / spawn_no_slice, which must FAIL exactly check (2), or (0)).
THREAD_TEST = 0
THREAD_NEG = False
# Set by --timer-lapic: the TIMER_LAPIC=1 image (the LAPIC one-shot forced).
TIMER_LAPIC = False
# Every x64 image is SMP (smp_x64.cc): PASS also needs the line that every CPU joined the scheduler
# (--threads-smp is gone and refused). --smp-test: the SMP_SELFTEST=1 image (-smptest): each of its checks
# ok, in order, and "failures 0". --smp-park-race: the SMP_PARK_RACE=1 image (-smpparkrace;
# thread_x64.cc's park race test in place of the unit; 3 CPUs or more): every round ok,
# "failures 0", exit 0.
# --smp-neg no_ipi|masked_call|locked_round|switch_locked: SMP_NEG's image
# (-smpnoipi, -smpmasked, -smplocked, -smpswitchlocked), a negative control that must FAIL: no_ipi
# with the self-test reporting failures and no PANIC, masked_call with the PANIC of a call from a
# handler, locked_round with the PANIC of a round holding a spin lock, switch_locked (with
# --thread-compute) with the PANIC of a switch holding one; no_answer (-smpnoanswer) with a call's
# "no answer within the bound" and the self-test reporting failures, no PANIC.
SMP_TEST = False
# --unit-stop-test N [--unit-stop-neg NAME]: the UNIT_STOP_TEST=N image (build.sh; 4 CPUs): every
# "unit stop: CPU ..." line ok and "unit stop test N: 3 of 3 CPUs acked, ... 0: ok"; with
# --unit-stop-neg the run must FAIL: the test line FAILED, or a PANIC of the stop's bounded wait.
# Under 3 CPU 2's trap (vector 6) ends the unit (--unit-end trap:6 is implied); under 4 the
# boot CPU's exit does, and CPU 2's trap, after the claim, acks without a frame or a line (a
# trap frame there is a second terminal frame, and the run FAILs); the boot CPU prints one
# "unit stop: CPU 2 trapped after the claim: vector 6 ..." line for it. Under 5 CPU 2's trap
# ends the unit and the boot CPU traps after its claim: CPU 2 prints that line for CPU 0.
UNIT_STOP_TEST = 0
UNIT_STOP_NEG = None


def stop_check(serial):
    """The UNIT_STOP_TEST image's lines: (ok, the lines)."""
    lines = re.findall(r"^unit stop[^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    cpus = [l for l in lines if l.startswith("unit stop: CPU ") and " acked at " in l]
    done = [l for l in lines if l.startswith("unit stop test ")]
    traps = [l for l in lines if " trapped after the claim: " in l]
    loser = {4: 2, 5: 0}.get(UNIT_STOP_TEST)
    want_traps = 1 if loser is not None else 0
    traps_ok = (len(traps) == want_traps and
                all(re.fullmatch(r"unit stop: CPU %x trapped after the claim: vector 6 error 0 rip [0-9a-f]+ "
                                 r"cr2 [0-9a-f]+ rsp [0-9a-f]+" % loser, l) for l in traps))
    ok = (not panics and len(cpus) == X64_CPUS - 1 and all(l.endswith(": ok") for l in cpus) and
          done == ["unit stop test %x: %x of %x CPUs acked, rounds published after the claim 0: ok" %
                   (UNIT_STOP_TEST, X64_CPUS - 1, X64_CPUS - 1)] and
          traps_ok and len(lines) == len(cpus) + len(done) + len(traps))
    if UNIT_STOP_NEG:
        shape = (any(l.endswith(": FAILED") for l in done) or
                 any("a CPU did not ack the unit's stop" in p or "smp: a bounded wait expired" in p
                     for p in panics))
        lines.append("unit stop negative control %s: %s" % (UNIT_STOP_NEG, "failed as required" if shape
                                                             else "NOT as required"))
    return ok, lines + panics[:2]

SMP_PARK_RACE = False
# --spawn-neg NAME (with --thread-test 7): the SPAWN_NEG=NAME image (build.sh), one of
# spawn placement's negative controls; the self-test must then fail (the run reports FAIL).
SPAWN_NEG = None
# --spawn-storm (with --thread-test 7): the SPAWN_STORM=1 image (build.sh, -t7storm), the
# storm mode in place of the rounds (2 CPUs or more): each THREAD_TEST7_STORM_CHECKS line ok, in order.
# --spawn-neg drop_wake goes with it: one remote wake dropped, so the self-test must fail.
SPAWN_STORM = False
# --spawn-lat 1|slot_spin (with --thread-test 7; not with --spawn-storm or --spawn-neg): the
# SPAWN_LAT image (build.sh, -t7lat / -t7latspin), the spawn-latency row in place of the rounds
# (1 CPU or more): each THREAD_TEST7_LAT_CHECKS line ok, in order; its latency lines are printed,
# not judged. slot_spin, the control (a fixed spin at every AllocSlot), also needs
# THREAD_TEST7_LAT_SPIN_CHECK ok.
SPAWN_LAT = None
# --slot-exhaust (with --thread-test 7; not with --spawn-storm, --spawn-lat or --spawn-neg): the
# SLOT_EXHAUST image (build.sh, -t7slotx), the slot caches' exhaustion phase in place of the rounds
# (1 CPU or more): each THREAD_TEST7_SLOTX_CHECKS line ok, in order. --slot-neg no_steal goes with
# it (-slotnosteal): a refusal takes no slot from another CPU's cache, so the cached-at-a-refusal
# check must FAIL, alone. --slot-neg no_state_test goes with --thread-test 1 (-slotnostate): the
# slot test skips the state test, so the slot self-test's probe check must FAIL, alone.
SLOT_EXHAUST = False
SLOT_NEG = None
# --line-place 1|no_moving (with --line-test 1): the
# LINE_PLACE_TEST image (build.sh; stub/line_selftest_x64.h): the line moves
# between the BSP and CPU 1 with its binder. 1: PASS also needs each
# "line place: ...: ok" check and "line place: done, failures 0".
# no_moving, the negative control, must FAIL (the race's closure count).
LINE_PLACE = None
LINE_PLACE_CHECKS = 8
# --line-cap (with --line-test 1, --smp 2 or more): the LINE_CAP_TEST image
# (-lcap; stub/line_cap_selftest_x64.h). PASS also needs the rows many, leak
# and resetup ok, in order, and "line cap: done, failures 0".
# --line-cap-neg one_cpu|no_free|no_key (with --line-cap): LINE_CAP_NEG's
# image (-lcapneg-<name>), which must FAIL with its own row BAD (many,
# leak, resetup respectively).
LINE_CAP = False
LINE_CAP_NEG = None
LINE_CAP_ROWS = ["many", "leak", "resetup"]
LINE_CAP_NEG_ROW = {"one_cpu": "many", "no_free": "leak", "no_key": "resetup"}
SMP_NEG = None
SMP_PARK_RACE_CHECKS = [
    "smp park race 0: a same-CPU unpark: no request word, no wake IPI, park returns: one owner",
    "smp park race 1: an unpark from CPU 1 right after park's Blocked store: one owner",
    "smp park race 2: an unpark from CPU 1 after park counted its block: one owner",
    "smp park race 3: an unpark from CPU 1 before park: park returns without blocking: one owner",
    "smp park race 4: an unpark from CPU 1 after park took the last permit: the next park returns: one owner",
    "smp park race 5: unparks from CPUs 1 and 2 at once: one request, applied once: one owner",
    "smp park race 6: an unpark from CPU 1 right before the idle loop's sti; hlt: the wait ends: one owner",
    "smp park race 7: unparks from CPUs 1 and 2 without pause against 5000 parks: no stall: one owner",
    "smp park race 8: a thread homed on CPU 1 unparked from the boot CPU runs again there: one owner",
    "smp park race 9: a thread unparked from CPU 2 preempts the boot CPU's spinning thread: one owner",
]
SMP_TEST_CHECKS = [
    "a call to each AP ran there, interrupts masked, on its interrupt stack",
    "a call to this CPU ran at once, interrupts masked",
    "1000 rounds: every CPU ran each round once",
    "a wake to this CPU while pending was suppressed, and taken once",
    "a wake to each AP was taken there",
    "an AP's wake to another AP was taken there",
]


def smp_check(serial):
    """The SMP lines (every x64 image): (ok, the lines). With --smp-neg the positive checks still decide
    (so the run FAILs), and a last line says whether the control failed the way it must."""
    lines = re.findall(r"^smp(?: selftest| park race(?: \d)?)?: [^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    # The colour and heal rows whose verdict is their own PANIC (HealCycleBegin's, the dispatch,
    # idle and strip-before-compare controls): that PANIC is checked by its row, not counted here.
    expected = ([HEAL_BEGIN_PANIC[HEAL_FAULT]] if HEAL_FAULT in HEAL_BEGIN_PANIC else []) + \
        ([HEAL_MARK_PANIC[HEAL_FAULT]] if HEAL_FAULT in HEAL_MARK_PANIC and GC_MARKER_TEST == 2 else []) + \
        (["a thread's colour is not its CPU's phase"] if BD5_NEG else []) + \
        (["idle: fs base moved while idle"] if IDLE_NEG else []) + \
        (["a coloured word reached a heap compare"] if IRM_NEG else [])
    panics = [p for p in panics if not any(p.endswith(": " + e) for e in expected)]
    joined = "smp: %x CPUs in the scheduler, vectors 30/31" % X64_UP in lines
    results = [l for l in lines if l.endswith((": ok", ": FAILED"))]
    done = [l for l in lines if l.startswith("smp selftest: done, failures ")]
    ok = joined and not panics
    if SMP_TEST:
        ok = (ok and results == ["smp selftest: %s: ok" % c for c in SMP_TEST_CHECKS] and
              done == ["smp selftest: done, failures 0"] and
              any(l.startswith("smp selftest: round latency max ") for l in lines))
    if SMP_PARK_RACE:
        # Every round once: its result, and its count line with no drain on
        # CPU 1 that wanted the test's thread.
        counts = [l for l in lines if re.match(r"smp park race \d: plays ", l)]
        ok = (ok and results == [c + ": ok" for c in SMP_PARK_RACE_CHECKS] and
              len(counts) == len(SMP_PARK_RACE_CHECKS) and
              all(l.endswith("a drain on CPU 1 wanted t 0") for l in counts) and
              "smp park race: done, failures 0" in lines)
    if SMP_NEG == "no_ipi":
        shape = joined and not panics and len(done) == 1 and done[0] != "smp selftest: done, failures 0"
    elif SMP_NEG == "masked_call":
        shape = joined and any("smp: cpu_call with interrupts masked" in p for p in panics)
    elif SMP_NEG == "locked_round":
        shape = joined and any("smp: cpu_call or round holding a spin lock" in p for p in panics)
    elif SMP_NEG == "switch_locked":
        shape = joined and any("thread: a switch holding a counted spin lock" in p for p in panics)
    elif SMP_NEG == "no_answer":
        shape = (joined and not panics and len(done) == 1 and done[0] != "smp selftest: done, failures 0" and
                 any(re.match(r"smp: no answer within the bound from CPU \d+ \(call\)$", l) for l in lines))
    if SMP_NEG:
        lines.append("smp negative control %s: %s" % (SMP_NEG, "failed as required" if shape else
                                                       "NOT as required"))
    return ok, lines + panics[:2]
# Set by --timer-test [N]: the TIMER_SELFTEST=N image (build.sh; N 1, the default, 2 or 3):
# the deadline queue's, the timer line's or the bounded parks' self-test.
TIMER_TEST = 0
# Set by --timer-line / --park-bound: an image built with TIMER_LINE_US / PARK_BOUND_US != 0
# (build.sh's -tline / -pbound). --timer-test 2 and 3 imply them.
TIMER_LINE = False
PARK_BOUND = False
# Set by --timer-slack S (with --timer-test 3): the TIMER_TEST_SLACK=S image (-tslackS), whose
# shortest-park check names S bounds instead of 1.25. --park-test-neg NAME (with --timer-test 3):
# the PARK_TEST_NEG=NAME image (-ptnegwd, -ptnegbp), a negative control: its self-test must FAIL
# (the run then passes only as the control's FAIL, never as the self-test's ok).
TIMER_SLACK = 0
PARK_TEST_NEG = ""
# The checks of each, in order (stub/timer_selftest_x64.cc).
TIMER_TEST_CHECKS_2 = [
    "the timer line made; unbound, nothing queued, the timer disarmed",
    "bound, the handler runs about once a period, never more often",
    "unbound: nothing queued, the timer disarmed, no run for 50 ms",
    "bound twice: one entry; unbound: none",
    "a wake and an expiry pending at the unbind run nothing",
]
TIMER_TEST_CHECKS_3 = [
    "alone: three parks return at their bound, none early; nothing queued after",
    "alone: the shortest park returns within 1.25 bounds (else: the timer's calibration)",
    "1000 sleepers: every park returns at its bound, none early, each counted",
    "unpark at the bound: both sides win; each permit taken once, a bound's return only when it was left",
    "every CPU's bound returns: the test's threads' and rule L's trimmer's",
]
TIMER_TEST_CHECKS = [
    "alone at the start: nothing queued, the timer disarmed",
    "a deadline in the past fires at once",
    "three entries fire in deadline order, none before its deadline",
    "equal deadlines fire in insertion order",
    "a removed entry does not fire; a re-inserted one fires once, at its new deadline",
    "1000 entries fire, each once, in deadline order, none early",
    "a far deadline (6 s) fires once, not early",
    "SccKabiLeaf24 non-decreasing, and runs in the timer interrupt",
    "alone at the end: nothing queued, the timer disarmed, every expiration counted",
]


# TIMER_SELFTEST=4 (stub/timer_lib_selftest_x64.cc): the timer library's kernel-test form.
TIMER_TEST_CHECKS_4 = [
    "T_c spawned with may_arm; a thread without it is refused by alarm_rearm",
    "(fw) the first wait returns within the bound, none early; T_c made its tables",
    "(fw2) after an alarm fired, an idle T_c is woken by a long wait: within the bound",
    "(fw3) a first claim published while T_c ends its pass is found by the rescan: within the bound",
    "(lt) waits inserted while T_c sleeps on 1 s: each within [w, w + w/8 + 2L + B + 1 us], L and B measured",
    "(cl) 2000 G2 wakes under a 2 s alarm: clock_c never ahead of real time, under 1 us behind after each step 2c, "
    "nothing early",
    "(mp) waits pushed while T_c is held at a pass's start for 20 ms: none early, each within the bound from T_c's resume",
    "(pp) a pass padded 30 ms before its rearm: a 100 ms wait within the bound",
    "(cn) 100 cancelled 5 s waits dropped and T_c disarmed within 1 s",
    "(tw) two threads, 2000 waits: home_core() called once per thread",
    "(j) a holder of the slot writing due: every wait within the bound, at most one visit per pass",
    "(i1) a push before the idle drop's revoke: the slot is kept, the wait fires",
    "(i2) a push after the revoke's re-read: the waiter re-inserts, the wait fires",
    "(e) 1000 waits racing T_c's park: none lost, none early, each within the bound",
    "(b) 1000 waits in 8 owners: all return, none early",
    "(a) nothing pending: T_c parked with no alarm queued, not woken for 50 ms",
]
# With --alarm-cap (ALARM_TEST_CAP=1: a rearm returns at most 1000 us), after (pp).
TIMER_TEST_CHECK_4_SAT = "(sat) a 2 ms wait after an idle of 50 x the cap: not early, the clock caught up first"
# Before (a), at 2 CPUs or more: the per-core tests (each core's T_c by spawn_on(c));
# at --smp 1 each is printed as skipped instead ("<name>: skipped (1 CPU)", each required).
TIMER_TEST_CHECKS_4_SMP = [
    "(pc) T_c on every other core by spawn_on(c) with may_arm, homed there",
    "(fw/c) the first wait on each other core returns within the bound, none early; that core's T_c made its tables",
    "(tw/c) two threads on each other core, 400 waits: home_core() once per thread, each its own core",
    "(lt/c) waits on each other core inserted while its T_c sleeps on 1 s: each within the bound",
    "(xc) threads on every core push into core 0's slot (a stale home), woken together: none lost, none early",
]
# Set by --timer-neg NAME (TIMER_SELFTEST=4 only): the image built with TIMER_NEG=NAME.
TIMER_NEG = ""


def timer_test_check(serial):
    """The TIMER_SELFTEST image's lines: each check ok, in order, then the self-test ok."""
    if TIMER_TEST == 4:
        lines = re.findall(r"^timer lib: [^\n]*$", serial, re.M)
        checks = list(TIMER_TEST_CHECKS_4)
        if ALARM_CAP:
            checks.insert(checks.index("(pp) a pass padded 30 ms before its rearm: a 100 ms wait within the bound") + 1,
                          TIMER_TEST_CHECK_4_SAT)
        if X64_CPUS > 1:
            checks[-1:-1] = TIMER_TEST_CHECKS_4_SMP
        want = ["timer lib: selftest: %s: ok" % c for c in checks] + ["timer lib: selftest ok"]
        results = [l for l in lines if l.endswith((" ok", " FAILED"))]
        skips = [l for l in lines if l.endswith(": skipped (1 CPU)")]
        want_skips = (["timer lib: selftest: %s: skipped (1 CPU)" % c for c in TIMER_TEST_CHECKS_4_SMP]
                      if X64_CPUS == 1 else [])
        return results == want and skips == want_skips, lines
    lines = re.findall(r"^timer: selftest[^\n]*$", serial, re.M)
    checks = list({1: TIMER_TEST_CHECKS, 2: TIMER_TEST_CHECKS_2, 3: TIMER_TEST_CHECKS_3}[TIMER_TEST])
    if TIMER_TEST == 3 and TIMER_SLACK:
        checks[1] = checks[1].replace(" within 1.25 bounds ", " within %d bounds " % TIMER_SLACK)
    want = ["timer: selftest: %s: ok" % c for c in checks] + ["timer: selftest ok"]
    results = [l for l in lines if l.endswith((" ok", " FAILED"))]
    if PARK_TEST_NEG:
        # The control's own check must be the one that failed: w_doubled, the first "none early" check (each of
        # three parks read early); block_with_permit, the race's check with its left re-parks' block count not 0.
        if PARK_TEST_NEG == "w_doubled":
            failed = "timer: selftest: %s: FAILED" % checks[0] in lines
        else:
            blocked = [l for l in lines if l.startswith("timer: selftest: race: FAILED part: left parks that blocked ")]
            failed = ("timer: selftest: %s: FAILED" % checks[3] in lines and len(blocked) == 1 and
                      blocked[0].rsplit(" ", 1)[1] not in ("0", "0000000000000000"))
        failed = failed and "timer: selftest FAILED" in lines
        return False, lines + ["park test negative control %s: %s" % (PARK_TEST_NEG, "failed as required" if failed
                                                                       else "NOT as required")]
    return results == want, lines
# Set by --alarm-test: the ALARM_SELFTEST=1 image (build.sh), the per-thread alarm's
# self-test (stub/alarm_selftest_x64.cc); --alarm-neg NAME: built with ALARM_NEG=NAME too
# (it must FAIL); --alarm-cap: built with ALARM_TEST_CAP=1 too (adds k10).
ALARM_TEST = False
ALARM_NEG = None
ALARM_CAP = False
ALARM_NEG_N = {"early_by_1": 1, "rearm_round_up": 2, "no_reap_unlink": 3, "any_thread": 4, "any_domain": 5,
               "pin_ignored": 6}
# Its checks, in order: the common ones, then DOMAINS' and the APs' where they fall.
ALARM_CHECKS_DOM_HEAD = [
    "k7: the timer domain and another made",
    "k7: alarm_register refuses root's handle, a non-root caller and a second call",
]
ALARM_CHECKS_HEAD = [
    "k1: delay to ticks is the exact ceiling, up to 2^32 us",
    "k1r: (S + D) to ticks is the exact ceiling, up to 2^40 us",
    "k3r: ticks to elapsed is the exact floor",
    "k1: 1000 arms on the boot CPU, none returns early",
    "K2: home_core is the CPU each thread runs on",
    "k2: a re-arm replaces the pending alarm: one return, at the new deadline",
    "k4: re-arms at expiry: at most one extra return a round, no double link",
    "k8: 10^4 rearms, arms between: the sum never ahead of the TSC, never a whole us behind",
    "k1r: rearm arms 2^32 us; 2^32 + 1 is refused and changes nothing",
    "k1r: 200 rearm rounds, none returns before d - 1 us",
    "k3r: rearm(NONE) gives the elapsed us rounded down, the alarm out, no later return",
    "k9: rearm(NONE) takes out a due alarm whose interrupt has not run",
]
ALARM_CHECKS_CAP = ["k10: after 50 ms, rearm returns the cap until caught up; the sum within 1 us"]
ALARM_CHECKS_K7 = [
    "k7': no flag and the core flag alone are refused at arm; may_arm arms",
    "k7': spawn_flags refuses an unknown flag, a core not in the scheduler, a spawned thread; main cannot arm",
    "k7': main cannot rearm, NONE included",
]
ALARM_CHECKS_DOM_MID = ["k7: another domain's spawn_flags (may_arm, core) is refused"]
ALARM_CHECKS_EXIT = ["k5: an exit takes its armed alarm out; no unpark reaches it after"]
ALARM_CHECKS_SMP = [
    "k1, K2: 1000 arms on each AP, none early, home_core its index",
    "k6: each AP idle: no expiry for 50 ms, the timer disarmed",
    "k3-place: pinned children stay on the spawner's core with every AP idle; unpinned ones leave it",
    "k3-on: spawn_on(c) for every core c: the child runs on c, home_core c",
    "k3-busy: spawn_on onto a core running a spinner: the child runs there, home_core that core",
]
# --smp 1: the checks that need a second CPU are printed as skipped instead
# ("<name>: skipped (1 CPU)", each required), and k3-place checks only its pinned half.
ALARM_CHECKS_SMP_1CPU = ["k3-place: pinned children stay on the spawner's core",
                         "k3-on: spawn_on(c) for every core c: the child runs on c, home_core c"]
ALARM_SKIPS_SMP_1CPU = ["k1, K2 on each AP", "k6 on each AP", "k3-place leave", "k3-busy"]
ALARM_CHECKS_DOM_KILL = ["k5: a kill's reap takes the armed alarm out; no unpark reaches it after"]
# With --alarm-cap: k1's catch-ups each within their core's budget (a slow host fails here, named).
ALARM_CHECKS_CAP_K1 = ["k1: every catch-up under the cap within its core's 8000 ms budget",
                       "k1: every catch-up after a park went through at least 2 capped returns"]
ALARM_CHECKS_TAIL = ["n1: %fs:72 is this CPU's AllocBlock at every switch-in",
                     "k6: idle: no expiry for 50 ms, the timer disarmed"]


# --tlb-test [--tlb-neg NAME]: rule L's test image, TLB_SELFTEST=1 [TLB_NEG=NAME] (build.sh; tlb_selftest_x64.cc:
# the trim drill as the unit's main thread, which exits 0 with no output, then the tlb line at the stack report, its
# state taken before the exit). It wants both drill threads spawned and every "tlb drill: wait X" line ended by its
# "X ok" line, tlb_seen's offset equal to the assembler's, at least one trim in the run
# (a release asked for a pass), at least one trimmed reuse, no mapped page on a trimmed reservation, no free one
# left after the report's own pass, nothing busy or live, and the held count equal to the free ones' mapped pages.
# Each negative control must FAIL it.
# --tlb-test 2 [--tlb-neg NAME]: the staleness probe (TLB_SELFTEST=2): every "tlb probe: ..." line ok, then
# "tlb probe ok"; a negative control must FAIL it (no_flush, idle_no_exit: the re-bind read sees the stale value;
# no_check, flushed_max: the blocked take reuses; no_dgate: the dispatch test finds no flush within the bound;
# no_take_wake: the "T6" row's takes never wake CPU 1's lone thread, so none reuses the trimmed reservation).
# --tlb-test 3 [--tlb-neg no_tlb_bound]: rule L's bound (TLB_SELFTEST=3): every "tlb bound: ..." line ok, then
# "tlb bound ok" (a tag CPU 1's lone thread holds passes within 20 ms of one laggard wake); the negative control
# (no gate at an interrupt's end) must FAIL it.
TLB_TEST = 0
TLB_NEG = None
# --tlb-kick (with --tlb-test 2, no --tlb-neg or --tlb-neg no_dgate): TLB_KICK_TEST=1 (build.sh, -tlbkick): no
# thread-context wake kick, the "T2" pair hands CPU 1 off strictly; as --tlb-test 2, plus the "T2 CPU 1 gates outside a
# dispatch in the window G, hand-offs H" line (a row is VOID on G != 0 or H == 0).
TLB_KICK = False
# --stackw [--stackw-neg no_relocate] (with --tlb-test 2): the stack window's take rows after the probe, STACKW_TEST=1
# [STACKW_NEG=no_relocate] (build.sh, -stackwtest, -stackwneg-NAME; stub/stack_x64.cc, StackwTake). Wanted: the
# "stackw take: ...: ok" line; exactly the doublings N = 200, 400, 800, 1000, 2000 ("stackw doubling: N <n> relocated
# <R> ticks <T>", hex), the 200 doubling's R = 10 and the 1000 doubling's R = L (the "stackw C hold: L <L>" line).
# no_relocate (a doubling moves no entry) must FAIL the take line (the ring's set differs), with no PANIC. VOID (exit
# 3, never a PASS): the start line's made >= 1f0 (the 200 doubling could not run under A's hold); a trim in A or C
# that retired no tag; a ring take while CPU 1 was held; the ring's span at the 200 or 1000 doubling not the test's
# given-back count there; a "stackw hold" line not ok, or a line missing.
STACKW = False
STACKW_NEG = None
STACKW_NEGS = ("no_relocate",)
STACKW_VOID = False
STACKW_DOUBLINGS = [0x200, 0x400, 0x800, 0x1000, 0x2000]
STACKW_TAKE = (r"^stackw take: made ([0-9a-f]+) bad takes ([0-9a-f]+) not from the ring ([0-9a-f]+) ring ([0-9a-f]+) "
               r"as given ([0-9a-f]+) unknown ([0-9a-f]+) missing ([0-9a-f]+): (ok|FAILED)$")
# --stack-lock-test 1|2 [--stack-lock-neg uncached|no_rehint]: STACK_LOCK_TEST's image (build.sh, -slt1/-slt2,
# -slneg-NAME). 1: the class lines at boot (with --thread-test 4 the image is THREAD_SELFTEST=4's): for k = 0..3
# "stack lock test: class k reused range zeroed yes" (NO under --stack-cache-neg no_zero_cached), for k = 1..3 the
# 64 pairs' lock entries delta 0, and class 1's double release refused; any " (other range)" line is VOID. With
# --tlb-test 2 the probe's "T4"/"T5" lines are judged with its others; no_rehint must FAIL the "T5" line. 2: the twin, per
# class k = 1..3 "stack lock: class k requests R entries E trims T ..." with E <= R/batch + R/spill + 2T
# (class 1: R + 2T; 2, 3: 2R + 2T), then the split (takes on CPU 1, releases on CPU 2) "stack lock: split class k
# requests R entries E trims T ... short S first take on cpu A, first release on cpu B, elsewhere M, caller cpu C
# cpu1 releases N" with (R - max)/batch <= E <= 2R/batch + 2T + S (S: refills that got fewer than a batch), VOID
# unless A = 1, B = 2, M = 0, C is neither, and N = 0 (CPU 1's own class-k releases would refill its cache without
# the lock); uncached must make class 1's
# E >= 2R, VOID if 2T >= R (the split is reported, not judged).
# Prints "stack lock test: MET | NOT MET | VOID (why)" and fails the run unless MET.
STACK_LOCK_TEST = 0
STACK_LOCK_NEG = None
STACK_LOCK_BATCH = {1: 2, 2: 1, 3: 1}  # stack_x64.h kStackCacheBatchOf; the spill is the same count
STACK_LOCK_MAX = {1: 4, 2: 2, 3: 2}  # stack_x64.h kStackCacheMaxOf
STACK_CACHED_BYTES_MAX = 655360  # stack_x64.h kStackCacheBoundBytes: the most bytes one CPU's caches hold


def stack_lock_test_check(serial):
    """(verdict, lines): verdict "MET", "NOT MET" or "VOID (why)"."""
    if STACK_LOCK_TEST == 1:
        lines = re.findall(r"^stack lock test: [^\n]*$", serial, re.M)
        if any(l.endswith(" (other range)") for l in lines):
            return "VOID (a re-take was another range)", lines
        want_zero = "NO" if STACK_CACHE_NEG == "no_zero_cached" else "yes"
        want = ["stack lock test: class %x reused range zeroed %s" % (k, want_zero) for k in range(4)]
        ok = all(w in lines for w in want)
        for k in (1, 2, 3):
            ok = ok and any(re.match(r"^stack lock test: class %x: 64 pairs on one CPU, lock entries delta 0: ok$" % k, l)
                            for l in lines)
        ok = ok and "stack lock test: class 1 released twice: refused 0: ok" in lines
        return ("MET" if ok else "NOT MET"), lines
    rows, split, short, split_void = {}, {}, {}, False
    lines = re.findall(r"^stack lock: [^\n]*$", serial, re.M)
    for l in lines:
        m = re.match(r"^stack lock: (split )?class ([123]) requests ([0-9a-f]+) entries ([0-9a-f]+) "
                     r"trims ([0-9a-f]+) ", l)
        if m:
            (split if m.group(1) else rows)[int(m.group(2))] = tuple(int(g, 16) for g in m.groups()[2:])
        m = re.match(r"^stack lock: split class ([123]) .* short ([0-9a-f]+) first take on cpu ([0-9a-f]+), first "
                     r"release on cpu ([0-9a-f]+), elsewhere ([0-9a-f]+), caller cpu ([0-9a-f]+) cpu1 releases "
                     r"([0-9a-f]+)$", l)
        if m:
            short[int(m.group(1))] = int(m.group(2), 16)
            a, b, moved, caller, n1 = (int(g, 16) for g in m.groups()[2:])
            split_void = split_void or (a, b, moved, n1) != (1, 2, 0, 0) or caller in (1, 2)
    if "stack lock: twin done" not in lines or set(rows) != {1, 2, 3}:
        return "NOT MET", lines + ["(twin lines missing or a take refused)"]
    r1, e1, t1 = rows[1]
    if STACK_LOCK_NEG == "uncached":
        if 2 * t1 >= r1:
            return "VOID (2T >= R: the WANTs cannot separate)", lines
        return ("MET" if e1 >= 2 * r1 else "NOT MET"), lines
    if "stack lock: split done" not in lines or set(split) != {1, 2, 3}:
        return "NOT MET", lines + ["(split lines missing or a take refused)"]
    if split_void or set(short) != {1, 2, 3}:
        return ("VOID (the split's takes were not all on CPU 1 or its releases all on CPU 2, the caller was one of "
                "them, CPU 1 released a class-k range, or a count is missing)"), lines
    ok = all(e <= 2 * (r // STACK_LOCK_BATCH[k]) + 2 * t for k, (r, e, t) in rows.items())
    ok = ok and all((r - STACK_LOCK_MAX[k]) // STACK_LOCK_BATCH[k] <= e <=
                    2 * (r // STACK_LOCK_BATCH[k]) + 2 * t + short[k] for k, (r, e, t) in split.items())
    return ("MET" if ok else "NOT MET"), lines
# --los: an LOS=1 image (build.sh; the large-object space, stub/heap_x64.h), its directory -los.
# --los-test [--los-neg NAME]: L's self-test, LOS=1 LOS_SELFTEST=1 [LOS_NEG=NAME] (build.sh; los_selftest_x64.cc,
# the unit's main thread). VOID (FAIL) unless "los self-test: begin (classes N)" is printed and the precondition
# lines (LOS_PRECOND) are ok wherever printed, except those a NEG declares FAILED (no_zeroer's). Without a NEG:
# every LOS_CHECKS line ok, in order, then
# "los self-test ok", 0 PANIC. A NEG in LOS_NEG_FAILS: exactly its lines FAILED, the others ok, "los self-test
# FAILED", 0 PANIC. A NEG in LOS_NEG_PANIC: at least one PANIC, every one ending in its text, no line FAILED and
# no "los self-test ok". With 1 CPU the self-test is skipped: VOID.
LOS = False
LOS_TEST = False
LOS_NEG = None
# --pair-in-l (with --los): the unit forges a dead pair inside a large object (units/dom dl7b_kp). In a --los
# image that runs the marker dom checks, the marker's end line carries "in L N" (marker_dom_x64.cc,
# MarkDomTraceWord): dead pairs whose cell is in L, traced as refused ones and never offered to heal_mark, whose
# release PANICs on a cell off S. No compiled unit makes one, so N must be 0; with --pair-in-l, at least 1.
PAIR_IN_L = False


def pair_in_l_check(serial, want_some):
    """(ok, line): the marker dom line's "in L N" against 0, or against >= 1 with want_some."""
    want = ">= 1" if want_some else "0"
    m = re.search(r"^marker dom: [^\n]* refused [0-9a-f]+ in L ([0-9a-f]+) unaligned [0-9a-f]+ traced [0-9a-f]+;",
                  serial, re.M)
    if m is None:
        return False, "marker dom: dead pairs in L %s: line MISSING" % want
    n = int(m.group(1), 16)
    good = n >= 1 if want_some else n == 0
    return good, "marker dom: dead pairs in L %s: %s (%x)" % (want, "ok" if good else "FAILED", n)
LOS_CHECKS = ["CPU 1 runs one compute-bound thread",
              "zeroer homed on CPU 0",
              "the promise is P frames, all ready and zero at the start",
              "each class's alloc gives a mapped slot of its class",
              "header found at first and last byte, none one past",
              "second release refused",
              "release leaves its slot Retired with its tag",
              "frames held until the tag",
              "tag not passed in 200 ms with no wake",
              "reap before the tag returns nothing",
              "reap after the laggard wakes returns the slot's frames",
              "the reuse took dirtied frames",
              "a reused slot's pages read zero",
              "the zeroer drained dirty",
              "shortage leaves the slot Free and the ready pool unchanged",
              "a short take maps no frame",
              "a concurrent taker keeps the frame invariant",
              "rearm raise",
              "rearm served",
              "every slot Free at the end",
              "the frame invariant holds at the end"]
LOS_PRECOND = ("CPU 1 runs one compute-bound thread", "zeroer homed on CPU 0", "tag not passed in 200 ms with no wake",
               "the reuse took dirtied frames", "rearm raise")
LOS_NEG_FAILS = {"reuse_before_tag": {"release leaves its slot Retired with its tag", "frames held until the tag",
                                      "reap after the laggard wakes returns the slot's frames"},
                 "free_at_unmap": {"frames held until the tag", "reap after the laggard wakes returns the slot's frames"},
                 "skip_zero": {"a reused slot's pages read zero"},
                 "no_zeroer": {"zeroer homed on CPU 0", "the reuse took dirtied frames", "the zeroer drained dirty",
                               "shortage leaves the slot Free and the ready pool unchanged", "a short take maps no frame",
                               "a concurrent taker keeps the frame invariant", "rearm raise", "rearm served"}}
LOS_NEG_PANIC = {"rearm_first": "los: the tag thread parked with a waiter's tag unserved",
                 "release_twice": "heap: L: a page unmapped was not the frame its shadow holds",
                 "ready_twice": "heap: L: the frame count is not the promise"}
LOS_NEGS = tuple(LOS_NEG_FAILS) + tuple(LOS_NEG_PANIC)
# --los-alloc N (with --los): the large-object report line (runtime_x64.cc, HeapCpuLosReport, every LOS=1 image's end)
# "los: allocs A, releases R, worst per-CPU stall ..." exactly once, with A = N and, without --los-park, R = 0; its "los
# wait: waits W, wakes K, bumps B, locked L, most woken M" line exactly once. --los-park (LOS_PARK_TEST=1, -losparktest;
# the large-object wait's test form): R = A - 1 (each allocation releases the one before), A >= 2, W = K, and W >= 1
# (VOID, a FAIL, if W = 0: no allocation waited, so the row shows nothing about the wait). --los-park-neg no_wake
# (LOS_PARK_TEST=1 LOS_NEG=no_wake), words_late (LOS_PARK_TEST=1 LOS_NEG=words_late: the release's charge words after
# its retire), held_leak (the release never retires: L short with nothing on its way) or count_first (a raise's count
# read before its epoch add): at least one PANIC, every one ending in LOS_PARK_NEG_PANIC's text, after L's boot line,
# and no exit line; judged by that alone, as an --los-neg PANIC row is.
LOS_ALLOC = None
LOS_PARK = False
LOS_PARK_NEG = None
LOS_PARK_NEG_PANIC = {"no_wake": "los wait: a parked allocation not woken",
                      "words_late": "los: a large object's charging CPU already set at its take",
                      "held_leak": "los: ready frames short with none held, dirty or zeroing",
                      "count_first": "los wait: a parked allocation not woken"}
# The wait line: waits, wakes, bumps (raises of L's wait epoch), raises that took the wait lock, the most one woke.
LOS_WAIT_LINE = (r"^los wait: waits ([0-9a-f]+), wakes ([0-9a-f]+), bumps ([0-9a-f]+), locked ([0-9a-f]+), "
                 r"most woken ([0-9a-f]+)$")
# --los-collect (with --los, the collecting image: GC_RECLAIM=1 LOS=1, no LOS_PARK_TEST): the reclaim releases large
# objects. The unit's exit line; the `los:` line exactly once with releases R = the reclaim line's `L released R`,
# R >= 1, and `credited` K > 0 (its value against the object size is the read's, from the runner's unit). With
# --los-collect-neg NAME (LOS_NEG=NAME, -losneg-NAME): reclaim_skips_l must show `L released 0` and `credited 0` if
# the unit ends, else the in-flight `los wait: parked` line and no exit line; the honest row also needs the wait
# line (`los wait: waits W, wakes K, bumps B, locked L, most woken M`) exactly once; backstop_skips_l must FAIL the
# honest check; l_backstop (the same forced backstop push, the repair whole) is judged as an honest run, and without
# --los-collect only names its image. Each of those two needs its forced push's line exactly once
# (`los: neg NAME: backstop push at A gen g`, LOS_FORCED_LINE); without it the row is not as required. --los-heal-rec (the DOMAINS collecting image): the marker heal line's
# `L adopted A, with a record A1`
# (A counts L log entries only: an L grey bit carries no record and is counted apart, `L grey adopted`)
# with A >= 1 (VOID otherwise) and A1 = A; with --los-collect-neg l_no_rec, A1 = 0.
LOS_COLLECT = False
LOS_COLLECT_NEG = None
LOS_HEAL_REC = False
LOS_COLLECT_NEGS = ("reclaim_skips_l", "backstop_skips_l", "l_backstop", "l_no_rec", "l_list_marked")
LOS_FORCED_LINE = r"^los: neg %s: backstop push at ([0-9a-f]+) gen ([0-9a-f]+)$"
# --los-oracle (with --gc-verify; LOS=1 in GC_RECLAIM_TEST's image, the oracle before every release): the unit's exit
# line, some `gcverify: #` line's `L objects N` with N >= 1 (decimal, as that line's counts), and the reclaim line's
# `L released R` with R >= 1 (hex): the oracle agreed before each large object's release. With --los-collect-neg
# l_list_marked (LOS_NEG=l_list_marked): at least one PANIC, every one ending in the veto's text, and no exit line.
LOS_ORACLE = False
LOS_ORACLE_VETO = "reclaim: release with the oracle disagreeing"


def los_oracle_check(serial):
    """--los-oracle: (as required, lines); for l_list_marked, ok means it failed as required."""
    exit_line = re.search(r"^scc_rt_exit_process: status ", serial, re.M) is not None
    if LOS_COLLECT_NEG == "l_list_marked":
        panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
        ok = bool(panics) and all(p.endswith(": " + LOS_ORACLE_VETO) for p in panics) and not exit_line
        return ok, panics + ["los oracle negative control l_list_marked: %s" % ("failed as required" if ok else "NOT as required")]
    lo = [int(x) for x in re.findall(r"^gcverify: #\d+ .* bytes, L objects (\d+); scan ", serial, re.M)]
    rel = re.findall(r"; L candidates [0-9a-f]+, L dead [0-9a-f]+ \(young [0-9a-f]+\), L released ([0-9a-f]+)$", serial, re.M)
    ok = exit_line and bool(lo) and max(lo) >= 1 and len(rel) == 1 and int(rel[0], 16) >= 1
    return ok, ["los oracle: collections %d, most L objects marked in one %d, L released %s: %s" % (
        len(lo), max(lo) if lo else 0, rel[0] if len(rel) == 1 else "(no reclaim line)", "ok" if ok else "WRONG")]


def los_collect_check(serial):
    """--los-collect / --los-heal-rec: (as required, lines); for a NEG, ok means it failed as required."""
    lines = re.findall(r"^(?:los(?: wait| zeroer)?: [^\n]*|reclaim: cycles [^\n]*|marker heal: [^\n]*)$", serial, re.M)
    exit_line = re.search(r"^scc_rt_exit_process: status ", serial, re.M) is not None
    parked = re.search(r"^los wait: parked \(class [0-9a-f]+, epoch [0-9a-f]+\)$", serial, re.M) is not None
    if LOS_HEAL_REC:
        m = re.findall(r"; L adopted ([0-9a-f]+), with a record ([0-9a-f]+), L grey adopted [0-9a-f]+, L objects [0-9a-f]+$", serial, re.M)
        if len(m) != 1 or int(m[0][0], 16) == 0:
            return False, lines + ["los heal rec: VOID (no L log entry adopted)"]
        a, a1 = (int(x, 16) for x in m[0])
        ok = a1 == 0 if LOS_COLLECT_NEG == "l_no_rec" else a1 == a
        return ok, lines + ["los heal rec: adopted %x, with a record %x: %s" % (a, a1, "as required" if ok else "NOT as required")]
    los = re.findall(r"^los: allocs ([0-9a-f]+), releases ([0-9a-f]+), worst per-CPU stall [0-9a-f]+ ticks "
                     r"\(class [0-9a-f]+, cpu [0-9a-f]+\), budget charged ([0-9a-f]+), credited ([0-9a-f]+)$", serial, re.M)
    rel = re.findall(r"; L candidates [0-9a-f]+, L dead [0-9a-f]+ \(young [0-9a-f]+\), L released ([0-9a-f]+)$", serial, re.M)
    wait = re.findall(LOS_WAIT_LINE, serial, re.M)
    if LOS_COLLECT_NEG == "reclaim_skips_l":
        if len(los) == 1 and len(rel) == 1:
            ok = int(rel[0], 16) == 0 and int(los[0][3], 16) == 0
        else:
            ok = parked and not exit_line
        return ok, lines + ["los collect negative control reclaim_skips_l: %s" % ("failed as required" if ok else "NOT as required")]
    honest = exit_line and len(los) == 1 and len(rel) == 1 and int(rel[0], 16) >= 1 and \
        int(los[0][1], 16) == int(rel[0], 16) and int(los[0][3], 16) > 0
    if LOS_COLLECT_NEG in ("backstop_skips_l", "l_backstop"):
        forced = re.findall(LOS_FORCED_LINE % LOS_COLLECT_NEG, serial, re.M)
        lines = lines + ["los: neg %s: backstop push at %s gen %s" % ((LOS_COLLECT_NEG,) + f) for f in forced]
        if len(forced) != 1:
            return False, lines + ["los collect %s: forced push lines %d, wanted 1: NOT as required" % (
                LOS_COLLECT_NEG, len(forced))]
    if LOS_COLLECT_NEG == "l_backstop":  # not a negative control: the repaired push must read as an honest run
        ok = honest and len(wait) == 1
        return ok, lines + ["los collect l_backstop: %s" % ("ok" if ok else "WRONG")]
    if LOS_COLLECT_NEG:  # judged on honest alone
        return not honest, lines + ["los collect negative control %s: %s" % (
            LOS_COLLECT_NEG, "failed as required" if not honest else "NOT as required")]
    ok = honest and len(wait) == 1
    return ok, lines + ["los collect: %s" % ("ok" if ok else "WRONG")]
# --dom-pub-test [--dom-pub-neg NAME] (with the DOMAINS marker image's flags): the domain publication self-test, DOM_PUB_SELFTEST=1
# [DOM_PUB_NEG=NAME] (build.sh; stub/dom_pub_selftest_x64.cc): every "dom pub test: <row>: ok", then "dom pub test: done, failures 0".
# A negative control in DOM_PUB_NEG_ROWS must FAIL exactly its rows, every other row ok, and the done line count them. A row whose
# end is a PANIC (dom_pub_panic_text: t2_short, and MARKER_DOM_NEG=3 no_zero with no --dom-pub-neg) is judged by panic_row_check
# alone: the setup row ok, every PANIC ending in its text, no row FAILED and no done line.
DOM_PUB_TEST = False
DOM_PUB_NEG = None
# --zero-neg NAME (build.sh ZERO_NEG=NAME, -zeroneg-<names>): the zeroers' negative controls (stub/zero_x64.cc).
ZERO_NEGS = ("no_low_water", "zeroer_drop", "no_handoff_wake", "kernel_wait_skip", "masked_fill",
             "no_low_water,kernel_wait_skip", "no_low_water,masked_fill", "no_low_water,no_handoff_wake",
             "no_low_water,resume_permit_lost", "write_past_cur")
ZERO_NEG = None
# --zero-xdom / --zero-xdom-nowrite (with --domains; build.sh ZERO_XDOM_TEST=1 / 2, -zxdom / -zxdomnw): the zeroers'
# cross-domain self-test in place of the unit (stub/zero_xdom_selftest_x64.cc), judged by zero_xdom_check.
ZERO_XDOM = 0
# --zero-xdom-kneg (with --zero-xdom and --zero-neg no_low_water; build.sh ZERO_XDOM_KNEG=1, -zxkneg): also a
# kernel-code thread in L allocating through slot 0; the row's declared end is the zero wait's PANIC
# (zero_xdom_kneg_check).
ZERO_XDOM_KNEG = False
ZERO_XDOM_KNEG_PANIC = "heap: kernel code waited on the heap (the zero wait)"
# --zero-orphan (build.sh ZERO_ORPHAN_TEST=1, -zorph): the zeroers' orphan self-test in place of the unit
# (stub/zero_orphan_selftest_x64.cc): ZERO_ORPHAN_VICTIMS reaped waiters' runs on one CPU's list at once
# (zero_orphan_check).
ZERO_ORPHAN = False
ZERO_ORPHAN_VICTIMS = 128
# --zero-check (build.sh ZERO_CHECK=1, -zchk): every new block's group and run checked zero: its line, every word zero.
# --zero-check-neg NAME (with --zero-check; HEAP_NEG=NAME, -heapneg-NAME): one of the zero step's knobs, which the
# check must catch: its PANIC.
ZERO_CHECK = False
ZERO_CHECK_NEG = None
ZERO_CHECK_NEGS = ("skip_zero_block", "skip_zero_run", "zero_first_page", "dirty_as_zeroed")
ZERO_CHECK_PANIC = "zero check: a new block's group or run is not zero"
# --zero-neg write_past_cur (with --zero-check): each refill leaves a nonzero word past cur; the tail check's PANIC.
ZERO_TAIL_PANIC = "zero check: a block's tail past cur is not zero"
DOM_PUB_ROWS = {"setup", "live", "retest", "garbage", "window", "inexact", "round_b", "refund", "held", "untouched"}
DOM_PUB_NEG_ROWS = {"no_reset": {"garbage", "inexact"}, "reset_after_inexact": {"inexact"}, "late_alloc": {"window"},
                    "exact_always": {"inexact"}, "no_round_b": {"round_b"}, "seg_short": {"held"}, "no_undo": {"refund"},
                    "retest_no_traced": {"retest"}}
# A row that reports a premise it did not sample reads "dom pub test: <row>: VOID, <cause>" (inexact: an epoch skipped);
# DOM_PUB_NEG_VOID: the NEGs whose rows must read VOID (and every other row ok).
DOM_PUB_NEG_VOID = {"skip_e2": {"inexact"}}
DOM_PUB_VOID = False
DOM_PUB_T2_PANIC = "domains: a tier-2 release other than its charge"
# --dom-ret-test [--dom-ret-neg NAME] (with the DOMAINS marker image's flags): the carve return self-test, DOM_RETURN_TEST=1
# [DOM_RETURN_NEG=NAME] (build.sh; stub/dom_return_selftest_x64.cc): every "dom ret test: <row>: ok", then "dom ret test:
# done, failures 0", and the domain report's carve line with "returned charged 0". A negative control must FAIL every row
# in DOM_RET_NEG_ROWS (other rows are reported, not judged); no_reserved_check ends in the walk's PANIC
# (DOM_RET_PANIC), after its invariant line FAILED, with no done line. Every row must be printed, for a NEG too: an arm
# whose setup is refused prints no row, and the run is then not as required.
DOM_RET_TEST = False
DOM_RET_NEG = None
DOM_RET_ROWS = {"setup", "loop", "charge", "threaded", "open", "late", "inflight", "device", "inexact", "nested held",
                "nested after", "invariant", "charged"}
DOM_RET_NEG_ROWS = {"return_early": {"charge", "threaded", "charged"}, "no_reserved_check": {"invariant"},
                    "inexact_return": {"inexact"}, "alloc_open_ignored": {"late", "inflight"}, "never_return": {"loop"}}
DOM_RET_PANIC = "domains: a record's zombie and reserved exceed its budget"
# --dom-free-test [--dom-free-neg NAME] (with the DOMAINS marker image's flags): the record free self-test, DOM_FREE=1
# DOM_FREE_TEST=1 [DOM_FREE_NEG=NAME] (build.sh; stub/dom_free_selftest_x64.cc): every "dom free test: <row>: ok", then
# "dom free test: done, failures 0", and one domain report line "domains: records freed N, ...". A negative control
# must FAIL every row in DOM_FREE_NEG_ROWS (other rows are reported, not judged). Every row must be printed.
# --dom-free-veto (with --dom-free-test; DOM_FREE_VETO=1): also one line "dom free veto: scans S, words read W" with
# S > 0 (a walk's frees were scanned with every CPU stopped); a word naming a listed record PANICs instead. With
# LOS=1 the line ends ", large pages read P" (reported, not judged).
# --dom-free-neg free_reached (with --dom-free-veto): the walk's reach test dropped, so a named record is listed; the
# control must end in the veto's PANIC (DOM_FREE_VETO_PANIC) with no done line, judged by the check alone.
DOM_FREE_TEST = False
DOM_FREE_NEG = None
DOM_FREE_VETO = False
DOM_FREE_VETO_LINE = r"^dom free veto: scans ([0-9a-f]+), words read ([0-9a-f]+)(, large pages read [0-9a-f]+)?$"
DOM_FREE_ROWS = {"setup", "stamp", "churn", "nested", "handle", "link", "overflow", "epoch"}
DOM_FREE_NEG_ROWS = {"overflow_ignored": {"overflow"}, "no_epoch_check": {"epoch"}, "free_reached": set()}
DOM_FREE_VETO_PANIC = "dom free veto: a freed record is still named"
DOM_FREE_LINE = (r"^domains: records freed [0-9a-f]+, skips carve [0-9a-f]+, children [0-9a-f]+, link [0-9a-f]+, "
                 r"pass [0-9a-f]+, epoch [0-9a-f]+, list steps [0-9a-f]+$")
DOM_PUB_ZERO_PANIC = "marker dom: the publication copied other than the charges flushed (a charge lost or added twice)"
# --heap-test [--heap-neg heap_remap]: the heap's self-test, HEAP_SELFTEST=1 [HEAP_NEG=heap_remap] (build.sh;
# heap_selftest_x64.cc, at the unit's end): every HEAP_CHECKS line ok, in order. The negative control must FAIL it
# (its remap changes S's entries after the setup hash).
HEAP_TEST = False
HEAP_NEG = None
# --r30-neg NAME: the R30_NEG=NAME image (build.sh; -r30neg-NAME): one step of the round before a heap refusal broken
# (heap_budget_x64.h HeapBudgetRound). The rows that judge it name their own lines; this flag only finds the image.
R30_NEGS = ("heap_no_round", "round_any_refusal", "retry_place_only")
R30_NEG = None
# --hbr (x64, with --unit-end abort:2; runtime/efi/units/lvb/hbr, README.md, in an image with rounds): the heap's last
# bytes while the other CPUs hold allowances, judged from the unit-end "heap budget:" line (heap_budget_x64.h
# HeapBudgetReport) and the heap line's HEAP_MB. bumped = charged - held. FAILED on any PANIC, judged first (a PANIC
# ends the boot before the budget line). Then VOID (exit 3) on no budget line or more than one, no heap line, fewer CPUs
# that took than --smp (a worker did not take on its own CPU), no refusal, or other than one abort line; else ok when
# bumped >= HEAP_MB - --smp x 4 KiB (no refusal while an idle CPU's allowance was stranded) and rounds <= refusals (at
# most one round per refusal), FAILED otherwise. The R30_NEG=heap_no_round image must FAIL it with 0 PANICs.
HBR = False
HBR_VOID = False
HBR_LINE = (r"^heap budget: takes ([0-9a-f]+), refusals ([0-9a-f]+), gives ([0-9a-f]+), rounds ([0-9a-f]+), "
            r"round skips ([0-9a-f]+), round retries ([0-9a-f]+), charged ([0-9a-f]+), held ([0-9a-f]+), "
            r"CPUs that took ([0-9a-f]+), takes after a switch ([0-9a-f]+) \(hex\)$")


def hbr_check(serial):
    """--hbr's verdict: (state "ok", "VOID" or "FAILED", the lines)."""
    bl = [[int(x, 16) for x in m.groups()] for m in re.finditer(HBR_LINE, serial, re.M)]
    hl = re.findall(r"^heap: HEAP_MB ([0-9a-f]+) MiB;", serial, re.M)
    aborts = re.findall(r"^scc_rt_abort: code ([0-9a-f]+):", serial, re.M)
    panic = len(re.findall(r"PANIC", serial))
    if panic or len(bl) != 1 or len(hl) != 1:  # a PANIC first: it ends the boot before HaltUnit's line
        return ("FAILED" if panic else "VOID"), ["hbr: budget lines %d, heap lines %d (one each), PANICs %d"
                                                 % (len(bl), len(hl), panic)]
    takes, refusals, gives, rounds, skips, retries, charged, held, takers, _ = bl[0]
    heap = int(hl[0], 16) << 20
    floor = heap - X64_CPUS * 4096
    bumped = charged - held if charged >= held else 0
    if takers < X64_CPUS or refusals == 0 or aborts != ["2"]:
        state = "VOID"
    elif bumped >= floor and rounds <= refusals:
        state = "ok"
    else:
        state = "FAILED"
    return state, ["hbr: bumped %x (charged %x, held %x), floor %x (HEAP_MB %x MiB - %d x 4 KiB); takes %x, refusals %x, "
                   "gives %x, rounds %x, round skips %x, round retries %x; CPUs that took %x (--smp %d), aborts %s, "
                   "PANICs %d" % (bumped, charged, held, floor, heap >> 20, X64_CPUS, takes, refusals, gives, rounds,
                                  skips, retries, takers, X64_CPUS, ",".join(aborts) or "-", panic)]


# --markq ROW (the mark queue's rows, with a marker image): one row's verdict from the marker line's queue fields
# (MarkReport), the per-cycle pool lines (markq pool:) and the MARKQ_SELFTEST drills' lines (markq selftest:).
# ROW is ms, sr, ar, arn, ard, cla, clb, clbd, bk, fr, g or tif. tif (MARKQ_NEG=markq_term_ignores_flag, GC_RECLAIM=1):
# the backstop took an object (VOID otherwise) and the reclaim line reads refused cycles >= 1 with bit 4 (the gate's
# word 4, the flags left set at a term) in its mask; the word has no line of its own, and a refused cycle's mask bit
# is its witness. A PANIC anywhere is FAILED first (a row whose verdict is
# its own PANIC is judged by its runner, not here); then VOID when the row's premise is unmet; else ok or FAILED.
MARKQ = None
MARKQ_ROWS = ("ms", "sr", "ar", "arn", "ard", "cla", "clb", "clbd", "bk", "fr", "g", "tif")
MARKQ_RECLAIM = r"^reclaim: cycles [^\n]*, refused cycles ([0-9a-f]+) \(mask ([0-9a-f]+)\)"
# --markq-slices N (with --markq ar): the fewest slices the array must give (2^20 m / 512 - 1 for the AR unit).
MARKQ_SLICES = 0
MARKQ_LINE = (r"^marker: flips [^\n]*, live bytes ([0-9a-f]+), pushed ([0-9a-f]+), scanned ([0-9a-f]+), "
              r"steals ([0-9a-f]+)/([0-9a-f]+), spills ([0-9a-f]+), refills ([0-9a-f]+), "
              r"pool chunks ([0-9a-f]+) \(grown ([0-9a-f]+) frames\), slices ([0-9a-f]+), "
              r"max task words ([0-9a-f]+), backstop objs ([0-9a-f]+) groups ([0-9a-f]+), "
              r"buffer backstop ([0-9a-f]+)$")
MARKQ_FIELDS = ("live", "pushed", "scanned", "steals", "steal_fails", "spills", "refills", "chunks", "grown",
                "slices", "max_words", "backstop_objs", "backstop_groups", "buffer_backstop")
MARKQ_POOL = (r"^markq pool: gen ([0-9a-f]+), chunks in use peak ([0-9a-f]+), frames taken ([0-9a-f]+), "
              r"returned ([0-9a-f]+)$")
MARKQ_DRILL = {
    "sr": [r"^markq selftest: steal race (owner first|thief first): held ([0-9a-f]+), taken ([0-9a-f]+): (ok|FAILED)$"],
    "cla": [r"^markq selftest: close a: held ([0-9a-f]+), seal dirty ([0-9a-f]+), late ([0-9a-f]+): (ok|FAILED)$"],
    "clb": [r"^markq selftest: close b: held ([0-9a-f]+), scanned ([0-9a-f]+), late ([0-9a-f]+): (ok|FAILED)$"],
    "clbd": [r"^markq selftest: close b \(backstop\): held ([0-9a-f]+), scanned ([0-9a-f]+), late ([0-9a-f]+): "
             r"(ok|FAILED)$"],
    "ard": [r"^markq selftest: slices across pairs: slices ([0-9a-f]+), pairs split ([0-9a-f]+), targets unmarked "
            r"([0-9a-f]+), inexact ([0-9a-f]+): (ok|FAILED)$"],
}


def markq_check(serial, row):
    """--markq ROW's verdict: (state "ok", "VOID" or "FAILED", the lines)."""
    panic = len(re.findall(r"PANIC \*\*\* \*\*\* \*\*\*", serial))
    ml = [dict(zip(MARKQ_FIELDS, (int(x, 16) for x in m.groups()))) for m in re.finditer(MARKQ_LINE, serial, re.M)]
    pools = [tuple(int(x, 16) for x in m.groups()) for m in re.finditer(MARKQ_POOL, serial, re.M)]
    out = ["markq %s: PANICs %d, marker lines %d, pool lines %d" % (row, panic, len(ml), len(pools))]
    if panic:
        return "FAILED", out
    if row in MARKQ_DRILL:
        got = [m.groups() for m in re.finditer(MARKQ_DRILL[row][0], serial, re.M)]
        out += ["markq %s drill: %s" % (row, " / ".join(",".join(g) for g in got) or "none")]
        if row == "sr":
            orders = sorted(g[0] for g in got)
            if orders != ["owner first", "thief first"] or any(int(g[1], 16) == 0 for g in got):
                return "VOID", out  # both orders once each, each drill held
            ok = all(int(g[2], 16) == 1 and g[3] == "ok" for g in got)
        elif row in ("cla", "clb", "clbd"):
            if len(got) != 1 or int(got[0][0], 16) == 0:
                return "VOID", out
            h, x, late, v = got[0]
            ok = int(x, 16) >= 1 and int(late, 16) == 0 and v == "ok"
        else:  # ard
            if len(got) != 1:
                return "VOID", out
            s, split, unmarked, inexact, v = got[0]
            if int(s, 16) < 2:
                return "VOID", out  # no array was cut
            ok = int(split, 16) == 0 and int(unmarked, 16) == 0 and int(inexact, 16) == 0 and v == "ok"
        return ("ok" if ok else "FAILED"), out
    if len(ml) != 1:
        return "VOID", out  # one unit-end marker line
    q = ml[0]
    out += ["markq %s: " % row + ", ".join("%s %x" % (k, q[k]) for k in MARKQ_FIELDS)]
    out += ["markq pool: gen %x, peak %x, taken %x, returned %x" % p for p in pools]
    if row == "ms":
        ok = q["steals"] > 0 and q["backstop_objs"] == 0 and q["buffer_backstop"] == 0
    elif row == "ar":
        if MARKQ_SLICES == 0:
            return "VOID", out + ["markq ar: no --markq-slices"]
        ok = q["slices"] >= MARKQ_SLICES and q["backstop_objs"] == 0
    elif row == "arn":  # markq_no_slice, the measured contrast: the array in one task
        ok = q["spills"] > 0 and q["max_words"] > (1 << 20)
    elif row == "bk":  # MARKQ_NEG=pool_dry: the backstop took objects (the oracle judges the repair)
        ok = q["backstop_objs"] > 0
    elif row == "fr":
        if not pools:
            return "VOID", out
        ok = all(p[2] == p[3] for p in pools)
    elif row == "tif":
        rc = [tuple(int(x, 16) for x in m.groups()) for m in re.finditer(MARKQ_RECLAIM, serial, re.M)]
        out += ["markq tif: reclaim refused cycles %x (mask %x)" % r for r in rc]
        if q["backstop_objs"] == 0 or len(rc) != 1:
            return "VOID", out  # no forced backstop push, or not one reclaim line
        ok = rc[0][0] >= 1 and (rc[0][1] >> 4) & 1 == 1
    else:  # g: reported; backstop 0 and every pool line returned what it took
        if not pools:
            return "VOID", out
        ok = q["backstop_objs"] == 0 and all(p[2] == p[3] for p in pools)
    return ("ok" if ok else "FAILED"), out


def markq_self_test():
    """markq_check on made-up serials, each accepted or refused as stated. Returns whether all were."""
    global MARKQ_SLICES
    was = MARKQ_SLICES

    def line(**kw):
        v = dict(live=0x100, pushed=0x40, scanned=0x40, steals=3, steal_fails=1, spills=0, refills=0, chunks=8,
                 grown=0, slices=0, max_words=0x10, backstop_objs=0, backstop_groups=0, buffer_backstop=0)
        v.update(kw)
        return ("marker: flips 3, threads walked 2; marked 40, live bytes %(live)x, pushed %(pushed)x, scanned "
                "%(scanned)x, steals %(steals)x/%(steal_fails)x, spills %(spills)x, refills %(refills)x, pool chunks "
                "%(chunks)x (grown %(grown)x frames), slices %(slices)x, max task words %(max_words)x, backstop objs "
                "%(backstop_objs)x groups %(backstop_groups)x, buffer backstop %(buffer_backstop)x\n" % v)

    def rcl(n, mask):
        return ("reclaim: cycles 9 (no snapshot 0), candidates 3, dead 1 (groups 1), refused cycles %x (mask %x), "
                "stale lists 0, not listed 0, demand collections 0, lists released 2, released 1 (groups 1), oracle "
                "vetoes 0\n" % (n, mask))

    def pool(t, r, gen=1):
        return "markq pool: gen %x, chunks in use peak 4, frames taken %x, returned %x\n" % (gen, t, r)

    def sr(h1=1, t1=1, h2=1, t2=1, v2="ok"):
        return ("markq selftest: steal race owner first: held %x, taken %x: %s\n" % (h1, t1, "ok" if t1 == 1 else
                                                                                       "FAILED") +
                "markq selftest: steal race thief first: held %x, taken %x: %s\n" % (h2, t2, v2))
    panic = "PANIC *** *** *** marktrace_x64.cc:1: x\n"
    ard = "markq selftest: slices across pairs: slices %x, pairs split %x, targets unmarked %x, inexact %x: %s\n"
    cases = [
        ("ms: steals, no backstop", "ms", line(), 0, "ok"),
        ("ms: no steal", "ms", line(steals=0), 0, "FAILED"),
        ("ms: a backstop object", "ms", line(backstop_objs=1), 0, "FAILED"),
        ("ms: a buffer backstop", "ms", line(buffer_backstop=1), 0, "FAILED"),
        ("ms: no marker line", "ms", "", 0, "VOID"),
        ("ms: two marker lines", "ms", line() + line(), 0, "VOID"),
        ("ms: a PANIC, no line", "ms", panic, 0, "FAILED"),
        ("ms: a PANIC beside a good line", "ms", line() + panic, 0, "FAILED"),
        ("ar: slices at the floor", "ar", line(slices=0x7ff), 0x7ff, "ok"),
        ("ar: one slice short", "ar", line(slices=0x7fe), 0x7ff, "FAILED"),
        ("ar: no floor given", "ar", line(slices=0x7ff), 0, "VOID"),
        ("ar: a backstop object", "ar", line(slices=0x800, backstop_objs=1), 0x7ff, "FAILED"),
        ("arn: spilled, one task over 2^20 words", "arn", line(spills=2, max_words=0x100000 + 1), 0, "ok"),
        ("arn: sliced (no contrast)", "arn", line(spills=0, max_words=0x200), 0, "FAILED"),
        ("bk: the backstop took objects", "bk", line(backstop_objs=5, backstop_groups=1), 0, "ok"),
        ("bk: no backstop object", "bk", line(), 0, "FAILED"),
        ("fr: taken = returned", "fr", line() + pool(2, 2) + pool(0, 0, 2), 0, "ok"),
        ("fr: one frame kept", "fr", line() + pool(2, 1), 0, "FAILED"),
        ("fr: no pool line", "fr", line(), 0, "VOID"),
        ("g: returned, no backstop", "g", line(grown=3) + pool(3, 3), 0, "ok"),
        ("g: a backstop object", "g", line(backstop_objs=1) + pool(3, 3), 0, "FAILED"),
        ("tif: refused with bit 4", "tif", line(backstop_objs=1, backstop_groups=1) + rcl(1, 0x10), 0, "ok"),
        ("tif: refused with bits 4 and 5", "tif", line(backstop_objs=1, backstop_groups=1) + rcl(2, 0x30), 0, "ok"),
        ("tif: refused, bit 4 clear", "tif", line(backstop_objs=1, backstop_groups=1) + rcl(1, 0x20), 0, "FAILED"),
        ("tif: no refused cycle", "tif", line(backstop_objs=1, backstop_groups=1) + rcl(0, 0), 0, "FAILED"),
        ("tif: no backstop object", "tif", line() + rcl(1, 0x10), 0, "VOID"),
        ("tif: no reclaim line", "tif", line(backstop_objs=1, backstop_groups=1), 0, "VOID"),
        ("tif: the flags PANIC", "tif", line(backstop_objs=1) + rcl(1, 0x10) +
         "PANIC *** *** *** markq_x64.cc:1: marker: flags left set at the term\n", 0, "FAILED"),
        ("sr: each order taken once", "sr", sr(), 0, "ok"),
        ("sr: taken twice", "sr", sr(t2=2, v2="FAILED"), 0, "FAILED"),
        ("sr: a drill that did not hold", "sr", sr(h2=0), 0, "VOID"),
        ("sr: one order only", "sr", sr().splitlines(True)[0], 0, "VOID"),
        ("cla: dirty seal, late 0", "cla", "markq selftest: close a: held 1, seal dirty 1, late 0: ok\n", 0, "ok"),
        ("cla: a clean seal", "cla", "markq selftest: close a: held 1, seal dirty 0, late 0: FAILED\n", 0, "FAILED"),
        ("cla: late left", "cla", "markq selftest: close a: held 1, seal dirty 1, late 1: FAILED\n", 0, "FAILED"),
        ("cla: not held", "cla", "markq selftest: close a: held 0, seal dirty 0, late 0: FAILED\n", 0, "VOID"),
        ("clb: scanned, late 0", "clb", "markq selftest: close b: held 1, scanned 1, late 0: ok\n", 0, "ok"),
        ("clb: not scanned", "clb", "markq selftest: close b: held 1, scanned 0, late 0: FAILED\n", 0, "FAILED"),
        ("clbd: the backstop arm", "clbd", "markq selftest: close b (backstop): held 1, scanned 1, late 0: ok\n", 0,
         "ok"),
        ("clbd: the plain line only", "clbd", "markq selftest: close b: held 1, scanned 1, late 0: ok\n", 0, "VOID"),
        ("ard: cut, no pair split", "ard", ard % (4, 0, 0, 0, "ok"), 0, "ok"),
        ("ard: a pair split", "ard", ard % (4, 1, 0, 0, "FAILED"), 0, "FAILED"),
        ("ard: a target unmarked", "ard", ard % (4, 0, 1, 0, "FAILED"), 0, "FAILED"),
        ("ard: the cycle went INEXACT", "ard", ard % (4, 0, 0, 1, "FAILED"), 0, "FAILED"),
        ("ard: not cut", "ard", ard % (1, 0, 0, 0, "ok"), 0, "VOID"),
        ("ard: the old two-field line", "ard", "markq selftest: slices across pairs: slices 4, pairs split 0: ok\n", 0,
         "VOID"),
    ]
    ok = True
    for name, row, serial, floor, want in cases:
        MARKQ_SLICES = floor
        got = markq_check(serial, row)[0]
        print("self-test: markq %s: %s" % (name, "ok" if got == want else "WRONG"))
        ok = ok and got == want
    MARKQ_SLICES = was
    return ok


# --region4g: the unit allocates one object whose scalar or trace region takes 4 GiB or more; SccRtAlloc's
# refusal line (runtime_x64.cc) comes right after the thread line, before every line of the unit's end
# (AFTER_BANNER's REGION4G_ROWS); the terminal line is the heap abort, code 2.
REGION4G = False
REGION4G_LINE = r"scc_rt_alloc: an object region of 4 GiB or more is refused\s+"


def stops_before_terminal(kind):
    """Whether the end's stop lines come before the terminal line: an exit quiesces and stops before its frame, and
    AbortOnKernelStack and FaultOnKernelStack (runtime_x64.cc) stop every CPU and the handed-out functions
    (KRAKEN_UNIT_STOP) before theirs; only a trap (stub_x64.cc, the exception handler) stops after its lines."""
    return kind != "trap"


def after_banner_rows(isa, stop_rows, drive_rows):
    """AFTER_BANNER[isa] with its rows: the stop's, the drive's, and --region4g's refusal line at its place."""
    return (AFTER_BANNER[isa].replace("DRIVE_ROWS", drive_rows).replace("STOP_ROWS", stop_rows)
            .replace("REGION4G_ROWS", REGION4G_LINE if REGION4G else ""))
# --heap-rounds0 (with --heap-test): HEAP_BUDGET_ROUNDS=0, every refill served
# from the budget's queue; the budget line must then show contended > 0 (the queue ran).
HEAP_ROUNDS0 = False
# --heap-budget-mix (with --heap-test): HEAP_BUDGET_MIX=1 (-hbmix), the odd CPUs queue at once and the even CPUs keep
# their optimistic rounds; the budget line must carry "mixed: raced N" (its value is the row's, not judged here).
HEAP_BUDGET_MIX = False
# --heap-run-storm (with --heap-test): HEAP_RUN_STORM=1 (-hrs), the storm also makes runs of two or three groups, so
# run claims meet held groups and roll back (heap_x64.cc Release). The budget line's "released" is recorded as evidence,
# not gated: how many claims roll back depends on how the CPUs' claims interleave (0 is possible; 2 .. 0x17 in the f5
# hrw512 rows), so a threshold would be a flake. The row gates on the heap checks (and the release_head_first NEG).
HEAP_RUN_STORM = False
# --heap-release-wait (with --heap-run-storm): HEAP_RELEASE_WAIT=1 (-hrw), the rollback waits between its tail and its
# first byte (the NEG's wait, in the fixed order): the run storm must still pass.
HEAP_RELEASE_WAIT = False
# --heap-maxrun (with --heap-test, alone): HEAP_MAXRUN=1 (-hmr), the placement row instead of the stress and storm
# (heap_selftest_x64.cc MaxRunRow): every HEAP_MAXRUN_CHECKS[1] line ok, in order. --heap-fill (the same): HEAP_MAXRUN=2
# (-hmf), the fill row: every HEAP_MAXRUN_CHECKS[2] line ok, in order.
HEAP_MAXRUN = 0
# --heap-release (with --heap-test, alone but for --heap-neg credit_twice): HEAP_RELEASE_SELFTEST=1 (-hrel), the
# known-dead release rows (heap_selftest_x64.cc ReleaseRow): every HEAP_RELEASE_CHECKS line ok, in order.
HEAP_RELEASE = False
HEAP_RELEASE_CHECKS = ["every fill done and listed in full",
                       "the reclaim freed exactly the listed groups, each region free or being zeroed",
                       "each credit is its group's charge",
                       "each CPU's word and the sum drop by exactly what was credited",
                       "an open block, a released group, a misaligned base and one below S refused, counted",
                       "every fill after the first makes at least half the first's bytes",
                       "released groups taken again, every object made zero",
                       "a run of the budget's whole room still placed after the cycles"]
# --heap-dirty-check (with --heap-release, no --heap-neg): HEAP_DIRTY_CHECK=1 (-hdz), HEAP_RELEASE_CHECKS and then
# every HEAP_DIRTY_CHECKS line ok, in order.
HEAP_DIRTY_CHECK = False
HEAP_DIRTY_CHECKS = ["every object made zero in every word, its groups whole for a run",
                     "the dirty and lost-CAS splits add up to their sums",
                     "released groups zeroed by the zeroers and taken again, by a block and by a run"]
# --heap-race (with --heap-test, alone but for --heap-neg release_count_after_cas; smp >= 3): HEAP_RACE=1 (-hrace), the
# release race row (heap_selftest_x64.cc RaceRow): every HEAP_RACE_CHECKS line ok, in order, and no PANIC. Its negative
# control release_count_after_cas must fail exactly HEAP_RACE_NEG_FAILS (each search refuses), every other line ok.
HEAP_RACE = False
HEAP_RACE_CHECKS = ["race take: CPU 1 fresh, S full but A (the top group); B (group 2) held by a run",
                    "race take: A taken and B freed behind the search, in the search",
                    "race take: B found by a search run again (zero short, not refused)",
                    "race run: S full but A (below the top group); B (the top group) held by a run",
                    "race run: A taken and B freed behind the search, in the search",
                    "race run: the run is B, placed by a search run again",
                    "race: every group held for zeroing finished, held 0"]
HEAP_RACE_NEG_FAILS = {"race take: B found by a search run again (zero short, not refused)",
                       "race run: the run is B, placed by a search run again"}
HEAP_PLACED_CHECKS = ["each CPU's first block and reserve at groups 2c and 2c + 1",
                      "the free groups one stretch of all but 2 per CPU, above the blocks"]
HEAP_MAXRUN_CHECKS = {1: HEAP_PLACED_CHECKS + ["a run of the budget's whole room placed at S's high end",
                                               "one more group's run then refused by the budget, not by S"],
                      2: HEAP_PLACED_CHECKS + ["runs of a group each until the budget refuses one, not S, "
                                               "less than one run's room left"]}
# --block-kb N (512, 1024 or 2048): the BLOCK_KB=N image (-bkN); 256 is the default image.
BLOCK_KB = 256
HEAP_NEGS = ("heap_remap", "budget_no_backout", "release_head_first", "credit_twice", "skip_zero_block", "skip_zero_run",
             "zero_first_page", "dirty_as_zeroed", "take_store_not_cas", "cpu_oob", "cpu_other", "release_count_after_cas",
             "budget_no_fifo", "budget_odd_queue")
# The dirty-path NEGs (with --heap-dirty-check): each must FAIL the whole-object zero check with nonzero words
# (a PANIC is NOT as required); VOID when the path it breaks never ran (its counter 0).
HEAP_DIRTY_NEGS = ("skip_zero_block", "skip_zero_run", "zero_first_page", "dirty_as_zeroed")
# --heap-take-wait / --heap-same-hint (with --heap-test, no --heap-release or --heap-maxrun/--heap-fill):
# HEAP_TAKE_WAIT=1 (-htw) / HEAP_SAME_HINT=1 (-hsh); with --heap-take-wait HEAP_CHECKS and then HEAP_TAKE_WAIT_CHECK.
# --heap-neg take_store_not_cas (with both): a PANIC or a FAILED stress line (two CPUs took one group).
HEAP_TAKE_WAIT = False
HEAP_SAME_HINT = False
HEAP_TAKE_WAIT_CHECK = "the take's CAS lost to another CPU at least once"
HEAP_STORE_NEG_LINES = ("every CPU's objects zero, disjoint, in blocks or runs",
                        "each CPU's block one group of its own, allocating, its words within its bounds")
# A negative control that must end in its own PANIC (the run PASSes only on it): --heap-neg release_head_first, with
# --heap-run-storm and --block-kb > 256 (a rollback frees the first byte before the tail; a taker's SetTail PANICs).
HEAP_NEG_PANIC = {"release_head_first": "heap: a group's later region was not in its first region's state",
                  "credit_twice": "heap budget: a credit for a group with no record (credited twice?)",
                  "cpu_oob": "heap: a block or run call names another CPU",
                  "cpu_other": "heap: a block or run call names another CPU",
                  "budget_odd_queue": "heap budget: a queued take holds an undecided add"}
# A negative control that may end in a PANIC instead of its FAILED lines, and the PANICs it may end in (any other
# PANIC is NOT as required): --heap-neg take_store_not_cas, two CPUs holding one group (the holder's SetGroup or the
# second taker's SetTail refuses).
HEAP_NEG_MAY_PANIC_TEXT = {"take_store_not_cas": ("heap: a held group changed under its holder",
                                                  "heap: a group's later region was not in its first region's state")}
# The negative controls whose required end may be a PANIC: the boot then stops short of the banner's later rows,
# so a run that PANICs is judged by heap_test_check alone (PASS only when it failed as required).
HEAP_NEG_MAY_PANIC = set(HEAP_NEG_PANIC) | set(HEAP_NEG_MAY_PANIC_TEXT)
HEAP_CHECKS = ["S's PDPT entries 0 before setup", "no page refused at setup", "S's entries unchanged after WakeupAPs",
               "S's entries unchanged at the unit's end", "S and L whole 1 GiB slots, adjacent",
               "the next bump address past L", "every space classified", "IsHeap exactly on blocks and runs",
               "a coloured address classified as its uncoloured one", "no block retired with room for its object",
               "every CPU's objects zero, disjoint, in blocks or runs",
               "each CPU's block one group of its own, allocating, its words within its bounds",
               "map checks refuse misaligned, below S and past the mapped part",
               "bytes made never pass HEAP_MB (one CPU storms to half, then every CPU to the heap abort)",
               "no optimistic refill went ahead of a queued one"]
# Each negative control's FAILED lines, exactly (the others must stay ok).
HEAP_NEG_FAILS = {"budget_no_backout": {"bytes made never pass HEAP_MB (one CPU storms to half, then every CPU to the heap abort)"},
                  "budget_no_fifo": {"no optimistic refill went ahead of a queued one"}}
TLB_NEGS = ("off8", "trim_count", "trim_partial", "no_unpark")
TLB_NEGS2 = ("no_flush", "idle_no_exit", "no_check", "no_dgate", "flushed_max", "no_take_wake")
TLB_NEGS3 = ("no_tlb_bound",)
TLB_BOUND_NEG_LINES = ["tlb bound: CPU 1 runs one compute-bound thread: ok",
                       "tlb bound: tag not passed in 200 ms with no wake: ok",
                       "tlb bound: laggard wakes sent (want at least 1): ok",
                       "tlb bound: tag passed within 20 ms of the wake, ticks: FAILED", "tlb bound FAILED"]
TLB_LINE = (r"^tlb: tlb_seen offset ([0-9a-f]+), TLB_SEEN ([0-9a-f]+), trims in the run ([0-9a-f]+), trims ([0-9a-f]+), "
            r"pages ([0-9a-f]+), trimmed ([0-9a-f]+) \(mapped ([0-9a-f]+)\), free ([0-9a-f]+) \(mapped ([0-9a-f]+)\), "
            r"busy ([0-9a-f]+), held ([0-9a-f]+), trimmed reuses ([0-9a-f]+), made ([0-9a-f]+), live ([0-9a-f]+), "
            r"self-gates ([0-9a-f]+)$")  # DisplayUint64: hex


def heap_test_check(serial):
    lines = re.findall(r"^heap test: [^\n]*$", serial, re.M)
    results = [l for l in lines if l.endswith((": ok", ": FAILED"))]
    want = ["heap test: %s: ok" % c for c in HEAP_CHECKS + ([HEAP_TAKE_WAIT_CHECK] if HEAP_TAKE_WAIT else [])]
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    if not HEAP_NEG and panics:
        return False, lines + ["heap test: (qemu_smoke) a PANIC in a run with no negative control"] + panics[:2]
    if HEAP_NEG in HEAP_DIRTY_NEGS:
        m = [re.search(r", nonzero ([0-9a-f]+), dirty block ([0-9a-f]+), dirty run ([0-9a-f]+) \(", l)
             for l in lines if l.startswith("heap test: dirty check: ")]
        if panics:
            v = "NOT as required (a PANIC)"
        elif len(m) != 1 or m[0] is None:
            v = "NOT as required (no dirty check line)"
        else:
            nz, db, dr = (int(x, 16) for x in m[0].groups())
            ran = {"skip_zero_run": dr, "zero_first_page": db + dr}.get(HEAP_NEG, db)
            zf = "heap test: %s: FAILED" % HEAP_DIRTY_CHECKS[0] in results
            v = "VOID (the path never ran)" if ran == 0 else "failed as required" if nz > 0 and zf else "NOT as required"
        # The caller passes a negative control only when this returns False: so False only when it failed as required.
        return not v.startswith("failed as required"), lines + ["heap negative control %s: %s" % (HEAP_NEG, v)] + panics[:2]
    if HEAP_NEG == "take_store_not_cas":
        ends = tuple(": " + t for t in HEAP_NEG_MAY_PANIC_TEXT[HEAP_NEG])
        hit = all(p.endswith(ends) for p in panics) and \
            (bool(panics) or any("heap test: %s: FAILED" % c in results for c in HEAP_STORE_NEG_LINES))
        return not hit, lines + ["heap negative control %s: %s" % (HEAP_NEG, "failed as required" if hit else "NOT as required")] + panics[:2]
    if HEAP_RACE:
        if HEAP_NEG == "release_count_after_cas":
            # The caller wants False from a negative control: False only when it failed exactly its lines.
            exact = not panics and results == ["heap test: %s: %s" % (c, "FAILED" if c in HEAP_RACE_NEG_FAILS else "ok")
                                               for c in HEAP_RACE_CHECKS]
            return not exact, lines + ["heap negative control %s: %s" % (
                HEAP_NEG, "failed as required" if exact else "NOT as required")] + panics[:2]
        return not panics and results == ["heap test: %s: ok" % c for c in HEAP_RACE_CHECKS], lines + panics[:2]
    if HEAP_MAXRUN:
        return results == ["heap test: %s: ok" % c for c in HEAP_MAXRUN_CHECKS[HEAP_MAXRUN]], lines
    if HEAP_RELEASE and HEAP_NEG not in HEAP_NEG_PANIC:
        return results == ["heap test: %s: ok" % c for c in HEAP_RELEASE_CHECKS + (HEAP_DIRTY_CHECKS if HEAP_DIRTY_CHECK else [])], lines
    if HEAP_NEG in HEAP_NEG_PANIC:
        panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
        shape = len(panics) >= 1 and all(p.endswith(": " + HEAP_NEG_PANIC[HEAP_NEG]) for p in panics)
        return not shape, lines + ["heap negative control %s: %s" % (HEAP_NEG, "failed as required" if shape else "NOT as required")] + panics[:2]
    if HEAP_NEG in HEAP_NEG_FAILS:
        # The negative control must fail exactly its lines: the caller wants False, so return False only then.
        fails = {c for c in HEAP_CHECKS if "heap test: %s: FAILED" % c in results}
        exact = len(results) == len(want) and fails == HEAP_NEG_FAILS[HEAP_NEG] and \
            all(r == w for r, w, c in zip(results, want, HEAP_CHECKS) if c not in fails)
        return not exact, lines
    if HEAP_ROUNDS0:
        m = [re.search(r", contended ([0-9a-f]+),", l) for l in lines if l.startswith("heap test: budget ")]
        if len(m) != 1 or m[0] is None or int(m[0].group(1), 16) == 0:
            return False, lines + ["heap test: (qemu_smoke) --heap-rounds0: no budget line with contended > 0"]
    if HEAP_BUDGET_MIX:
        m = [re.search(r", mixed: raced ([0-9a-f]+),", l) for l in lines if l.startswith("heap test: budget ")]
        if len(m) != 1 or m[0] is None:
            return False, lines + ["heap test: (qemu_smoke) --heap-budget-mix: not exactly one budget line with mixed: raced"]
    if HEAP_RUN_STORM:
        # Exactly one budget line with its released count (a verdict); the count itself is evidence only (above).
        m = [re.search(r", released ([0-9a-f]+)$", l) for l in lines if l.startswith("heap test: budget ")]
        if len(m) != 1 or m[0] is None:
            return False, lines + ["heap test: (qemu_smoke) --heap-run-storm: not exactly one budget line with released"]
        lines = lines + ["heap test: (qemu_smoke) --heap-run-storm: released %s (evidence, not gated)" % m[0].group(1)]
        # The release race (the images whose Release waits): exactly one line with every round run (64 at smp >= 2,
        # 0 of 0 at smp 1); its counts of CPU 1's runs are evidence only. The other images print no such line.
        race = re.findall(r"^heap test: release race rounds ([0-9a-f]+) of ([0-9a-f]+), CPU 1's runs [0-9a-f]+, "
                          r"of them the group just given back [0-9a-f]+, zero takes [0-9a-f]+$", serial, re.M)
        rounds = "%x" % (64 if X64_CPUS >= 2 else 0)
        if race != ([(rounds, rounds)] if HEAP_RELEASE_WAIT else []):
            return False, lines + ["heap test: (qemu_smoke) --heap-run-storm: the release race line is not as required"]
    return results == want, lines


def panic_row_check(serial, setup_re, text, results, end_re):
    """(exact, panics) for a row whose declared end is a PANIC: exact iff setup_re matches a line, there is at least one
    PANIC and every one ends in text, no result line FAILED, and end_re (the self-test's end line) matches no line."""
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    exact = re.search(setup_re, serial, re.M) is not None and bool(panics) and \
        all(p.endswith(": " + text) for p in panics) and not any(r.endswith(": FAILED") for r in results) and \
        re.search(end_re, serial, re.M) is None
    return exact, panics


def los_test_check(serial):
    """(passed, lines): passed is what a row without a NEG wants; with a NEG, True unless it failed exactly as
    declared (so the caller's `!= bool(LOS_NEG)` turns a NEG that did not fire into a FAIL)."""
    lines = re.findall(r"^los self-test[^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    results = [l for l in lines if l.endswith((": ok", ": FAILED"))]
    begun = any(re.fullmatch(r"los self-test: begin \(classes [0-9a-f]+\)", l) for l in lines)
    void = not begun or any("los self-test: %s: FAILED" % c in results for c in LOS_PRECOND
                            if c not in LOS_NEG_FAILS.get(LOS_NEG, ()))  # a NEG's declared lines are its WANT
    if void:
        return bool(LOS_NEG), lines + ["los self-test: VOID (no begin line, or a precondition line FAILED)"] + panics[:2]
    if LOS_NEG in LOS_NEG_PANIC:
        exact, _ = panic_row_check(serial, r"^los self-test: begin \(classes [0-9a-f]+\)$", LOS_NEG_PANIC[LOS_NEG], results,
                                   r"^los self-test ok$")
        return not exact, lines + ["los negative control %s: %s" % (LOS_NEG, "failed as required" if exact else "NOT as required")] + panics[:2]
    fails = LOS_NEG_FAILS.get(LOS_NEG, set())
    want = ["los self-test: %s: %s" % (c, "FAILED" if c in fails else "ok") for c in LOS_CHECKS]
    end = "los self-test FAILED" if fails else "los self-test ok"
    exact = not panics and results == want and lines[-1:] == [end]
    if LOS_NEG:
        return not exact, lines + ["los negative control %s: %s" % (LOS_NEG, "failed as required" if exact else "NOT as required")] + panics[:2]
    return exact, lines + panics[:2]


def los_alloc_check(serial):
    """(ok, lines) for --los-alloc / --los-park / --los-park-neg (LOS_ALLOC's comment)."""
    if LOS_PARK_NEG:
        exact, panics = panic_row_check(serial, r"^los frames: promise ", LOS_PARK_NEG_PANIC[LOS_PARK_NEG], [],
                                        r"^scc_rt_exit_process")
        return exact, ["los park negative control %s: %s" % (LOS_PARK_NEG, "failed as required" if exact
                                                             else "NOT as required")] + panics[:2]
    los = re.findall(r"^los: allocs ([0-9a-f]+), releases ([0-9a-f]+), worst per-CPU stall [0-9a-f]+ ticks "
                     r"\(class [0-9a-f]+, cpu [0-9a-f]+\), budget charged [0-9a-f]+, credited [0-9a-f]+$", serial, re.M)
    wait = [m[:2] for m in re.findall(LOS_WAIT_LINE, serial, re.M)]
    lines = re.findall(r"^los(?: wait)?: [^\n]*$", serial, re.M)
    if len(los) != 1 or len(wait) != 1:
        return False, lines + ["los alloc: the report lines are not there exactly once"]
    a, r = (int(x, 16) for x in los[0])
    w, k = (int(x, 16) for x in wait[0])
    if LOS_PARK and w == 0:
        return False, lines + ["los park: VOID (no allocation waited)"]
    ok = (LOS_ALLOC is None or a == LOS_ALLOC) and (r == a - 1 and a >= 2 and w == k if LOS_PARK else r == 0)
    return ok, lines + ["los alloc: allocs %x, releases %x, waits %x, wakes %x: %s" % (a, r, w, k, "ok" if ok else "WRONG")]


def dom_pub_panic_text():
    """The declared PANIC text of a domain publication row whose end is a PANIC, else None."""
    if DOM_PUB_NEG == "t2_short":
        return DOM_PUB_T2_PANIC
    if DOM_PUB_TEST and DOM_PUB_NEG is None and MARKER_DOM_NEG == 3:
        return DOM_PUB_ZERO_PANIC
    return None


# --stackb-test [--stackb-mode 2|3] [--stackb-neg NAME] (with --dom-pub-test): the tier-2 charge words' rows,
# STACKB_TEST=1|2|3 [STACKB_NEG=NAME] (build.sh; stub/dom_pub_selftest_x64.cc, StackbRows; -stackbtest, -stackbtest2,
# -stackbtest3, -stackbnegN). Mode 1 (SB): the "stackb test: <row>: ...: ok" lines exactly in STACKB_ROWS' order, then
# "stackb test: done, failures N" counting the FAILED ones. Mode 2 (SBM, Form B's move rows):
# one image booted twice, --smp 4 (STACKB_SBM_ROWS[4]) and --smp 2 with the laggard (STACKB_SBM_ROWS[2]), each
# boot its rows in order and its own done line. Mode 3 (SBS, --smp 2): X-stop, no row lines; the stack line's `move
# waits stopped 1` and `; the last mover's CPU 1 acked at 5`, no "did not ack", 0 PANIC (its x64: PASS is the
# boot's). A negative control must FAIL exactly its rows (STACKB_NEG_ROWS), or end in its PANIC (STACKB_NEG_PANIC,
# judged alone, as the boot never reaches the unit's end). VOID (exit 3, never a PASS): a flush-wait row (xbig,
# xdrain, xstop) whose `stackb test info: <row>: unflushed seen N` is missing or N = 0 (no laggard was seen); xtrial
# whose `stackb test info: xtrial: rc before N` is missing or N != 0; conservation when no move ran (the stack line's
# `moves 0`); a row that starts from an empty free ring (STACKB_RING_ROWS) without its `stackb test info: <row>: free
# ring empty: yes` (in a boot that ends in its control's PANIC, only for the rows that printed a line before it); SBS
# unless the stack line shows `; flush-ended waits 0` and no `stackb test info: xstop: wait ended by flush` (a flush on
# CPU 0's path: X-stop's precondition not met); move_nostop (X-stopn) when that line is present.
# move_claimed FAILs xclaim alone, or ends in any PANIC (judged alone). The move counters sit in the stack report
# line's tail after `drained pages N`.
# --stackb-hold (with --stackb-mode 2 --smp 2; STACKB_HOLD=1, -sbhold): X-drain's laggard holds CPU 1 masked from
# before the drain to the take's flush wait; the boot must print `stackb test info: xdrain: held CPU 1 unflushed for
# the drain's tag: yes` (else VOID). Under drained_nowait that line, printed before the take, stands in for xdrain's
# `unflushed seen` (which only a flush wait counts). `stackb test info: xdrain: hold broken by a round or call N`
# with N != 0 is VOID (the hold ended early).
STACKB_HOLD = False
STACKB_TEST = False
STACKB_MODE = 1
STACKB_NEG = None
STACKB_VOID = False
STACKB_NEG_N = {"no_free_drain": 1, "no_drain": 2, "move_claimed": 3, "move_ring_only": 4, "drained_nowait": 5,
                "no_move": 6, "trial_brakes": 7, "move_nostop": 8, "ring_scan": 9}  # build.sh STACKB_NEG
STACKB_NEG_MODE = {"no_free_drain": 1, "no_drain": 1, "move_claimed": 2, "move_ring_only": 2, "drained_nowait": 2,
                   "no_move": 2, "trial_brakes": 2, "move_nostop": 3, "ring_scan": 1}
STACKB_NEG_SMP = {"move_claimed": 4, "move_ring_only": 2, "drained_nowait": 2, "no_move": 4, "trial_brakes": 4,
                  "move_nostop": 2}  # the boot whose rows the control breaks
STACKB_ROWS = ["release", "reuse", "foreign_moved", "refused", "commitfail", "drain", "free", "trim", "grow",
               "stack_take", "spawnstack", "freebusy", "freestop", "idx"]
STACKB_SBM_ROWS = {4: ["xchurn", "xreq", "xtrial", "xzero", "xclaim", "conservation"], 2: ["xbig", "xrecl", "xdrain"]}
STACKB_FLUSH_ROWS = ("xbig", "xdrain", "xstop")
# The rows whose setup starts from an empty free ring (setup 1): each prints `stackb test info:
# <row>: free ring empty: yes` once the trimmer has emptied it (no deadline; --wait bounds the boot).
STACKB_RING_ROWS = ("refused", "commitfail", "drain", "free", "xtrial", "xzero", "xclaim", "xbig", "xrecl", "xdrain",
                    "xstop")
STACKB_FLUSH_ENDED = r"; flush-ended waits ([0-9a-f]+)"
STACKB_NEG_ROWS = {"no_free_drain": {"free", "freebusy", "freestop", "idx"},
                   "no_drain": {"drain", "grow", "stack_take", "spawnstack", "freestop"},
                   "move_claimed": {"xclaim"}, "move_ring_only": {"xrecl"}, "no_move": {"xchurn"},
                   "trial_brakes": {"xtrial"}, "ring_scan": {"idx"}}
STACKB_NEG_PANIC = {"drained_nowait": "stack: a drained top used before its flush",
                    "move_nostop": "smp: a CPU did not ack the unit's stop"}
STACKB_MOVE_TAIL = (r", moves ([0-9a-f]+), moved bytes ([0-9a-f]+), move unmapped pages ([0-9a-f]+), drained takes "
                    r"([0-9a-f]+), move waits ([0-9a-f]+), move waits stopped ([0-9a-f]+), trial refusals ([0-9a-f]+)")
STACKB_TICKS_TAIL = r"; move ticks max ([0-9a-f]+) mean ([0-9a-f]+)"


def stackb_info(serial, row, what):
    """The hex N of `stackb test info: <row>: <what> N`, or None when the line is missing."""
    m = re.search(r"^stackb test info: %s: %s ([0-9a-f]+)$" % (row, re.escape(what)), serial, re.M)
    return int(m.group(1), 16) if m else None


def stackb_test_check(serial):
    """The tier-2 charge words' rows (--stackb-test): (state, lines), state "ok" (as required, for a negative control
    too), "FAILED" or "VOID"."""
    lines = re.findall(r"^stackb test[^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    stack = re.findall(r"^stack[^\n]*, drained pages [^\n]*$", serial, re.M)  # the stack report line, its tail
    tail = [m for m in (re.search(STACKB_MOVE_TAIL, l) for l in stack) if m]
    extra = []
    if STACKB_MODE == 1:
        rows = STACKB_ROWS
    elif STACKB_MODE == 2:
        rows = STACKB_SBM_ROWS[X64_CPUS]
    else:
        rows = []
    void = []
    held = re.search(r"^stackb test info: xdrain: held CPU 1 unflushed for the drain's tag: yes$", serial, re.M)
    if STACKB_HOLD and "xdrain" in rows and not held:
        void.append("xdrain: `held CPU 1 unflushed for the drain's tag: yes` missing (the hold not shown)")
    broken = stackb_info(serial, "xdrain", "hold broken by a round or call")
    if STACKB_HOLD and broken:
        void.append("xdrain: hold broken by a round or call %x (another round or call reached CPU 1)" % broken)
    for r in rows + (["xstop"] if STACKB_MODE == 3 else []):
        if r == "xdrain" and STACKB_HOLD and STACKB_NEG == "drained_nowait":
            continue  # no flush wait to count it: the held line above is the guard
        if r in STACKB_FLUSH_ROWS:
            n = stackb_info(serial, r, "unflushed seen")
            if n is None or n < 1:
                void.append("%s: unflushed seen %s (want at least 1: no laggard)" % (r, "missing" if n is None else "0"))
    if "xtrial" in rows:
        n = stackb_info(serial, "xtrial", "rc before")
        if n != 0:
            void.append("xtrial: rc before %s (want 0)" % ("missing" if n is None else "%x" % n))
    if "conservation" in rows and STACKB_NEG != "no_move" and not any(int(m.group(1), 16) >= 1 for m in tail):
        void.append("conservation: no move ran (the stack line's moves 0, or no move counters)")
    ends_in_panic = STACKB_NEG in STACKB_NEG_PANIC or (STACKB_NEG == "move_claimed" and bool(panics))
    ring_void = []
    for r in rows + (["xstop"] if STACKB_MODE == 3 else []):
        if r not in STACKB_RING_ROWS:
            continue
        if ends_in_panic and not any(l.startswith(("stackb test: %s: " % r, "stackb test info: %s: " % r)) for l in lines):
            continue  # the control's PANIC came before this row began
        if not re.search(r"^stackb test info: %s: free ring empty: yes$" % r, serial, re.M):
            ring_void.append("%s: `free ring empty: yes` missing (the row's empty-ring setup not shown)" % r)
    void += ring_void
    by_flush = re.search(r"^stackb test info: xstop: wait ended by flush$", serial, re.M) is not None
    if STACKB_MODE == 3 and not STACKB_NEG:
        fe = [int(m.group(1), 16) for m in (re.search(STACKB_FLUSH_ENDED, l) for l in stack) if m]
        if not fe or any(n != 0 for n in fe) or by_flush:
            void.append("xstop: flush-ended waits %s%s (want 0 and no such line: CPU 0 must not flush before the "
                        "unit's end)" % ("missing" if not fe else ",".join("%x" % n for n in fe),
                                         ", `wait ended by flush`" if by_flush else ""))
    if STACKB_NEG == "move_nostop" and by_flush:
        void.append("xstop: `wait ended by flush` (CPU 0 flushed: the stop test was not what ended the wait)")
    if STACKB_NEG in STACKB_NEG_PANIC:
        text = STACKB_NEG_PANIC[STACKB_NEG]
        exact = bool(panics) and all(p.endswith(": " + text) for p in panics) and \
            not any(l.endswith(": FAILED") for l in lines) and \
            not any(l.startswith("stackb test: done, ") for l in lines)
        if STACKB_NEG == "move_nostop":
            exact = exact and not any(re.search(r"move waits stopped [1-9a-f]", l) for l in stack)
        if void:
            return "VOID", lines + ["stackb test: VOID: " + v for v in void] + panics[:2]
        return ("ok" if exact else "FAILED"), lines + ["stackb negative control %s: %s" % (
            STACKB_NEG, "failed as required" if exact else "NOT as required (want every PANIC to end %r)" % text)] + panics[:2]
    if STACKB_NEG == "move_claimed" and panics:  # xclaim FAILED, or a PANIC (judged alone)
        if ring_void:
            return "VOID", lines + ["stackb test: VOID: " + v for v in ring_void] + panics[:2]
        exact = not any(l.startswith("stackb test: done, ") for l in lines)
        return ("ok" if exact else "FAILED"), lines + ["stackb negative control move_claimed: %s" % (
            "failed as required (PANIC)" if exact else "NOT as required (a PANIC after the done line)")] + panics[:2]
    fail = STACKB_NEG_ROWS.get(STACKB_NEG, set()) & set(rows)
    want = [(r, "FAILED" if r in fail else "ok") for r in rows]
    got = [(m.group(1), m.group(2)) for m in (re.match(r"^stackb test: ([a-z_]+): [^\n]*: (ok|FAILED)$", l) for l in lines) if m]
    if STACKB_MODE == 3:
        done_ok = not [l for l in lines if l.startswith("stackb test: done, ")]
        st = [m for m in tail if int(m.group(6), 16) == 1]
        acked = any(l.endswith("; the last mover's CPU 1 acked at 5") for l in stack)
        ok = (got == [] and done_ok and bool(st) and acked and not panics and "did not ack" not in serial)
        extra = [] if ok else ["(stackb SBS: wanted `move waits stopped 1` and `; the last mover's CPU 1 acked at 5` on the "
                               "stack line, no row lines, no \"did not ack\", 0 PANIC)"]
    else:
        done = "stackb test: done, failures %x" % len(fail)
        ok = got == want and [l for l in lines if l.startswith("stackb test: done, ")] == [done] and \
            (STACKB_MODE == 1 or not panics)
        if STACKB_MODE == 2 and not STACKB_NEG:
            ticks = any(re.search(STACKB_TICKS_TAIL, l) for l in stack)
            ok = ok and bool(tail) and ticks
            if not (tail and ticks):
                extra.append("(stackb SBM: the stack line's move counters or `; move ticks max N mean N` missing)")
        if not ok:
            extra.append("(stackb test: wanted %s, then %r)" % (", ".join("%s %s" % w for w in want), done))
    if STACKB_NEG == "ring_scan":  # the walk is what fails idx: it examined at least the other record's entries
        m = re.search(r"^stackb test info: idx: visits, other's free entries ([0-9a-f]+) ([0-9a-f]+)$", serial, re.M)
        if m is None or int(m.group(1), 16) < int(m.group(2), 16):
            ok = False
            extra.append("(stackb negative control ring_scan: idx visits %s, want at least the other's free entries)"
                         % ("missing" if m is None else m.group(1)))
    if void:
        return "VOID", lines + ["stackb test: VOID: " + v for v in void] + panics[:2]
    return ("ok" if ok else "FAILED"), lines + [m.group(0) for m in tail[:1]] + extra + panics[:2]


def ne_step_neg():
    """Whether the image is a script's negative one: rh with --marker-dom-neg 11 (no_dead_recolour), rc with
    --heal-neg-mark 13 (dead_stale_return), rk with --heal-neg-mark 14 (heal_no_record_edge)."""
    return ((NE_STEP == "rh" and MARKER_DOM_NEG == 11) or (NE_STEP == "rc" and HEAL_NEG_MARK == 13) or
            (NE_STEP == "rk" and HEAL_NEG_MARK == 14))


def ne_step_check(serial):
    """The name-edge step driver's lines (--ne-step): (state, lines), state "ok" (as required), "VOID" or "FAILED".
    VOID: a line ending "the row reads VOID" (the driver stopped its script: a timeout, a refused or raced frame, a
    missed step, an undrained scan). Otherwise one start line of the script and its gates 1 to N in order (N:
    NE_STEP_GATES), and then:
    - the script's own image: the done line, counting N gate calls;
    - a negative image (ne_step_neg): the copy's load at gate N at G's colour (good again at G + 3) with no heal call
      since gate N - 1 (VOID otherwise: the reverted path was not taken), and the closure check's PANIC at the term on
      a record it does not reach (its "not reached" line first), with no done line.
    rk (a handle copied from cell to cell; its gate lines add "record edges N"): T3's load of Z, between gates 3 and 4,
    must be a heal (heal calls at gate 4 above gate 3's; VOID otherwise: the window was not met). Then its own image
    also wants record edges at gate 4 above gate 3's, and its negative image (14) the same record edges at both, in
    place of the colour test, with the PANIC and no done line; there gates 1 to 4 suffice (the PANIC may come at
    G + 2's term, before release 4)."""
    lines = re.findall(r"^ne step: [^\n]*$", serial, re.M)
    if any(l.endswith("; the row reads VOID") for l in lines):
        return "VOID", lines
    n, h = NE_STEP_GATES[NE_STEP], "([0-9a-f]+)"
    starts = [m for m in (re.match(r"^ne step: start %s G %s, colours G %s G\+1 %s G\+2 %s$" % ((NE_STEP,) + (h,) * 4), l)
                          for l in lines) if m]
    rk = NE_STEP == "rk"
    gates = [m for m in (re.match(r"^ne step: gate %s gen %s name %s colour %s heal calls %s dead no write %s%s$" % (
        (h,) * 6 + (" record edges ([0-9a-f]+)" if rk else "",)), l) for l in lines) if m]
    done = [l for l in lines if l.startswith("ne step: done ")]
    # rk's negative image may PANIC at G + 2's term, after gate 4 and before release 4: gates 1 to 4 or 1 to 5.
    ns = (n - 1, n) if rk and ne_step_neg() else (n,)
    if len(starts) != 1 or [int(m.group(1), 16) for m in gates] not in [list(range(1, k + 1)) for k in ns]:
        return "FAILED", lines + ["(ne step: want one start line of %s and gates 1 to %s in order)" % (
            NE_STEP, " or ".join("%x" % k for k in ns))]
    if rk and int(gates[3].group(5), 16) <= int(gates[2].group(5), 16):
        return "VOID", lines + ["(ne step: T3's load of Z between gates 3 and 4 was no heal)"]
    edged = rk and int(gates[3].group(7), 16) > int(gates[2].group(7), 16)
    if not ne_step_neg():
        want = "ne step: done %s; gate calls %x, passes " % (NE_STEP, n)
        if len(done) == 1 and done[0].startswith(want) and re.match(r"^[0-9a-f]+, spurious returns [0-9a-f]+$",
                                                                    done[0][len(want):]) and (edged or not rk):
            return "ok", lines
        return "FAILED", lines + ["(ne step: want one line %r ...%s)" % (
            want, ", and record edges at gate 4 above gate 3's" if rk else "")]
    if rk:
        if edged:
            return "VOID", lines + ["(ne step: record edges moved between gates 3 and 4: the arm was not left out)"]
    else:
        load, prev = gates[n - 1], gates[n - 2]
        if load.group(4) != starts[0].group(2) or load.group(5) != prev.group(5):
            return "VOID", lines + ["(ne step: the load at gate %x is not at G's colour %s with no heal call)" % (
                n, starts[0].group(2))]
    panic = re.search(r"^closure: record [0-9a-f]+ \(root kind [a-z]+, generation [0-9a-f]+\) not reached\n"
                      r"(?:[^\n]*\n)*?\*\*\* \*\*\* \*\*\* PANIC \*\*\* \*\*\* \*\*\* \S*closure_check_x64\.cc:\d+: "
                      r"closure: a record the closure names is not reached at the term$", serial, re.M)
    if panic and not done:
        return "ok", lines + [panic.group(0).split("\n")[0], panic.group(0).split("\n")[-1]]
    return "FAILED", lines + ["(ne step: want the closure check's not-reached PANIC at the term, and no done line)"]


def dom_pub_test_check(serial):
    """The domain publication self-test's rows (--dom-pub-test): (ok, lines), ok meaning as required. Without a NEG: every row
    ok and the done line with 0 failures. With --dom-pub-neg: exactly the NEG's rows FAILED, every other ok, and the done line
    counting them. A PANIC row (dom_pub_panic_text): panic_row_check."""
    lines = re.findall(r"^dom pub test[^\n]*$", serial, re.M)
    text = dom_pub_panic_text()
    if text is not None:
        results = [l for l in lines if l.endswith((": ok", ": FAILED"))]
        exact, panics = panic_row_check(serial, r"^dom pub test: setup: [^\n]*: ok$", text, results,
                                        r"^dom pub test: done, failures ")
        return exact, lines + ["dom pub PANIC row: %s" % ("as required" if exact else "NOT as required")] + panics[:2]
    global DOM_PUB_VOID
    rows = {}
    for l in lines:
        m = re.match(r"^dom pub test: ([a-z_]+): [^\n]*: (ok|FAILED)$", l) or \
            re.match(r"^dom pub test: ([a-z_]+): (VOID), [^\n]*$", l)
        if m:
            rows[m.group(1)] = m.group(2)
    done = [l for l in lines if l.startswith("dom pub test: done, failures ")]
    if set(rows) != DOM_PUB_ROWS or len(done) != 1:
        return False, lines + ["(dom pub test: rows or done line missing)"]
    if DOM_PUB_NEG in DOM_PUB_NEG_VOID:
        want = DOM_PUB_NEG_VOID[DOM_PUB_NEG]
        return all(v == ("VOID" if k in want else "ok") for k, v in rows.items()) and \
            done[0] == "dom pub test: done, failures 0", lines
    voids = [k for k, v in rows.items() if v == "VOID"]
    if voids:  # a premise not sampled: no verdict on that row (a NEG's tooth included); the rest as required
        DOM_PUB_VOID = True
        want = DOM_PUB_NEG_ROWS[DOM_PUB_NEG] if DOM_PUB_NEG else set()
        rest_ok = all(v == ("FAILED" if k in want else "ok") for k, v in rows.items() if k not in voids) and \
            done[0] == "dom pub test: done, failures %x" % len([k for k in want if k not in voids])
        return rest_ok, lines + ["(dom pub test: VOID: %s)" % ", ".join(sorted(voids))]
    if not DOM_PUB_NEG:
        return all(v == "ok" for v in rows.values()) and done[0] == "dom pub test: done, failures 0", lines
    want = DOM_PUB_NEG_ROWS[DOM_PUB_NEG]
    return all(v == ("FAILED" if k in want else "ok") for k, v in rows.items()) and \
        done[0] == "dom pub test: done, failures %x" % len(want), lines

# --line-rec-test [--line-rec-neg NAME] (with --dom-pub-test and --smp 2 or more): the line slots' record word rows, LINE_REC_TEST=1
# [LINE_REC_NEG=NAME] (build.sh; stub/dom_pub_selftest_x64.cc; -linerectest, -linerecnegN): the "line rec test: <row>: ...: ok"
# lines exactly in LINE_REC_LINES' order (a VOID line, "line rec test: <row>: VOID, ...", counts as VOID, never ok), then "line rec
# test: done, failures N" counting the FAILED lines. A negative control must give exactly its LINE_REC_NEG_LINES results instead;
# one whose end is a PANIC (LINE_REC_NEG_PANIC: no_p2word, at the first Phase 2 after env's bind) is judged by panic_row_check
# alone: base ok, every PANIC ending in its text, no line FAILED and no done line.
LINE_REC_TEST = False
LINE_REC_NEG = None
LINE_REC_NEG_N = {"rec0": 1, "no_sweep": 2, "no_p2word": 3, "no_p2clear": 4}  # build.sh LINE_REC_NEG
LINE_REC_LINES = [("setup", "ok"), ("base", "ok"), ("env", "ok"), ("smp", "ok"), ("dead", "ok"), ("dead", "ok"), ("sweep", "ok"),
                  ("p2", "ok"), ("p2", "ok")]
LINE_REC_NEG_LINES = {
    "rec0": {2: "FAILED", 5: "FAILED"},  # the walk charges no record: env's and dead's generations are INEXACT
    "no_sweep": {4: "FAILED", 6: "FAILED", 7: "VOID", 8: "VOID"},  # the kills leave the word: p2's premise is not met
    "no_p2clear": {8: "FAILED"},  # Phase 2 never clears a dead record's word
}
LINE_REC_NEG_PANIC = {"no_p2word": "line: Phase 2: a slot's record word names a record not reached"}  # line_x64.cc LinePhase2Words
# --line-heal-test (with --line-rec-test and --closure-check): LINE_HEAL_TEST=1 (build.sh, -lineheal;
# stub/dom_pub_selftest_x64.cc LineHealRows), in place of the record word's rows: "line heal test: <row>: ...: ok" lines
# in LINE_HEAL_LINES' order for the image (the honest one; LINE_REC_NEG=no_sweep: setup, d_h1, d_h2; rec0: setup, d_h1),
# then "line heal test: done, failures 0". A VOID line ("line heal test: <row>: VOID, ...") makes the boot VOID (exit 3),
# never ok: d_h2's when no run met the dead record, bs2's when no unmade slot is left.
LINE_HEAL_TEST = False
LINE_HEAL_VOID = False
# --line-heal-chain-neg (with --line-heal-test): LINE_HEAL_CHAIN_NEG=1's image (build.sh, -lhchainneg): one setup
# chain link stored late, so the closure check must PANIC (cause F); read by the row from the serial, not judged here.
LINE_HEAL_CHAIN_NEG = False
LINE_HEAL_LINES = {None: ["boot", "setup", "d_h1", "d_h3", "bad_rec", "rec0", "bs1", "bs2"],
                   "no_sweep": ["boot", "setup", "d_h1", "d_h2"], "rec0": ["boot", "setup", "d_h1"]}
def line_heal_test_check(serial):
    """The line handler's heal rows (--line-heal-test): (state "ok", "VOID" or "FAILED", the lines)."""
    lines = re.findall(r"^line heal test[^\n]*$", serial, re.M)
    got = []
    for l in lines:
        m = re.match(r"^line heal test: ([a-z0-9_]+): (?:(VOID), [^\n]*|[^\n]*: (ok|FAILED))$", l)
        if m:
            got.append((m.group(1), m.group(2) or m.group(3)))
    want = LINE_HEAL_LINES.get(LINE_REC_NEG)
    if want is None:
        return "FAILED", lines + ["(line heal test: no rows for --line-rec-neg %s)" % LINE_REC_NEG]
    done = [l for l in lines if l.startswith("line heal test: done, ")]
    names_ok = [g[0] for g in got] == want and done == ["line heal test: done, failures 0"]
    if not names_ok or any(v == "FAILED" for _, v in got):
        return "FAILED", lines + ["(line heal test: wanted %s ok, then 'line heal test: done, failures 0')" % ", ".join(want)]
    return ("VOID" if any(v == "VOID" for _, v in got) else "ok"), lines


def line_rec_test_check(serial):
    """The line record word rows (--line-rec-test): (ok, lines), ok meaning as required, for a negative control too."""
    lines = re.findall(r"^line rec test[^\n]*$", serial, re.M)
    if LINE_REC_NEG in LINE_REC_NEG_PANIC:  # Phase 2 roots no word: its check's PANIC
        results = [l for l in lines if l.endswith((": ok", ": FAILED"))]
        exact, panics = panic_row_check(serial, r"^line rec test: base: [^\n]*: ok$", LINE_REC_NEG_PANIC[LINE_REC_NEG], results,
                                        r"^line rec test: done, failures ")
        return exact, lines + ["line rec PANIC row: %s" % ("as required" if exact else "NOT as required")] + panics[:2]
    want = list(LINE_REC_LINES)
    for k, v in LINE_REC_NEG_LINES.get(LINE_REC_NEG, {}).items():
        want[k] = (want[k][0], v)
    got = []
    for l in lines:
        m = re.match(r"^line rec test: ([a-z0-9]+): (?:(VOID), [^\n]*|[^\n]*: (ok|FAILED))$", l)
        if m:
            got.append((m.group(1), m.group(2) or m.group(3)))
    done = "line rec test: done, failures %x" % sum(1 for _, v in want if v == "FAILED")
    ok = got == want and [l for l in lines if l.startswith("line rec test: done, ")] == [done]
    return ok, lines + ([] if ok else ["(line rec test: wanted %s, then %r)" % (
        ", ".join("%s %s" % w for w in want), done)])


def stack_window_check(serial):
    """The stack window line against the pool line (STACK_WINDOW_LINE): (ok, line); no line at all is ok here."""
    sw = re.findall(STACK_WINDOW_LINE, serial, re.M)
    if not sw:
        return True, "stack window: no line (the boot stopped before it)"
    pool = re.findall(r"^stack pool: [0-9a-f]+ - [0-9a-f]+, windows ([0-9a-f]+),", serial, re.M)
    if len(sw) != 1 or len(pool) != 1:
        return False, "stack window: %d lines, %d pool lines (want 1 each): FAILED" % (len(sw), len(pool))
    w = int(pool[0], 16)
    lo, s, c = (int(x, 16) for x in sw[0])
    want_s = 1 if STACK_WINDOW_ONE else 255 - w
    want = (POOL_WINDOW_BASE + w * 2 ** 39, want_s, want_s * 2 ** 39 // (2 ** 26 + 2 ** 12))
    ok = (lo, s, c) == want
    return ok, "stack window: %x, entries %x, reservations %x (want %x, %x, %x from windows %x): %s" % (
        lo, s, c, want[0], want[1], want[2], w, "ok" if ok else "FAILED")


def stackw_check(serial):
    """The stack window's take rows (--stackw): (state, lines), state "ok" (as required, for the negative control
    too), "FAILED" or "VOID"."""
    lines = re.findall(r"^stackw [^\n]*$", serial, re.M)
    panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
    def one(rx):
        m = [re.match(rx, l) for l in lines]
        m = [x for x in m if x]
        return m[0] if len(m) == 1 else None
    take = one(STACKW_TAKE)
    start = one(r"^stackw start: made ([0-9a-f]+) ring ([0-9a-f]+)$")
    chold = one(r"^stackw C hold: L ([0-9a-f]+) head ([0-9a-f]+)$")
    gave = {w: one(r"^stackw info: %s given back ([0-9a-f]+)$" % w) for w in ("A", "C")}
    tags = {w: one(r"^stackw info: %s trims retired a tag: (yes|no)$" % w) for w in ("A", "C")}
    held = one(r"^stackw info: ring takes while CPU 1 held ([0-9a-f]+)$")
    placed = {w: one(r"^stackw info: %s placed: (yes|no)$" % w) for w in ("A", "B")}
    dbl_re = r"^stackw doubling: N ([0-9a-f]+) relocated ([0-9a-f]+) ticks ([0-9a-f]+)$"
    dbl = [tuple(int(g, 16) for g in m.groups()) for m in (re.match(dbl_re, l) for l in lines) if m]
    span = {int(m.group(1), 16): int(m.group(2), 16) for m in
            (re.match(r"^stackw info: doubling N ([0-9a-f]+) ring span ([0-9a-f]+)$", l) for l in lines) if m}
    holds = [l for l in lines if l.startswith("stackw hold ")]
    extra, void = [], []
    if panics:
        return "FAILED", lines + panics + ["stackw: a PANIC (NOT MET ahead of every VOID clause)"]
    if (None in (take, start, chold, held) or None in gave.values() or None in tags.values() or None in placed.values()
            or len(holds) != 4):
        void.append("a line missing or repeated (start, placed, C hold, given back, trims, ring takes, take, 4 holds)")
    else:
        if int(start.group(1), 16) >= 0x1f0:
            void.append("made at the start >= 1f0")
        void += ["%s trims retired no tag" % w for w in ("A", "C") if tags[w].group(1) != "yes"]
        if int(held.group(1), 16) != 0:
            void.append("a ring take while CPU 1 was held")
        for n, w in ((0x200, "A"), (0x1000, "C")):
            if span.get(n) != int(gave[w].group(1), 16):
                void.append("ring span at the %x doubling is not %s's given-back count" % (n, w))
        void += ["not ok: " + l for l in holds if not l.endswith(": ok")]
    if void:
        return "VOID", lines + ["stackw: VOID: " + v for v in void]
    r = {n: rr for n, rr, _ in dbl}
    l_held = int(chold.group(1), 16)
    checks = [("the doublings are N = " + ", ".join("%x" % n for n in STACKW_DOUBLINGS),
               [d[0] for d in dbl] == STACKW_DOUBLINGS),
              ("the 200 doubling relocated 10", r.get(0x200) == 0x10),
              ("the 1000 doubling relocated L = %x" % l_held, r.get(0x1000) == l_held)]
    extra = ["stackw: %s: %s" % (n, "ok" if c else "FAILED") for n, c in checks]
    take_ok = take.group(8) == "ok"
    if STACKW_NEG:
        # The bite: the ring's set differs (unknown or missing entries), both placements made, every take good, all
        # 0x2001 made; a FAILED take line for any other reason is not the control's.
        bad, made, unknown, missing = (int(take.group(i), 16) for i in (2, 1, 6, 7))
        both = all(placed[w].group(1) == "yes" for w in ("A", "B"))
        ok = not take_ok and both and bad == 0 and made == 0x2001 and (unknown != 0 or missing != 0)
        extra.append("stackw: negative control %s: the take line %s"
                     % (STACKW_NEG, "FAILED on the ring's set as required" if ok else "NOT FAILED on the ring's set"))
    else:
        ok = take_ok and all(c for _, c in checks)
    return "ok" if ok else "FAILED", lines + extra


def dom_free_test_check(serial):
    """The record free self-test's rows (--dom-free-test): (ok, lines), ok meaning as required. Without a NEG: every
    row ok, the done line with 0 failures and one free line. With --dom-free-neg: every row the NEG names FAILED."""
    lines = re.findall(r"^dom free test[^\n]*$", serial, re.M)
    free = re.findall(DOM_FREE_LINE, serial, re.M)
    lines = lines + free
    veto = re.findall(DOM_FREE_VETO_LINE, serial, re.M)
    if DOM_FREE_NEG == "free_reached":
        hits = re.findall(r"^dom free veto: a word names [^\n]*$", serial, re.M)
        panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
        done = [l for l in lines if l.startswith("dom free test: done, failures ")]
        ok = bool(hits) and not done and bool(panics) and all(p.endswith(DOM_FREE_VETO_PANIC) for p in panics)
        return ok, lines + hits[:2] + panics[:2] + [
            "dom free negative control %s: %s" % (DOM_FREE_NEG, "as required" if ok else "NOT as required")]
    if DOM_FREE_VETO:
        lines = lines + ["dom free veto: scans %s, words read %s%s" % v for v in veto]
        if len(veto) != 1 or int(veto[0][0], 16) == 0:
            return False, lines + ["(dom free veto: no line, or no scan)"]
    rows = {}
    for l in lines:
        m = re.match(r"^dom free test: ([a-z ]+): [^\n]*: (ok|FAILED)$", l)
        if m:
            rows[m.group(1)] = "FAILED" if rows.get(m.group(1)) == "FAILED" else m.group(2)
    done = [l for l in lines if l.startswith("dom free test: done, failures ")]
    if set(rows) != DOM_FREE_ROWS or len(done) != 1 or len(free) != 1:
        return False, lines + ["(dom free test: rows, done line or free line missing)"]
    if not DOM_FREE_NEG:
        return all(v == "ok" for v in rows.values()) and done[0] == "dom free test: done, failures 0", lines
    want = DOM_FREE_NEG_ROWS[DOM_FREE_NEG]
    other = sorted(k for k, v in rows.items() if v == "FAILED" and k not in want)
    ok = all(rows[k] == "FAILED" for k in want)
    return ok, lines + ["(other rows FAILED, reported: %s)" % other,
                        "dom free negative control %s: %s" % (DOM_FREE_NEG, "as required" if ok else "NOT as required")]


def dom_ret_test_check(serial):
    """The carve return self-test's rows (--dom-ret-test): (ok, lines), ok meaning as required. Without a NEG: every row ok,
    the done line with 0 failures, and one carve line with returned charged 0. With --dom-ret-neg: every row the NEG names
    FAILED (no_reserved_check: its invariant line FAILED, then the walk's PANIC and no done line)."""
    lines = re.findall(r"^dom ret test[^\n]*$", serial, re.M)
    carve = re.findall(r"^domains: carves returned [0-9a-f]+, bytes 0x[0-9a-f]+, walks [0-9a-f]+, pages read [0-9a-f]+, returned charged ([0-9a-f]+)$", serial, re.M)
    lines = lines + ["(carve lines: %s)" % carve]
    rows = {}
    for l in lines:
        m = re.match(r"^dom ret test: ([a-z ]+): [^\n]*: (ok|FAILED)$", l)
        if m:
            rows[m.group(1)] = "FAILED" if rows.get(m.group(1)) == "FAILED" else m.group(2)
    done = [l for l in lines if l.startswith("dom ret test: done, failures ")]
    if DOM_RET_NEG == "no_reserved_check":
        panics = re.findall(r"PANIC \*\*\* \*\*\* \*\*\* [^\n]*", serial)
        ok = rows.get("invariant") == "FAILED" and not done and bool(panics) and all(p.endswith(DOM_RET_PANIC) for p in panics)
        return ok, lines + panics[:2] + ["dom ret negative control %s: %s" % (DOM_RET_NEG, "as required" if ok else "NOT as required")]
    if set(rows) != DOM_RET_ROWS or len(done) != 1:
        return False, lines + ["(dom ret test: rows or done line missing)"]
    if not DOM_RET_NEG:
        return all(v == "ok" for v in rows.values()) and done[0] == "dom ret test: done, failures 0" and carve == ["0"], lines
    want = DOM_RET_NEG_ROWS[DOM_RET_NEG]
    other = sorted(k for k, v in rows.items() if v == "FAILED" and k not in want)
    ok = all(rows[k] == "FAILED" for k in want)
    return ok, lines + ["(other rows FAILED, reported: %s)" % other,
                        "dom ret negative control %s: %s" % (DOM_RET_NEG, "as required" if ok else "NOT as required")]


def tlb_test_check(serial):
    if TLB_TEST in (2, 3):
        what = "tlb probe" if TLB_TEST == 2 else "tlb bound"
        lines = re.findall(r"^" + what + r"[^\n]*$", serial, re.M)
        bad = [l for l in lines if l.endswith(": FAILED")]
        ok = bool(lines) and not bad and lines[-1] == what + " ok"
        if TLB_TEST == 3 and TLB_NEG and not ok and [re.sub(r" [0-9a-f]+: (ok|FAILED)$", r": \1", l) for l in lines] != TLB_BOUND_NEG_LINES:
            # The negative control counts only when it fails at the bound, every earlier line ok.
            return True, lines + ["tlb bound: the negative control did not fail at the bound alone"]
        return ok, lines
    # The trim drill (TLB_SELFTEST=1, tlb_selftest_x64.cc): each thread spawned ok, and every "wait X" line followed by
    # its "X ok" line (a boot that stops inside a wait names it here).
    drill = re.findall(r"^tlb drill: [^\n]*$", serial, re.M)
    waits = [l[len("tlb drill: wait "):] for l in drill if l.startswith("tlb drill: wait ")]
    ended = {l[len("tlb drill: "):-len(" ok")] for l in drill if l.endswith(" ok") and not l.endswith(": ok")}
    spawns = [l for l in drill if l.endswith((": ok", ": FAILED"))]
    unended = [w for w in waits if w not in ended]
    drill_ok = len(spawns) == 2 and all(l.endswith(": ok") for l in spawns) and not unended
    drill_lines = drill + ["tlb drill: (qemu_smoke) stopped inside the wait: " + w for w in unended]
    m = re.search(TLB_LINE, serial, re.M)
    if m is None:
        return False, drill_lines + ["tlb: no tlb line"]
    (off, asm, run_trims, trims, pages, trimmed, tmapped, free, fmapped, busy, held, reuses, made,
     live, self_gates) = (int(g, 16) for g in m.groups())
    checks = [("offset equals the assembler's", off == asm), ("a trim in the run", run_trims >= 1),
              ("pages trimmed", pages >= trims >= 1), ("a trimmed reuse", reuses >= 1),
              ("no trimmed page mapped", tmapped == 0),
              # The state is taken while the trimmer may be inside a pass (busy 1): its reservation and those after
              # it stay free, and one page may be unmapped but not yet taken off the held count.
              ("no free one left (unless the trimmer was stopped in a pass)", busy == 1 or (free == 0 and fmapped == 0)),
              ("nothing live", live == 0 and busy in (0, 1)),
              ("held = the free ones' mapped pages", fmapped <= held <= fmapped + busy)]
    checks.append(("the drill ran to its end", drill_ok))
    return all(ok for _, ok in checks), drill_lines + [m.group(0)] + ["tlb: %s: %s" % (n, "ok" if ok else "FAILED")
                                                                       for n, ok in checks]


# --rseq-test [--rseq-neg NAME] [--tcg-insn-tb]: the restartable sequences' self-test (RSEQ_SELFTEST=1, build.sh;
# stub/rseq_selftest_x64.h), 3 CPUs or more: its lines "rseq: selftest: ...: ok" or FAILED, then "rseq: selftest done,
# failures N". --tcg-insn-tb runs QEMU with one instruction per translation block, so that an interrupt can land inside
# a window (TCG takes interrupts only between blocks): with it, PASS needs every check ok (RSEQ_TEST_CHECKS of them).
# With --lvb-raw-test instead (a raw test unit, scc --inline-alloc): the same venue, so an interrupt can land inside a
# compiled allocation block (kind 1); the flag only sets QEMU's accel, and the rows read RseqReport's kind-1 count.
# Without it (the venue control, tb_ctl) the windows are never interrupted inside: PASS needs every check ok but
# (a) and (d') (no rewind to log), and the rewinds are printed. A negative control (RSEQ_NEG=NAME image) must FAIL the
# checks RSEQ_NEGS names, and pass those RSEQ_NEG_KEEP names (late: the rewind still precedes the preemption check).
RSEQ_TEST = False
RSEQ_NEG = None
TCG_INSN_TB = False
# --rseq-storm (with --rseq-test): the RSEQ_STORM=1 image's storm and mechanism rows in place of st_a; --rseq-mech:
# the RSEQ_STORM=2 image's mechanism rows only. Any number of checks, the negative controls' wanted FAILs in
# RSEQ_STORM_NEGS. --icount: QEMU's deterministic clock (-accel tcg,thread=single
# and -icount shift=0,sleep=off: one instruction is one nanosecond), RSEQ_SELFTEST images only.
RSEQ_STORM = 0
ICOUNT = False
# --rseq-board (with --rseq-storm): the RSEQ_BOARD=1 image's summary page (rseq_selftest_x64.cc BoardPage): its header,
# the (h) and mechanism verdict lines and the final line naming both. QEMU's numbers are not board time, so (h) is
# printed, not judged; the mechanism verdict must be PASS (FAIL for a negative control), or FAIL only through storm
# rows' (g) checks, which QEMU's timing fails by venue (the storm rows' known TCG result). That acceptance exists only
# here, in the QEMU harness: the image's page always counts (g) in its mechanism verdict, so a board readout never
# gets it.
RSEQ_BOARD = False
# --rseq-kwin-clamp (with --dom-alloc-audit): RSEQ_KWIN_CLAMP=1's image (-kwclamp, build.sh): lim := cur at every
# interrupt entry in the allocation routine's window, so the hazard happens at every hit (Q-POS/Q-NEG).
RSEQ_KWIN_CLAMP = False
# storm_g: A stops committing halfway in the table rows, so (g) must fail on a fix row whose base row grows and on
# pend_d3 (its pass condition waived: QEMU's storm rows take no pass). storm_late: A starts committing halfway, so
# (g) must fail on a fix row, and on pend_d3 unless the run prints it not exercised (RSEQ_STORM_NEGS_IF_EXERCISED).
RSEQ_STORM_NEGS = {"no_fallback": ("mech d0 ",), "fb_no_restore": ("end (i) ",),
                   "fb_timer_32": ("end (j) ",), "storm_g": ("storm fix_p", "storm pend_d3 (g) "),
                   "storm_late": ("storm fix_p", "storm pend_d3 (g) ")}
RSEQ_STORM_NEGS_IF_EXERCISED = {"storm_late": {"storm pend_d3 (g) ": "rseq: storm pend_d3: (g) not exercised"}}
RSEQ_TEST_CHECKS = 21
RSEQ_NEGS = {"no_rewind": ("st_a (b)", "st_a (c)"), "restart_at_start": ("st_a (b)",), "late": ("st_a (c)",),
             "commit_incl": ("int Y",)}
RSEQ_NEG_KEEP = {"late": ("st_a (b)",)}
# Not self-test values (build.sh, RSEQ_SELFTEST=0): the unit runs with the allocation routine's window
# (no_kernel_window; DOM_ALLOC_AUDIT's over-bumps NEG) or the allocation blocks (no_kind1) counted, not moved;
# drive_drop_restart (with --drive): the drive drops a stop at an allocation block's start (thread_x64.cc).
RSEQ_UNIT_NEGS = ("no_kernel_window", "no_kind1", "drive_drop_restart")
# RseqReport's line (runtime_x64.cc): optional in the end's expected tail; the rows that judge its counts read it.
RSEQ_REPORT_LINE = (r"rseq: kernel window ([0-9a-f]+); kind-1 ([0-9a-f]+); table rewinds ([0-9a-f]+); "
                    r"passes ([0-9a-f]+), overruns ([0-9a-f]+)(?:; interrupt entries ([0-9a-f]+) in ([0-9a-f]+) "
                    r"(?:us|ticks); in-flight bumps ([0-9a-f]+))? \(hex\)")
RSEQ_REPORT_TAIL = r"(?:\s+" + RSEQ_REPORT_LINE + r")?"
RSEQ_TB_CTL_FAILS = ("st_a (a)", "(d')")


def rseq_board_check(serial, ok, lines):
    """The board page's lines, after the rows' own: (ok, the lines)."""
    page = re.search(r"^KRAKEN RS-0 BOARD SUMMARY  \(control: (\S+)\)$(.*?)^RS-0 BOARD: mechanism (PASS|FAIL), \(h\) (PASS|FAIL)$",
                     serial, re.M | re.S)
    if not page:
        return False, lines + ["rseq: board page: MISSING"]
    mech = re.search(r"^mechanism: (PASS|FAIL) \(failures (\d+);", page.group(2), re.M)
    h = re.search(r"^\(h\): (PASS|FAIL)$", page.group(2), re.M)
    rows = re.findall(r"^(?:base|fix)_p\d{4} |^pend_d(?:3|12) ", page.group(2), re.M)
    mechs = re.findall(r"^mech d(?:0|3|6|12) ", page.group(2), re.M)
    failed = re.findall(r"^rseq: selftest: (.*): FAILED$", serial, re.M)
    venue = [f for f in failed if re.match(r"storm \S+ \(g\) ", f)]
    want_mech = "FAIL" if RSEQ_NEG else "PASS"
    shape = (page.group(1) == (RSEQ_NEG or "none") and bool(mech) and bool(h) and mech.group(1) == page.group(3) and
             h.group(1) == page.group(4) and len(rows) == 10 and len(mechs) == 4 and
             mech is not None and int(mech.group(2)) == len(failed))
    verdict = page.group(3) == want_mech or (not RSEQ_NEG and failed and len(venue) == len(failed))
    good = shape and bool(verdict)
    # The venue's (g) FAILs are the rows' own checks; the page decides here.
    return ok and good, lines + ["rseq: board page: %s (mechanism %s, wanted %s%s; (h) %s, QEMU: not judged; %d rows, %d mech)" %
                          ("ok" if good else "FAILED", page.group(3), want_mech,
                           "; QEMU venue: (g) storm FAIL accepted: " + ", ".join(v.split(" (g)")[0] for v in venue)
                           if page.group(3) == "FAIL" and not RSEQ_NEG and venue and len(venue) == len(failed) else "",
                           page.group(4), len(rows), len(mechs))]


def rseq_test_check(serial):
    """The RSEQ_SELFTEST image's lines: (ok, the lines)."""
    lines = re.findall(r"^rseq: (?:selftest|storm)[^\n]*$", serial, re.M)
    checks = [l for l in lines if l.endswith((": ok", ": FAILED"))]
    failed = [l[len("rseq: selftest: "):] for l in checks if l.endswith(": FAILED")]
    passed = [l[len("rseq: selftest: "):] for l in checks if l.endswith(": ok")]
    head = "rseq: selftest: negative control " + (RSEQ_NEG or "none")
    done = bool(re.search(r"^rseq: selftest done, failures [0-9a-f]+$", serial, re.M))
    ok = head in lines and done and (RSEQ_STORM or len(checks) == RSEQ_TEST_CHECKS)
    if RSEQ_BOARD:
        ok, lines = rseq_board_check(serial, ok, lines)
        if not RSEQ_NEG:
            return ok, lines  # the page's verdict, with QEMU's storm (g) venue rule, stands for the run
    if RSEQ_NEG and RSEQ_STORM:
        want = [w for w in RSEQ_STORM_NEGS[RSEQ_NEG] if not any(f.startswith(w) for f in failed) and
                not RSEQ_STORM_NEGS_IF_EXERCISED.get(RSEQ_NEG, {}).get(w, "\0") in serial]
        ok = ok and not want
        lines = lines + ["rseq: negative control %s: wanted FAILED %s: %s" %
                         (RSEQ_NEG, ", ".join(RSEQ_STORM_NEGS[RSEQ_NEG]), "all" if not want else "MISSING " + ", ".join(want))]
    elif RSEQ_NEG:
        want = [w for w in RSEQ_NEGS[RSEQ_NEG] if not any(f.startswith(w + ":") for f in failed)]
        keep = [k for k in RSEQ_NEG_KEEP.get(RSEQ_NEG, ()) if not any(p.startswith(k + ":") for p in passed)]
        ok = ok and not want and not keep
        lines = lines + ["rseq: negative control %s: wanted FAILED %s: %s" %
                         (RSEQ_NEG, ", ".join(RSEQ_NEGS[RSEQ_NEG]), "all" if not want else "MISSING " + ", ".join(want))]
        if RSEQ_NEG in RSEQ_NEG_KEEP:
            lines.append("rseq: negative control %s: wanted ok %s: %s" %
                         (RSEQ_NEG, ", ".join(RSEQ_NEG_KEEP[RSEQ_NEG]), "all" if not keep else "FAILED " + ", ".join(keep)))
    elif TCG_INSN_TB:
        ok = ok and not failed
    else:
        extra = [f for f in failed if not f.startswith(tuple(w + ":" for w in RSEQ_TB_CTL_FAILS))]
        ok = ok and not extra
        lines = lines + ["rseq: tb_ctl (default translation blocks): only (a) and (d') may fail: %s" %
                         ("yes" if not extra else "NO: " + "; ".join(extra))]
    return ok, lines


def alarm_test_check(serial):
    """The ALARM_SELFTEST image's lines: each check ok, in order, then the self-test ok."""
    lines = re.findall(r"^alarm: selftest[^\n]*$", serial, re.M)
    checks = ((ALARM_CHECKS_DOM_HEAD if DOMAINS_ON else []) + ALARM_CHECKS_HEAD +
              (ALARM_CHECKS_CAP if ALARM_CAP else []) + ALARM_CHECKS_K7 +
              (ALARM_CHECKS_DOM_MID if DOMAINS_ON else []) + ALARM_CHECKS_EXIT +
              (ALARM_CHECKS_SMP if X64_CPUS > 1 else ALARM_CHECKS_SMP_1CPU) +
              (ALARM_CHECKS_DOM_KILL if DOMAINS_ON else []) +
              (ALARM_CHECKS_CAP_K1 if ALARM_CAP else []) + ALARM_CHECKS_TAIL)
    want = ["alarm: selftest: %s: ok" % c for c in checks] + ["alarm: selftest ok"]
    results = [l for l in lines if l.endswith((" ok", " FAILED"))]
    skips = [l for l in lines if l.endswith(": skipped (1 CPU)")]
    want_skips = (["alarm: selftest: %s: skipped (1 CPU)" % s for s in ALARM_SKIPS_SMP_1CPU]
                  if X64_CPUS == 1 else [])
    # n1's cross-core case (hex): with 2 or more CPUs at least one n1 thread first ran off main's core, else n1 is VOID
    # (rc as a FAIL; the line tells them apart), checked before the results, so a boot with 0 reads VOID whatever n1's
    # own check says. With 1 CPU there is no other core: the count must be 0.
    off = re.findall(r"^alarm: selftest: n1: first runs off the spawner's core ([0-9a-f]+)$", serial, re.M)
    if len(off) != 1:
        return False, lines + ["alarm: n1: VOID (first runs off the spawner's core: %d lines)" % len(off)]
    if X64_CPUS > 1 and int(off[0], 16) == 0:
        return False, lines + ["alarm: n1: VOID (first runs off the spawner's core 0)"]
    if X64_CPUS == 1 and int(off[0], 16) != 0:
        return False, lines + ["alarm: n1: first runs off the spawner's core %s with 1 CPU: WRONG" % off[0]]
    return results == want and skips == want_skips, lines
# Set by --thread-compute: the THREAD_COMPUTE=1 image (a compute thread beside the unit).
THREAD_COMPUTE = False
# The slot self-test's checks, in order (stub/runtime_x64.cc, ThreadSlotSelfTest).
THREAD_TEST_CHECKS = [
    "main's TCB at slot + 256 with its header, runnable",
    "10000 slots: each TCB at slot + 256, below the mark, after the previous slot, set up",
    "10000 slots: each header at tcb - 8",
    "10000 slots: the mark takes a TCB only once handed out, refuses its slot's start, "
    "slot + 8 and tcb + 8",
    "10000 slots: a slot the cache holds, below the mark, is not a TCB until published",
    "10000 slots: mapped pages of the page allocator's block, zeroed",
    "10000 slots: unpark through slot 4's entry and the routine, every colour",
    "page allocator: allocs grew by the pages of the slots handed out to caches exactly",
    "a unit slot: handed out from unit pages, after the others",
]
# The check SLOT_NEG=no_state_test (--slot-neg no_state_test) must fail, alone.
THREAD_TEST_PROBE_CHECK = 4


# The thread self-test's checks, in order (stub/thread_selftest_x64.cc).
THREAD_TEST2_CHECKS = [
    "two threads spawned through alloc_tcb, thread_init and spawn",
    "two threads blocked in park resumed in the other order",
    "r12 kept across the switches, each thread",
    "MXCSR kept across the switches, each thread",
]


# THREAD_SELFTEST=4's checks, in order (stub/thread_selftest_x64.cc).
THREAD_TEST4_CHECKS = [
    "a tier-2 thread spawned on its reservation, its top 32 KiB committed",
    "C-1: stack_limit = committed low + 256; that byte is there, the page below is not",
    "C-1: a frame ending exactly at stack_limit runs; 16 bytes deeper fails the check",
    "C-5: grow commits at least twice the committed bytes, moves nothing, lowers the limit",
    "C-1: then frames down to the new limit run; below the new committed pages nothing is there",
    "2000 threads spawned and exited, every 10th on a reservation it grew",
    "every stack returned: no pool range left live, each one carved on a free list, no reservation or page left",
]
# Checked after the kept-reservation check, just before the stack check (stack_x64.cc, ClaimLive).
THREAD_TEST4_RACE_CHECK = "one class-0 range released by two threads at once is accepted once"
# Checked just before the stack check (stack_x64.h, Translations).
THREAD_TEST4_KEEP_CHECK = ("kept reservations: released pages stay mapped and are counted held, reused pages read zero, "
                           "a failed commit keeps what it mapped")
THREAD_TEST4_KEEP_NEGS = ("keep_no_zero", "keep_unmap", "keep_miscount", "cap_fail_keep", "cap_count_tier1",
                          "bump_floor_stack")
# THREAD_NEG=no_commit's end (--thread-test 4 --thread-neg): a page fault
# (vector 14) on a page of the thread's reservation that is not committed,
# said by TrapStub (stub_x64.cc, StackFaultWhere), and no further check.
THREAD_NEG4_LINES = (r"^cpu exception: vector e error [0-9a-f]+ rip [0-9a-f]+ cr2 [0-9a-f]+\n"
                     r"cpu exception: the address is on a page of the thread's stack reservation "
                     r"that is not committed$")


# THREAD_SELFTEST=3's checks, in order (stub/thread_selftest_x64.cc).
THREAD_TEST3_CHECKS = [
    "a compute thread spawned",
    "the compute thread ran between main's wakes",
    "the handler's wakes reached main through yields at a routine's return or preemptions",
    "the handler's unparks went through the wake list",
    "r12 kept across the yields, both threads",
    "MXCSR kept across the yields, both threads",
]


# THREAD_SELFTEST=5's checks, in order (stub/thread_selftest_x64.cc).
THREAD_TEST5_CHECKS = [
    "a kernel spawn onto a CPU with no slice arms one, and its thread runs while main spins",
    "a spinner and a parked thread both progress beside main",
    "2, 4 and 8 CPU-bound threads: each one's charged service within 1/10 (2), 1/4 (4) of the mean, none under 1/2 (8)",
    "ymm0-15, rbx, rbp, r8-r15 and MXCSR kept across preemptions",
    "preemptions at slices' ends counted, every save area back in the pool",
]
THREAD_TEST7_CHECKS = [
    "4 CPUs or more in the scheduler",
    "every round started with the other CPUs in their idle wait",
    "every round's threads started, woke and exited within the bound",
    "every child ran exactly once",
    "burst: one child per CPU, all on distinct CPUs",
    "two spawners: no two children on one CPU but the spawners'",
    "hand-over order: no pushed item left untaken with no wake, taker on another CPU",
]
THREAD_TEST7_STORM_CHECKS = [
    "storm: 2 CPUs or more in the scheduler",
    "storm: started with the other CPUs in their idle wait",
    "storm: spawner threads on every CPU",
    "storm: every spawn accepted",
    "storm: every storm thread ran exactly once",
    "storm: every storm thread woken exactly once, no park returned before its wake",
    "storm: every storm thread exited, none lost",
]
THREAD_TEST7_LAT_CHECKS = [
    "lat: every phase started with the other CPUs in their idle wait",
    "lat: b-all and c-again: a spawner on every CPU",
    "lat: every spawn accepted",
    "lat: every child started once and exited, none lost",
    "lat: every spawn and every child timed once",
]
THREAD_TEST7_SLOTX_CHECKS = [
    "slotx: every taker refused, none with a slot's unit room left",
    "slotx: no cache held a slot when a refusal read them",
    "slotx: every slot handed out to a cache was taken or is still cached",
]
THREAD_TEST7_LAT_SPIN_CHECK = "lat: slot_spin: the spin on every alloc_tcb, each a-phase alloc_tcb at least the spin"
THREAD_TEST6_CHECKS = [
    "weights 1, 2, 4: each share within 5 % of 1/7, 2/7, 4/7",
    "a thread back from a 500 ms sleep gets at most 60 % of 100 ms",
    "a driver beside 8 CPU-bound threads: 200 wakes served, the median within r/f + q",
    "the driver's wakes preempt a CPU-bound thread at the interrupt's end",
    "an ordinary thread with a 50 us request: at least 3/4 of its 200 wakes preempt (earliest deadline)",
    "every delayed leave woken in place or removed at a pick, none left",
    "every lag at a leave within Theorem 1's max(r_max, q), q measured and at most 50 ms; E-2's clamp never fired",
]


def thread_test_check(serial):
    """The THREAD_SELFTEST image's lines: each check ok, in order, then the self-test ok:
    (ok, the lines)."""
    if THREAD_TEST == 1:
        lines = re.findall(r"^threads: [^\n]*$", serial, re.M)
        want = ["threads: %s: ok" % c for c in THREAD_TEST_CHECKS] + ["threads: slot self-test ok"]
        if SLOT_NEG == "no_state_test":
            want = ["threads: %s: %s" % (c, "FAILED" if i == THREAD_TEST_PROBE_CHECK else "ok")
                    for i, c in enumerate(THREAD_TEST_CHECKS)] + ["threads: slot self-test FAILED"]
    else:
        n = THREAD_TEST
        lines = re.findall(r"^threads: selftest%d[^\n]*$" % n, serial, re.M)
        checks = {2: THREAD_TEST2_CHECKS, 3: THREAD_TEST3_CHECKS, 4: THREAD_TEST4_CHECKS,
                  5: THREAD_TEST5_CHECKS, 6: THREAD_TEST6_CHECKS, 7: THREAD_TEST7_CHECKS}[n]
        if n == 7 and SPAWN_STORM:
            checks = THREAD_TEST7_STORM_CHECKS
        if n == 7 and SPAWN_LAT:
            checks = THREAD_TEST7_LAT_CHECKS + ([THREAD_TEST7_LAT_SPIN_CHECK] if SPAWN_LAT == "slot_spin" else [])
        if n == 7 and SLOT_EXHAUST:
            checks = THREAD_TEST7_SLOTX_CHECKS
        if n == 4:
            checks = checks[:-1] + [THREAD_TEST4_KEEP_CHECK, THREAD_TEST4_RACE_CHECK] + checks[-1:]

        def want4(failed):  # every check ok but those named, which FAIL, and the self-test FAILED
            return ["threads: selftest4: %s: %s" % (c, "FAILED" if c in failed else "ok") for c in checks] + [
                "threads: selftest4 FAILED"]
        want = ["threads: selftest%d: %s: ok" % (n, c) for c in checks] + [
            "threads: selftest%d ok" % n]
        if n == 7 and SLOT_NEG == "no_steal":
            want = ["threads: selftest7: %s: %s" % (c, "FAILED" if i == 1 else "ok")
                    for i, c in enumerate(checks)] + ["threads: selftest7 FAILED"]
        if n == 5 and THREAD_NEG in ("charge_4x", "charge_2x", "spawn_no_slice"):
            # One check FAILs, every other check ok: (2) for charge_4x / charge_2x (worker 0 charged
            # four or two times), (0) for spawn_no_slice (the kernel spawn arms no slice).
            failed = 0 if THREAD_NEG == "spawn_no_slice" else 2
            want = ["threads: selftest5: %s: %s" % (c, "FAILED" if i == failed else "ok")
                    for i, c in enumerate(checks)] + ["threads: selftest5 FAILED"]
        elif n == 4 and THREAD_NEG == "lose_res":
            # The lost reservation is caught twice: its held pages are counted but not on a free
            # list (the kept-reservation check), and it stays live (the stack check).
            want = want4({THREAD_TEST4_KEEP_CHECK, checks[-1]})
        elif n == 4 and THREAD_NEG in ("leak_stack", "lose_range", "no_end_wait"):
            # A stack control: every check ok but the stack check, which FAILs, and the
            # self-test FAILED; no other check may be the one that catches it.
            want = want4({checks[-1]})
        elif n == 4 and THREAD_NEG in THREAD_TEST4_KEEP_NEGS:
            # A kept-reservation control: that check FAILs, the checks after it are ok.
            want = want4({THREAD_TEST4_KEEP_CHECK})
        elif n == 4 and STACK_CACHE_NEG == "no_cas":
            # The claim's control: the double-release check FAILs (both releases accepted), every
            # other check ok (the stack check reads counts sampled before it).
            want = want4({THREAD_TEST4_RACE_CHECK})
        elif n == 4 and THREAD_NEG in ("reserve_cap", "bump_floor"):
            # The old cap's control, and the bump floor's: the first thread's five checks ok, then the
            # unit aborts in the spawn loop, so no later check and no self-test line.
            want = want[:5]
            results = [l for l in lines if l.endswith((" ok", " FAILED"))]
            return results == want, lines
        elif n == 4 and THREAD_NEG == "slow_exit":
            # The end wait's positive control: every check ok, and the wait did yield.
            m = re.search(r"^threads: selftest4: pool live .*, exits counted [0-9a-f]+ of [0-9a-f]+ after ([0-9a-f]+) yields,", serial, re.M)
            if m is None or int(m.group(1), 16) < 0x64:
                return False, lines + ["end wait: fewer than 100 yields, or its line MISSING"]
        elif n == 4 and UNIT_TRAP_STK:
            # UNIT_TRAP_STK: the probe thread's first act faults (UnitTrap), before main prints any check.
            results = [l for l in lines if l.endswith((" ok", " FAILED"))]
            return results == [], lines
        elif n == 4 and THREAD_NEG:
            # The control passes its own way: the first thread's store below
            # its committed pages traps, after the first four checks' worth
            # of the thread's work and before main prints any check.
            m = re.search(THREAD_NEG4_LINES, serial, re.M)
            lines = lines + ([m.group(0)] if m else ["no-commit trap line MISSING"])
            return m is not None and lines[:-1] == [], lines
    if THREAD_TEST == 4:
        # Evidence only: how often the stack pool's lock was taken from a thread stack
        # with interrupts on, which the lock now masks. Shown, not judged; MISSING if absent.
        m = re.search(r"^threads: stack pool lock taken on a thread stack with interrupts on: "
                      r"[0-9a-f]+ \(masked by the lock\)$", serial, re.M)
        lines = lines + [m.group(0) if m else "stack pool lock line MISSING"]
    results = [l for l in lines if l.endswith((" ok", " FAILED"))]
    return results == want, lines


def line_test_check(serial):
    """The LINE_SELFTEST image's lines: (ok, the lines)."""
    lines = re.findall(r"^line(?: selftest)?: [^\n]*$", serial, re.M)
    made = [l for l in lines if re.fullmatch(
        r"line: line selftest, vector [0-9a-f]+, slot [0-9a-f]+, CPU [0-9a-f]+, line [0-9a-f]+", l)]
    tests = [l for l in lines if l.startswith("line selftest: ")]
    ok = len(made) == 1
    if UNIT_TRAP_LINE:
        # The first bind's handler is the unit's ud2: the unit ends there, before any check prints.
        ok = ok and not any(l.endswith((": ok", ": BAD")) for l in tests)
        return ok, lines
    if LINE_TEST == 1:
        oks = [l for l in tests if l.endswith(": ok")]
        masks = [l for l in tests if "changed-register mask" in l]
        # Taken: the two binds' runs, the busy run and the parked run.
        # With --line-place the place checks' runs come on top (any count).
        count = re.search(r"^irq: line selftest, vector [0-9a-f]+: interrupts taken %s, pending at exit 0$" %
                          ("[0-9a-f]+" if LINE_PLACE else "4"), serial, re.M)
        lines.append(count.group(0) if count else "count line MISSING or not 4")
        ok = (ok and len(oks) == 7 and not any("BAD" in l for l in tests) and
              len(masks) == 2 and all(l.endswith("mask 0") for l in masks) and
              tests[-1:] == ["line selftest: done, failures 0"] and count is not None)
        if LINE_CAP:
            cap = re.findall(r"^line cap: [^\n]*$", serial, re.M)
            lines += cap
            rows = [l[len("line cap: "):] for l in cap if l.endswith((": ok", ": BAD"))]
            names = [r.split(":")[0] for r in rows]
            oks = [r.split(":")[0] for r in rows if r.endswith(": ok")]
            ok = (ok and names == LINE_CAP_ROWS and oks == LINE_CAP_ROWS and
                  cap[-1:] == ["line cap: done, failures 0"])
            if LINE_CAP_NEG:
                bad_row = LINE_CAP_NEG_ROW[LINE_CAP_NEG]
                lines.append("line cap negative control %s: %s" % (
                    LINE_CAP_NEG, "failed as required" if bad_row in names and bad_row not in oks
                    else "NOT as required"))
                ok = False
        if LINE_PLACE:
            place = re.findall(r"^line place: [^\n]*$", serial, re.M)
            lines += place
            ok = (ok and len([l for l in place if l.endswith(": ok")]) == LINE_PLACE_CHECKS and
                  not any(l.endswith(": BAD") for l in place) and place[-1:] == ["line place: done, failures 0"])
    elif LINE_TEST == 2:
        fault = re.search(r"^scc_rt_fault: slot 2 from [0-9a-f]+: called from an interrupt "
                          r"handler \(only unpark and abort may be\)$", serial, re.M)
        ok = ok and tests == ["line selftest: the handler calls print"] and fault is not None
        lines.append(fault.group(0) if fault else "fault line MISSING")
    elif LINE_TEST == 3:
        m = [re.fullmatch(r"line selftest: the handler reads ([0-9a-f]+), under the interrupt "
                          r"stack", l) for l in tests]
        trap = re.search(r"^cpu exception: vector e error [0-9a-f]+ rip [0-9a-f]+ cr2 ([0-9a-f]+)$",
                         serial, re.M)
        ok = (ok and len(tests) == 1 and m[0] is not None and trap is not None and
              trap.group(1) == m[0].group(1))
        lines.append(trap.group(0) if trap else "trap line MISSING")
        hok, hline = handler_trap_ok(serial)
        ok = ok and hok
        lines.append(hline)
    elif LINE_TEST == 4:
        fault = re.search(r"^scc_rt_fault: slot 11 from [0-9a-f]+: the line is not the slot's "
                          r"line$", serial, re.M)
        ok = ok and tests == ["line selftest: rebind with a wrong line word"] and fault is not None
        lines.append(fault.group(0) if fault else "fault line MISSING")
    return ok, lines


def line_env_test_check(serial):
    """The LINE_ENV_SELFTEST image's lines (see --line-env-test): (ok, the lines)."""
    lines = [l for l in serial.splitlines() if l.startswith(LINE_ENV_PREFIXES[:3])]
    ok = "line env test: done" in lines
    heal = re.search(r"^line heal: recoloured ([0-9a-f]+), lost ([0-9a-f]+), no write [0-9a-f]+; "
                     r"walk recoloured ([0-9a-f]+), lost [0-9a-f]+$", serial, re.M)
    lines.append(heal.group(0) if heal else "line heal line MISSING")
    if LINE_HEAL_DRILL in (2, 3):  # the mark check alone, then the exit
        if "heal line env drill: premarked 0" not in lines:
            ok = False
            lines.append("heal line env drill: VOID (the env was marked before the call)")
        if LINE_ENV_L and "heal line env drill: env in L 1" not in lines:
            ok = False
            lines.append("heal line env drill: VOID (the env is not a large object)")
        if LINE_HEAL_DRILL == 2:
            return (ok and "heal line env drill: marked 1, pushes +1" in lines and heal is not None and
                    int(heal.group(1), 16) == 1), lines
        named = "heal line env drill: the env is not marked in the current set" in lines
        lines.append("heal line env drill negative control: %s" % ("failed as required" if named else "NOT as required"))
        return ok and named, lines
    m = None
    for l in lines:
        m = m or re.fullmatch(r"line env test: G ([0-9a-f]+) w colour ok ([01]) before ([0-9a-f]+) ([01]) ([01]) "
                              r"after ([0-9a-f]+) ([01]) ([01]) held env marked ([01])", l)
    if m is None:
        ok = False
        lines.append("line env test: the window line MISSING")
    else:
        g = m.group(1)
        if not (m.group(3) == m.group(6) == g and m.group(4) == m.group(7) == "1" and
                m.group(5) == m.group(8) == "0" and m.group(9) == "1"):
            ok = False
            lines.append("line env test: VOID (the swap outside generation %s's window, or the held env not marked)" % g)
    census = re.search(r"^marker heal: [^\n]* stale fields [0-9a-f]+ envs ([0-9a-f]+)\b", serial, re.M)
    lines.append("census stale envs %s" % census.group(1) if census else "census line MISSING")
    # --line-heal-drill 1 makes the heal's one exchange lose, so it recolours nothing (R = 0); its own rule
    # below takes lost >= 1 in R's place.
    ok = (ok and heal is not None and (LINE_HEAL_DRILL == 1 or int(heal.group(1), 16) >= 1) and
          int(heal.group(3), 16) >= 1 and census is not None and census.group(1) == "0")
    if LINE_XCHG_DRILL:
        ok = ok and "line xchg drill: attempts %x, old as drilled 1" % (LINE_XCHG_DRILL + 1) in lines
    if LINE_HEAL_DRILL == 1:
        ok = (ok and heal is not None and int(heal.group(2), 16) >= 1 and
              "line env test: slot good 1" in lines)
    return ok, lines


def run(isa, wait, nic=None, gc_dump=False, cm=None, reload_test=False):
    tmp = tempfile.mkdtemp(prefix="kraken-efi-")
    mon = os.path.join(tmp, "mon.sock")
    argv = ([] if MACOS else ["unshare", "-rn"]) + cmdline(isa, tmp, mon, nic, cm)
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        for _ in range(100):
            if os.path.exists(mon) or p.poll() is not None:
                break
            time.sleep(0.1)
        # The early exit (end_mark): an x64 run stops waiting once the unit's end is done, --wait
        # staying the bound. So does one whose run can show nothing more (stop_mark): a PANIC line at once,
        # a trap once its line is whole and the serial has then gained nothing for TRAP_QUIET_S (not under
        # --page-test 3, whose APs' expected traps are left out of the frames); with --unit-stop-test, only once
        # its round's summary line ("unit stop test N: ...") has printed as well. Not for a64, the NIC
        # and board runs, or --unit-stop-neg (its images skip the stop round, so other CPUs may print
        # after the mark). Per 0.5 s poll: one read
        # of the bytes the serial gained and a find in them; once a bump line has begun to arrive,
        # end_mark (a frame parse of the whole serial after the banner) on each poll that gained
        # bytes.
        early = not NO_EARLY_EXIT and isa == "x64" and nic is None and not UNIT_STOP_NEG
        if early:
            deadline = time.monotonic() + wait
            serial_path, seen, bumped = os.path.join(tmp, "serial.txt"), b"", False
            key = b"\nbump: block "
            quiet_since, trapped = None, False
            while time.monotonic() < deadline and p.poll() is None:
                time.sleep(min(0.5, max(0.0, deadline - time.monotonic())))
                try:
                    with open(serial_path, "rb") as f:
                        f.seek(len(seen))
                        more = f.read()
                except FileNotFoundError:
                    continue
                bumped = bumped or key in seen[-(len(key) - 1):] + more
                seen += more
                if bumped and more and end_mark(seen):
                    break
                if more:
                    quiet_since = time.monotonic()
                    stop = stop_mark(seen) if (b"PANIC" in seen or b"cpu exception: vector" in seen) else None
                    if stop == "panic":
                        print("early stop: panic after %d s" % (time.monotonic() - deadline + wait))
                        break
                    trapped = stop == "trap" and PAGE_TEST != 3  # PAGE_TEST 3: an AP's trap is not the end
                elif (quiet_since is not None and trapped and time.monotonic() - quiet_since >= TRAP_QUIET_S and
                      (not UNIT_STOP_TEST or b"\nunit stop test " in seen)):
                    print("early stop: trap after %d s" % (time.monotonic() - deadline + wait))
                    break
        else:
            time.sleep(wait)
        if p.poll() is not None:
            print("%s: FAIL (QEMU exited with %d)\n%s" % (isa, p.returncode, p.stdout.read().decode()))
            return False
        pcs = []
        for _ in range(8 if isa == "x64" else 4):
            pcs.append(pc_of(monitor(mon, ["info registers"])[0], isa))
            time.sleep(0.3 if isa == "x64" else 0.5)
        dis = ""
        if None not in pcs:
            dis = monitor(mon, ["x /8xb 0x%x" % (min(pcs) - 4)])[0]
        raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
        # No terminal frame yet: look again after 3 s, so a guest still printing when the --wait
        # window ends reads as WINDOW rather than as a hang (the verdict is a FAIL either way).
        _WINDOW["grew"] = False
        bi0 = raw.find(BANNER.encode())
        if bi0 < 0 or not any(k in TERMINAL for k, _ in parse_frames(raw[bi0:])[1]):
            time.sleep(3)
            _WINDOW["grew"] = len(open(os.path.join(tmp, "serial.txt"), "rb").read()) > len(raw)
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    # Frames only after the banner; before it, the firmware's text, any bytes.
    bi = raw.find(BANNER.encode())
    head, tail = (raw, b"") if bi < 0 else (raw[:bi], raw[bi:])
    text, frames, frame_errors = parse_frames(tail)
    page3_traps = 0
    if PAGE_TEST == 3:
        # The page-table lock's negative control: an AP may take a page fault
        # in the step's own range (page_test_check), and halts; its trap
        # frame is that expected outcome, not the unit's end. Such frames
        # alone are left out; any other trap still ends the run.
        rng = re.search(r"^pages: multi-CPU: mapping range ([0-9a-f]+) - ([0-9a-f]+)\r?$", text, re.M)
        if rng:
            lo, hi = int(rng.group(1), 16), int(rng.group(2), 16)

            def in_range(kind, payload):
                return (kind == "trap" and frame_value(payload, 0) == 0xE and
                        lo <= (frame_value(payload, 3) or 0) < hi)
            page3_traps = sum(1 for k, p in frames if in_range(k, p))
            text, frames, frame_errors = parse_frames(tail, skip=in_range)
    # Newlines as a text-mode read gives them ("\r\n" and "\r" become "\n").
    serial = re.sub(r"\r\n?", "\n", head.decode(errors="replace") + text)
    i = serial.find(BANNER)
    after = serial[i + len(BANNER):].strip() if i >= 0 else ""
    if gc_dump:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("gcdump: "))
    # An AP's RAM type check line (CheckRamTypes, before it joins) comes after the banner; judged by
    # mtrr_check with --mtrr-check.
    after = "\n".join(l for l in after.splitlines() if not l.startswith("mtrr ram check: "))
    if ALLOC_FAST_DOM_NEG:  # dom_wide's boot line (dom_alloc_x64.cc, DomAllocFastWindowInit); the rows read them
        after = "\n".join(l for l in after.splitlines() if not l.startswith("alloc fast: "))
    if GC_VERIFY:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("gcverify: ") and (not RECLAIM or not l.startswith("reclaim: ") or l.startswith("reclaim: cycles ") or l.startswith("reclaim: audit: ")))  # --reclaim: its event lines (the end line and the audit line are PhaseReport rows)
    if FRAG_TRACE:  # --frag-trace: its report-only "frag:" lines (placed, released, the end line) come and go with the run
        after = "\n".join(l for l in after.splitlines() if not l.startswith("frag: "))
    if MS_TEST:  # MSTEST's line (StackReport, mstest_check), at each report
        after = "\n".join(l for l in after.splitlines() if not l.startswith("mstest: "))
    if IRQ_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("irq"))
    if IR_TEST:
        # The self-test runs between the thread's line and the unit.
        after = "\n".join(l for l in after.splitlines() if not l.startswith(
            ("irq remap selftest: ", "dmar: fault: ", "dmar: faults irq remap selftest: ",
             "pci: MSI to be set up for ")))  # EnableMsi's start line (pci_x64.cc), once per edu message
    if IR_TABLE_TEST:
        # The table rows run inside the self-test (ir_table_check's), and so do their takes' lines.
        after = ir_table_strip(after)
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("dmar: GSTS ", "dmar: IRTE ")) and
                           not re.match(IR_TABLE_FULL, l))
    if IR_TO_AP:
        # Entry 2 is made after the banner (DmarRemapInterrupt's lines).
        after = re.sub(r"^dmar: GSTS [^\n]*\ndmar: IRTE 2: [^\n]*(?:\n|$)", "", after, flags=re.M)
    if IR_LINE_MOVE:
        # The move row's line (made at set-up), its entry 3 (made in the job) and its count at the end;
        # the negative control's stray line (ir_test_check judges it).
        after = re.sub(r"^dmar: GSTS [^\n]*\ndmar: IRTE 3: [^\n]*(?:\n|$)", "", after, flags=re.M)
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("line: ir move, ", "irq: ir move, ")) and
                           not re.fullmatch(r"irq: CPU 1: device vectors used [0-9a-f]+ of [0-9a-f]+, "
                                            r"moves kept on the owner \(target full\) 1", l) and
                           not (IR_LINE_MOVE_NEG and re.match(IR_LINE_MOVE_STRAY, l)))
    if LINE_TEST:
        # --line-cap: its lines' counts at the unit's end too ("irq: cap, " and "irq: cap keyed, ").
        after = "\n".join(l for l in after.splitlines()
                          if not l.startswith(("line", "irq: line selftest") + (("irq: cap",) if LINE_CAP else ())))
    if LINE_ENV_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(LINE_ENV_PREFIXES))
    if UNPARK_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("unpark selftest"))
    if HEDGE_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("hedge selftest"))
    if ALLOC_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("alloc selftest"))
    if END_HOLD_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("end hold test: "))
    if KABI_COLOUR_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("kabi colour selftest"))
    if KABI_COLOUR_TEST == 3:  # judged in kabi_colour_check: present exactly under --kabi-colour-neg 16
        after = "\n".join(l for l in after.splitlines() if l not in KABI_COLOUR3_REFUSALS)
    if TID_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("tid test: "))
    if HEAL_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("heal raw"))
    if HEAL_DRILL:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("heal drill: "))
    if PHASE_COLOURS:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("phase colours: "))
    if PHASE_SCALE:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("phase scale: "))
    if PAGE_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("pages: "))
    if page3_traps:
        after = page3_drop_exception_text(after)
    if isa == "x64":  # every x64 image is SMP
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("smp: ", "smp selftest: ", "smp park race")))
    if UNIT_STOP_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("unit stop"))
    if DOMAINS_ON:
        # the domain budget wait's class line (dom_alloc_x64.cc, DomWaitReport) with the domains lines
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("domains: ", "domgc: ", "wait: domain by class ")))
    k4neg2_refusals = None
    if K4_NEG == 2:
        # K4_NEG=pool_charge charges the pool take to the domain, so the self-test's take at
        # budget is refused (devmem_x64.cc, Say): one line, exactly, between the K4 lines.
        k4neg2_refusals = re.findall(r"^devmem: domtest refused: the domain's budget would be crossed$", after, re.M)
        after = "\n".join(l for l in after.splitlines()
                           if l != "devmem: domtest refused: the domain's budget would be crossed")
    k6_owners = None
    if K6_SUFFIX:
        # The K6 self-test runs between the BSP's entry and the thread's line, from its owners
        # line to its done line (devmem_check judges it), and its line's count follows the
        # thread's line. Without the done line nothing is cut, and the text does not match.
        # The cut also takes the dmar, pci and line lines the self-test prints inside its span;
        # the "irq: k6 " lines are dropped wherever they are, since only a K6 image prints them.
        after = re.sub(K6_SPAN, "", after, count=1, flags=re.M | re.S)
        after = "\n".join(l for l in after.splitlines() if not l.startswith("irq: k6 "))
        if ACS_TOPO in ("rp", "sw"):
            # The function was refused, so the K6 self-test did not run: only its owners
            # line is printed (acs_check judges the refusal).
            after = "\n".join(l for l in after.splitlines() if not l.startswith("devmem: K6 device owners: "))
        elif nic != "devmem":
            # A K6 image without the device-memory self-test (a production image): the owners
            # line (devmem_x64.cc, DevMemStartOwners) is printed once, before the thread's line,
            # with no self-test span around it. It is taken out here and must appear exactly once.
            k6_owners = re.findall(r"^devmem: K6 device owners: [^\n]*$", after, re.M)
            after = "\n".join(l for l in after.splitlines() if not l.startswith("devmem: K6 device owners: "))
    if MARKQ_TEST or MARKQ or MARKQ_STATS_CHECK or GC_MARKER_TEST == 2:
        # Every GC_MARKER_TEST=2 image prints one pool line per term (markq_pool_x64.cc), and a MARKQ_STATS_CHECK=1
        # image its one stats line (marker_roots_x64.cc, MarkReport), with or without --markq; --markq judges the pool
        # lines, and the row that runs a stats image judges the stats line itself.
        after = "\n".join(l for l in after.splitlines()
                          if not l.startswith(("markq selftest: ", "markq pool: ", "--- mark queue pool self-test",
                                               "markq stats: ")))
    if FRAME_TEST:
        after = "\n".join(l for l in after.splitlines()
                          if not l.startswith(("frames: ", "frame self-test: ", "--- frame allocator self-test")))
    if THREAD_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("threads: "))
    if TIMER_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("timer: ", "timer lib: ")))
    if ALARM_TEST:
        after = "\n".join(l for l in after.splitlines()
                          if not l.startswith(("alarm: ", "thread: alloc_blk at switch-in: ")))
    if TLB_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("tlb: ", "tlb drill: ", "tlb probe", "tlb bound")))
    if STACKW:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("stackw "))
    if STACK_LOCK_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("stack lock test: ", "stack lock: ")))
    # L's boot line (heap_x64.cc LosPromiseFrames, any LOS=1 image): the promise's size and its zeroing time.
    after = "\n".join(l for l in after.splitlines() if not l.startswith("los frames: promise "))
    if LOS:  # the large-object report (runtime_x64.cc, HeapCpuLosReport): every LOS=1 image's end; los_alloc_check
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("los: ", "los wait: ", "los zeroer: ")))
    if LOS_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("los self-test", "los race: ")))
    if DOM_PUB_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("dom pub test"))
    if LINE_REC_TEST:
        # The rows' lines, and their test line's making and its count at the unit's end (LineCreate; irq_x64.cc).
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("line rec test", "line: line rec test, ", "irq: line rec test, ")))
    if LINE_HEAL_TEST:
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("line heal test", "line: line heal test, ", "irq: line heal test, ",
                                                "irq: line heal fake")))
    if STACKB_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("stackb test"))
    if NE_STEP:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("ne step: "))
    if ZERO_XDOM:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("zero: cross-domain"))
    if ZERO_ORPHAN:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("zero orphan test:"))
    if DOM_RET_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("dom ret test"))
    if DOM_FREE_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith(("dom free test", "dom free veto")))
    if HEAP_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("heap test: "))
    if RSEQ_TEST:
        after = "\n".join(l for l in after.splitlines() if not l.startswith("rseq: "))
    if DTIME_LINE:
        # The dtime line's making and its count at the unit's end (drive_timing_x64.cc DtLineSetup;
        # irq_x64.cc); dtime_check matches its count against the kicks.
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("line: dtime line, ", "irq: dtime line, ")))
    if RSEQ_BOARD:  # the summary page (rseq_board_check reads it): from its header to its final line
        after = re.sub(r"^KRAKEN RS-0 BOARD SUMMARY .*?^RS-0 BOARD: mechanism [^\n]*\n?", "", after, flags=re.M | re.S)
    if TIMER_LINE:
        # The timer line's making and its count at the unit's end (stub/line_x64.h).
        after = "\n".join(l for l in after.splitlines()
                           if not l.startswith(("line: timer, ", "irq: timer, ")))
    if FLIP_LINES:  # a line per flip (marker_roots_x64.cc MarkFlip), anywhere in the run
        after = "\n".join(l for l in after.splitlines() if not l.startswith("marker: flip to generation "))
    stable = None not in pcs and max(pcs) - min(pcs) <= 8
    rng = image_range(serial, nic) if isa == "x64" else None
    in_image = rng is not None and None not in pcs and all(rng[0] <= pc < rng[1] for pc in pcs)
    # QEMU here has no disassembler: look for the instruction bytes just
    # before the PC (x86 `hlt` = f4 at pc-1; AArch64 `wfi` = d503207f at pc-4
    # or at pc while it is about to execute it).
    bs = [int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})\b", dis.split(":", 1)[-1])]
    if isa == "x64":
        at_halt = len(bs) >= 4 and bs[3] == 0xF4
        # Moving between samples is the timer at work; stuck must be at hlt.
        idle = in_image and (not stable or at_halt)
    else:
        wfi = [0x7F, 0x20, 0x03, 0xD5]
        at_halt = bs[0:4] == wfi or bs[4:8] == wfi
    if isa == "x64":
        state = ("outside the stub's image %s" % ("[%#x, %#x)" % rng if rng else "(load address not printed)")
                 if not in_image else "stuck, not at a hlt" if not idle
                 else "idle at hlt" if stable else "servicing interrupts / idle")
        cpu_ok = idle
    else:
        state = "halt insn " + ("seen" if at_halt else "NOT seen")
        cpu_ok = stable and at_halt
    board = nic is not None and nic.startswith("board-")
    unit_ok, unit_lines = True, []
    if board:
        # The last screen's last line: the DMA test's, else the timing's (the report
        # line after a PASS, the not-run line after the refusal), else the summary's RESULT.
        expected = (r"\nC17 R-RESULT: [^\n]*$" if not BOARD_NO_DMA else
                    r"\nT[04] [^\n]*$" if BOARD_INV_TIME else r"\nI18 RESULT: [^\n]*$")
    elif isa == "x64":
        kind, value = UNIT["end"]
        if value == "failed":  # --unit-end exit:failed: the negative control's own FAILED count
            value = neg_status_check(serial, neg_part(), (kind, None))[1]
            UNIT["end"] = (kind, value)
        # With a remapping unit set up (its poll before the unit runs is
        # printed), the unit's end polls it again (runtime_x64.cc, HaltUnit),
        # after the terminal line: no fault.
        end_poll = (r"\s+dmar: faults at the unit's end: 0" if re.search(
            r"^dmar: faults before the unit runs: ", serial, re.M) else "")
        # Each function bus mastering was turned on for has it turned off
        # again at the unit's end, right after the terminal line
        # (pci_x64.h, StopHandedOutBusMastering): the command register read
        # back with Bus Master Enable (bit 2) clear. The runtime records a
        # function once, at its first turn-on (StartBusMastering), so a
        # function turned on again (the K6 self-test, after a teardown) has
        # one line, in first turn-on order.
        # Each may follow its pre-line ("to be turned off for", printed before
        # the write), right before it. --pci-neg ro_bme_end: the stop meets a
        # Bus Master Enable that stays 1, and says so instead (bit 2 set).
        bm_end = (r"stays on for %s at the unit's end \(command [0-9a-f]{3}[4-7c-f]\)" if PCI_NEG == "ro_bme_end"
                  else r"off for %s at the unit's end \(command [0-9a-f]{3}[0-389ab]\)")
        bm_off = "".join(
            (r"(?:\s+pci: bus mastering to be turned off for %s)?\s+pci: bus mastering " + bm_end) %
            (re.escape(f), re.escape(f)) for f in dict.fromkeys(re.findall(
                r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", serial, re.M)))
        # A unit that made lendable buffers gets their count by state next
        # (devmem_x64.h, DevMemReportAtEnd); the unit's own checks read it.
        # Under DOMAINS_OPASS the pass states' counts follow on a line of
        # their own (devmem_x64.cc, DevMemReportPass).
        lent = r"(?:\s+devmem: lendable buffers at the unit's end: [0-9a-f]+, lent [0-9a-f]+ " \
               r"\(vouched [0-9a-f]+\), handed out [0-9a-f]+, free [0-9a-f]+" \
               r"(?:\s+devmem: pass states at the unit's end: passed [0-9a-f]+, held [0-9a-f]+, " \
               r"free and handed back [0-9a-f]+)?)?"
        # The restart windows' counts (runtime_x64.cc, RseqReport), right after the buffer count: printed when
        # the unit has a window table or the image counts interrupt entries (KRAKEN_RSEQ_ENTRIES).
        lent += RSEQ_REPORT_TAIL
        # The heap budget's counts (heap_budget_x64.h, HeapBudgetReport), right after: images with rounds only.
        lent += r"(?:\s+" + HBR_LINE[1:-1] + r")?"
        # The bump's use at the end (runtime_x64.cc, HaltUnit; x64_mmu.h,
        # BumpReport), last.
        bump = r"\s+" + BUMP_LINE
        # The collector's side-map slots (sidemap_x64.cc, SideMapReport), right before the bump's line.
        sidemap = r"(?:\s+sidemap: slot [^\n]*)*"
        if kind == "trap":
            # TrapStub (stub_x64.cc) is not HaltUnit: after the stop lines
            # it halts, with no buffer count, fault poll or bump report.
            lent = end_poll = bump = ""
        drive_rows = (r"drive: policy [a-z-]+\s+drive: starts [^\n]*\s+drive: safe-point [^\n]*\s+"
                      r"drive: call-target [^\n]*\s+") if DRIVE else ""
        if DRIVE_CT_NOGUARD:
            # THREAD_NEG=drive_ct_noguard's own line, right after the call-target line
            drive_rows += r"drive: noguard arms [^\n]*\s+"
        if DRIVE_CT_GUARD:
            # DriveCtGuardTest's lines (thread_x64.cc), one per callee then the summary: as many as the run printed;
            # their counts are its runner's to judge.
            drive_rows += r"(?:drive: ct guard [^\n]*\s+){%d}" % len(re.findall(r"^drive: ct guard ", serial, re.M))
        if SCHED_DRIVE:
            drive_rows += r"drive: #DB [^\n]*\s+drive: sched [^\n]*\s+"
        if DRIVE_TIMING:
            # Every "dtime: " line the run printed, as one block here: which lines each knob prints, and each
            # line's fields, are dtime_check's (and its redrive, cause, wake and depth checks), so a line added
            # to DtReport changes no count here.
            drive_rows += r"(?:dtime: [^\n]*\s+){%d}" % len(re.findall(r"^dtime: ", serial, re.M))
            if DTIME_DEPTH:
                drive_rows += r"KRAKEN DTIME DEPTH SUMMARY: [^\n]*\s+"
            if DTIME_SPLIT:
                drive_rows += r"KRAKEN DTIME SPLIT SUMMARY: [^\n]*\s+"
        if PHASE and GC_MARKER_TEST == 2:
            # The marker's report lines (marker_roots_x64.cc, MarkReport), first in PhaseReport:
            # the roots/trace line, then the allocation colour and termination line.
            drive_rows += r"marker: flips [^\n]*\s+" + (r"marker line envs: [^\n]*\s+" if DOMAINS_ON else "") + r"marker colour: [^\n]*\s+" + (r"marker dom: [^\n]*\s+" if COLOURS and DOMAINS_ON else "") + (r"marker dom null_live: [^\n]*\s+" if MARKER_DOM_NEG == 5 else "") + (r"marker heal handler: [^\n]*\s+" if COLOURS and DOMAINS_ON else "") + (r"line heal: [^\n]*\s+marker heal: [^\n]*\s+" if COLOURS else "") + (r"marker tw time [^\n]*\s+" if MARK_TW_TIME else "") + (r"closure: terms [^\n]*\s+" if CLOSURE_CHECK else "") + (r"reclaim: cycles [^\n]*\s+" if RECLAIM else "") + (r"reclaim: cycles [^\n]*\s+reclaim: released by the driver: [^\n]*\s+(?:reclaim: (?:unrun-(?:child test words|hold:)|yield-hold:) [^\n]*\s+)?heap: rescans [^\n]*\s+wait: waits [^\n]*\s+reclaim: retakes [^\n]*\s+driver: (?:ack|no ack \([^)\n]*\))\s+driver: raises [^\n]*\s+(?:driver: warning: [^\n]*\s+)?" if RECLAIM_PRODUCT else "") + (r"reclaim: audit: [^\n]*\s+" if ALLTHREADS == 2 else "") + (r"alloc: [^\n]*\s+" if COLOUR_ALLOC_FAST else "") + (r"alloc place: [^\n]*\s+" if ALLOC_PLACE_COUNT else "") + (r"marker clamp: [^\n]*\s+" if COLOUR_ALLOC_FAST else "")  # PhaseReport: KRAKEN_RECLAIM_REPORT after MARK_REPORT, then ALLOC_REPORT, ALLOC_PLACE_REPORT and MARK_CLAMP_REPORT
        if PHASE and COLOUR_ALLOC_FAST and GC_MARKER_TEST != 2:
            drive_rows += r"alloc: [^\n]*\s+"  # PhaseReport's ALLOC_REPORT
        if PHASE and ALLOC_PLACE_COUNT and GC_MARKER_TEST != 2:
            drive_rows += r"alloc place: [^\n]*\s+"  # PhaseReport's ALLOC_PLACE_REPORT, before the phase lines
        if PHASE:
            drive_rows += phase_report_rows()
        # --gc-driver-product at an abort: the abort's end (runtime_x64.cc's abort report) prints no drive, marker or
        # phase report before the abort line; right after it, the reclaim report and the flips line, then the halt's.
        abort_tail = ""
        if kind == "utrap":
            drive_rows = ""  # UnitTrap's end (HaltUnit) prints none of the exit's drive, marker or phase reports
        if GC_DRIVER_PRODUCT and kind == "abort":
            drive_rows = ""
            abort_tail = (r"\s+reclaim: cycles [^\n]*\s+reclaim: released by the driver: [^\n]*"
                          r"(?:\s+reclaim: (?:unrun-(?:child test words|hold:)|yield-hold:) [^\n]*)?\s+heap: rescans [^\n]*"
                          r"\s+wait: waits [^\n]*\s+reclaim: retakes [^\n]*\s+driver: no ack \(abort path\)\s+driver: raises [^\n]*"
                          r"(?:\s+driver: warning: [^\n]*)?\s+phase: flips [^\n]*")
        # The unit-end stop (pci_x64.h, StopHandedOutInterrupts): one line
        # per function bus mastering was turned on for, MSI and MSI-X off (or
        # absent), and Bus Master Enable read back clear. It comes before the
        # terminal line at an exit (irq_x64.h, QuiesceHandedOutInterrupts), an
        # abort or a fault (KRAKEN_UNIT_STOP in AbortOnKernelStack and
        # FaultOnKernelStack, runtime_x64.cc); after it only at a trap, without
        # the IOMMU step (stops_before_terminal); under --end-hold-test the
        # abort's CPU holds the IOMMU's lock, and the stop leaves that step
        # (1 and 2; with 3 and 4 another CPU holds it, and the end waits).
        irtes = (r"IRTEs not cleared \(trap\)" if kind == "trap" else
                 r"IRTEs not cleared \(IOMMU lock held here\)" if END_HOLD_TEST in (1, 2) else
                 r"IRTEs cleared [0-9]+")
        stops = [r"stop: turning messages off for %s\s+stop: %s (?:no MSI|MSI off), (?:no MSI-X|MSI-X off), %s"
                 % (re.escape(f), re.escape(f), irtes)
                 for f in dict.fromkeys(re.findall(r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ",
                                                   serial, re.M))]  # once per function, as bm_off
        stop_first = stops_before_terminal(kind)
        before = "".join(s + r"\s+" for s in stops) if stop_first else ""
        after_terminal = "".join(r"\s+" + s for s in stops) if not stop_first else ""
        expected = (after_banner_rows(isa, before, drive_rows) + TERMINAL_LINE[kind](value, UNIT.get("cause")) +
                    abort_tail + after_terminal + bm_off +
                    lent + end_poll + sidemap + bump + "$")
        unit_ok, unit_lines = unit_check(frames, frame_errors, UNIT)
        if kind == "utrap":
            # A unit trap prints no TrapStub line: a "cpu exception:" line means a kernel trap came too.
            ce = len(re.findall(r"^cpu exception:", serial, re.M))
            unit_lines.append("utrap: cpu exception lines %d %s" % (ce, "ok" if ce == 0 else "FAILED"))
            unit_ok = unit_ok and ce == 0
        if DRIVE:
            drive_ok, drive_lines = drive_check(serial)
            unit_ok, unit_lines = unit_ok and drive_ok, unit_lines + drive_lines
            if DRIVE_TIMING:
                dt_ok, dt_lines = dtime_check(serial)
                unit_ok, unit_lines = unit_ok and dt_ok, unit_lines + dt_lines
    else:
        expected = after_banner_rows(isa, "", "")
    ok = i >= 0 and re.search(expected, after) is not None and cpu_ok and unit_ok
    if isa == "x64" and not board and UNIT["end"][0] == "exit":
        z_ok, z_lines = zero_lines_check(serial)
        ok = ok and z_ok
        for line in z_lines:
            print(line)
    if PHASE and not board:  # a board run halts in the board check, before the unit and its collection
        phase_ok, phase_lines = phase_check(serial)
        if PHASE_FLIPPER_CPU:
            pf_ok, pf_lines = phase_flipper_check(serial)
            phase_ok, phase_lines = phase_ok and pf_ok, phase_lines + pf_lines
        ok = ok and phase_ok
        for line in phase_lines:
            print(line)
    if GC_DRIVER_PRODUCT and not board:
        drv_ok, drv_lines = gc_driver_check(serial)
        ok = ok and drv_ok
        for line in drv_lines:
            print(line)
    if DEAD_BRANCH:
        db_verdict, db_lines = dead_branch_check(serial, DEAD_BRANCH)
        ok = ok and db_verdict == "MET"
        for line in db_lines + ["dead branch %s: %s" % (DEAD_BRANCH, db_verdict)]:
            print(line)
    if MARKER_CENSUS and MARKER_NEG == 0:
        my = re.search(r"^marker colour: .*, young window not grey ([0-9a-f]+)", serial, re.M)
        mc = re.search(r"^marker heal: .*; census recorded ([0-9a-f]+) young from start ([0-9a-f]+) no block ([0-9a-f]+) stale ([0-9a-f]+) "
                       r"stale live ([0-9a-f]+) not placed ([0-9a-f]+)(?:; L adopted [0-9a-f]+, with a record [0-9a-f]+, L grey adopted [0-9a-f]+, L objects [0-9a-f]+)?$", serial, re.M)  # LOS=1: L's suffix
        cen_ok = my is not None and mc is not None and int(my.group(1), 16) == 0 and int(mc.group(5), 16) == 0
        print("marker census: " + ("young window not grey %s, " % my.group(1) if my else "young window line MISSING, ") +
              ("recorded %s young from start %s no block %s stale %s stale live %s not placed %s" % mc.groups() if mc else "census MISSING") +
              " (wanted: young window not grey 0, stale live 0): " + ("ok" if cen_ok else "FAILED"))
        ok = ok and cen_ok
    if PHASE_SCALE:
        ps_ok, ps_lines = phase_scale_check(serial)
        ok = ok and ps_ok
        for line in ps_lines:
            print(line)
    if PHASE_COLOURS:
        pc_ok, pc_lines = phase_colours_check(serial)
        ok = ok and pc_ok
        for line in pc_lines:
            print(line)
    if k4neg2_refusals is not None:
        ok = ok and len(k4neg2_refusals) == 1
        print("K4_NEG=pool_charge: the pool take's refusal line %d time(s)%s" % (
            len(k4neg2_refusals), "" if len(k4neg2_refusals) == 1 else " WRONG"))
    # The boot carve's line (x64 stub_x64.cc, BootCarveReport): with --carve-neg it must
    # say that every per-CPU request went to the bump (no frame); otherwise, where it is
    # printed (a boot that stops before the CPUs are set up has none), that none did.
    carve_m = re.search(r"^carve: per-CPU memory from frames ([0-9a-f]+), requests the bump served ([0-9a-f]+)"
                   r"( \(no frame: the bump instead\))?$", serial, re.M)
    if carve_m is None:
        carve_ok = not CARVE_NEG
    elif CARVE_NEG:
        carve_ok = int(carve_m.group(1), 16) == 0 and int(carve_m.group(2), 16) > 0 and carve_m.group(3) is not None
    else:
        carve_ok = int(carve_m.group(2), 16) == 0 and carve_m.group(3) is None
    if CARVE_NEG or not carve_ok:
        print("%s%s" % (carve_m.group(0) if carve_m else "carve: line MISSING", "" if carve_ok else " WRONG"))
    ok = ok and carve_ok
    # FRAME_PERM_NEG=1 (stub_x64.cc, BootCarveReport): the stray free of the first carve frame
    # must be refused, once; no other image prints the line.
    perm = re.findall(r"^carve: a free of a carve frame: (refused|ACCEPTED)$", serial, re.M)
    perm_ok = perm == ["refused"] if FRAME_PERM_NEG == 1 else perm == []
    if FRAME_PERM_NEG == 1 or not perm_ok:
        print("carve: stray free of a carve frame: %s%s" % (", ".join(perm) or "line MISSING", "" if perm_ok else " WRONG"))
    ok = ok and perm_ok
    # FRAME_PERM_NEG=2 (stub_x64.cc, BootCarveReport): the stray free of the frame under every page of
    # S must be refused: once, refused N of N, N > 0 and N the heap line's "from frames" count (so a probe
    # that walks fewer pages fails); no other image prints the line.
    sperm = re.findall(r"^heap: a free of every S frame: refused ([0-9a-f]+) of ([0-9a-f]+), bump pages ([0-9a-f]+)$",
                       serial, re.M)
    s_frames = re.findall(r"^heap: S .* from frames ([0-9a-f]+), from the bump ([0-9a-f]+)\)", serial, re.M)
    if FRAME_PERM_NEG in (2, 3):
        sperm_ok = (len(sperm) == 1 and len(s_frames) == 1 and int(sperm[0][1], 16) > 0 and
                    sperm[0][0] == sperm[0][1] and int(sperm[0][1], 16) == int(s_frames[0][0], 16) and
                    int(sperm[0][2], 16) == int(s_frames[0][1], 16))
    else:
        sperm_ok = sperm == []
    # FRAME_PERM_NEG=3 (stub_x64.cc, HoldFramesForBump): frames held back around the heap's setup, so
    # S is of both kinds: the bump count must be above 0 too, and every held frame given back, once;
    # no other image prints the held line.
    held = re.findall(r"^heap: forced bump: frames held back ([0-9a-f]+), given back ([0-9a-f]+)$", serial, re.M)
    if FRAME_PERM_NEG == 3:
        held_ok = (sperm_ok and int(sperm[0][2], 16) > 0 and len(held) == 1 and int(held[0][0], 16) > 0 and
                   held[0][0] == held[0][1])
        sperm_ok = held_ok
        print("heap: forced bump: %s%s" % ("; ".join("held back %s, given back %s" % m for m in held) or "line MISSING",
                                           "" if held_ok else " WRONG"))
    elif held != []:
        sperm_ok = False
        print("heap: forced bump line in an image without FRAME_PERM_NEG=3 WRONG")
    if FRAME_PERM_NEG in (2, 3) or not sperm_ok:
        print("heap: stray free of every S frame: %s%s" % (
            "; ".join("refused %s of %s, bump pages %s" % m for m in sperm) or "line MISSING",
            " (heap line: from frames %s, from the bump %s)" % s_frames[0] if s_frames else " (heap line MISSING)") +
            ("" if sperm_ok else " WRONG"))
    ok = ok and sperm_ok
    # The heap's limit line (runtime_x64.cc, HeapLimitLine; SetupHeap): HEAP_MB (hex) and the per-object bound,
    # once on every boot that prints the heap line, never otherwise.
    hl = re.findall(r"^heap: HEAP_MB ([0-9a-f]+) MiB; an object's scalar and trace regions below 4 GiB each$", serial, re.M)
    if len(hl) != (1 if s_frames else 0):
        print("heap: limit line %d times (heap line %d times) WRONG" % (len(hl), len(s_frames)))
        ok = False
    # HEAP_TIME=1 (stub_x64.cc, HeapzEnd): "heapz: S <MiB> MiB zeroed and mapped in <us> us (decimal; frames F,
    # bump B, refused R, TSC ticks per second T) PASS|FAIL", then the same fields as "KRAKEN HEAPZ SUMMARY: ...".
    # Wanted: each line once, both PASS with equal fields, F and B equal to the heap line's from-frames and from-bump
    # (hex there), MiB > 0. No other image prints either line. The time is info (QEMU), never a board number.
    hz_re = (r" S (\d+) MiB zeroed and mapped in (\d+) us \(decimal; frames (\d+), bump (\d+), refused (\d+), "
             r"TSC ticks per second (\d+)\) (PASS|FAIL)$")
    hz = re.findall(r"^heapz:" + hz_re, serial, re.M)
    hzs = re.findall(r"^KRAKEN HEAPZ SUMMARY:" + hz_re, serial, re.M)
    if HEAP_TIME:
        hz_ok = (len(hz) == 1 and hzs == hz and hz[0][6] == "PASS" and int(hz[0][0]) > 0 and len(s_frames) == 1 and
                 int(hz[0][2]) == int(s_frames[0][0], 16) and int(hz[0][3]) == int(s_frames[0][1], 16))
        print("heapz: %s%s" % ("; ".join("S %s MiB in %s us, frames %s, bump %s, refused %s, tsc %s Hz: %s" % m
                                         for m in hz) or "line MISSING",
                               (" (summary %d line(s))" % len(hzs)) + ("" if hz_ok else " WRONG")))
    else:
        hz_ok = hz == [] and hzs == []
        if not hz_ok:
            print("heapz: line in an image without HEAP_TIME WRONG")
    ok = ok and hz_ok
    if k6_owners is not None:
        ok = ok and len(k6_owners) == 1
        print("K6 owners line (production image): %d (want 1)%s" % (
            len(k6_owners), "" if len(k6_owners) == 1 else " WRONG"))
    nic_lines = []
    if board:
        # knobs.txt (build.sh) must agree with --board-no-dma / --board-inv-time.
        knobs = board_knobs(image_dir(isa, nic))
        if knobs is None or (knobs["KRAKEN_BOARD_DMA_TEST"] == "0") != BOARD_NO_DMA or \
                (knobs["KRAKEN_BOARD_INV_TIME"] == "1") != BOARD_INV_TIME:
            nic_ok, nic_lines = False, ["knobs.txt in %s: %s, which does not match --board-no-dma %s, "
                                        "--board-inv-time %s: REFUSED" %
                                        (image_dir(isa, nic), knobs, BOARD_NO_DMA, BOARD_INV_TIME)]
        else:
            nic_ok, nic_lines = board_check(serial, nic, knobs)
        ok = ok and nic_ok
    elif nic == "devmem":
        nic_ok, nic_lines = (acs_check(serial) if ACS_TOPO in ("rp", "sw") else
                             devmem_check(serial, os.path.join(tmp, "tx.pcap")))
        if ACS_TOPO in ("rp0", "rcmf"):
            premise = re.findall(ACS_PREMISE if ACS_TOPO == "rp0" else ACS_PREMISE_RC, serial, re.M)
            nic_ok = nic_ok and len(premise) == 1
            nic_lines = nic_lines + (premise or ["root port premise line MISSING"])
        ok = ok and nic_ok
    elif nic is not None:
        nic_ok, nic_lines = nic_check(serial, nic, cm)
        ok = ok and nic_ok
    gc_line = None
    tsc_line = None
    if isa == "x64":
        tm = re.search(r"^(?:tsc: AP [^\n]*\n)?tsc: rate [^\n]*$", serial, re.M)
        tsc_line = tm.group(0) if tm else "tsc line MISSING"
        if TSC_EXPECT is not None:
            ok = ok and tm is not None and re.search(TSC_EXPECT, tsc_line, re.M) is not None
        m = re.search(GC_LINE, serial, re.M)
        gc_line = m.group(0) if m else "gc tables self-check line MISSING or failures != 0"
        ok = ok and m is not None
        # The CPU feature line (irq_x64.h, IrqPrintCpuFeatures); the board
        # check halts before it.
        am = re.search(r"^cpu: AVX (?:yes|no): [^\n]*$", serial, re.M)
        nm = re.search(r"^cpu: NX %s: [^\n]*$" % ("no" if NO_NX else "yes"), serial, re.M)
        cpu_line = ((am.group(0) if am else "cpu: AVX line MISSING") + "\n" +
                    (nm.group(0) if nm else "cpu: NX %s line MISSING" % ("no" if NO_NX else "yes")))
        ok = ok and ((am is not None and nm is not None) or board)
        # --cpu-cap: every CPU QEMU offers that the stub did not bring up has its skip line (SetupApLapics).
        if CPU_CAP is not None and not board:
            skips = re.findall(r"^cpu: (?:above CPU_CAP; skipped|x2APIC id above 254 skipped \(xAPIC mode\)): "
                               r"[0-9a-f]+$", serial, re.M)
            cpu_line += "\ncpu cap %d: %d skip lines, want %d" % (CPU_CAP, len(skips), X64_CPUS - X64_UP)
            ok = ok and len(skips) == X64_CPUS - X64_UP
        # The I/O APIC line (stub_x64.cc, MaskIoApics), every register read
        # through IoApicRead: QEMU's q35 has one I/O APIC, with 18h entries,
        # so a select that never reached the chip shows here as a different
        # count. The board check halts before it.
        ioapic_lines = re.findall(r"^ioapic: .*$", serial, re.M)
        write_test = [l for l in ioapic_lines if l.startswith("ioapic: write test: ")]
        ioapic_lines = [l for l in ioapic_lines if l not in write_test]
        ok = ok and (len(write_test) == 1 and re.match(IOAPIC_TEST_LINE, write_test[0]) is not None
                     if IOAPIC_TEST else not write_test)
        ok = ok and (bool(ioapic_lines) or board)
        ok = ok and all(re.match(IOAPIC_LINE, l) for l in ioapic_lines)
        mm = re.search(MIRROR_LINES, serial, re.M)
        mirror_lines = ("\n".join(l for l in mm.group(0).splitlines() if l.startswith("lower"))
                        if mm else "mirrored lower half lines MISSING or failures != 0")
        # The board check halts before the self-test (it runs after the CPUs
        # are set up); it still needs the gc tables line above.
        ok = ok and (mm is not None or board)
        im = re.search(IDT_LINE, serial, re.M)
        idt_line = im.group(0) if im else "\n".join(re.findall(r"^idt: [^\n]*$", serial, re.M)) or "idt line MISSING"
        ok = ok and (im is not None or board)
        # THREAD_SELFTEST=4 images also refuse a table page in the pool's self-test (stack_x64.cc).
        stack_found, stack_t4_ok, stack_lines = stack_pool_check(serial, STACK_NEG, THREAD_TEST == 4)
        ok = ok and (stack_found or board) and stack_t4_ok
        if not board:
            def inside(w, *xs):
                return all(w[0] <= x < w[1] for x in xs)
            pm = re.search(r"^stack pool: ([0-9a-f]+) - ([0-9a-f]+), windows ([0-9a-f]+),", serial, re.M)
            tm = re.search(r"^thread: TCB ([0-9a-f]+), stack ([0-9a-f]+) - ([0-9a-f]+)$", serial, re.M)
            pool = None
            if pm is not None and 1 <= int(pm.group(3), 16) <= POOL_WINDOWS_MAX:
                pool = (POOL_WINDOW_BASE, POOL_WINDOW_BASE + (int(pm.group(3), 16) << 39))
            win_ok = (pool is not None and tm is not None and
                      (int(pm.group(1), 16), int(pm.group(2), 16)) == pool and
                      inside(SLOT_WINDOW, int(tm.group(1), 16)) and
                      int(tm.group(1), 16) % SLOT_STRIDE == TCB_PREFIX and
                      inside(pool, int(tm.group(2), 16), int(tm.group(3), 16) - 1))
            stack_lines += "\n" + (tm.group(0) if tm else "thread line MISSING") + (
                "" if win_ok else "\nWRONG: the TCB or a stack is outside its window")
            ok = ok and win_ok
            bm = re.search(LOWER_BUMP_LINE, serial, re.M)
            sb = re.search(START_BLOCK_LINE, serial, re.M)
            bound_ok = (bm is not None and int(bm.group(1), 16) < (1 << 44) - 4096 and
                        sb is not None and 0x1000 <= int(sb.group(1), 16) < (1 << 44) - 4096)
            stack_lines += "\n" + (sb.group(0) if sb else "start block line MISSING")
            if sb is None or not 0x1000 <= int(sb.group(1), 16) < (1 << 44) - 4096:
                stack_lines += "\nWRONG: the start block is page 0 or out of bounds"
            stack_lines += "\n" + (bm.group(0) if bm else "lower bump line MISSING or FAILED")
            ok = ok and bound_ok
            um = re.search(UNIT_WINDOW_LINE, serial, re.M)
            unit_ok = um is not None and int(um.group(1), 16) <= UNIT_WINDOW_END
            stack_lines += "\n" + (um.group(0) if unit_ok else "unit window line MISSING or wrong")
            ok = ok and unit_ok
            rm = re.search(RELOAD_LINES, serial, re.M)
            if reload_test:
                stack_lines += "\n" + (rm.group(0) if rm else "reload refusal MISSING")
            ok = ok and (rm is not None) == reload_test
            # At the unit's exit or abort the stack report (StackReport, stack_x64.cc) prints the pool lock's
            # counts, at least the boot self-test's refill, and the most bytes a CPU's caches held, at most
            # the stated bound (stack_x64.h), when any range was cached.
            if re.search(r"^scc_rt_(?:exit_process|abort): ", serial, re.M):
                lk = re.search(r"^stack pool lock: entries ([0-9a-f]+), contended [0-9a-f]+, spin cycles [0-9a-f]+, "
                               r"max [0-9a-f]+$", serial, re.M)
                cb = re.search(r"^stack pool: cached bytes per CPU max ([0-9a-f]+)$", serial, re.M)
                lock_ok = lk is not None and int(lk.group(1), 16) >= 1
                cached_ok = cb is None or int(cb.group(1), 16) <= STACK_CACHED_BYTES_MAX
                stack_lines += "\n" + (lk.group(0) if lk else "stack pool lock line MISSING") + (
                    "" if lock_ok else "\nWRONG: no pool lock entry")
                if cb is not None:
                    stack_lines += "\n" + cb.group(0) + ("" if cached_ok else "\nWRONG: above the cached bound")
                ok = ok and lock_ok and cached_ok
        pool_line = None
        if not board:
            pm = re.search(DEVMEM_POOL, serial, re.M)
            lo, hi = (int(pm.group(1), 16), int(pm.group(2), 16)) if pm else (0, 0)
            pool_ok = (pm is not None and hi - lo == DEVMEM_POOL_BYTES and lo % 4096 == 0 and
                       hi <= 1 << 39)
            pool_line = pm.group(0) if pool_ok else "device-memory pool line MISSING or wrong"
            ok = ok and pool_ok
    dump_lines = []
    if gc_dump:
        dump_ok, dump_lines = gc_dump_check(serial)
        ok = ok and dump_ok
    if GC_VERIFY:
        verify_ok, verify_lines = gc_verify_check(serial, GC_VERIFY)
        ok = ok and verify_ok
    if RECLAIM:
        rcl_ok, rcl_lines = reclaim_test_check(serial)
        verify_lines = list(verify_lines) + rcl_lines
        ok = ok and rcl_ok
    # A mark-queue drill (--markq-test 2 to 5; 3 to 5 replace the unit's main thread, 2 runs at boot) frees no domain
    # or group, so the product reclaim's released lists are not its claim: its section is printed, not judged.
    rclp_judged = RECLAIM_PRODUCT and MARKQ_TEST < 2
    if RECLAIM_PRODUCT and not board:
        rclp_ok, rclp_lines = reclaim_product_check(serial)
        ok = ok and (rclp_ok or not rclp_judged)
    if GC_VERIFY and GC_MARKER_TEST == 2 and COLOURS and DOMAINS_ON:
        # The drain traced a dead pair the release refused: the drain's start and the leaf's differed.
        # An unaligned dead pair (traced, never offered): a cell off its 16-byte granule.
        tm = re.search(r"^marker dom: [^\n]* unaligned ([0-9a-f]+) traced ([0-9a-f]+);", serial, re.M)
        tr_ok = tm is not None and int(tm.group(2), 16) == 0
        ua_ok = tm is not None and int(tm.group(1), 16) == 0
        verify_lines = list(verify_lines) + ["marker dom: dead pairs traced after a refused release 0: " +
                                             ("ok" if tr_ok else "FAILED" if tm else "line MISSING"),
                                             "marker dom: unaligned dead pairs 0: " +
                                             ("ok" if ua_ok else "FAILED" if tm else "line MISSING")]
        ok = ok and tr_ok and ua_ok
        if LOS:
            pl_ok, pl_line = pair_in_l_check(serial, PAIR_IN_L)
            verify_lines = list(verify_lines) + [pl_line]
            ok = ok and pl_ok
    elif PAIR_IN_L:  # its count is read only with the marker dom checks
        verify_lines = list(verify_lines) + ["marker dom: dead pairs in L >= 1: FAILED (--pair-in-l needs --gc-verify, "
                                             "--gc-marker-image, --colours and --domains)"]
        ok = False
    # PhaseReport's counts line (runtime_x64.cc, AllocReport) and the lost-clamp line
    if COLOUR_ALLOC_FAST and PHASE and not board:
        afc_ok, afc_lines = alloc_fast_colours_check(serial)
        ok = ok and afc_ok
    if DOM_ALLOC_AUDIT:  # judged with or without --phase
        dau_ok, dau_lines = dom_alloc_audit_check(serial)
        ok = ok and dau_ok
    if IRQ_TEST:
        irq_ok, irq_lines = irq_test_check(serial)
        ok = ok and irq_ok
    if IR_TEST:
        ir_ok, ir_lines = ir_test_check(serial)
        ok = ok and ir_ok
    if IR_TABLE_TEST:
        irt_ok, irt_lines = ir_table_check(serial)
        ok = ok and irt_ok
    # Every image: the quiesce's lines (masked, then held), if any, are well formed; the
    # IR_SELFTEST image leaves edu's MSI on, so it must have one (not --ir-line-torn's: it ends
    # at a fault, where the stop's lines turn edu's MSI off and no quiesce runs).
    quiesce_ok, quiesce_lines = quiesce_check(serial, 1 if IR_TEST and not IR_LINE_TORN else 0)
    bm_pre_ok, bm_pre_lines = bm_pre_check(serial)
    quiesce_ok, quiesce_lines = quiesce_ok and bm_pre_ok, quiesce_lines + bm_pre_lines
    ok = ok and quiesce_ok
    if LINE_TEST:
        line_ok, line_lines = line_test_check(serial)
        ok = ok and line_ok
    if LINE_ENV_TEST:
        line_env_ok, line_env_lines = line_env_test_check(serial)
        ok = ok and line_env_ok
    else:
        line_env_lines = [l for l in serial.splitlines() if l.startswith(LINE_ENV_PREFIXES[:3])][:2]
        ok = ok and not line_env_lines
    if UNPARK_TEST:
        unpark_ok, unpark_lines = unpark_test_check(serial)
        ok = ok and unpark_ok
    if HEDGE_TEST:
        hedge_ok, hedge_lines = hedge_test_check(serial)
        ok = ok and hedge_ok
    if ALLOC_TEST:
        alloc_ok, alloc_lines = alloc_test_check(serial)
        ok = ok and alloc_ok
    if END_HOLD_TEST:
        hold_ok, hold_lines = end_hold_check(serial)
        ok = ok and hold_ok
    if KABI_COLOUR_TEST:
        kabi_colour_ok, kabi_colour_lines = kabi_colour_check(serial)
        ok = ok and kabi_colour_ok
    if TID_TEST:
        tid_ok, tid_lines = tid_test_check(serial)
        ok = ok and tid_ok
    if HEAL_TEST:
        heal_raw_ok, heal_raw_lines = heal_raw_check(serial)
        ok = ok and heal_raw_ok
    if HEAL_DRILL:
        heal_drill_ok, heal_drill_lines = heal_drill_check(serial)
        ok = ok and heal_drill_ok
    if HEAL_FAULT in HEAL_BEGIN_PANIC or (HEAL_FAULT in HEAL_MARK_PANIC and GC_MARKER_TEST == 2 and HEAL_TEST):
        # The begin PANIC (or a mark probe's) ends the run before the unit ends: its own check is the verdict.
        if HEAL_TEST:
            ok = heal_raw_ok
        else:
            ok = domains_check(serial)[0]
    phase_neg = None  # the dispatch or idle negative control's verdict, applied last
    for neg, pat, what in ((BD5_NEG, BD5_PANIC, "dispatch colour"), (IDLE_NEG, IDLE_PANIC, "idle fs")):
        if neg:
            # The negative control ends in its PANIC, whatever else the run shows
            # (the workload's own checks cannot finish after it).
            seen = re.search(pat, serial, re.M)
            print("--- %s negative control: %s ---" % (what, "PANIC seen" if seen else "NO PANIC"))
            phase_neg = seen is not None
    if IRM_NEG:
        # The negative control ends in the PANIC, whatever else the run shows.
        irm_panic = re.search(IRM_PANIC, serial, re.M)
        print("--- strip-before-compare negative control: %s ---" % ("PANIC seen" if irm_panic else "NO PANIC"))
        ok = irm_panic is not None
    if PAGE_TEST:
        page_ok, page_lines = page_test_check(serial)
        ok = ok and page_ok
    if FRAME_TEST:
        frame_ok, frame_lines = frame_test_check(serial)
        ok = ok and frame_ok
    if MARKQ_TEST == 1:
        markq_ok, markq_void, markq_lines = markq_test_check(serial)
        ok = ok and markq_ok
        global MARKQ_VOID
        MARKQ_VOID = MARKQ_VOID or (markq_ok and markq_void)
    if UNIT_PERMS and isa == "x64":
        up_ok, up_lines = unit_perms_check(serial)
        ok = ok and up_ok
        for l in up_lines:
            print(l)
        print("unit perms check: %s" % ("ok" if up_ok else "FAILED"))
    if isa == "x64":
        ms_ok, ms_lines = ms_line_check(serial)
        if MS_TEST:
            t_ok, t_lines = mstest_check(serial)
            ms_ok, ms_lines = ms_ok and t_ok, ms_lines + t_lines
        ok = ok and ms_ok
        for l in ms_lines:
            print(l)
        print("morestack check: %s" % ("ok" if ms_ok else "FAILED"))
    if DOMAINS_ON:
        dom_ok, dom_lines = (True, []) if board else domains_check(serial)  # a board run makes no unit domain
        # A DOMAINS image confines interrupts (dmar_x64.cc kConfined), and
        # the stub says so once.
        confined = re.findall(r"^dmar: confined: (?:yes|no)$", serial, re.M)
        dom_ok = dom_ok and confined == ["dmar: confined: yes"]
        dom_lines = dom_lines + (confined or ["dmar: confined line MISSING"])
        ok = ok and dom_ok
        for l in dom_lines:
            print(l)
        print("domains check: %s" % ("ok" if dom_ok else "FAILED"))
    if THREAD_TEST:
        thread_ok, thread_lines = thread_test_check(serial)
        ok = ok and thread_ok
    if TIMER_TEST:
        timer_ok, timer_lines = timer_test_check(serial)
        ok = ok and timer_ok
    if ALARM_TEST:
        alarm_ok, alarm_lines = alarm_test_check(serial)
        ok = ok and alarm_ok
    if TLB_TEST:
        tlb_ok, tlb_lines = tlb_test_check(serial)
        ok = ok and (tlb_ok != bool(TLB_NEG or STACK_LOCK_NEG == "no_rehint"))  # a negative control must FAIL it
    if isa == "x64":
        swl_ok, swl_line = stack_window_check(serial)
        ok = ok and swl_ok
        print(swl_line)
    if STACKW:
        sw_state, sw_lines = stackw_check(serial)  # "ok" means as required, for the negative control too
        ok = ok and sw_state == "ok"
        global STACKW_VOID
        STACKW_VOID = STACKW_VOID or sw_state == "VOID"
    if STACK_LOCK_TEST:
        sl_verdict, sl_lines = stack_lock_test_check(serial)
        ok = ok and sl_verdict == "MET"
    if LOS_TEST:
        los_ok, los_lines = los_test_check(serial)
        ok = ok and (los_ok != bool(LOS_NEG))  # a negative control must FAIL the check
    if LOS_ALLOC is not None or LOS_PARK or LOS_PARK_NEG:
        los_alloc_ok, los_alloc_lines = los_alloc_check(serial)
        ok = ok and los_alloc_ok
    if LOS_COLLECT or LOS_HEAL_REC:
        los_collect_ok, los_collect_lines = los_collect_check(serial)
        ok = ok and los_collect_ok
    if LOS_ORACLE:
        los_oracle_ok, los_oracle_lines = los_oracle_check(serial)
        ok = ok and los_oracle_ok
    if DOM_PUB_TEST:
        pub_ok, pub_lines = dom_pub_test_check(serial)  # ok means as required, for a NEG and a PANIC row too
        ok = ok and pub_ok
    if LINE_HEAL_TEST:
        heal_state, rec_lines = line_heal_test_check(serial)
        rec_ok = heal_state == "ok"
        global LINE_HEAL_VOID
        LINE_HEAL_VOID = LINE_HEAL_VOID or heal_state == "VOID"
        ok = ok and heal_state != "FAILED"
    elif LINE_REC_TEST:
        rec_ok, rec_lines = line_rec_test_check(serial)  # ok means as required, for a NEG too
        ok = ok and rec_ok
    if STACKB_TEST:
        sb_state, sb_lines = stackb_test_check(serial)  # "ok" means as required, for a NEG too
        sb_ok = sb_state == "ok"
        ok = ok and sb_ok
        global STACKB_VOID
        STACKB_VOID = STACKB_VOID or sb_state == "VOID"
    if ZERO_XDOM_KNEG:
        kn_state, kn_lines = zero_xdom_kneg_check(serial)
        print("--- zeroers' cross-domain self-test, kernel-code NEG (%s) ---\n" % kn_state + "\n".join(kn_lines))
    elif ZERO_XDOM:
        xd_ok, xd_lines = zero_xdom_check(serial)
        ok = ok and xd_ok
        print("--- zeroers' cross-domain self-test (%s) ---\n" % ("ok" if xd_ok else "FAILED") + "\n".join(xd_lines))
    if ZERO_ORPHAN:
        zo_state, zo_lines = zero_orphan_check(serial)
        ok = ok and zo_state == "ok"
        print("--- zeroers' orphan self-test (%s) ---\n" % zo_state + "\n".join(zo_lines))
    if ZERO_CHECK:
        zc_ok, zc_lines = zero_check_check(serial)
        neg = ZERO_CHECK_NEG or (ZERO_NEG if ZERO_NEG == "write_past_cur" else None)
        ok = zc_ok if neg else ok and zc_ok  # a NEG ends in the check's PANIC, short of the unit's end
        print("--- zero check%s (%s) ---\n" % (" negative control " + neg if neg else "",
                                           "ok" if zc_ok else "FAILED") + "\n".join(zc_lines))
    if DOM_RET_TEST:
        ret_ok, ret_lines = dom_ret_test_check(serial)  # ok means as required, for a NEG too
        ok = ok and ret_ok
    if DOM_FREE_TEST:
        free_ok, free_lines = dom_free_test_check(serial)  # ok means as required, for a NEG too
        ok = ok and free_ok
    if HEAP_TEST:
        heap_ok, heap_lines = heap_test_check(serial)
        ok = ok and (heap_ok != bool(HEAP_NEG))  # the negative control must FAIL the check
    if RSEQ_TEST:
        rseq_ok, rseq_lines = rseq_test_check(serial)  # a negative control's wanted FAILs are in it
        ok = ok and rseq_ok
    if isa == "x64" and not board:  # the board check halts before the APs join
        smp_ok, smp_lines = smp_check(serial)
        if board:
            smp_ok = board_smp_verdict(serial, smp_ok)
        # The refusal must end the run: after it, only HaltUnit's last lines (the RAM type
        # check's summary, the side-map slots, the bump allocator's line).
        tail = [l for l in serial.splitlines()
                if l.strip() and not l.startswith(("bump: ", "sidemap: ", "mtrr ram check: "))][-1:]
        if (UNPARK_TEST and not any(l.startswith("smp: ") for l in smp_lines) and
                tail and re.match(r"^scc_rt_fault: slot 4 from [0-9a-f]+: the thread is not a TCB$", tail[0])):
            smp_ok, smp_lines = True, ["smp: not applicable (unpark test ends before the join)"]
        if irq_trap_before_join(serial, smp_lines):
            smp_ok, smp_lines = True, ["smp: not applicable (the interrupt self-test's trap ends the run "
                                       "before the join)"]
        ok = ok and smp_ok
    if UNIT_STOP_TEST:
        stop_ok, stop_lines = stop_check(serial)
        ok = ok and stop_ok
    if MTRR_CHECK and isa == "x64":
        mtrr_ok, mtrr_lines = mtrr_check(serial)
        # A refusing image (the default) with a refusal (mtrr_check's: uc_ram, pat_ram, force with an AP)
        # stops at the PANIC: judged by the check alone.
        refused = MTRR_NEG in ("uc_ram", "pat_ram") or (MTRR_NEG == "force" and X64_UP > 1)
        ok = mtrr_ok if MTRR_REFUSE and refused else ok and mtrr_ok
        print("--- RAM type check (%s) ---\n" % ("ok" if mtrr_ok else "FAILED") + "\n".join(mtrr_lines))
    # Every unit the stub sets up says whether it sets SNP (dmar_x64.cc EnableUnit), as QEMU was
    # told (--snoop-control); with none set up (no function handed out) there is nothing to check.
    units_up = len(re.findall(r"^dmar: setting up the unit at ", serial, re.M))
    snoop_lines = len(re.findall("^" + re.escape(SNOOP_LINE[SNOOP_CONTROL]), serial, re.M))
    snoop_ok = snoop_lines == units_up
    ok = ok and snoop_ok
    park_line = None
    if PARK_CALLS is not None:
        pk = re.search(r"^park: calls ([0-9a-f]+), spurious wakes [0-9a-f]+$", serial, re.M)
        park_line = pk.group(0) if pk else "park line MISSING"
        if pk is None or int(pk.group(1), 16) != PARK_CALLS:
            park_line += "\nWRONG: expected %d calls" % PARK_CALLS
            ok = False
    kexit_line = None
    if KERNEL_EXITS is not None:
        ke = re.search(r"^threads: spawns [^\n]*, kernel threads exited ([0-9a-f]+)$", serial, re.M)
        kexit_line = "kernel threads exited " + (ke.group(1) if ke else "MISSING (no threads line with the count)")
        n = int(ke.group(1), 16) if ke else None
        if n is None or (n < 1 if KERNEL_EXITS == "+" else n != KERNEL_EXITS):
            kexit_line += "\nWRONG: expected %s" % ("at least 1" if KERNEL_EXITS == "+" else "%d" % KERNEL_EXITS)
            ok = False
    if K6_SUFFIX.endswith("-k6end-quarantine"):
        # The image ends inside the devmem self-test, before the unit's
        # thread exists, so the after-banner and window checks above do not
        # apply: the row is judged by quarantine_ok alone (the verdict printed next).
        q_ok, q_lines = quarantine_ok(serial)
        ok = q_ok
        print("--- K6_END=quarantine (%s) ---\n" % ("ok" if q_ok else "FAILED") + "\n".join(q_lines))
    if PCI_NEG == "ro_bme_end":
        e_ok, e_lines = pci_stays_end_ok(serial)
        ok = ok and e_ok
        print("--- PCI_NEG=ro_bme_end (%s) ---\n" % ("ok" if e_ok else "FAILED") + "\n".join(e_lines))
    if PCI_NEG in PCI_STUCK_NEGS:
        # The function is not handed out, so the --nic checks above do not
        # apply: the row is judged by pci_stuck_ok alone.
        p_ok, p_lines = pci_stuck_ok(serial)
        ok = p_ok
        print("--- PCI_NEG=%s (%s) ---\n" % (PCI_NEG, "ok" if p_ok else "FAILED") + "\n".join(p_lines))
    if HEAP_TEST and HEAP_NEG in HEAP_NEG_MAY_PANIC and re.search(r"PANIC \*\*\* \*\*\* \*\*\* ", serial):
        # The boot stopped at a PANIC, short of the banner's later rows and the other checks above: a heap
        # negative control that may end so is judged by heap_test_check alone (the line printed with it).
        ok = not heap_ok
    if LOS_TEST and LOS_NEG in LOS_NEG_PANIC:
        # A large-object space control that ends in its PANIC never reaches the unit's end (its exit line, the
        # CPUs' halt, the SMP join, and the checks above that need them): it is judged by los_test_check alone.
        ok = not los_ok
    if STACKB_TEST and (STACKB_NEG in STACKB_NEG_PANIC or
                        (STACKB_NEG == "move_claimed" and re.search(r"PANIC \*\*\* \*\*\* \*\*\* ", serial))):
        # A Form B control that ends in its PANIC never reaches the unit's end: judged by stackb_test_check alone.
        ok = sb_ok
    if LOS_PARK_NEG:
        ok = los_alloc_ok  # the same: the watchdog's PANIC ends the boot short of the unit's end
    if LOS_COLLECT_NEG == "reclaim_skips_l" and not LOS_HEAL_REC:
        ok = los_collect_ok  # these may end short of the unit's end (a wait that never returns): judged by the check
    if LOS_COLLECT_NEG == "l_list_marked":
        ok = los_oracle_ok  # the veto's PANIC ends the boot short of the unit's end: judged by the check alone
    if DOM_RET_TEST and DOM_RET_NEG == "no_reserved_check":
        # The carve return's control ends in the walk's PANIC, short of the unit's end: judged by dom_ret_test_check alone.
        ok = ret_ok
    if DOM_FREE_TEST and DOM_FREE_NEG == "free_reached":
        # The veto's control ends in its PANIC, short of the unit's end: judged by dom_free_test_check alone.
        ok = free_ok
    if DOM_PUB_TEST and dom_pub_panic_text() is not None:
        # A domain publication row that ends in its PANIC never reaches the unit's end either: it is judged by
        # dom_pub_test_check alone, whose ok already means as required.
        ok = pub_ok
    if DEAD_BRANCH in ("NL1", "NL2"):
        # The row ends in the audit's PANIC, short of the unit's end: it is judged by dead_branch_check alone.
        ok = db_verdict == "MET"
    if LINE_REC_TEST and LINE_REC_NEG in LINE_REC_NEG_PANIC:
        # So does a line record word control whose end is its PANIC (inside the line rows, before the publication rows'
        # done line): line_rec_test_check, and every publication row ok.
        pub_rows = dict(re.findall(r"^dom pub test: ([a-z_]+): [^\n]*: (ok|FAILED)$", serial, re.M))
        ok = rec_ok and set(pub_rows) == DOM_PUB_ROWS and all(v == "ok" for v in pub_rows.values())
    if ZERO_XDOM_KNEG:
        # The kernel-code NEG ends in the zero wait's PANIC, short of the unit's end: judged by zero_xdom_kneg_check
        # alone (VOID is not a pass).
        ok = kn_state == "ok"
    if GC_DRIVER_PRODUCT and GC_DRIVER_NEG == "refuse" and not board:
        # The driver's refusal ends in its PANIC, short of the unit's end (its exit, the CPUs' halt, the SMP join, and
        # the checks above that need them): the row is judged by gc_driver_check's shape alone.
        ok = drv_ok
    cas_void = False
    if CAS_UNIT:
        cas_state, cas_lines = cas_unit_check(serial)
        cas_void = cas_state == "VOID"
        ok = ok and cas_state == "ok"
        global CAS_UNIT_VOID
        CAS_UNIT_VOID = CAS_UNIT_VOID or cas_void
        print("--- cas unit %s (%s) ---\n" % (CAS_UNIT, cas_state) + "\n".join(cas_lines))
    if HBR:
        hbr_state, hbr_lines = hbr_check(serial)
        ok = ok and hbr_state == "ok"
        global HBR_VOID
        HBR_VOID = HBR_VOID or hbr_state == "VOID"
        print("--- hbr (%s) ---\n" % hbr_state + "\n".join(hbr_lines))
    if MARKQ:
        markq_state, markq_lines = markq_check(serial, MARKQ)
        ok = ok and markq_state == "ok"
        MARKQ_VOID = MARKQ_VOID or markq_state == "VOID"
        print("--- markq %s (%s) ---\n" % (MARKQ, markq_state) + "\n".join(markq_lines))
    ne_void = False
    if NE_STEP:
        ne_state, ne_lines = ne_step_check(serial)
        # A negative image ends in the closure check's PANIC, short of the unit's end (its exit, the CPUs' halt, the
        # SMP join, and the checks above that need them): it is judged by ne_step_check alone. A VOID line never hides
        # another check's FAIL.
        ne_void = ne_state == "VOID" and (ne_step_neg() or ok)
        ok = ne_state == "ok" if ne_step_neg() else ok and ne_state == "ok"
        global NE_STEP_VOID
        NE_STEP_VOID = NE_STEP_VOID or ne_void
    print("%s%s%s: %s (banner %s; output after banner ends %r; pc samples %s; %s)" % (
        isa, " " + nic if board else "", "" if cm is None else " caching-mode=" + cm,
        "VOID" if cas_void else "PASS" if ok else "VOID" if ne_void else "FAIL", "seen" if i >= 0 else "MISSING", after[-60:],
        ",".join("?" if p is None else hex(p) for p in pcs), state))
    if units_up or SNOOP_CONTROL:
        print("snoop control: %d of %d units set up say %r%s" % (
            snoop_lines, units_up, SNOOP_LINE[SNOOP_CONTROL], "" if snoop_ok else " (WRONG)"))
    if unit_lines:
        grow = re.findall(r"^stack(?: grow(?: \(tier 2\))?)?: [^\n]*$", serial, re.M)
        print("--- the unit (%s) ---\n" % ("ok" if unit_ok else "WRONG") +
              "\n".join(unit_lines + grow + re.findall(r"^scc_rt_fault: [^\n]*$", serial, re.M)))
    if tsc_line:
        print("--- counter check ---\n" + tsc_line)
    if gc_line:
        print("--- gc tables ---\n" + gc_line)
        print("--- cpu features ---\n" + cpu_line)
        print("--- mirrored lower half ---\n" + mirror_lines)
        print("--- idt ---\n" + idt_line)
        print("--- stack pool ---\n" + stack_lines)
        if pool_line:
            print("--- device memory ---\n" + pool_line)
    if nic_lines:
        print(("--- board check ---\n" if board else "--- device memory self-test ---\n"
               if nic == "devmem" else "--- virtio-net ---\n") + "\n".join(nic_lines))
    if gc_dump:
        print("--- gc dump (%s) ---\n" % ("ok" if dump_ok else "BAD SHAPE") + "\n".join(dump_lines))
    if GC_VERIFY:
        print("--- gc verify, %s (%s) ---\n" % (GC_VERIFY, "ok" if verify_ok else "FAILED") +
              "\n".join(verify_lines))
    if RECLAIM_PRODUCT and not board:
        print("--- reclaim, product (%s) ---\n" % ("ok" if rclp_ok else "FAILED" if rclp_judged else
                                                  "not judged: a mark-queue drill") + "\n".join(rclp_lines))
    if COLOUR_ALLOC_FAST and PHASE and not board:
        print("--- alloc fast colours (%s) ---\n" % ("ok" if afc_ok else "FAILED") + "\n".join(afc_lines))
    if DOM_ALLOC_AUDIT:
        print("--- domain allocation audit (%s) ---\n" % ("ok" if dau_ok else "FAILED") + "\n".join(dau_lines))
    if IRQ_TEST:
        print("--- interrupt self-test (%s) ---\n" % ("ok" if irq_ok else "FAILED") +
              "\n".join(irq_lines))
    if IR_TEST:
        print("--- interrupt remapping self-test (%s) ---\n" % ("ok" if ir_ok else "FAILED") +
              "\n".join(ir_lines))
    if IR_TABLE_TEST:
        print("--- interrupt remapping table (%s) ---\n" % ("ok" if irt_ok else "FAILED") +
              "\n".join(irt_lines))
    print("--- unit-end quiesce (%s) ---\n" % ("ok" if quiesce_ok else "FAILED") +
          "\n".join(quiesce_lines))
    if NO_INTREMAP:
        confined = re.findall(r"^dmar: confined: (?:yes|no)$", serial, re.M)
        stops = re.findall(CONFINED_STOP, serial, re.M)
        offs = re.findall(r"^irq remap: OFF \([^()\n]+\): interrupts NOT confined$", serial, re.M)
        if ALL_UNITS:
            as_required = (confined == ["dmar: confined: yes"] and len(stops) == 1 and not ok and
                           not re.search(r"^dmar: translation on", serial, re.M) and
                           not re.search(r"^pci: bus mastering on", serial, re.M))
        else:
            as_required = confined == ["dmar: confined: no"] and not stops and len(offs) >= 1
        print("--- no interrupt remapping (intremap=off) ---\n" + "\n".join(confined + stops + offs) +
              "\nno-intremap negative control (%s): %s" % (
                  "confined" if ALL_UNITS else "not confined",
                  ("failed as required" if ALL_UNITS else "went on with the OFF line, as required")
                  if as_required else "NOT as required"))
    if LINE_TEST:
        print("--- line self-test %d (%s) ---\n" % (LINE_TEST, "ok" if line_ok else "FAILED") +
              "\n".join(line_lines))
    if LINE_ENV_TEST:
        print("--- line env self-test (%s) ---\n" % ("ok" if line_env_ok else "FAILED") + "\n".join(line_env_lines))
    elif line_env_lines:
        print("--- a line env self-test line in a run without --line-env-test (FAILED) ---\n" +
              "\n".join(line_env_lines))
    if HEDGE_TEST:
        print("--- hedge self-test %d (%s) ---\n" % (HEDGE_TEST, "ok" if hedge_ok else "FAILED") +
              "\n".join(hedge_lines))
    if UNPARK_TEST:
        print("--- unpark self-test %d (%s) ---\n" % (UNPARK_TEST, "ok" if unpark_ok else "FAILED") +
              "\n".join(unpark_lines))
    if ALLOC_TEST:
        print("--- alloc self-test (%s) ---\n" % ("ok" if alloc_ok else "FAILED") +
              "\n".join(alloc_lines))
    if END_HOLD_TEST:
        print("--- end hold test %d (%s) ---\n" % (END_HOLD_TEST, "ok" if hold_ok else "FAILED") +
              "\n".join(hold_lines))
    if HEAL_TEST:
        print("--- heal self-test without DOMAINS (%s) ---\n" % ("ok" if heal_raw_ok else "FAILED") +
              "\n".join(heal_raw_lines))
    if HEAL_DRILL:
        print("--- heal drill, the E11 bridge (%s) ---\n" % ("ok" if heal_drill_ok else "FAILED") +
              "\n".join(heal_drill_lines))
    if KABI_COLOUR_TEST:
        print("--- kabi colour self-test %d (%s) ---\n" % (KABI_COLOUR_TEST,
                                                       "ok" if kabi_colour_ok else "FAILED") +
              "\n".join(kabi_colour_lines))
    if TID_TEST:
        print("--- tid test, a flip between the two spawns (%s) ---\n" % ("ok" if tid_ok else "FAILED") +
              "\n".join(tid_lines))
    if PAGE_TEST:
        print("--- page allocator self-test (%s) ---\n" % ("ok" if page_ok else "FAILED") +
              "\n".join(page_lines))
    if MARKQ_TEST == 1:
        print("--- mark queue pool self-test%s (%s) ---\n" % (" negative control " + MARKQ_NEG if MARKQ_NEG else "",
                                                        "VOID" if markq_ok and markq_void else
                                                        "ok" if markq_ok else "FAILED") + "\n".join(markq_lines))
    if THREAD_TEST:
        print("--- %s self-test (%s) ---\n" % ("slot" if THREAD_TEST == 1 else "thread",
                                                 "ok" if thread_ok else "FAILED") +
              "\n".join(thread_lines))
    if TIMER_TEST:
        print("--- timer self-test (%s) ---\n" % ("ok" if timer_ok else "FAILED") + "\n".join(timer_lines))
    if ALARM_TEST:
        print("--- alarm self-test%s (%s) ---\n" % (" negative control " + ALARM_NEG if ALARM_NEG else "",
                                                   "ok" if alarm_ok else "FAILED") + "\n".join(alarm_lines))
    if TLB_TEST:
        print("--- rule L test%s (%s) ---\n" % (" negative control " + TLB_NEG if TLB_NEG else "",
                                              "ok" if tlb_ok else "FAILED") + "\n".join(tlb_lines))
    if STACKW:
        print("--- stack window take rows%s (%s) ---\n" % (" negative control " + STACKW_NEG if STACKW_NEG else "",
                                                       sw_state) + "\n".join(sw_lines))
    if STACK_LOCK_TEST:
        print("--- stack lock test%s ---\n" % (" negative control " + STACK_LOCK_NEG if STACK_LOCK_NEG else "") +
              "\n".join(sl_lines) + "\nstack lock test: " + sl_verdict)
    if LOS_TEST:
        print("--- large-object space self-test%s (%s) ---\n" % (" negative control " + LOS_NEG if LOS_NEG else "",
                                                             "ok" if los_ok else "FAILED") + "\n".join(los_lines))
    if LOS_ALLOC is not None or LOS_PARK or LOS_PARK_NEG:
        print("--- large objects%s (%s) ---\n" % (" negative control " + LOS_PARK_NEG if LOS_PARK_NEG else "",
                                                  "ok" if los_alloc_ok else "FAILED") + "\n".join(los_alloc_lines))
    if LOS_ORACLE:
        print("--- large objects under the oracle%s (%s) ---\n" % (" negative control " + LOS_COLLECT_NEG if LOS_COLLECT_NEG else "",
                                                               "ok" if los_oracle_ok else "FAILED") + "\n".join(los_oracle_lines))
    if LOS_COLLECT or LOS_HEAL_REC:
        print("--- large objects collected%s (%s) ---\n" % (" negative control " + LOS_COLLECT_NEG if LOS_COLLECT_NEG else "",
                                                            "ok" if los_collect_ok else "FAILED") + "\n".join(los_collect_lines))
    if DOM_PUB_TEST:
        print("--- domain publication self-test%s (%s) ---\n" % (" negative control " + DOM_PUB_NEG if DOM_PUB_NEG else "",
                                              "ok" if pub_ok else "FAILED") + "\n".join(pub_lines))
    if LINE_HEAL_TEST:
        print("--- line handler heal self-test%s (%s) ---\n" % (" under " + LINE_REC_NEG if LINE_REC_NEG else "",
                                                             heal_state) + "\n".join(rec_lines))
    elif LINE_REC_TEST:
        print("--- line record word self-test%s (%s) ---\n" % (" negative control " + LINE_REC_NEG if LINE_REC_NEG else "",
                                                           "ok" if rec_ok else "FAILED") + "\n".join(rec_lines))
    if STACKB_TEST:
        print("--- tier-2 charge words self-test%s%s (%s) ---\n" % (
            "" if STACKB_MODE == 1 else " mode %d smp %d" % (STACKB_MODE, X64_CPUS),
            " negative control " + STACKB_NEG if STACKB_NEG else "", sb_state) + "\n".join(sb_lines))
    if NE_STEP:
        print("--- name-edge step driver %s%s (%s) ---\n" % (NE_STEP, ", negative image" if ne_step_neg() else "",
                                                          ne_state) + "\n".join(ne_lines))
    if DOM_RET_TEST:
        print("--- carve return self-test%s (%s) ---\n" % (" negative control " + DOM_RET_NEG if DOM_RET_NEG else "",
                                                       "ok" if ret_ok else "FAILED") + "\n".join(ret_lines))
    if DOM_FREE_TEST:
        print("--- record free self-test%s (%s) ---\n" % (" negative control " + DOM_FREE_NEG if DOM_FREE_NEG else "",
                                                      "ok" if free_ok else "FAILED") + "\n".join(free_lines))
    if HEAP_TEST:
        print("--- heap self-test%s (%s) ---\n" % (" negative control " + HEAP_NEG if HEAP_NEG else "",
                                               "ok" if heap_ok else "FAILED") + "\n".join(heap_lines))
    if RSEQ_TEST:
        print("--- restartable sequences test%s, %s (%s) ---\n" %
              (" negative control " + RSEQ_NEG if RSEQ_NEG else "",
               "-accel tcg,one-insn-per-tb=on" if TCG_INSN_TB else "-accel tcg (tb_ctl)",
               "ok" if rseq_ok else "FAILED") + "\n".join(rseq_lines))
    if isa == "x64" and not board:
        print("--- smp%s (%s) ---\n" % (" negative control " + SMP_NEG if SMP_NEG else "",
                                       "ok" if smp_ok else "FAILED") + "\n".join(smp_lines))
    if UNIT_STOP_TEST:
        print("--- unit stop test %d%s (%s) ---\n" % (UNIT_STOP_TEST, " negative control " + UNIT_STOP_NEG if UNIT_STOP_NEG else "",
                                                     "ok" if stop_ok else "FAILED") + "\n".join(stop_lines))
    if park_line:
        print("--- park ---\n" + park_line)
    if kexit_line:
        print("--- kernel thread exits ---\n" + kexit_line)
    # The thread routines' counts and park's, when the unit spawned (thread_x64.h).
    tl = re.findall(r"^(?:threads: spawns|park: calls) [^\n]*$", serial, re.M)
    if tl and not park_line:
        print("--- threads ---\n" + "\n".join(tl))
    if not cpu_ok and dis:
        print("--- bytes from pc-4 ---\n" + dis)
    if phase_neg is not None:
        ok = phase_neg
    if not ok:
        print("--- serial (tail) ---\n" + serial[-2000:])
    # KRAKEN_SERIAL_COPY=FILE keeps the whole serial output (for the frame allocator's evidence).
    if os.environ.get("KRAKEN_SERIAL_COPY"):
        # "{cm}" in FILE (DOMAINS K6a evidence): one file per caching mode.
        with open(os.environ["KRAKEN_SERIAL_COPY"].replace("{cm}", str(cm)), "w", errors="replace") as f:
            f.write(serial)
    shutil.rmtree(tmp, ignore_errors=True)
    return ok



def reclaim_test_check(serial):
    """--reclaim: the end line (reclaim_x64.cc, ReclaimReport), with the L part a LOS image appends, and no oracle veto.
    Under --allthreads 2 (the audit) nothing is released and the audit line follows the end line. Otherwise the
    release --reclaim-expect names: s, released groups > 0; l, the L part present with L released > 0; both, each."""
    rm = re.search(r"^reclaim: cycles [0-9a-f]+ \(no snapshot [0-9a-f]+\), candidates [0-9a-f]+, dead [0-9a-f]+ "
                   r"\(groups [0-9a-f]+\), refused cycles [0-9a-f]+ \(mask [0-9a-f]+\), stale lists [0-9a-f]+, "
                   r"not listed [0-9a-f]+, demand collections [0-9a-f]+, lists released [0-9a-f]+, "
                   r"released [0-9a-f]+ \(groups ([0-9a-f]+)\), oracle vetoes 0"
                   r"(?:; L candidates [0-9a-f]+, L dead [0-9a-f]+ \(young [0-9a-f]+\), "
                   r"L released ([0-9a-f]+))?$", serial, re.M)  # the L part: LOS images
    line = rm.group(0) if rm else "reclaim: line MISSING or malformed"
    if ALLTHREADS == 2:
        am = re.search(r"^reclaim: audit: audits [0-9a-f]+ \(complete [0-9a-f]+, incomplete [0-9a-f]+\), [^\n]*"
                       r"unmarked candidate 0, [^\n]*lists dropped unreleased [0-9a-f]+$", serial, re.M)
        ok = rm is not None and int(rm.group(1), 16) == 0 and am is not None
        return ok, [line, am.group(0) if am else "reclaim: audit: line MISSING or malformed",
                    "reclaim: groups released 0, audit line: " + ("ok" if ok else "FAILED")]
    s_ok = rm is not None and int(rm.group(1), 16) > 0
    l_ok = rm is not None and rm.group(2) is not None and int(rm.group(2), 16) > 0
    ok, what = {"s": (s_ok, "groups released > 0"), "l": (l_ok, "L released > 0"),
                "both": (s_ok and l_ok, "groups released > 0 and L released > 0")}[RECLAIM_EXPECT]
    return ok, [line, "reclaim: %s: %s" % (what, "ok" if ok else "FAILED")]


def reclaim_product_check(serial):
    """--reclaim-product: the end line, the driver's line and the heap's line (reclaim_x64.cc, ReclaimReport),
    each exactly once, and no "release: rounds" line. Lists and groups released > 0, the groups equal to the
    end line's released groups, nothing refused, rescan_capped 0 (with DOMAINS as without). Under
    MARKER_DOM_HOLD: nothing released, every armed list refused (held victim).
    --gc-driver-empty-list: the groups may be 0 (lists still > 0).
    --reclaim-product-quiet adds: refused cycles 0, no group 0 and run windows refused 0. refused (unrun child) is 0, except
    under --gc-driver-neg-unrun-child (nothing released, refused (unrun child) >= 1, test words >= 1),
    --gc-driver-unrun-real (groups may be 0; refused (unrun child) >= 1, test words >= 1, decided on path 4, released
    two or more generations after it; no decided cycle FAILs as VOID) and --unrun-data (data). --gc-driver-unrun-interior:
    refused (unrun child) 0, test words >= 1. The wait line, exactly once: its
    waits are its block, run and capped re-waits; --alloc-waits adds waits > 0, every wake by a settle and none waiting;
    --alloc-wait-force-capped adds capped re-waits >= 1; --alloc-wait-early-wake takes wakes > wakes by a settle in the place
    of every wake by a settle. The retake line, exactly once: checked = same generation (at an
    abort, where another CPU's take may be in flight, checked <= same generation), young <= checked, same generation <=
    retakes, by another CPU <= retakes; --alloc-retakes adds retakes and by another CPU >= 1 and young = checked = same
    generation. A PANIC "a released group taken before its generation's heal TAMS was armed" FAILs by name."""
    early = "reclaim: a released group taken before its generation's heal TAMS was armed"
    if early in serial:
        return False, ["reclaim: PANIC \"%s\"" % early]
    h = r"([0-9a-f]+)"
    end = re.findall(r"^reclaim: cycles [0-9a-f]+ \(no snapshot [0-9a-f]+\), candidates [0-9a-f]+, dead [0-9a-f]+ "
                     r"\(groups [0-9a-f]+\), refused cycles " + h + r" \(mask [0-9a-f]+\), stale lists [0-9a-f]+, not listed "
                     r"[0-9a-f]+, demand collections 0, lists released " + h + r", released [0-9a-f]+ \(groups " + h +
                     r"\), oracle vetoes 0(?:; L candidates [0-9a-f]+, L dead [0-9a-f]+ \(young [0-9a-f]+\), "
                     r"L released [0-9a-f]+)?$", serial, re.M)  # the L part: LOS images (ReclaimReport)
    drv = re.findall(r"^reclaim: released by the driver: lists " + h + r", groups " + h + r", refused \(pair coverage\) " +
                     h + r", refused \(held victim\) " + h + r", refused \(unrun child\) " + h + r"$", serial, re.M)
    tw = re.findall(r"^reclaim: unrun-child test words " + h + r"$", serial, re.M)
    real = re.findall(r"^reclaim: unrun-child test words " + h + r"; decided at " + h + r" \(path " + h + r", listed " + h +
                      r"\), released at " + h + r", object " + h + r" group " + h + r", skipped " + h +
                      r"(?:: [0-9a-f]+/[0-9a-f]+(?:, [0-9a-f]+/[0-9a-f]+)*)?$", serial, re.M)
    hold = re.findall(r"^reclaim: unrun-hold: held at " + h + r", released at " + h + r", mark ends held " + h +
                      r", lists while held " + h + r", unrun refusals while held " + h + r"$", serial, re.M)
    yhold = re.findall(r"^reclaim: yield-hold: forced " + h + r", missed " + h + r", early " + h + r", held at " + h +
                       r", released at " + h + r", mark ends held " + h + r"$", serial, re.M)
    if GC_DRIVER_UNRUN_REAL:
        tw = [r[0] for r in real] + tw
    elif real:
        tw = tw + [r[0] for r in real]
    unrun_test = GC_DRIVER_NEG == "unrun_child" or GC_DRIVER_UNRUN_INTERIOR or GC_DRIVER_UNRUN_REAL
    hp = re.findall(r"^heap: rescans " + h + r", rescan_capped " + h + r", no group " + h + r", run windows refused " + h + r"$",
                    serial, re.M)
    wt = re.findall(r"^wait: waits " + h + r" \(block " + h + r", run " + h + r", capped re-waits " + h + r"\), wakes " + h +
                    r" \(by a settle " + h + r"\), refused after a wait " + h + r", reaped while waiting " + h +
                    r", waiting at the report " + h + r"$", serial, re.M)
    rt = re.findall(r"^reclaim: retakes " + h + r" \(by another CPU " + h + r", same generation " + h + r"\), young " + h +
                    r" of checked " + h + r"$", serial, re.M)
    rounds = len(re.findall(r"^release: rounds", serial, re.M))
    if (len(end) != 1 or len(drv) != 1 or len(hp) != 1 or len(wt) != 1 or len(rt) != 1 or len(tw) != (1 if unrun_test else 0)
            or len(real) != (1 if GC_DRIVER_UNRUN_REAL else 0) or len(hold) != (1 if GC_DRIVER_UNRUN_HOLD else 0)
            or len(yhold) != (1 if GC_DRIVER_YIELD_HOLD else 0)):
        return False, ["reclaim: lines MISSING, malformed or repeated (end %d, driver %d, heap %d, wait %d, retakes %d, unrun-child"
                       " test words %d, of them with the decided cycle %d, unrun-hold %d, yield-hold %d)"
                       % (len(end), len(drv), len(hp), len(wt), len(rt), len(tw), len(real), len(hold), len(yhold))]
    refused_cycles, consumed, released = (int(x, 16) for x in end[0])
    lists, groups, pair, held, unrun = (int(x, 16) for x in drv[0])
    test_words = int(tw[0], 16) if tw else 0
    capped, no_group, run_refused = (int(x, 16) for x in hp[0][1:])
    if MARKER_DOM_HOLD:
        ok = lists == 0 and groups == 0 and consumed == 0 and held > 0 and pair == 0
        want = "released 0, refused (held victim) > 0, refused (pair coverage) 0"
        if not UNRUN_DATA:
            ok = ok and unrun == 0
            want += ", refused (unrun child) 0"
    elif MARKER_NEG == 10:
        # MARKER_NEG=no_field_recolour leaves scanned fields on their old colour, which the heal's gate word counts
        # (stale fields; marker_heal_x64.cc, MarkHealReclaimGate): every list is refused by that word alone.
        mask = re.findall(r"^reclaim: cycles [^\n]*, refused cycles [0-9a-f]+ \(mask ([0-9a-f]+)\)", serial, re.M)
        ok = (lists == 0 and groups == 0 and consumed == 0 and pair == 0 and held == 0 and refused_cycles >= 1 and
              mask == ["8000"])
        want = "released 0, refused cycles >= 1, mask 8000 (the heal's gate word alone)"
        if not UNRUN_DATA:
            ok = ok and unrun == 0
            want += ", refused (unrun child) 0"
    elif GC_DRIVER_NEG == "unrun_child":
        ok = lists == 0 and groups == 0 and consumed == 0 and pair == 0 and held == 0 and unrun >= 1 and test_words >= 1
        want = "released 0, refused (unrun child) >= 1, test words >= 1"
    else:
        ok = (lists > 0 and (groups > 0 or GC_DRIVER_EMPTY_LIST or GC_DRIVER_UNRUN_REAL or GC_DRIVER_UNRUN_HOLD or GC_DRIVER_YIELD_HOLD) and lists == consumed and groups == released and pair == 0
              and held == 0 and capped == 0)
        want = (("lists > 0" if GC_DRIVER_EMPTY_LIST or GC_DRIVER_UNRUN_REAL or GC_DRIVER_UNRUN_HOLD or GC_DRIVER_YIELD_HOLD
                 else "lists and groups > 0") +
                ", equal to the end line's, refused 0, rescan_capped 0")
        if GC_DRIVER_UNRUN_INTERIOR:
            ok = ok and unrun == 0 and test_words >= 1
            want += ", refused (unrun child) 0, test words >= 1"
        elif GC_DRIVER_UNRUN_REAL:
            words, decided, path, listed, released_at, obj, group, skips = (int(x, 16) for x in real[0])
            ok = (ok and unrun >= 1 and words >= 1 and decided != 0 and path == 4 and released_at >= decided + 2)
            want += (", refused (unrun child) >= 1, test words >= 1, decided on path 4, released at >= decided + 2"
                     " (decided %d, path %d, listed %d, released at %d, object %x, group %x, skipped %d)"
                     % (decided, path, listed, released_at, obj, group, skips))
            if decided == 0:
                want += " VOID: no decided cycle"
        elif not UNRUN_DATA:
            ok = ok and unrun == 0
            want += ", refused (unrun child) 0"
        if GC_DRIVER_UNRUN_HOLD:
            held_at, released_at, held_ends, held_lists, held_unrun = (int(x, 16) for x in hold[0])
            want += (" (unrun-hold: held at %d, released at %d, mark ends held %d, lists while held %d, unrun refusals"
                     " while held %d)" % (held_at, released_at, held_ends, held_lists, held_unrun))
        if GC_DRIVER_YIELD_HOLD:
            forced, missed, early, held_at, released_at, held_ends = (int(x, 16) for x in yhold[0])
            want += (" (yield-hold: forced %d, missed %d, early %d, held at %d, released at %d, mark ends held %d)"
                     % (forced, missed, early, held_at, released_at, held_ends))
    ok = ok and rounds == 0
    want += ", no release: rounds line"
    if RECLAIM_PRODUCT_QUIET:
        ok = ok and refused_cycles == 0 and no_group == 0 and run_refused == 0
        want += ", refused cycles 0, no group 0, run windows refused 0"
    waits, wblock, wrun, capped_rewaits, wakes, settle_wakes, after, reaped, waiting = (int(x, 16) for x in wt[0])
    ok = ok and waits == wblock + wrun + capped_rewaits
    want += ", waits = block + run + capped re-waits"
    if ALLOC_WAITS and not ALLOC_WAIT_EARLY_WAKE:
        ok = ok and waits > 0 and wakes == settle_wakes and waiting == 0
        want += ", waits > 0, every wake by a settle, none waiting"
    if ALLOC_WAIT_EARLY_WAKE:
        ok = ok and waits > 0 and wakes > settle_wakes and (waiting == 0 or not ALLOC_WAITS)
        want += ", waits > 0, wakes > wakes by a settle" + (", none waiting" if ALLOC_WAITS else "")
    if ALLOC_WAIT_FORCE_CAPPED:
        ok = ok and capped_rewaits >= 1
        want += ", capped re-waits >= 1"
    retakes, other, same, young, checked = (int(x, 16) for x in rt[0])
    aborted = re.search(r"^scc_rt_abort: code ", serial, re.M) is not None
    ok = (ok and (checked <= same if aborted else checked == same) and young <= checked and same <= retakes
          and other <= retakes)
    want += ((", checked <= same generation (abort)" if aborted else ", checked = same generation") +
             ", young <= checked, same generation and by another CPU <= retakes")
    if ALLOC_RETAKES:
        ok = ok and retakes >= 1 and other >= 1 and young == checked == same
        want += ", retakes and by another CPU >= 1, young = checked = same generation (same generation %d)" % same
    counts = ("lists %d, groups %d, refused (pair coverage) %d, refused (held victim) %d, refused (unrun child) %d; refused cycles %d; "
              "rescan_capped %d, no group %d, run windows refused %d; release: rounds lines %d%s"
              % (lists, groups, pair, held, unrun, refused_cycles, capped, no_group, run_refused, rounds,
                 "; unrun-child test words %d" % test_words if unrun_test else ""))
    waited = ("wait: waits %d (block %d, run %d, capped re-waits %d), wakes %d (by a settle %d), refused after a wait %d, "
              "reaped %d, waiting %d" % (waits, wblock, wrun, capped_rewaits, wakes, settle_wakes, after, reaped, waiting))
    retaken = ("reclaim: retakes %d (by another CPU %d, same generation %d), young %d of checked %d"
               % (retakes, other, same, young, checked))
    return ok, [counts, waited, retaken, want + ": " + ("ok" if ok else "FAILED")]



def alloc_fast_colours_check(serial):
    """Slot 0 SccRtAllocFast under --colours: the alloc line, its block bytes past the slow path's (the fast path's:
    > 0, or 0 under --alloc-fast-neg slow or --no-unit-alloc), and, in the marker's image, `marker clamp: lost 0`.
    (ok, lines). The abort's end prints neither line (PhaseReport, which prints both, is the exit's report): absent
    as declared, as phase_check's abort end."""
    if GC_DRIVER_PRODUCT and UNIT["end"][0] == "abort":
        present = [l for l in (r"^alloc: fast colours, ", r"^marker clamp: ") if re.search(l, serial, re.M)]
        return not present, ["alloc: abort end: no alloc or clamp line (%s)" % ("absent, as declared" if not present else
                                                                                "a line present: FAILED")]
    am = re.search(r"^alloc: fast colours, slow calls ([0-9a-f]+), slow block bytes ([0-9a-f]+), run bytes ([0-9a-f]+), "
                   r"block bytes ([0-9a-f]+)$", serial, re.M)
    cm = re.search(r"^marker clamp: lost ([0-9a-f]+)$", serial, re.M)
    lines = [am.group(0) if am else "alloc: line MISSING or malformed"]
    ok = am is not None
    if GC_MARKER_TEST == 2:
        lines.append(cm.group(0) if cm else "marker clamp: line MISSING or malformed")
        ok = ok and cm is not None and int(cm.group(1), 16) == 0
    if am is not None:
        b, t = int(am.group(2), 16), int(am.group(4), 16)
        fast = t - b
        zero = ALLOC_FAST_NEG_SLOW or NO_UNIT_ALLOC
        want = ("fast bytes 0 (slow NEG)" if ALLOC_FAST_NEG_SLOW else "fast bytes 0 (no unit allocation)" if zero
                else "fast bytes > 0")
        good = fast == 0 if zero else fast > 0
        lines.append("alloc: fast bytes %x, %s: %s" % (fast, want, "ok" if good else "FAILED"))
        ok = ok and good
    return ok, lines


def dom_alloc_audit_check(serial):
    """--dom-alloc-audit: DomAllocReport's over-bumps (dom_alloc_x64.cc, at every unit end, --phase or not) and,
    where slot 0 is SccRtAllocFast, the asm's in-flight audit. (ok, lines)."""
    om = re.search(r"^domains: .*; over-bumps ([0-9a-f]+)$", serial, re.M)
    neg = RSEQ_NEG == "no_kernel_window"
    n = int(om.group(1), 16) if om else None
    # Under the window's NEG the over-bump (a publication's refund met by a bump) is reported, not judged: the
    # NEG's evidence is the in-flight audit below. Otherwise it is judged 0.
    ok = om is not None and (neg or n == 0)
    lines = [(om.group(0) if om else "domains: allocation line with over-bumps MISSING") + ", want " +
             ("any (no_kernel_window NEG: reported)" if neg else "0") + ": " + ("ok" if ok else "FAILED")]
    if not COLOUR_ALLOC_FAST:  # the in-flight audit is the asm's
        return ok, lines
    # The in-flight audit (alloc_fast_x64.asm after SccRtAllocFast's commit; the rseq line): bumps decided on a lim an
    # interrupt lowered inside the window and not sent to its exit. Want 0, or > 0 under RSEQ_NEG=no_kernel_window.
    rm = re.search(r"^" + RSEQ_REPORT_LINE + r"$", serial, re.M)
    b = int(rm.group(8), 16) if rm and rm.group(8) is not None else None
    good = b is not None and ((b > 0) if neg else (b == 0))
    lines.append("rseq: in-flight bumps %s, want %s: %s" % ("%x" % b if b is not None else "MISSING",
                 "> 0 (no_kernel_window NEG)" if neg else "0", "ok" if good else "FAILED"))
    return ok and good, lines


def main():
    if sys.argv[1:] == ["--self-test"]:
        sys.exit(0 if self_test() else 1)
    refusal = socket_path_refusal(smoke_socket_paths())
    if refusal:
        sys.exit("qemu_smoke: " + refusal)
    if not QDIR:
        sys.exit("qemu_smoke: set KRAKEN_QEMU_DIR to the directory holding "
                 "qemu-system-x86_64, qemu-system-aarch64 and fw/edk2-aarch64-code.fd")
    args = sys.argv[1:]
    if "--dmar-await-test" in args:
        global AWAIT_TEST
        AWAIT_TEST = True
        args.remove("--dmar-await-test")
        wait = 20.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --dmar-await-test is x64 only and takes only --wait")
        sys.exit(0 if await_test(wait) else 1)
    # The image class, as build.sh picks it: with no image-class flag (those that
    # name build.sh's collector-class knobs, below), the image is the collecting default
    # (GC_MARKER=1 GC_RECLAIM=1 COLOURS=1 PHASE_HS=1 DRIVE_POLICY=always DOMAINS=1), judged with the flags that name
    # it. --nocollect-test and --nodomains-test name build.sh's two test recipes and take no class flag; any class
    # flag given keeps its meaning, the others off, as build.sh does for a recipe that names a class knob.
    class_flags = ("--domains", "--dom-test", "--drive", "--drive-never", "--drive-in-cycle", "--colours", "--phase",
                   "--marker-image", "--gc-marker-image", "--gc-marker-test", "--reclaim", "--reclaim-product")
    given = [f for f in class_flags if f in args]
    recipe = [f for f in ("--nocollect-test", "--nodomains-test") if f in args]
    if recipe:
        if len(recipe) > 1 or given:
            sys.exit("qemu_smoke: --nocollect-test and --nodomains-test each name the whole image: one, with no "
                     + ", ".join(class_flags))
        args.remove(recipe[0])
        if recipe[0] == "--nodomains-test":
            args += ["--drive", "--colours", "--phase", "--gc-marker-image", "--reclaim-product", "--gc-driver-product"]
    elif not given:
        args += ["--domains", "--drive", "--colours", "--phase", "--marker-image", "--reclaim-product",
                 "--gc-driver-product"]
    global UNIT_PERMS, UNIT_PERM_TEST, UNIT_PERMS_NEG
    if "--unit-perms" in args:
        args.remove("--unit-perms")
    if "--no-unit-perms" in args:
        args.remove("--no-unit-perms")
        UNIT_PERMS = False
    for flag in ("--unit-perm-test", "--unit-perms-neg"):
        if flag in args:
            k = args.index(flag)
            args.pop(k)
            n = int(args.pop(k))
            UNIT_PERMS = True
            if flag == "--unit-perm-test":
                UNIT_PERM_TEST = n
            else:
                UNIT_PERMS_NEG = n
    # Without NX nothing is execute-disable: tests 2, 4, 6 and 8 (calls into data, or into the text at its
    # identity address) and UNIT_PERMS_NEG=no_ap_nxe (2) test an execute-disable or NXE fault that cannot
    # happen, so they mean nothing on --no-nx.
    if NO_NX and (UNIT_PERM_TEST in (2, 4, 6, 8) or UNIT_PERMS_NEG == 2):
        sys.exit("qemu_smoke: --unit-perm-test 2/4/6/8 and --unit-perms-neg 2 need NX; not with --no-nx")
    if UNIT_PERM_TEST or UNIT_PERMS_NEG:
        wait = 40.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if "--smp" in args:
            k = args.index("--smp")
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --unit-perm-test/--unit-perms-neg are x64 only and take only --wait")
        sys.exit(0 if unit_perms_fault_test(wait) else 1)
    global MS_NEG, MS_TEST
    for flag in ("--ms-neg", "--ms-test"):
        if flag in args:
            k = args.index(flag)
            args.pop(k)
            n = int(args.pop(k))
            if flag == "--ms-neg":
                if n not in MS_NEG_RULE:
                    sys.exit("qemu_smoke: --ms-neg takes 1 to 9")
                MS_NEG = n
            else:
                if n not in (1, 2):
                    sys.exit("qemu_smoke: --ms-test takes 1 or 2")
                MS_TEST = n
    if MS_NEG or MS_TEST == 2:
        wait = 40.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --ms-neg/--ms-test 2 are x64 only and take only --wait")
        sys.exit(0 if ms_fault_test(wait) else 1)
    if "--stack-neg-nomem" in args:
        global STACK_NEG_NOMEM
        STACK_NEG_NOMEM = True
        args.remove("--stack-neg-nomem")
        wait = 60.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --stack-neg-nomem is x64 only and takes only --wait")
        sys.exit(0 if stack_nomem_test(wait) else 1)
    if "--w16-neg" in args:
        k = args.index("--w16-neg")
        args.pop(k)
        wait = 30.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --w16-neg is x64 only and takes only --wait")
        sys.exit(0 if w16_neg_test(wait) else 1)
    if "--db-test" in args:
        global DB_TEST
        DB_TEST = True
        args.remove("--db-test")
        wait = 600.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --db-test is x64 only and takes only --wait")
        sys.exit(0 if db_test(wait) else 1)
    if "--xhc" in args:
        k = args.index("--xhc")
        args.pop(k)
        neg = k < len(args) and args[k] == "evro"
        if neg:
            args.pop(k)
        disk = args.pop(k) if not neg and k < len(args) and args[k] in XHC_DISK_MK else None
        wneg = disk == "fat32" and k < len(args) and args[k] == "wneg"
        if wneg:
            args.pop(k)
        dom = "--domains" in args
        if dom:
            args.remove("--domains")
        wait = 300.0
        if "--wait" in args:
            k = args.index("--wait")
            wait = float(args[k + 1])
            del args[k:k + 2]
        if args != ["x64"]:
            sys.exit("qemu_smoke: --xhc [evro | fat32 [wneg] | <disk mode: %s>] is x64 only and takes only --nocollect-test "
                     "or --domains, and --wait" % " | ".join(m for m in XHC_DISK_MK if m != "fat32"))
        xhc_setup(dom, disk, wneg)
        sys.exit(0 if xhc_test(wait, neg, dom) else 1)
    if "--snoop-control" in args:
        global SNOOP_CONTROL
        SNOOP_CONTROL = True
        args.remove("--snoop-control")
    if "--unit-out" in args:
        k = args.index("--unit-out")
        UNIT["out"] = codecs.escape_decode(args[k + 1].encode())[0]
        del args[k:k + 2]
    global UNIT_TRAP_PATCH, UNIT_TRAP_NEG, UNIT_TRAP_LATE, UNIT_TRAP_LINE, UNIT_TRAP_STK
    if "--unit-trap-stk" in args:
        args.remove("--unit-trap-stk")
        UNIT_TRAP_STK = True
    if "--unit-trap-late" in args:
        args.remove("--unit-trap-late")
        UNIT_TRAP_LATE = True
    if "--unit-trap-line" in args:
        args.remove("--unit-trap-line")
        UNIT_TRAP_LINE = True
    if "--unit-trap-patch" in args:
        k = args.index("--unit-trap-patch")
        UNIT_TRAP_PATCH = args[k + 1]
        if UNIT_TRAP_PATCH not in ("ud2", "pf", "rsp", "fs", "icebp", "tf", "thr"):
            sys.exit("qemu_smoke: --unit-trap-patch ud2|pf|rsp|fs|icebp|tf|thr")
        del args[k:k + 2]
    if "--unit-trap-neg" in args:
        k = args.index("--unit-trap-neg")
        UNIT_TRAP_NEG = args[k + 1]
        if UNIT_TRAP_NEG not in ("no_route", "fs_tcb"):
            sys.exit("qemu_smoke: --unit-trap-neg no_route|fs_tcb")
        del args[k:k + 2]
    if "--unit-end" in args:
        k = args.index("--unit-end")
        kind, _, value = args[k + 1].partition(":")
        value, _, cause = value.partition(":")
        if kind not in TERMINAL_LINE:
            sys.exit("qemu_smoke: --unit-end KIND:N, KIND one of " + ", ".join(TERMINAL_LINE))
        if value == "failed" and kind != "exit":
            sys.exit("qemu_smoke: --unit-end failed is exit:failed")
        if cause and (kind != "abort" or abort_cause_id(cause) is None):
            sys.exit("qemu_smoke: --unit-end abort:K:CAUSE, CAUSE one of " + ", ".join(ABORT_CAUSES) +
                     " (+wait for the allocation wait's final refusal)")
        UNIT["end"] = (kind, value if value == "failed" else int(value, 0))
        if cause:
            UNIT["cause"] = abort_cause_id(cause)
        del args[k:k + 2]
    wait = 20.0
    if "--wait" in args:
        k = args.index("--wait")
        wait = float(args[k + 1])
        del args[k:k + 2]
    global TSC_EXPECT
    if "--tsc-expect" in args:
        k = args.index("--tsc-expect")
        TSC_EXPECT = args[k + 1]
        del args[k:k + 2]
    nic = None
    for flag, kind in (("--nic", "plain"), ("--nic-page-per-vq", "page-per-vq"),
                       ("--nic-root-port", "root-port")):
        if flag in args:
            nic = kind
            args.remove(flag)
    reload_test = "--reload-test" in args
    if reload_test:
        args.remove("--reload-test")
    gc_dump = "--gc-dump" in args
    if gc_dump:
        args.remove("--gc-dump")
    global GC_VERIFY
    for flag, mode in (("--gc-verify", "any"), ("--gc-verify-strict", "strict"),
                       ("--gc-verify-neg", "neg")):
        if flag in args:
            GC_VERIFY = mode
            args.remove(flag)
    if GC_VERIFY and gc_dump:
        sys.exit("qemu_smoke: --gc-verify* and --gc-dump need different images")
    if "--gc-allcpu" in args:
        global GC_ALLCPU
        k = args.index("--gc-allcpu")
        if k + 1 >= len(args) or args[k + 1] not in ("1", "2") or GC_VERIFY != "any":
            sys.exit("qemu_smoke: --gc-allcpu 1|2 goes with --gc-verify")
        GC_ALLCPU = int(args[k + 1])
        del args[k:k + 2]
    board = "--board-check" in args
    if board:
        args.remove("--board-check")
    global BOARD_NO_DMA, BOARD_INV_TIME
    for flag in ("--board-no-dma", "--board-inv-time"):
        if flag in args:
            args.remove(flag)
            if not board:
                sys.exit("qemu_smoke: %s only with --board-check" % flag)
            if flag == "--board-no-dma":
                BOARD_NO_DMA = True
            else:
                BOARD_INV_TIME = True
    if board:
        if nic is not None or gc_dump:
            sys.exit("qemu_smoke: --board-check brings its own devices; no --nic* or --gc-dump")
    global D2
    global IOAPIC_TEST
    if "--ioapic-test" in args:
        args.remove("--ioapic-test")
        IOAPIC_TEST = True
    if "--d2" in args:
        args.remove("--d2")
        if "--devmem" not in args:
            sys.exit("qemu_smoke: --d2 only with --devmem")
        D2 = True
    if "--devmem" in args:
        args.remove("--devmem")
        if nic is not None or gc_dump or board:
            sys.exit("qemu_smoke: --devmem brings its own devices; no --nic*, --gc-dump or "
                     "--board-check")
        nic = "devmem"
    global K6_SUFFIX, ACS_TOPO
    if "--acs-topo" in args:
        k = args.index("--acs-topo")
        ACS_TOPO = args[k + 1]
        if ACS_TOPO not in ACS_TOPOS or nic != "devmem" or "--k6" not in args:
            sys.exit("qemu_smoke: --acs-topo rp|sw|rp0|rcmf, with --devmem and --k6")
        del args[k:k + 2]
    global IRQ_TEST, PARK_CALLS, LINE_TEST, LEND_MODE, IR_TEST, DMAR_NEG, ALL_UNITS, REG_INVAL, UNPARK_TEST, HEDGE_TEST
    global ALLOC_TEST, ALLOC_PLACE_COUNT
    global NO_INTREMAP
    global IR_BLOCKING
    global FW_QI_TEST
    global END_HOLD_TEST
    global FRAME_RUN
    global PAGE_TEST, FRAME_TEST, THREAD_TEST, DOMAINS_ON, DOM_TEST, DOM_SPAWNS, K5_NEG, K4_NEG, K4_SLAB_STRICT, K7BR_PROBE, FR_NEG, K7_NEG, K5_HANDOFF, K7B, GLIVE_ROW, GLIVE_NEG, GLIVE_W
    global CARVE_NEG, FRAME_PERM_NEG, HEAP_TIME, STAT_NEG, DEBUG_ASSERT
    global PAIR_NEG
    global K10_SLOT_FAULT, DOM_NEG, HEAL_FAULT, HEAL_NEG, HEAL_TEST, HEAL_DRILL, HEAL_DRILL_COUNTS, HEAL_NEG_RAW, HEAL_T20, HEAL_NEG_ROUND, HEAL_TIMING
    global HEAL_T24, HEAL_NEG_CNT
    global STACK_NEG
    global PCI_NEG
    if "--pci-neg" in args:
        k = args.index("--pci-neg")
        PCI_NEG = args[k + 1]
        if PCI_NEG not in PCI_NEGS:
            sys.exit("qemu_smoke: --pci-neg " + "|".join(PCI_NEGS))
        del args[k:k + 2]
    if "--stack-neg" in args:
        args.remove("--stack-neg")
        STACK_NEG = True
    global THREAD_NEG
    if "--thread-test" in args:
        k = args.index("--thread-test")
        args.pop(k)
        THREAD_TEST = 1
        if k < len(args) and args[k] in ("2", "3", "4", "5", "6", "7"):
            THREAD_TEST = int(args.pop(k))
            UNIT["out"], UNIT["end"] = b"", (("utrap", 14) if UNIT_TRAP_STK and THREAD_TEST == 4 else ("exit", 0))
    global TIMER_LAPIC
    if "--timer-lapic" in args:
        args.remove("--timer-lapic")
        TIMER_LAPIC = True
    global SMP_TEST, SMP_NEG, SMP_PARK_RACE, SPAWN_NEG, LINE_PLACE, LINE_CAP, LINE_CAP_NEG
    if "--spawn-neg" in args:
        k = args.index("--spawn-neg")
        args.pop(k)
        SPAWN_NEG = args.pop(k) if k < len(args) else ""
        if SPAWN_NEG not in ("idle_noclaim", "glive_plain", "home_skip", "hand_as_wake", "take_order", "drop_wake"):
            sys.exit("qemu_smoke: --spawn-neg idle_noclaim, glive_plain, home_skip, hand_as_wake, take_order "
                     "or drop_wake")
        if THREAD_TEST != 7:
            sys.exit("qemu_smoke: --spawn-neg goes with --thread-test 7")
    global SPAWN_STORM
    if "--spawn-storm" in args:
        args.remove("--spawn-storm")
        SPAWN_STORM = True
        if THREAD_TEST != 7:
            sys.exit("qemu_smoke: --spawn-storm goes with --thread-test 7")
    if SPAWN_STORM != (SPAWN_NEG == "drop_wake") and SPAWN_NEG is not None:
        sys.exit("qemu_smoke: with --spawn-storm, --spawn-neg drop_wake only; drop_wake goes with --spawn-storm")
    global SPAWN_LAT
    if "--spawn-lat" in args:
        k = args.index("--spawn-lat")
        args.pop(k)
        SPAWN_LAT = args.pop(k) if k < len(args) else ""
        if SPAWN_LAT not in ("1", "slot_spin"):
            sys.exit("qemu_smoke: --spawn-lat 1 or slot_spin")
        if THREAD_TEST != 7:
            sys.exit("qemu_smoke: --spawn-lat goes with --thread-test 7")
        if SPAWN_STORM or SPAWN_NEG is not None:
            sys.exit("qemu_smoke: --spawn-lat goes without --spawn-storm and --spawn-neg")
    global SLOT_EXHAUST, SLOT_NEG
    if "--slot-exhaust" in args:
        args.remove("--slot-exhaust")
        SLOT_EXHAUST = True
        if THREAD_TEST != 7:
            sys.exit("qemu_smoke: --slot-exhaust goes with --thread-test 7")
        if SPAWN_STORM or SPAWN_LAT or SPAWN_NEG is not None:
            sys.exit("qemu_smoke: --slot-exhaust goes without --spawn-storm, --spawn-lat and --spawn-neg")
    if "--slot-neg" in args:
        k = args.index("--slot-neg")
        args.pop(k)
        SLOT_NEG = args.pop(k) if k < len(args) else ""
        if SLOT_NEG not in ("no_steal", "no_state_test"):
            sys.exit("qemu_smoke: --slot-neg no_steal or no_state_test")
        if SLOT_NEG == "no_steal" and not SLOT_EXHAUST:
            sys.exit("qemu_smoke: --slot-neg no_steal goes with --slot-exhaust")
        if SLOT_NEG == "no_steal":
            UNIT["out"], UNIT["end"] = b"", ("exit", 1)  # the cached-at-refusal check's one failure
        if SLOT_NEG == "no_state_test" and THREAD_TEST != 1:
            sys.exit("qemu_smoke: --slot-neg no_state_test goes with --thread-test 1")
    if "--line-place" in args:
        k = args.index("--line-place")
        args.pop(k)
        LINE_PLACE = args.pop(k) if k < len(args) else ""
        if LINE_PLACE not in ("1", "no_moving"):
            sys.exit("qemu_smoke: --line-place 1 or no_moving")
    if "--line-cap" in args:
        args.remove("--line-cap")
        LINE_CAP = True
    if "--line-cap-neg" in args:
        k = args.index("--line-cap-neg")
        args.pop(k)
        LINE_CAP_NEG = args.pop(k) if k < len(args) else ""
        if LINE_CAP_NEG not in LINE_CAP_NEG_ROW or not LINE_CAP:
            sys.exit("qemu_smoke: --line-cap-neg one_cpu|no_free|no_key goes with --line-cap")
    if "--smp-park-race" in args:
        args.remove("--smp-park-race")
        SMP_PARK_RACE = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if "--threads-smp" in args:  # every image is SMP; a leftover flag would be read as the ISA
        sys.exit("qemu_smoke: --threads-smp is gone (every image is SMP): drop it")
    global UNIT_STOP_TEST, UNIT_STOP_NEG
    if "--unit-stop-test" in args:
        k = args.index("--unit-stop-test")
        UNIT_STOP_TEST = int(args[k + 1]) if k + 1 < len(args) and args[k + 1] in ("1", "2", "3", "4", "5") else 0
        if not UNIT_STOP_TEST:
            sys.exit("qemu_smoke: --unit-stop-test 1 to 5")
        del args[k:k + 2]
        if UNIT_STOP_TEST in (3, 5):
            UNIT["end"] = ("trap", 6)
    if "--unit-stop-neg" in args:
        k = args.index("--unit-stop-neg")
        UNIT_STOP_NEG = args[k + 1] if k + 1 < len(args) else ""
        if UNIT_STOP_NEG not in ({1: ("no_round", "ack_in_routine"),
                             2: ("no_serve", "no_skip", "no_release", "no_stop_test"),
                             3: ("trap_no_round",), 4: ("trap_no_claim", "trap_no_record")}.get(UNIT_STOP_TEST, ())):
            sys.exit("qemu_smoke: --unit-stop-neg after --unit-stop-test: 1 no_round|ack_in_routine, "
                     "2 no_serve|no_skip|no_release|no_stop_test, 3 trap_no_round, 4 trap_no_claim|trap_no_record")
        del args[k:k + 2]
    if "--smp-test" in args:
        args.remove("--smp-test")
        SMP_TEST = True
    if "--smp-neg" in args:
        k = args.index("--smp-neg")
        args.pop(k)
        SMP_NEG = args.pop(k) if k < len(args) else ""
        if SMP_NEG not in ("no_ipi", "masked_call", "locked_round", "switch_locked", "no_answer"):
            sys.exit("qemu_smoke: --smp-neg no_ipi, masked_call, locked_round, switch_locked or no_answer")
        SMP_TEST = True
    global TIMER_TEST
    if "--timer-test" in args:
        k = args.index("--timer-test")
        args.pop(k)
        TIMER_TEST = 1
        if k < len(args) and args[k] in ("1", "2", "3", "4"):
            TIMER_TEST = int(args.pop(k))
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    global ALARM_TEST, ALARM_NEG, ALARM_CAP
    if "--alarm-cap" in args:
        args.remove("--alarm-cap")
        ALARM_CAP = True
        if TIMER_TEST != 4:  # with --timer-test 4: the library's image with the low cap, (sat) added
            ALARM_TEST = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if "--alarm-test" in args:
        args.remove("--alarm-test")
        ALARM_TEST = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if "--alarm-neg" in args:
        k = args.index("--alarm-neg")
        args.pop(k)
        ALARM_NEG = args.pop(k) if k < len(args) else ""
        if ALARM_NEG not in ALARM_NEG_N:
            sys.exit("qemu_smoke: --alarm-neg " + ", ".join(ALARM_NEG_N))
        ALARM_TEST = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    global TIMER_NEG
    if "--timer-neg" in args:
        k = args.index("--timer-neg")
        args.pop(k)
        TIMER_NEG = args.pop(k)
    global TIMER_SLACK, PARK_TEST_NEG
    if "--timer-slack" in args:
        k = args.index("--timer-slack")
        args.pop(k)
        TIMER_SLACK = int(args.pop(k)) if k < len(args) and args[k].isdigit() else -1
        if not 2 <= TIMER_SLACK <= 100 or TIMER_TEST != 3:
            sys.exit("qemu_smoke: --timer-slack S (2 to 100) goes with --timer-test 3")
    if "--park-test-neg" in args:
        k = args.index("--park-test-neg")
        args.pop(k)
        PARK_TEST_NEG = args.pop(k) if k < len(args) else ""
        if PARK_TEST_NEG not in ("w_doubled", "block_with_permit") or TIMER_TEST != 3:
            sys.exit("qemu_smoke: --park-test-neg w_doubled or block_with_permit goes with --timer-test 3")
    global TIMER_LINE, PARK_BOUND
    if "--timer-line" in args:
        args.remove("--timer-line")
        TIMER_LINE = True
    if "--park-bound" in args:
        args.remove("--park-bound")
        PARK_BOUND = True
    TIMER_LINE = TIMER_LINE or TIMER_TEST == 2
    PARK_BOUND = PARK_BOUND or TIMER_TEST == 3
    global THREAD_COMPUTE
    if "--thread-compute" in args:
        args.remove("--thread-compute")
        THREAD_COMPUTE = True
    if "--thread-neg" in args:
        k = args.index("--thread-neg")
        args.pop(k)
        # --alarm-test's control: alloc_blk_skip (THREAD_NEG=alloc_blk_skip: the n1 check must FAIL).
        if THREAD_TEST == 0 and ALARM_TEST and k < len(args) and args[k] == "alloc_blk_skip":
            THREAD_NEG = args.pop(k)
        elif THREAD_TEST not in (2, 4, 5, 6):
            sys.exit("qemu_smoke: --thread-neg goes with --thread-test 2, 4, 5 or 6, "
                     "or alloc_blk_skip with --alarm-test")
        else:
            THREAD_NEG = True
        # --thread-test 6's two controls: lag_kept (the default) and no_charge.
        if THREAD_TEST == 6 and k < len(args) and args[k] in ("lag_kept", "no_charge"):
            THREAD_NEG = args.pop(k)
        # --thread-test 5's controls: no_preempt (the default), charge_4x, charge_2x and spawn_no_slice.
        if THREAD_TEST == 5 and k < len(args) and args[k] in ("charge_4x", "charge_2x", "spawn_no_slice"):
            THREAD_NEG = args.pop(k)
            UNIT["out"], UNIT["end"] = b"", ("exit", 1)  # check (2)'s or check (0)'s one failure
        # --thread-test 4's stack controls: leak_stack, lose_range, lose_res and no_end_wait (no_commit is the default);
        # slow_exit, the end wait's positive control, keeps the unit's normal end.
        if THREAD_TEST == 4 and k < len(args) and args[k] in ("leak_stack", "lose_range", "lose_res", "no_end_wait",
                                                              "keep_no_zero", "keep_unmap", "keep_miscount",
                                                              "cap_fail_keep", "cap_count_tier1", "bump_floor_stack"):
            THREAD_NEG = args.pop(k)
            # The stack check's one failure; lose_res also fails the kept-reservation check.
            UNIT["out"], UNIT["end"] = b"", ("exit", 2 if THREAD_NEG == "lose_res" else 1)
        elif THREAD_TEST == 4 and k < len(args) and args[k] == "slow_exit":
            THREAD_NEG = args.pop(k)
        elif THREAD_TEST == 4 and k < len(args) and args[k] in ("reserve_cap", "bump_floor"):
            # The old cap: the 1024th reserve takes the `threads` abort (kAbortThreads) mid-loop.
            # The bump floor: alloc_tcb's slot is refused its page table, the same abort.
            THREAD_NEG = args.pop(k)
            UNIT["out"], UNIT["end"] = b"", ("abort", 5)
        elif THREAD_TEST == 4:
            UNIT["out"], UNIT["end"] = b"", ("trap", 14)  # the page below the committed ones
    if "--page-test" in args:
        k = args.index("--page-test")
        args.pop(k)
        PAGE_TEST = 1
        if k < len(args) and args[k] in ("2", "3"):
            PAGE_TEST = int(args.pop(k))
    if "--domains" in args:
        args.remove("--domains")
        DOMAINS_ON = True
    global TABLE_REFUSE, STACK_CACHE_NEG
    if "--stack-cache-neg" in args:
        k = args.index("--stack-cache-neg")
        args.pop(k)
        STACK_CACHE_NEG = args.pop(k) if k < len(args) else ""
        if STACK_CACHE_NEG not in ("no_cas", "no_zero_cached"):
            sys.exit("qemu_smoke: --stack-cache-neg no_cas|no_zero_cached")
        STACK_NEG = STACK_CACHE_NEG == "no_zero_cached"
        # no_cas: selftest4 exits with its one failure (the double release); no_zero_cached boots on to exit 0.
        if STACK_CACHE_NEG == "no_cas":
            UNIT["out"], UNIT["end"] = b"", ("exit", 1)
    if "--table-refuse" in args:
        args.remove("--table-refuse")
        TABLE_REFUSE = True
    global STACK_WINDOW_ONE, RES_TABLE_REFUSE, STACK_BUMP_TABLES
    if "--stack-window-one" in args:
        args.remove("--stack-window-one")
        STACK_WINDOW_ONE = True
    if "--res-table-refuse" in args:
        args.remove("--res-table-refuse")
        RES_TABLE_REFUSE = True
    if "--stack-bump-tables" in args:
        args.remove("--stack-bump-tables")
        STACK_BUMP_TABLES = True
    for gone in ("--held-cap-reached", "--held-cap-neg", "--held-cap-equal", "--held-cap-count-neg"):
        if gone in args:
            sys.exit("qemu_smoke: %s: removed with the held-stack cap (build.sh HELD_STACK_CAP)" % gone)
    if "--k6" in args:
        k = args.index("--k6")
        K6_SUFFIX = args[k + 1]
        if not K6_SUFFIX.startswith("-k6"):
            sys.exit("qemu_smoke: --k6 -k6[-k6neg-NAME][-k6end-NAME]")
        del args[k:k + 2]
    if "--k5-neg" in args:
        k = args.index("--k5-neg")
        args.pop(k)
        K5_NEG = int(args.pop(k))
    if "--k5-handoff" in args:  # with --dom-test 3: the K5_HANDOFF image (1 on, 2 no_handoff, 3 reap_off_home)
        k = args.index("--k5-handoff")
        args.pop(k)
        K5_HANDOFF = int(args.pop(k))
    if "--glive-row" in args:  # with --dom-test 3: the GLIVE_ROW image (1 a, 2 b, 3 ctl)
        k = args.index("--glive-row")
        args.pop(k)
        GLIVE_ROW = int(args.pop(k))
        if GLIVE_ROW not in (1, 2, 3, 4, 5, 6, 7, 8):
            sys.exit("qemu_smoke: --glive-row 1..8")
    if "--glive-w" in args:
        k = args.index("--glive-w")
        args.pop(k)
        GLIVE_W = int(args.pop(k))
    if "--glive-neg" in args:
        k = args.index("--glive-neg")
        args.pop(k)
        GLIVE_NEG = int(args.pop(k))
        if GLIVE_NEG not in (1, 2, 3) or not GLIVE_ROW:
            sys.exit("qemu_smoke: --glive-neg 1, 2 or 3, after --glive-row")
    if "--k7b" in args:  # with --dom-test 3: the K7B image (build.sh K7B; 1 on, 2..10 its variants)
        k = args.index("--k7b")
        args.pop(k)
        K7B = int(args.pop(k))
    if "--stat-neg" in args:  # x64 only: the STAT_NEG=1 image (build.sh), -statneg; with --page-test
        args.remove("--stat-neg")
        STAT_NEG = True
        if PAGE_TEST != 1:
            sys.exit("qemu_smoke: --stat-neg goes with --page-test (after it)")
    if "--carve-neg" in args:  # x64 only: the CARVE_NEG=1 image (build.sh), -carveneg
        args.remove("--carve-neg")
        CARVE_NEG = True
    if "--heap-time" in args:  # x64 only: the HEAP_TIME=1 image (build.sh), -heaptime
        args.remove("--heap-time")
        HEAP_TIME = True
    if "--debug-assert" in args:  # x64 only: the DEBUG_ASSERT=1 image (build.sh), -dbgassert
        args.remove("--debug-assert")
        DEBUG_ASSERT = True
    if "--frame-perm-neg" in args:  # x64 only: the FRAME_PERM_NEG=1 image (build.sh), -permneg; "2": -permneg2; "3": -permneg3
        k = args.index("--frame-perm-neg")
        args.pop(k)
        FRAME_PERM_NEG = 1
        if k < len(args) and args[k] in ("2", "3"):
            FRAME_PERM_NEG = int(args.pop(k))
    if "--k4-neg" in args:
        k = args.index("--k4-neg")
        args.pop(k)
        K4_NEG = int(args.pop(k))
    if "--k4-slab-strict" in args:  # checked against --dom-test once that is read
        args.remove("--k4-slab-strict")
        K4_SLAB_STRICT = True
    if "--k7br-probe" in args:  # checked against --dom-test once that is read
        args.remove("--k7br-probe")
        K7BR_PROBE = True
    if UNIT["end"][1] == "failed" and not neg_part():
        sys.exit("qemu_smoke: --unit-end exit:failed needs --k4-neg or --k5-neg 2")
    if "--dom-neg" in args:
        k = args.index("--dom-neg")
        args.pop(k)
        DOM_NEG = int(args.pop(k))
    if "--k10-slot-fault" in args:
        k = args.index("--k10-slot-fault")
        args.pop(k)
        K10_SLOT_FAULT = int(args.pop(k))
    if "--dom-spawns" in args:
        k = args.index("--dom-spawns")
        args.pop(k)
        DOM_SPAWNS = int(args.pop(k))
    if "--dom-test" in args:
        k = args.index("--dom-test")
        args.pop(k)
        DOMAINS_ON, DOM_TEST = True, 1
        if k < len(args) and args[k] in ("2", "3", "4", "5", "6", "7"):
            DOM_TEST = int(args.pop(k))
    if GLIVE_ROW and (DOM_TEST != 3 or K5_NEG or K5_HANDOFF or K7B):
        sys.exit("qemu_smoke: --glive-row goes with --dom-test 3, without --k5-neg, --k5-handoff or --k7b")
    if K4_SLAB_STRICT and DOM_TEST != 4:
        sys.exit("qemu_smoke: --k4-slab-strict goes with --dom-test 4")
    if K7BR_PROBE and DOM_TEST != 4:
        sys.exit("qemu_smoke: --k7br-probe goes with --dom-test 4")
    if "--heal-fault" in args:  # with --dom-test 7: the HEAL_FAULT=N image
        k = args.index("--heal-fault")
        args.pop(k)
        HEAL_FAULT = int(args.pop(k))
    if "--heal-neg" in args:  # with --dom-test 7: the HEAL_NEG=pair_push_before_dead_test image
        args.remove("--heal-neg")
        HEAL_NEG = True
    if "--heal-t20" in args:  # with --dom-test 7 and --smp-test: the HEAL_T20=1 image
        args.remove("--heal-t20")
        HEAL_T20 = True
    if "--heal-timing" in args:  # with --dom-test 7: the HEAL_TIMING=1 image
        args.remove("--heal-timing")
        HEAL_TIMING = True
    if "--heal-t24" in args:  # with --dom-test 7 and --smp-test: the HEAL_T24=1 image
        args.remove("--heal-t24")
        HEAL_T24 = True
    if "--heal-neg-cnt" in args:  # with --heal-t24: the HEAL_NEG=cnt_row0 image
        args.remove("--heal-neg-cnt")
        HEAL_NEG_CNT = True
    if "--heal-neg-round" in args:  # with --heal-t20: the HEAL_NEG=no_round image
        args.remove("--heal-neg-round")
        HEAL_NEG_ROUND = True
    if "--heal-test" in args:  # with --colours: the HEAL_SELFTEST=1 image
        args.remove("--heal-test")
        HEAL_TEST = True
    if "--heal-drill" in args:  # with --colours: the HEAL_DRILL=1 image
        args.remove("--heal-drill")
        HEAL_DRILL = True
    if "--heal-drill-counts" in args:  # with --heal-drill: C,P,O,W,L in hex
        i = args.index("--heal-drill-counts")
        HEAL_DRILL_COUNTS = args[i + 1]
        if not re.match(r"^[0-9a-f]+(,[0-9a-f]+){4}$", HEAL_DRILL_COUNTS) or not HEAL_DRILL:
            sys.exit("--heal-drill-counts: C,P,O,W,L in hex, with --heal-drill")
        del args[i:i + 2]
    for flag, n in (("--heal-neg-fs", 2), ("--heal-neg-open", 3), ("--heal-neg-outside", 7),
                    ("--heal-neg-nohdr", 8)):  # with --heal-test
        if flag in args:
            args.remove(flag)
            HEAL_NEG_RAW = n
    if "--k7-neg" in args:  # with --dom-test 6: the K7_NEG image (1 no_home_edge when no N follows)
        k = args.index("--k7-neg")
        args.pop(k)
        K7_NEG = int(args.pop(k)) if k < len(args) and args[k] in ("1", "2", "3", "4", "5", "6") else 1
    if "--fr-neg" in args:  # with --dom-test 6: the FR_NEG=heal_before_dead_test image
        args.remove("--fr-neg")
        FR_NEG = True
    if "--pair-name-neg" in args:  # with --dom-test 6: the PAIR_NEG=name_unchecked image
        args.remove("--pair-name-neg")
        PAIR_NEG = True
    if "--frame-test" in args:
        k = args.index("--frame-test")
        args.pop(k)
        FRAME_TEST = 1
        if k < len(args) and args[k] in ("2", "3"):
            FRAME_TEST = int(args.pop(k))
    if "--frame-run" in args:
        args.remove("--frame-run")
        FRAME_RUN = True
    if "--reg-inval" in args:
        args.remove("--reg-inval")
        REG_INVAL = True
    if "--fw-qi-test" in args:
        k = args.index("--fw-qi-test")
        FW_QI_TEST = int(args[k + 1], 0)
        if FW_QI_TEST not in (1, 2, 3, 4) or REG_INVAL:
            sys.exit("qemu_smoke: --fw-qi-test 1 to 4, not with --reg-inval")
        del args[k:k + 2]
    if "--all-units" in args:
        args.remove("--all-units")
        if nic is None or nic == "devmem" or board:
            sys.exit("qemu_smoke: --all-units goes with --nic, --nic-root-port or "
                     "--nic-page-per-vq")
        ALL_UNITS = True
    if "--no-intremap" in args:
        args.remove("--no-intremap")
        if nic is None or nic == "devmem" or board:
            sys.exit("qemu_smoke: --no-intremap goes with --nic, --nic-root-port or --nic-page-per-vq")
        NO_INTREMAP = True
    if "--ir-test" in args:
        args.remove("--ir-test")
        if nic is not None or gc_dump or board:
            sys.exit("qemu_smoke: --ir-test brings its own devices; no --nic*, --devmem, "
                     "--gc-dump or --board-check")
        IR_TEST = True
        nic = "plain"
    global IR_TO_AP
    if "--ir-to-ap" in args:
        args.remove("--ir-to-ap")
        if not IR_TEST:
            sys.exit("qemu_smoke: --ir-to-ap goes with --ir-test")
        IR_TO_AP = True
    global IR_TO_AP_NEG
    if "--ir-to-ap-neg" in args:
        k = args.index("--ir-to-ap-neg")
        args.pop(k)
        IR_TO_AP_NEG = args.pop(k) if k < len(args) else ""
        if IR_TO_AP_NEG != "keep_dst" or not IR_TO_AP:
            sys.exit("qemu_smoke: --ir-to-ap-neg keep_dst goes with --ir-to-ap")
    global IR_LINE_MOVE, IR_LINE_MOVE_NEG
    if "--ir-line-move" in args:
        args.remove("--ir-line-move")
        if not IR_TO_AP:
            sys.exit("qemu_smoke: --ir-line-move goes with --ir-to-ap")
        IR_LINE_MOVE = True
    if "--ir-line-move-neg" in args:
        k = args.index("--ir-line-move-neg")
        args.pop(k)
        IR_LINE_MOVE_NEG = args.pop(k) if k < len(args) else ""
        if IR_LINE_MOVE_NEG != "free_before_drain" or not IR_LINE_MOVE:
            sys.exit("qemu_smoke: --ir-line-move-neg free_before_drain goes with --ir-line-move")
    global IR_LINE_TORN
    if "--ir-line-torn" in args:
        args.remove("--ir-line-torn")
        if not IR_LINE_MOVE or IR_LINE_MOVE_NEG:
            sys.exit("qemu_smoke: --ir-line-torn goes with --ir-line-move, not --ir-line-move-neg")
        IR_LINE_TORN = True
        UNIT["out"], UNIT["end"] = b"", ("fault", 0x11)  # stub/ir_selftest_x64.h: IrTornMain, not the unit
    global IR_LINE_TORN_NEG
    if "--ir-line-torn-neg" in args:
        k = args.index("--ir-line-torn-neg")
        args.pop(k)
        IR_LINE_TORN_NEG = args.pop(k) if k < len(args) else ""
        if IR_LINE_TORN_NEG != "keep_vector" or not IR_LINE_TORN:
            sys.exit("qemu_smoke: --ir-line-torn-neg keep_vector goes with --ir-line-torn")
    global IR_TABLE_TEST, IR_TABLE_NEG, IR_TABLE_BIG
    if "--ir-table-test" in args:
        args.remove("--ir-table-test")
        if not IR_TEST or IR_TO_AP or IR_BLOCKING:
            sys.exit("qemu_smoke: --ir-table-test goes with --ir-test, not --ir-to-ap")
        IR_TABLE_TEST = True
    if "--ir-table-big" in args:
        args.remove("--ir-table-big")
        if not IR_TABLE_TEST:
            sys.exit("qemu_smoke: --ir-table-big goes with --ir-table-test")
        IR_TABLE_BIG = True
    if "--ir-table-neg" in args:
        k = args.index("--ir-table-neg")
        args.pop(k)
        IR_TABLE_NEG = args.pop(k) if k < len(args) else ""
        if IR_TABLE_NEG not in IR_TABLE_NEGS or not IR_TABLE_TEST:
            sys.exit("qemu_smoke: --ir-table-neg no_reuse, halt or no_sid, with --ir-table-test")
    if "--ir-test-blocking" in args:
        args.remove("--ir-test-blocking")
        if nic is not None or gc_dump or board or ALL_UNITS:
            sys.exit("qemu_smoke: --ir-test-blocking brings its own devices and image; no --nic*, "
                     "--devmem, --gc-dump, --board-check, --ir-test or --all-units")
        IR_TEST = IR_BLOCKING = ALL_UNITS = True
        nic = "edu"
    if "--dmar-neg" in args:
        k = args.index("--dmar-neg")
        args.pop(k)
        DMAR_NEG = args.pop(k) if k < len(args) else ""
        if DMAR_NEG not in DMAR_NEG_LINE or not IR_TEST:
            sys.exit("qemu_smoke: --dmar-neg ir_other or other_unit, with --ir-test or "
                     "--ir-test-blocking")
    if "--unpark-test" in args:
        k = args.index("--unpark-test")
        UNPARK_TEST = int(args[k + 1], 0)
        if UNPARK_TEST not in (1, 2):
            sys.exit("qemu_smoke: --unpark-test 1 or 2")
        del args[k:k + 2]
        UNIT["out"], UNIT["end"] = b"", ("fault", 4)
    if "--hedge-test" in args:
        k = args.index("--hedge-test")
        HEDGE_TEST = int(args[k + 1], 0)
        if HEDGE_TEST not in HEDGE_TEST_END:
            sys.exit("qemu_smoke: --hedge-test 1 to 4")
        del args[k:k + 2]
        UNIT["out"], UNIT["end"] = b"", HEDGE_TEST_END[HEDGE_TEST]
    if "--alloc-test" in args:
        args.remove("--alloc-test")
        ALLOC_TEST = True
    if "--alloc-place-count" in args:
        args.remove("--alloc-place-count")
        ALLOC_PLACE_COUNT = True
    if "--end-hold-test" in args:
        k = args.index("--end-hold-test")
        END_HOLD_TEST = int(args[k + 1], 0)
        if END_HOLD_TEST not in (1, 2, 3, 4):
            sys.exit("qemu_smoke: --end-hold-test 1 to 4")
        del args[k:k + 2]
        if END_HOLD_TEST in (1, 2):
            UNIT["end"] = ("abort", 1)
    if "--lend-mode" in args:
        k = args.index("--lend-mode")
        LEND_MODE = args[k + 1]
        if LEND_MODE not in DEVMEM_CHECKS:
            sys.exit("qemu_smoke: --lend-mode enforced or vouched")
        del args[k:k + 2]
    global LINE_ENV_TEST, LINE_XCHG_DRILL, LINE_HEAL_DRILL, LINE_ENV_NEG, LINE_ENV_L
    for flag, top in (("--line-xchg-drill", 3), ("--line-heal-drill", 3)):
        if flag in args:
            k = args.index(flag)
            v = int(args[k + 1], 0)
            if not 1 <= v <= top:
                sys.exit("qemu_smoke: %s 1-%d" % (flag, top))
            del args[k:k + 2]
            if flag == "--line-xchg-drill":
                LINE_XCHG_DRILL = v
            else:
                LINE_HEAL_DRILL = v
    if "--line-env-neg" in args:
        k = args.index("--line-env-neg")
        if args[k + 1] not in LINE_ENV_NEG_NAMES:
            sys.exit("qemu_smoke: --line-env-neg no_walk_recolour or no_heal_entry")
        LINE_ENV_NEG = LINE_ENV_NEG_NAMES[args[k + 1]]
        del args[k:k + 2]
    if "--line-env-test" in args:
        args.remove("--line-env-test")
        LINE_ENV_TEST = True
        if "--gc-marker-image" not in args or "--colours" not in args or "--reclaim" in args or "--reclaim-product" in args:
            sys.exit("qemu_smoke: --line-env-test goes with --gc-marker-image and --colours, not --reclaim or --reclaim-product")
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if (LINE_XCHG_DRILL or LINE_HEAL_DRILL or LINE_ENV_NEG) and not LINE_ENV_TEST:
        sys.exit("qemu_smoke: --line-xchg-drill, --line-heal-drill and --line-env-neg go with --line-env-test")
    if "--line-env-l" in args:
        args.remove("--line-env-l")
        if LINE_HEAL_DRILL not in (2, 3) or "--los" not in args:
            sys.exit("qemu_smoke: --line-env-l goes with --line-heal-drill 2 or 3 and --los")
        LINE_ENV_L = True
    if "--line-test" in args:
        k = args.index("--line-test")
        LINE_TEST = int(args[k + 1], 0)
        if LINE_TEST not in LINE_TEST_END:
            sys.exit("qemu_smoke: --line-test 1, 2, 3 or 4")
        del args[k:k + 2]
        UNIT["out"], UNIT["end"] = b"", (("utrap", 6) if UNIT_TRAP_LINE and LINE_TEST == 1 else LINE_TEST_END[LINE_TEST])
        if nic is not None or gc_dump or board:
            sys.exit("qemu_smoke: --line-test has its own image; no --nic*, --devmem, "
                     "--gc-dump or --board-check")
    if "--park-calls" in args:
        k = args.index("--park-calls")
        PARK_CALLS = int(args[k + 1], 0)
        del args[k:k + 2]
    global KERNEL_EXITS
    if "--kernel-exits" in args:
        k = args.index("--kernel-exits")
        v = args[k + 1] if k + 1 < len(args) else ""
        KERNEL_EXITS = "+" if v == "+" else int(v, 0)
        del args[k:k + 2]
    global DRIVE, DRIVE_MIN_STOPS, DRIVE_NO_END, DRIVE_CT_CHECK, DRIVE_CT_NOGUARD, DRIVE_CT_GUARD, DRIVE_LOOKUP_REFUSED
    global SCHED_DRIVE, SCHED_MIN_BLOCKS, SCHED_NO_REDRIVE
    for flag, name in (("--sched-drive", "SCHED_DRIVE"), ("--sched-no-redrive", "SCHED_NO_REDRIVE")):
        if flag in args:
            globals()[name] = True
            args.remove(flag)
    for flag, mode in (("--sched-wd-kspin", 1), ("--sched-wd-kspin2", 2)):
        if flag in args:
            globals()["SCHED_WD_KSPIN"] = mode
            args.remove(flag)
    if (SCHED_NO_REDRIVE or SCHED_WD_KSPIN) and not SCHED_DRIVE:
        sys.exit("qemu_smoke: --sched-no-redrive and --sched-wd-kspin(2) need --sched-drive")
    if "--sched-min-blocks" in args:
        k = args.index("--sched-min-blocks")
        SCHED_MIN_BLOCKS = int(args[k + 1])
        del args[k:k + 2]
    for flag in ("--drive-step", "--drive-min-steps", "--drive-tf-leak", "--drive-probe", "--drive-min-handoffs",
                 "--drive-min-both"):
        if flag in args:
            sys.exit("qemu_smoke: %s: removed with DRIVE_STEP" % flag)
    for flag in ("--drive-min-mid", "--drive-no-mid", "--drive-sp-lie"):
        if flag in args:
            sys.exit("qemu_smoke: %s: removed with the mid-block dispatch" % flag)
    global DRIVE_MIN_MS_RET
    if "--drive-min-ms-ret" in args:
        k = args.index("--drive-min-ms-ret")
        DRIVE_MIN_MS_RET = int(args[k + 1])
        del args[k:k + 2]
        if not SCHED_DRIVE:
            sys.exit("qemu_smoke: --drive-min-ms-ret needs --sched-drive")
    for flag, mode in (("--drive", "always"), ("--drive-never", "never"), ("--drive-in-cycle", "in-cycle")):
        if flag in args:
            DRIVE = mode
            args.remove(flag)
    if "--dtime-line-neg" in args:
        args.remove("--dtime-line-neg")
        globals()["DTIME_LINE_NEG"] = True
    if "--dtime-line" in args:
        args.remove("--dtime-line")
        globals()["DTIME_LINE"] = True
    for flag, name in (("--dtime-nicwake-neg", "DTIME_NICWAKE_NEG"), ("--dtime-nicwake", "DTIME_NICWAKE")):
        if flag in args:
            args.remove(flag)
            globals()[name] = True
    for flag, name in (("--dtime-split-neg", "DTIME_SPLIT_NEG"), ("--dtime-split", "DTIME_SPLIT"),
                       ("--dtime-depth", "DTIME_DEPTH"), ("--dtime-wake", "DTIME_WAKE"),
                       ("--dtime-redrive-neg", "DTIME_REDRIVE_NEG"), ("--dtime-redrive", "DTIME_REDRIVE"),
                       ("--dtime-driver-neg", "DTIME_DRIVER_NEG"), ("--dtime-driver", "DTIME_DRIVER")):
        if flag in args:
            args.remove(flag)
            globals()[name] = True
    if DTIME_DRIVER:
        globals()["DTIME_WAKE"] = True
    if DTIME_DRIVER_NEG and not DTIME_DRIVER:
        sys.exit("qemu_smoke: --dtime-driver-neg goes with --dtime-driver")
    if "--dtime-place" in args:
        args.remove("--dtime-place")
        globals()["DTIME_PLACE"] = True
    for flag, name in (("--dtime-cause-neg", "DTIME_CAUSE_NEG"), ("--dtime-cause", "DTIME_CAUSE")):
        if flag in args:
            args.remove(flag)
            globals()[name] = True
    if "--dtime-cause-min-forced" in args:
        k = args.index("--dtime-cause-min-forced")
        globals()["DTIME_CAUSE_MIN_FORCED"] = int(args[k + 1])
        del args[k:k + 2]
    if DTIME_CAUSE_NEG and not DTIME_CAUSE:
        sys.exit("qemu_smoke: --dtime-cause-neg goes with --dtime-cause")
    if DTIME_CAUSE and DTIME_WAKE:
        sys.exit("qemu_smoke: --dtime-cause goes without --dtime-wake or --dtime-driver")
    if "--dtime-share-neg" in args:
        k = args.index("--dtime-share-neg")
        globals()["DTIME_SHARE_NEG"] = args[k + 1] if k + 1 < len(args) else ""
        del args[k:k + 2]
        if DTIME_SHARE_NEG not in DTIME_SHARE_NEGS:
            sys.exit("qemu_smoke: --dtime-share-neg %s: removed with the mid-block dispatch" % DTIME_SHARE_NEG
                     if DTIME_SHARE_NEG in ("no_mid", "mid_stale") else "qemu_smoke: --dtime-share-neg double")
    if "--dtime-redrive-threads" in args:
        args.remove("--dtime-redrive-threads")
        globals()["DTIME_REDRIVE_THREADS"] = True
    if "--dtime-redrive-min-callret" in args:
        k = args.index("--dtime-redrive-min-callret")
        globals()["DTIME_REDRIVE_MIN_CALLRET"] = int(args[k + 1])
        del args[k:k + 2]
    if DTIME_REDRIVE_NEG and not DTIME_REDRIVE:
        sys.exit("qemu_smoke: --dtime-redrive-neg goes with --dtime-redrive")
    if DTIME_SPLIT_NEG and not DTIME_SPLIT:
        sys.exit("qemu_smoke: --dtime-split-neg goes with --dtime-split")
    global PHASE, PHASE_NEG, PHASE_MIN_FLIPS, PHASE_FLIPS, PHASE_FLIP_US, PHASE_EAGER, PHASE_MIN_ARMED
    if "--phase-eager" in args:
        args.remove("--phase-eager")
        PHASE_EAGER = True
    if "--phase-scale" in args:
        args.remove("--phase-scale")
        globals()["PHASE_SCALE"] = True
    if "--phase-c3a" in args:
        args.remove("--phase-c3a")
        globals()["PHASE_C3A"] = True
        globals()["PHASE_MIN_MID"] = 1
    if "--phase-spin" in args:
        args.remove("--phase-spin")
        globals()["PHASE_SPIN"] = True
    if "--phase-rf" in args:
        args.remove("--phase-rf")
        globals()["PHASE_RF"] = True
    for flag, name, conv in (("--phase-rf-frac", "PHASE_RF_FRAC", int), ("--phase-rf-neg", "PHASE_RF_NEG", str),
                             ("--phase-rf-burst-us", "PHASE_RF_BURST_US", int),
                             ("--phase-rf-min-picks", "PHASE_RF_MIN_PICKS", int)):
        if flag in args:
            k = args.index(flag)
            globals()[name] = conv(args[k + 1])
            del args[k:k + 2]
    if "--phase-min-mid" in args:
        k = args.index("--phase-min-mid")
        globals()["PHASE_MIN_MID"] = int(args[k + 1])
        del args[k:k + 2]
    if "--phase-round-delay-us" in args:
        k = args.index("--phase-round-delay-us")
        globals()["PHASE_ROUND_DELAY_US"] = int(args[k + 1])
        del args[k:k + 2]
        if not 1 <= PHASE_ROUND_DELAY_US <= 100000:
            sys.exit("qemu_smoke: --phase-round-delay-us 1 to 100000")
    if "--phase-shapes" in args:
        args.remove("--phase-shapes")
        globals()["PHASE_SHAPES"] = True
    for flag, name in (("--phase-flips", "PHASE_FLIPS"), ("--phase-flip-us", "PHASE_FLIP_US"), ("--phase-flipper-cpu", "PHASE_FLIPPER_CPU")):
        if flag in args:
            k = args.index(flag)
            globals()[name] = int(args[k + 1])
            del args[k:k + 2]
    if "--phase" in args:
        args.remove("--phase")
        PHASE = True
    if "--phase-colours" in args:
        args.remove("--phase-colours")
        globals()["PHASE_COLOURS"] = True
    if "--phase-colours-neg" in args:
        k = args.index("--phase-colours-neg")
        globals()["PHASE_COLOURS_NEG"] = args[k + 1] if k + 1 < len(args) else ""
        del args[k:k + 2]
        if PHASE_COLOURS_NEG not in PHASE_COLOURS_NEG_LINE or PHASE_COLOURS_NEG == "fs_colour":
            sys.exit("qemu_smoke: --phase-colours-neg colour_end, no_mask_flip, narrow_range, skip_running, ack_late or mask_gen")
    if "--phase-neg" in args:
        k = args.index("--phase-neg")
        PHASE_NEG = args[k + 1] if k + 1 < len(args) else ""
        del args[k:k + 2]
        if PHASE_NEG not in PHASE_NEG_PANIC:
            sys.exit("qemu_smoke: --phase-neg " + ", ".join(PHASE_NEG_PANIC))
    if "--phase-min-flips" in args:
        k = args.index("--phase-min-flips")
        PHASE_MIN_FLIPS = int(args[k + 1])
        del args[k:k + 2]
    if "--phase-min-armed" in args:
        k = args.index("--phase-min-armed")
        PHASE_MIN_ARMED = int(args[k + 1])
        del args[k:k + 2]
    if "--phase-min-residue" in args:
        sys.exit("qemu_smoke: --phase-min-residue: removed with the phase residue count")
    if not 0 <= PHASE_FLIPPER_CPU <= 15:
        sys.exit("qemu_smoke: --phase-flipper-cpu 1 to 15")
    if (PHASE_NEG or PHASE_MIN_FLIPS != 1 or PHASE_MIN_ARMED != 0 or PHASE_FLIPS != 64 or PHASE_FLIP_US != 1000 or
            PHASE_EAGER or PHASE_SCALE or PHASE_FLIPPER_CPU) and not PHASE:
        sys.exit("qemu_smoke: --phase-neg, --phase-min-flips, --phase-min-armed, --phase-flips, --phase-flip-us, --phase-flipper-cpu, "
                 "--phase-eager and --phase-scale need --phase")
    if PHASE_NEG in ("eager_skip", "eager_miss") and not PHASE_EAGER:
        sys.exit("qemu_smoke: --phase-neg eager_skip and eager_miss go with --phase-eager")
    if PHASE and not (DRIVE == "never" if PHASE_NEG == "o3_midblock" else
                      DRIVE == "in-cycle" if PHASE_NEG in PHASE_NEG_IN_CYCLE_ONLY or PHASE_C3A else
                      DRIVE == "always" if PHASE_NEG in PHASE_NEG_ALWAYS_ONLY else
                      DRIVE in ("always", "in-cycle") and not (DRIVE == "in-cycle" and PHASE_EAGER)):
        sys.exit("qemu_smoke: --phase goes with --drive or --drive-in-cycle (lazy only; --phase-neg o3_midblock with "
                 "--drive-never; " + ", ".join(PHASE_NEG_IN_CYCLE_ONLY) + " and --phase-c3a with --drive-in-cycle; " +
                 " and ".join(PHASE_NEG_ALWAYS_ONLY) + " with --drive)")
    if PHASE_NEG == "c3a_skip" and not PHASE_C3A:
        sys.exit("qemu_smoke: --phase-neg c3a_skip goes with --phase-c3a")
    if PHASE_SPIN and (not PHASE or X64_CPUS < 2):
        sys.exit("qemu_smoke: --phase-spin needs --phase and --smp 2 or more (the spin is on a CPU other than the flipper's)")
    if (PHASE_RF_FRAC != 8 or PHASE_RF_BURST_US or PHASE_RF_NEG or PHASE_RF_MIN_PICKS != 1) and not PHASE_RF:
        sys.exit("qemu_smoke: --phase-rf-frac, --phase-rf-burst-us, --phase-rf-neg and --phase-rf-min-picks go with --phase-rf")
    if PHASE_RF and (DRIVE != "in-cycle" or PHASE_NEG or not PHASE):
        sys.exit("qemu_smoke: --phase-rf goes with --phase and --drive-in-cycle, without --phase-neg")
    if PHASE_C3A and X64_CPUS < 2:
        sys.exit("qemu_smoke: --phase-c3a needs --smp 2 or more (at --smp 1 no unit thread is running at a flip)")
    if (PHASE_ROUND_DELAY_US or PHASE_SHAPES) and not (PHASE and DRIVE == "in-cycle"):
        sys.exit("qemu_smoke: --phase-round-delay-us and --phase-shapes go with --phase and --drive-in-cycle")
    if "--dtime-min-wakes" in args:
        k = args.index("--dtime-min-wakes")
        globals()["DTIME_MIN_WAKES"] = int(args[k + 1])
        del args[k:k + 2]
    if "--slice-us" in args:
        k = args.index("--slice-us")
        globals()["SLICE_US"] = int(args[k + 1])
        del args[k:k + 2]
        if SLICE_US not in (50, 100, 200, 250, 500, 1000):
            sys.exit("qemu_smoke: --slice-us 50, 100, 200, 250, 500 or 1000")
    if "--drive-timing" in args:
        args.remove("--drive-timing")
        globals()["DRIVE_TIMING"] = True
        if DRIVE is None:
            sys.exit("qemu_smoke: --drive-timing needs --drive, --drive-never or --drive-in-cycle")
    if DTIME_SHARE_NEG and not DRIVE_TIMING:
        sys.exit("qemu_smoke: --dtime-share-neg needs --drive-timing")
    if (DTIME_SPLIT or DTIME_DEPTH or DTIME_WAKE or DTIME_REDRIVE) and not DRIVE_TIMING:
        sys.exit("qemu_smoke: --dtime-split, --dtime-depth, --dtime-wake, --dtime-driver and --dtime-redrive need "
                 "--drive-timing")
    if DTIME_SPLIT and DTIME_DEPTH:
        sys.exit("qemu_smoke: --dtime-split and --dtime-depth are separate images")
    if "--drive-min-stops" in args:
        k = args.index("--drive-min-stops")
        DRIVE_MIN_STOPS = int(args[k + 1])
        del args[k:k + 2]
    if "--drive-no-end" in args:
        DRIVE_NO_END = True
        args.remove("--drive-no-end")
        if DRIVE != "always":
            sys.exit("qemu_smoke: --drive-no-end needs --drive")
    if "--drive-ct-check" in args:
        DRIVE_CT_CHECK = True
        args.remove("--drive-ct-check")
        if DRIVE != "always":
            sys.exit("qemu_smoke: --drive-ct-check needs --drive")
    if "--drive-ct-noguard" in args:
        DRIVE_CT_NOGUARD = True
        args.remove("--drive-ct-noguard")
        if DRIVE != "always" or DRIVE_NO_END:
            sys.exit("qemu_smoke: --drive-ct-noguard needs --drive, alone")
    if "--drive-lookup-refused" in args:
        DRIVE_LOOKUP_REFUSED = True
        args.remove("--drive-lookup-refused")
        if DRIVE != "always" or DRIVE_NO_END or DRIVE_CT_NOGUARD or SCHED_DRIVE or "--drive-ct-guard" in args:
            sys.exit("qemu_smoke: --drive-lookup-refused needs --drive, alone")
    if "--drive-ct-guard" in args:
        DRIVE_CT_GUARD = True
        args.remove("--drive-ct-guard")
        if DRIVE != "always":
            sys.exit("qemu_smoke: --drive-ct-guard needs --drive")
    global TLB_TEST, TLB_NEG, HEAP_TEST, HEAP_NEG, HEAP_ROUNDS0, HEAP_BUDGET_MIX, HEAP_RUN_STORM, HEAP_RELEASE_WAIT, BLOCK_KB, HEAP_MAXRUN, REGION4G
    global HEAP_RELEASE, HEAP_DIRTY_CHECK, HEAP_TAKE_WAIT, HEAP_SAME_HINT, HEAP_RACE
    if "--heap-dirty-check" in args:
        args.remove("--heap-dirty-check")
        HEAP_DIRTY_CHECK = True
        k = args.index("--heap-neg") if "--heap-neg" in args else -1
        if "--heap-release" not in args or (k >= 0 and args[k + 1:k + 2] not in [[n] for n in HEAP_DIRTY_NEGS]):
            sys.exit("qemu_smoke: --heap-dirty-check (with --heap-release; --heap-neg only " + ", ".join(HEAP_DIRTY_NEGS) + ")")
    for flag in ("--heap-take-wait", "--heap-same-hint"):
        if flag in args:
            args.remove(flag)
            if "--heap-test" not in args or any(a in args for a in ("--heap-release", "--heap-maxrun", "--heap-fill")):
                sys.exit("qemu_smoke: %s (with --heap-test, no --heap-release, --heap-maxrun or --heap-fill)" % flag)
            if flag == "--heap-take-wait":
                HEAP_TAKE_WAIT = True
            else:
                HEAP_SAME_HINT = True
    if "--heap-release" in args:
        args.remove("--heap-release")
        HEAP_RELEASE = True
        if "--heap-test" not in args or any(a in args for a in ("--heap-run-storm", "--heap-rounds0", "--heap-maxrun",
                                                                  "--heap-fill")):
            sys.exit("qemu_smoke: --heap-release (with --heap-test, alone but for --heap-neg credit_twice)")
    if "--heap-race" in args:
        args.remove("--heap-race")
        HEAP_RACE = True
        k = args.index("--heap-neg") if "--heap-neg" in args else -1
        if "--heap-test" not in args or any(a in args for a in (
                "--heap-run-storm", "--heap-rounds0", "--heap-maxrun", "--heap-fill", "--heap-release",
                "--heap-take-wait", "--heap-same-hint", "--block-kb")) or (
                k >= 0 and args[k + 1:k + 2] != ["release_count_after_cas"]):
            sys.exit("qemu_smoke: --heap-race (with --heap-test, alone but for --heap-neg release_count_after_cas)")
    for flag, mode in (("--heap-maxrun", 1), ("--heap-fill", 2)):
        if flag in args:
            args.remove(flag)
            if HEAP_MAXRUN or "--heap-test" not in args or any(
                    a in args for a in ("--heap-run-storm", "--heap-rounds0", "--heap-neg")):
                sys.exit("qemu_smoke: %s (with --heap-test, alone)" % flag)
            HEAP_MAXRUN = mode
    if "--heap-release-wait" in args:
        args.remove("--heap-release-wait")
        HEAP_RELEASE_WAIT = True
        if "--heap-run-storm" not in args or "--heap-neg" in args:
            sys.exit("qemu_smoke: --heap-release-wait (with --heap-run-storm, no --heap-neg)")
    if "--block-kb" in args:
        k = args.index("--block-kb")
        args.pop(k)
        BLOCK_KB = int(args.pop(k)) if k < len(args) and args[k] in ("512", "1024", "2048") else 0
        if BLOCK_KB == 0:
            sys.exit("qemu_smoke: --block-kb 512, 1024 or 2048")
    if "--heap-run-storm" in args:
        args.remove("--heap-run-storm")
        HEAP_RUN_STORM = True
        if "--heap-test" not in args:
            sys.exit("qemu_smoke: --heap-run-storm (with --heap-test)")
    if "--heap-rounds0" in args:
        args.remove("--heap-rounds0")
        HEAP_ROUNDS0 = True
        if "--heap-test" not in args:
            sys.exit("qemu_smoke: --heap-rounds0 (with --heap-test)")
    if "--heap-budget-mix" in args:
        args.remove("--heap-budget-mix")
        HEAP_BUDGET_MIX = True
        if "--heap-test" not in args or HEAP_ROUNDS0 or "--heap-neg" in args:
            sys.exit("qemu_smoke: --heap-budget-mix (with --heap-test, no --heap-rounds0 or --heap-neg)")
    if "--heap-test" in args:
        args.remove("--heap-test")
        HEAP_TEST = True
    if "--region4g" in args:
        args.remove("--region4g")
        REGION4G = True
    if "--heap-neg" in args:
        k = args.index("--heap-neg")
        args.pop(k)
        HEAP_NEG = args.pop(k) if k < len(args) else ""
        if not HEAP_TEST or HEAP_NEG not in HEAP_NEGS:
            sys.exit("qemu_smoke: --heap-neg " + ", ".join(HEAP_NEGS) + " (with --heap-test)")
        if (HEAP_NEG == "credit_twice" and not HEAP_RELEASE) or (HEAP_RELEASE and HEAP_NEG != "credit_twice" and HEAP_NEG not in HEAP_DIRTY_NEGS):
            sys.exit("qemu_smoke: --heap-neg credit_twice needs --heap-release, and --heap-release takes no other --heap-neg but a dirty-path one")
        if HEAP_NEG in HEAP_DIRTY_NEGS and not HEAP_DIRTY_CHECK:
            sys.exit("qemu_smoke: --heap-neg %s needs --heap-dirty-check" % HEAP_NEG)
        if HEAP_NEG == "take_store_not_cas" and not (HEAP_TAKE_WAIT and HEAP_SAME_HINT):
            sys.exit("qemu_smoke: --heap-neg take_store_not_cas needs --heap-take-wait and --heap-same-hint")
        if HEAP_NEG in ("cpu_oob", "cpu_other") and (HEAP_RELEASE or HEAP_RUN_STORM or HEAP_ROUNDS0 or HEAP_TAKE_WAIT or HEAP_SAME_HINT):
            sys.exit("qemu_smoke: --heap-neg %s (with --heap-test alone)" % HEAP_NEG)
        if HEAP_NEG == "release_count_after_cas" and not HEAP_RACE:
            sys.exit("qemu_smoke: --heap-neg release_count_after_cas needs --heap-race")
        if HEAP_NEG == "release_head_first" and (not HEAP_RUN_STORM or BLOCK_KB == 256):
            sys.exit("qemu_smoke: --heap-neg release_head_first needs --heap-run-storm and --block-kb > 256")
    if "--tlb-test" in args:
        k = args.index("--tlb-test")
        args.pop(k)
        TLB_TEST = 1
        if k < len(args) and args[k] in ("2", "3"):
            TLB_TEST = int(args.pop(k))
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)  # each is the unit's main thread (1: the trim drill)
    global STACKW, STACKW_NEG
    if "--stackw" in args:
        args.remove("--stackw")
        if TLB_TEST != 2:
            sys.exit("qemu_smoke: --stackw goes with --tlb-test 2")
        STACKW = True
    if "--stackw-neg" in args:
        k = args.index("--stackw-neg")
        args.pop(k)
        STACKW_NEG = args.pop(k) if k < len(args) else ""
        if not STACKW or STACKW_NEG not in STACKW_NEGS:
            sys.exit("qemu_smoke: --stackw-neg " + ", ".join(STACKW_NEGS) + " (with --stackw)")
    global STACK_LOCK_TEST, STACK_LOCK_NEG
    if "--stack-lock-test" in args:
        k = args.index("--stack-lock-test")
        args.pop(k)
        STACK_LOCK_TEST = int(args.pop(k)) if k < len(args) and args[k] in ("1", "2") else 0
        if not STACK_LOCK_TEST:
            sys.exit("qemu_smoke: --stack-lock-test 1|2")
        if STACK_LOCK_TEST == 2:
            UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if "--stack-lock-neg" in args:
        k = args.index("--stack-lock-neg")
        args.pop(k)
        STACK_LOCK_NEG = args.pop(k) if k < len(args) else ""
        if STACK_LOCK_NEG not in {1: ("uncached", "no_rehint"), 2: ("uncached",)}.get(STACK_LOCK_TEST, ()):
            sys.exit("qemu_smoke: --stack-lock-neg uncached|no_rehint (with --stack-lock-test 1) or uncached (with 2)")
    if "--tlb-neg" in args:
        k = args.index("--tlb-neg")
        args.pop(k)
        TLB_NEG = args.pop(k) if k < len(args) else ""
        if TLB_NEG not in {1: TLB_NEGS, 2: TLB_NEGS2, 3: TLB_NEGS3}.get(TLB_TEST, ()):
            sys.exit("qemu_smoke: --tlb-neg " + ", ".join(TLB_NEGS) + " (with --tlb-test), " + ", ".join(TLB_NEGS2) +
                     " (with --tlb-test 2) or " + ", ".join(TLB_NEGS3) + " (with --tlb-test 3)")
    global TLB_KICK
    if "--tlb-kick" in args:
        args.remove("--tlb-kick")
        TLB_KICK = True
        if TLB_TEST != 2 or TLB_NEG not in (None, "no_dgate"):
            sys.exit("qemu_smoke: --tlb-kick needs --tlb-test 2, with no --tlb-neg or --tlb-neg no_dgate")
    global MARKQ, MARKQ_SLICES
    if "--markq" in args:
        k = args.index("--markq")
        args.pop(k)
        if k >= len(args) or args[k] not in MARKQ_ROWS:
            sys.exit("qemu_smoke: --markq takes one of " + ", ".join(MARKQ_ROWS))
        MARKQ = args.pop(k)
    if "--markq-slices" in args:
        k = args.index("--markq-slices")
        args.pop(k)
        if MARKQ != "ar" or k >= len(args) or not args[k].isdigit() or int(args[k]) == 0:
            sys.exit("qemu_smoke: --markq-slices N (N > 0) goes with --markq ar")
        MARKQ_SLICES = int(args.pop(k))
    global LOS, LOS_TEST, LOS_NEG
    if "--los" in args:
        args.remove("--los")
        LOS = True
    if "--los-test" in args:
        args.remove("--los-test")
        LOS = LOS_TEST = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    global HBR
    if "--hbr" in args:
        args.remove("--hbr")
        HBR = True
        if UNIT["end"] != ("abort", 2):
            sys.exit("qemu_smoke: --hbr goes with --unit-end abort:2")
    global R30_NEG
    if "--r30-neg" in args:
        k = args.index("--r30-neg")
        args.pop(k)
        R30_NEG = args.pop(k) if k < len(args) else ""
        if R30_NEG not in R30_NEGS:
            sys.exit("qemu_smoke: --r30-neg " + ", ".join(R30_NEGS))
    if "--los-neg" in args:
        k = args.index("--los-neg")
        args.pop(k)
        LOS_NEG = args.pop(k) if k < len(args) else ""
        if not LOS_TEST or LOS_NEG not in LOS_NEGS:
            sys.exit("qemu_smoke: --los-neg " + ", ".join(LOS_NEGS) + " (with --los-test)")
    global PAIR_IN_L
    if "--pair-in-l" in args:
        args.remove("--pair-in-l")
        if not LOS:
            sys.exit("qemu_smoke: --pair-in-l (with --los or --los-test)")
        PAIR_IN_L = True
    global LOS_ALLOC, LOS_PARK, LOS_PARK_NEG
    if "--los-alloc" in args:
        k = args.index("--los-alloc")
        args.pop(k)
        LOS_ALLOC = int(args.pop(k), 0) if k < len(args) and re.fullmatch(r"(0x)?[0-9a-f]+", args[k]) else None
        if LOS_ALLOC is None:
            sys.exit("qemu_smoke: --los-alloc N (with --los)")
    if "--los-park" in args:
        args.remove("--los-park")
        LOS_PARK = True
    global LOS_COLLECT, LOS_COLLECT_NEG, LOS_HEAL_REC
    if "--los-collect" in args:
        args.remove("--los-collect")
        LOS_COLLECT = True
    if "--los-heal-rec" in args:
        args.remove("--los-heal-rec")
        LOS_HEAL_REC = True
    global LOS_ORACLE
    if "--los-oracle" in args:
        if not GC_VERIFY or LOS_COLLECT or LOS_HEAL_REC:  # GC_VERIFY: --gc-verify*, parsed above
            sys.exit("qemu_smoke: --los-oracle goes with --gc-verify, not --los-collect or --los-heal-rec")
        args.remove("--los-oracle")
        LOS_ORACLE = True
    if "--los-collect-neg" in args:
        k = args.index("--los-collect-neg")
        args.pop(k)
        LOS_COLLECT_NEG = args.pop(k) if k < len(args) else ""
        if LOS_COLLECT_NEG not in LOS_COLLECT_NEGS or (LOS_COLLECT_NEG == "l_no_rec") != LOS_HEAL_REC or \
                (LOS_COLLECT_NEG == "l_list_marked") != LOS_ORACLE or \
                not (LOS_COLLECT or LOS_HEAL_REC or LOS_ORACLE or LOS_COLLECT_NEG == "l_backstop"):
            if LOS_COLLECT_NEG in ("rescan_skips_l", "l_push_lost"):
                sys.exit("qemu_smoke: --los-collect-neg %s: removed with the single mark queue's Rescan "
                         "(backstop_skips_l and l_backstop are its successors)" % LOS_COLLECT_NEG)
            sys.exit("qemu_smoke: --los-collect-neg " + ", ".join(LOS_COLLECT_NEGS[:2]) +
                     " (with --los-collect), l_backstop (with or without it), l_no_rec (with --los-heal-rec)"
                     " or l_list_marked (with --los-oracle)")
    if "--los-park-neg" in args:
        k = args.index("--los-park-neg")
        args.pop(k)
        LOS_PARK_NEG = args.pop(k) if k < len(args) else ""
        if not LOS_PARK or LOS_PARK_NEG not in LOS_PARK_NEG_PANIC:
            sys.exit("qemu_smoke: --los-park-neg " + ", ".join(LOS_PARK_NEG_PANIC) + " (with --los-park)")
    if (LOS_ALLOC is not None or LOS_PARK) and (not LOS or LOS_TEST):
        sys.exit("qemu_smoke: --los-alloc and --los-park go with --los, not --los-test")
    global ZERO_NEG, ZERO_XDOM, ZERO_XDOM_KNEG, ZERO_CHECK, ZERO_CHECK_NEG, ZERO_ORPHAN
    if "--zero-neg" in args:
        k = args.index("--zero-neg")
        args.pop(k)
        ZERO_NEG = args.pop(k) if k < len(args) else ""
        if ZERO_NEG not in ZERO_NEGS:
            sys.exit("qemu_smoke: --zero-neg " + ", ".join(ZERO_NEGS))
    for flag, v in (("--zero-xdom", 1), ("--zero-xdom-nowrite", 2)):
        if flag in args:
            args.remove(flag)
            ZERO_XDOM = v
            UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if ZERO_XDOM and ZERO_NEG not in (None, "no_low_water", "no_low_water,resume_permit_lost"):
        sys.exit("qemu_smoke: --zero-xdom with --zero-neg no_low_water or no_low_water,resume_permit_lost only")
    if ZERO_NEG == "no_low_water,resume_permit_lost" and ZERO_XDOM != 1:
        sys.exit("qemu_smoke: --zero-neg no_low_water,resume_permit_lost with --zero-xdom only")
    if "--zero-xdom-kneg" in args:
        args.remove("--zero-xdom-kneg")
        ZERO_XDOM_KNEG = True
        if not ZERO_XDOM or ZERO_NEG != "no_low_water":
            sys.exit("qemu_smoke: --zero-xdom-kneg with --zero-xdom (or --zero-xdom-nowrite) and --zero-neg "
                     "no_low_water only")
    if "--zero-orphan" in args:
        args.remove("--zero-orphan")
        ZERO_ORPHAN = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
        if ZERO_XDOM or ZERO_NEG:
            sys.exit("qemu_smoke: --zero-orphan without --zero-xdom and --zero-neg")
    if "--zero-check" in args:
        args.remove("--zero-check")
        ZERO_CHECK = True
    if ZERO_NEG == "write_past_cur" and not ZERO_CHECK:
        sys.exit("qemu_smoke: --zero-neg write_past_cur with --zero-check only")
    if "--zero-check-neg" in args:
        k = args.index("--zero-check-neg")
        args.pop(k)
        ZERO_CHECK_NEG = args.pop(k) if k < len(args) else ""
        if not ZERO_CHECK or ZERO_CHECK_NEG not in ZERO_CHECK_NEGS:
            sys.exit("qemu_smoke: --zero-check-neg " + ", ".join(ZERO_CHECK_NEGS) + " (with --zero-check)")
    global DOM_PUB_TEST, DOM_PUB_NEG
    if "--dom-pub-test" in args:
        args.remove("--dom-pub-test")
        DOM_PUB_TEST = True
    if "--dom-pub-neg" in args:
        k = args.index("--dom-pub-neg")
        args.pop(k)
        DOM_PUB_NEG = args.pop(k) if k < len(args) else ""
        if not DOM_PUB_TEST or (DOM_PUB_NEG not in DOM_PUB_NEG_ROWS and DOM_PUB_NEG not in DOM_PUB_NEG_VOID and
                                DOM_PUB_NEG != "t2_short"):
            sys.exit("qemu_smoke: --dom-pub-neg " + ", ".join(sorted(DOM_PUB_NEG_ROWS) + sorted(DOM_PUB_NEG_VOID) +
                                                              ["t2_short"]) + " (with --dom-pub-test)")
    global LINE_REC_TEST, LINE_REC_NEG
    if "--line-rec-test" in args:
        args.remove("--line-rec-test")
        if not DOM_PUB_TEST or X64_CPUS < 2:
            sys.exit("qemu_smoke: --line-rec-test goes with --dom-pub-test and --smp 2 or more (its smp row)")
        LINE_REC_TEST = True
    if "--line-rec-neg" in args:
        k = args.index("--line-rec-neg")
        args.pop(k)
        LINE_REC_NEG = args.pop(k) if k < len(args) else ""
        if not LINE_REC_TEST or LINE_REC_NEG not in LINE_REC_NEG_N:
            sys.exit("qemu_smoke: --line-rec-neg " + ", ".join(sorted(LINE_REC_NEG_N)) + " (with --line-rec-test)")
    global LINE_HEAL_TEST
    if "--line-heal-test" in args:
        args.remove("--line-heal-test")
        if not LINE_REC_TEST or "--closure-check" not in args or (LINE_REC_NEG is not None and LINE_REC_NEG not in LINE_HEAL_LINES):
            sys.exit("qemu_smoke: --line-heal-test goes with --line-rec-test and --closure-check (--line-rec-neg: no_sweep or rec0)")
        LINE_HEAL_TEST = True
    global STACKB_TEST, STACKB_NEG
    if "--stackb-test" in args:
        args.remove("--stackb-test")
        if not DOM_PUB_TEST:
            sys.exit("qemu_smoke: --stackb-test goes with --dom-pub-test")
        STACKB_TEST = True
    global STACKB_MODE
    if "--stackb-mode" in args:
        k = args.index("--stackb-mode")
        args.pop(k)
        m = args.pop(k) if k < len(args) else ""
        if not STACKB_TEST or m not in ("2", "3"):
            sys.exit("qemu_smoke: --stackb-mode 2 or 3 (with --stackb-test)")
        STACKB_MODE = int(m)
        if X64_CPUS not in ({2: (2, 4), 3: (2,)}[STACKB_MODE]):
            sys.exit("qemu_smoke: --stackb-mode 2 boots at --smp 4 or --smp 2 (the laggard's), 3 at --smp 2")
    global STACKB_HOLD
    if "--stackb-hold" in args:
        args.remove("--stackb-hold")
        if not STACKB_TEST or STACKB_MODE != 2:
            sys.exit("qemu_smoke: --stackb-hold goes with --stackb-test --stackb-mode 2")
        STACKB_HOLD = True
    if "--stackb-neg" in args:
        k = args.index("--stackb-neg")
        args.pop(k)
        STACKB_NEG = args.pop(k) if k < len(args) else ""
        # no_free_drain also on the charged_res reclaim image (--k6 ...-reclaimend-charged_res): its reclaim PANICs.
        res_end = STACKB_NEG == "no_free_drain" and K6_SUFFIX.endswith("-reclaimend-charged_res")
        if not (STACKB_TEST or res_end) or STACKB_NEG not in STACKB_NEG_N:
            sys.exit("qemu_smoke: --stackb-neg " + ", ".join(sorted(STACKB_NEG_N)) +
                     " (with --stackb-test; no_free_drain also with --k6 ...-reclaimend-charged_res)")
        if STACKB_TEST and STACKB_NEG_MODE[STACKB_NEG] != STACKB_MODE:
            sys.exit("qemu_smoke: --stackb-neg %s goes with --stackb-mode %d" % (STACKB_NEG, STACKB_NEG_MODE[STACKB_NEG]))
        if STACKB_TEST and STACKB_NEG in STACKB_NEG_SMP and X64_CPUS != STACKB_NEG_SMP[STACKB_NEG]:
            sys.exit("qemu_smoke: --stackb-neg %s boots at --smp %d" % (STACKB_NEG, STACKB_NEG_SMP[STACKB_NEG]))
    global LINE_HEAL_CHAIN_NEG
    if "--line-heal-chain-neg" in args:
        args.remove("--line-heal-chain-neg")
        if not LINE_HEAL_TEST:
            sys.exit("qemu_smoke: --line-heal-chain-neg goes with --line-heal-test")
        LINE_HEAL_CHAIN_NEG = True
    global DOM_RET_TEST, DOM_RET_NEG
    if "--dom-ret-test" in args:
        args.remove("--dom-ret-test")
        DOM_RET_TEST = True
    if "--dom-ret-neg" in args:
        k = args.index("--dom-ret-neg")
        args.pop(k)
        DOM_RET_NEG = args.pop(k) if k < len(args) else ""
        if not DOM_RET_TEST or DOM_RET_NEG not in DOM_RET_NEG_ROWS:
            sys.exit("qemu_smoke: --dom-ret-neg " + ", ".join(sorted(DOM_RET_NEG_ROWS)) + " (with --dom-ret-test)")
    global DOM_FREE_TEST, DOM_FREE_NEG, DOM_FREE_VETO
    if "--dom-free-test" in args:
        args.remove("--dom-free-test")
        DOM_FREE_TEST = True
    if "--dom-free-neg" in args:
        k = args.index("--dom-free-neg")
        args.pop(k)
        DOM_FREE_NEG = args.pop(k) if k < len(args) else ""
        if not DOM_FREE_TEST or DOM_FREE_NEG not in DOM_FREE_NEG_ROWS:
            sys.exit("qemu_smoke: --dom-free-neg " + ", ".join(sorted(DOM_FREE_NEG_ROWS)) + " (with --dom-free-test)")
    if "--dom-free-veto" in args:
        args.remove("--dom-free-veto")
        DOM_FREE_VETO = True
        if not DOM_FREE_TEST:
            sys.exit("qemu_smoke: --dom-free-veto: only with --dom-free-test")
    if DOM_FREE_NEG == "free_reached" and not DOM_FREE_VETO:
        sys.exit("qemu_smoke: --dom-free-neg free_reached: only with --dom-free-veto")
    global RSEQ_TEST, RSEQ_NEG, TCG_INSN_TB, RSEQ_STORM, ICOUNT, RSEQ_BOARD
    if "--rseq-test" in args:
        args.remove("--rseq-test")
        RSEQ_TEST = True
        UNIT["out"], UNIT["end"] = b"", ("exit", 0)
    if "--rseq-neg" in args:
        k = args.index("--rseq-neg")
        args.pop(k)
        RSEQ_NEG = args.pop(k) if k < len(args) else ""
        if RSEQ_NEG in RSEQ_UNIT_NEGS:
            if RSEQ_TEST:
                sys.exit("qemu_smoke: --rseq-neg %s goes without --rseq-test (the unit runs)" % RSEQ_NEG)
        elif not RSEQ_TEST or RSEQ_NEG not in RSEQ_NEGS and RSEQ_NEG not in RSEQ_STORM_NEGS:
            sys.exit("qemu_smoke: --rseq-neg " + ", ".join(list(RSEQ_NEGS) + list(RSEQ_STORM_NEGS)) +
                     " (with --rseq-test), or " + ", ".join(RSEQ_UNIT_NEGS) + " (without)")
    for flag in ("--rseq-storm", "--rseq-mech", "--icount"):
        if flag in args:
            args.remove(flag)
            if not RSEQ_TEST:
                sys.exit("qemu_smoke: %s goes with an RSEQ_SELFTEST image only (--rseq-test)" % flag)
            if flag == "--icount":
                ICOUNT = True
            elif RSEQ_STORM:
                sys.exit("qemu_smoke: --rseq-storm or --rseq-mech, not both")
            else:
                RSEQ_STORM = 1 if flag == "--rseq-storm" else 2
    if "--rseq-kwin-clamp" in args:
        args.remove("--rseq-kwin-clamp")
        globals()["RSEQ_KWIN_CLAMP"] = True
    if "--rseq-board" in args:
        args.remove("--rseq-board")
        RSEQ_BOARD = True
        if RSEQ_STORM != 1:
            sys.exit("qemu_smoke: --rseq-board goes with --rseq-test --rseq-storm")
    if RSEQ_NEG and (RSEQ_NEG in RSEQ_STORM_NEGS) != bool(RSEQ_STORM):
        sys.exit("qemu_smoke: --rseq-neg %s goes %s --rseq-storm or --rseq-mech" % (RSEQ_NEG, "with" if not RSEQ_STORM else "without"))
    if "--tcg-insn-tb" in args:
        args.remove("--tcg-insn-tb")
        TCG_INSN_TB = True  # with --rseq-test, or with --lvb-raw-test (checked once that flag is parsed, below)
    if "--trap-ist1" in args:
        global TRAP_IST1
        TRAP_IST1 = True
        args.remove("--trap-ist1")
    global MTRR_CHECK, MTRR_NEG, MTRR_REFUSE, SIDEMAP_NEG
    if "--mtrr-check" in args:
        args.remove("--mtrr-check")
        MTRR_CHECK = True
    if "--mtrr-neg" in args:
        k = args.index("--mtrr-neg")
        args.pop(k)
        MTRR_NEG = args.pop(k) if k < len(args) else ""
        if MTRR_NEG not in ("force", "uc_ram", "pat_ram"):
            sys.exit("qemu_smoke: --mtrr-neg force, uc_ram or pat_ram")
        MTRR_CHECK = True
    if "--mtrr-report" in args:
        args.remove("--mtrr-report")
        MTRR_REFUSE = False
        MTRR_CHECK = True
    if "--sidemap-neg" in args:
        i = args.index("--sidemap-neg")
        if i + 1 >= len(args) or args[i + 1] not in ("short", "norun"):
            sys.exit("--sidemap-neg needs short or norun")
        SIDEMAP_NEG = args[i + 1]
        del args[i:i + 2]
    global COLOURS, COLOUR_NEG, IRM_NEG, KABI_COLOUR_TEST, KABI_COLOUR_NEG, BD5_NEG, IDLE_NEG, COLOUR1_FLOOR, LVB_RAW_TEST
    global TID_TEST, TID_NEG
    if "--lvb-raw-test" in args:
        args.remove("--lvb-raw-test")
        LVB_RAW_TEST = True
    if TCG_INSN_TB and not (RSEQ_TEST or LVB_RAW_TEST):
        sys.exit("qemu_smoke: --tcg-insn-tb goes with an RSEQ_SELFTEST image (--rseq-test) or a raw test unit's image "
                 "(--lvb-raw-test) only")
    if "--colour1-floor" in args:
        k = args.index("--colour1-floor")
        COLOUR1_FLOOR = int(args[k + 1], 0)
        del args[k:k + 2]
    global PHASE_THREAD_NEG
    if "--phase-thread-neg" in args:
        k = args.index("--phase-thread-neg")
        PHASE_THREAD_NEG = args[k + 1]
        del args[k:k + 2]
        if PHASE_THREAD_NEG not in ("running_mask", "old_rule"):
            sys.exit("qemu_smoke: --phase-thread-neg running_mask or old_rule")
    for flag in ("--bd5-neg", "--idle-neg"):
        if flag in args:
            args.remove(flag)
            if flag == "--bd5-neg":
                BD5_NEG = True
            else:
                IDLE_NEG = True
    for flag in ("--colours", "--colour-neg", "--colour-neg-handle", "--colour-neg-bad", "--irm-neg"):
        if flag in args:
            args.remove(flag)
            if flag == "--colours":
                COLOURS = True
            elif flag == "--colour-neg":
                COLOUR_NEG = 1
            elif flag == "--colour-neg-handle":
                COLOUR_NEG = 2
            elif flag == "--colour-neg-bad":
                COLOUR_NEG = 3
            else:
                IRM_NEG = True
    for flag in ("--kabi-colour-test", "--kabi-colour-neg"):
        if flag in args:
            k = args.index(flag)
            n = int(args[k + 1], 0)
            del args[k:k + 2]
            if flag == "--kabi-colour-test":
                if n not in (1, 2, 3):
                    sys.exit("qemu_smoke: --kabi-colour-test 1, 2 or 3")
                KABI_COLOUR_TEST = n
            else:
                if n not in (2, 12, 13, 16):
                    sys.exit("qemu_smoke: --kabi-colour-neg 2, 12, 13 or 16")
                KABI_COLOUR_NEG = n
    if (COLOUR_NEG or IRM_NEG or KABI_COLOUR_TEST) and not COLOURS:
        sys.exit("qemu_smoke: --colour-neg, --irm-neg and --kabi-colour-test need --colours")
    if (HEAL_TEST or HEAL_FAULT in (10, 11)) and not COLOURS:
        sys.exit("qemu_smoke: --heal-test and --heal-fault 10/11 need --colours")
    if HEAL_NEG_RAW and not HEAL_TEST and not (HEAL_NEG_RAW == 2 and PHASE_COLOURS):
        sys.exit("qemu_smoke: --heal-neg-fs and --heal-neg-open need --heal-test (--heal-neg-fs also --phase-colours)")
    if (PHASE_COLOURS or PHASE_COLOURS_NEG) and not (PHASE_COLOURS and PHASE and COLOURS and HEAL_DRILL):
        sys.exit("qemu_smoke: --phase-colours needs --phase, --colours and --heal-drill; --phase-colours-neg needs --phase-colours")
    if HEAL_NEG_RAW == 3 and HEAL_FAULT != 5:
        sys.exit("qemu_smoke: --heal-neg-open needs --heal-fault 5")
    if HEAL_TEST and (DOMAINS_ON or HEAL_FAULT not in (0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16) or
                      (HEAL_FAULT in (15, 16) and not LOS)):
        sys.exit("qemu_smoke: --heal-test: no --dom-test; --heal-fault 1 or 5-11 (12-14 with --gc-marker-image, "
                 "15-16 with --los)")
    if (BD5_NEG or IDLE_NEG) and not COLOURS:
        sys.exit("qemu_smoke: --bd5-neg and --idle-neg need --colours")
    if PHASE_THREAD_NEG and not COLOURS:
        sys.exit("qemu_smoke: --phase-thread-neg needs --colours")
    if COLOUR_NEG == 2 and not DOMAINS_ON:
        sys.exit("qemu_smoke: --colour-neg-handle needs --domains")
    if KABI_COLOUR_NEG and not KABI_COLOUR_TEST:
        sys.exit("qemu_smoke: --kabi-colour-neg needs --kabi-colour-test")
    if (KABI_COLOUR_NEG == 16) != (KABI_COLOUR_TEST == 3 and KABI_COLOUR_NEG != 0):
        sys.exit("qemu_smoke: --kabi-colour-neg 16 goes with --kabi-colour-test 3, and only it")
    if "--tid-test" in args:
        args.remove("--tid-test")
        TID_TEST = True
    if TID_TEST and not (COLOURS and PHASE):
        sys.exit("qemu_smoke: --tid-test needs --colours and --phase")
    if "--tid-neg" in args:
        args.remove("--tid-neg")
        TID_NEG = True
    if TID_NEG and not COLOURS:
        sys.exit("qemu_smoke: --tid-neg needs --colours")
    for flag, mode in (("--irq-test", "plain"), ("--irq-test-pf", "pf")):
        if flag in args:
            IRQ_TEST = mode
            args.remove(flag)
    if IRQ_TEST == "pf":
        UNIT["out"], UNIT["end"] = b"", ("trap", 14)
    if IRQ_TEST:
        if nic == "devmem" or board or gc_dump or GC_VERIFY:
            sys.exit("qemu_smoke: --irq-test* has its own image; no --devmem, --board-check, "
                     "--gc-dump or --gc-verify*")
    need = [(LINE_PLACE, 2, "--line-place"), (LINE_CAP, 2, "--line-cap"), (SMP_TEST, 2, "--smp-test / --smp-neg"),
            (UNIT_STOP_TEST, 2, "--unit-stop-test"), (PAGE_TEST in (2, 3), 3, "--page-test 2/3"),
            (THREAD_TEST == 7 and not SPAWN_STORM and not SPAWN_LAT and not SLOT_EXHAUST, 4, "--thread-test 7"),
            (THREAD_TEST == 7 and SPAWN_STORM, 2, "--thread-test 7 --spawn-storm"),
            (RSEQ_TEST and not RSEQ_STORM, 3, "--rseq-test"), (RSEQ_STORM, 2, "--rseq-storm/--rseq-mech"),
            (IR_LINE_MOVE, 4, "--ir-line-move")]
    for on, cpus, what in need:
        if on and X64_CPUS < cpus:
            sys.exit("qemu_smoke: %s needs %d CPUs or more (--smp %d)" % (what, cpus, X64_CPUS))
    global GC_MARKER_TEST, GC_LOADPASS_NEG, GC_LOADMAPS_NEG, KABI_NODOM_NEG, GC_PAIRS_USE_TEST, UNIT_REFUSED, LOAD_BUMP_NEG
    if "--load-bump-neg" in args:
        args.remove("--load-bump-neg")
        LOAD_BUMP_NEG = True
    global LOAD_BUMP_ID_NEG, UNIT_RO_NEG
    if "--load-bump-id-neg" in args:
        args.remove("--load-bump-id-neg")
        LOAD_BUMP_ID_NEG = True
    if "--unit-ro-neg" in args:
        k = args.index("--unit-ro-neg")
        if k + 1 >= len(args) or args[k + 1] not in ("identity", "window", "text"):
            sys.exit("qemu_smoke: --unit-ro-neg identity|window|text")
        UNIT_RO_NEG = args[k + 1]
        del args[k:k + 2]
    global DOMGC_BUMP_NEG
    if "--domgc-bump-neg" in args:
        args.remove("--domgc-bump-neg")
        DOMGC_BUMP_NEG = True
    # --marker-image (GC_MARKER=1, with --domains) is the marker's image as --gc-marker-image is without DOMAINS:
    # the marker's sub-flags below take either, so it is read here as --gc-marker-image plus MARKER_PRODUCT.
    global MARKER_PRODUCT
    if "--gc-marker-image" in args and DOMAINS_ON:
        sys.exit("qemu_smoke: --gc-marker-image is the marker without DOMAINS; with --domains it is --marker-image")
    if "--marker-image" in args:
        if not DOMAINS_ON or "--gc-marker-image" in args:
            sys.exit("qemu_smoke: --marker-image goes with --domains, not with --gc-marker-image")
        args[args.index("--marker-image")] = "--gc-marker-image"
        MARKER_PRODUCT = True
    if "--gc-marker-test" in args and "--gc-marker-image" in args:
        sys.exit("qemu_smoke: --gc-marker-test and --gc-marker-image are two images; give one")
    global MARKER_NEG
    if "--marker-neg" in args:
        i = args.index("--marker-neg")
        if i + 1 < len(args) and args[i + 1] == "8":
            sys.exit("qemu_smoke: --marker-neg 8 (term_flag_late): removed with the single mark queue "
                     "(MARKQ_NEG=markq_seal_unmasked is its successor)")
        if i + 1 >= len(args) or args[i + 1] not in ("1", "2", "3", "4", "5", "6", "7", "9", "10", "11", "12", "13", "18", "19", "20") or "--gc-marker-image" not in args or (args[i + 1] == "19" and "--marker-census" not in args):
            sys.exit("qemu_smoke: --marker-neg 1-7, 9-13, 18 or 20 goes with --gc-marker-image; 19 also with "
                     "--marker-census")
        MARKER_NEG = int(args[i + 1])
        del args[i:i + 2]
    global MARKER_DOM_NEG
    if "--marker-dom-neg" in args:
        i = args.index("--marker-dom-neg")
        if i + 1 >= len(args) or args[i + 1] not in ("1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12") or "--gc-marker-image" not in args or not COLOURS:
            sys.exit("qemu_smoke: --marker-dom-neg 1-12 goes with --gc-marker-image, --domains and --colours")
        MARKER_DOM_NEG = int(args[i + 1])
        del args[i:i + 2]
    global GC_VERIFY_DOM_NEG, DEAD_BRANCH
    if "--gc-verify-dom-neg" in args:
        i = args.index("--gc-verify-dom-neg")
        if i + 1 >= len(args) or args[i + 1] != "1" or "--gc-marker-image" not in args or not COLOURS or "--allthreads" not in args:
            sys.exit("qemu_smoke: --gc-verify-dom-neg 1 goes with --gc-marker-image, --domains, --colours and --allthreads")
        GC_VERIFY_DOM_NEG = 1
        del args[i:i + 2]
    if "--dead-branch" in args:
        i = args.index("--dead-branch")
        if i + 1 >= len(args) or args[i + 1] not in DEAD_BRANCH_ROWS or "--gc-marker-image" not in args or not COLOURS or \
                "--reclaim" not in args or "--allthreads" not in args:
            sys.exit("qemu_smoke: --dead-branch %s goes with --gc-marker-image, --domains, --colours, --reclaim and "
                     "--allthreads 2" % "|".join(DEAD_BRANCH_ROWS))
        DEAD_BRANCH = args[i + 1]
        del args[i:i + 2]
    global MARKER_DOM_HOLD
    if "--marker-dom-hold" in args:
        if "--gc-marker-image" not in args or not COLOURS:
            sys.exit("qemu_smoke: --marker-dom-hold goes with --gc-marker-image, --domains and --colours")
        MARKER_DOM_HOLD = 1
        args.remove("--marker-dom-hold")
    global DOM_CYCLE_NEG
    if "--dom-cycle-neg" in args:
        i = args.index("--dom-cycle-neg")
        if i + 1 >= len(args) or args[i + 1] not in ("1", "2") or "--gc-marker-image" not in args or not COLOURS:
            sys.exit("qemu_smoke: --dom-cycle-neg 1 or 2 goes with --gc-marker-image, --domains, --colours and --allthreads")
        DOM_CYCLE_NEG = int(args[i + 1])
        del args[i:i + 2]
    global HEAL_NEG_MARK
    if "--heal-neg-mark" in args:
        i = args.index("--heal-neg-mark")
        if i + 1 >= len(args) or args[i + 1] not in ("9", "10", "11", "12", "13", "14") or "--gc-marker-image" not in args or not COLOURS or not DOMAINS_ON:
            sys.exit("qemu_smoke: --heal-neg-mark 9-14 goes with --gc-marker-image, --domains and --colours")
        HEAL_NEG_MARK = int(args[i + 1])
        del args[i:i + 2]
    global NE_STEP
    if "--ne-step" in args:
        i = args.index("--ne-step")
        if i + 1 >= len(args) or args[i + 1] not in ("rh", "rc", "rk") or "--gc-marker-image" not in args or not COLOURS or X64_CPUS < 2:
            sys.exit("qemu_smoke: --ne-step rh, rc or rk goes with --gc-marker-image, --domains, --colours and --smp 2 or more")
        NE_STEP = args[i + 1]
        del args[i:i + 2]
    global MARKQ_TEST, MARKQ_NEG, MARKQ_STATS_CHECK
    marker_image = "--gc-marker-image" in args or "--marker-image" in args
    if "--markq-test" in args:
        i = args.index("--markq-test")
        if i + 1 >= len(args) or args[i + 1] not in ("1", "2", "3", "4", "5") or not marker_image:
            sys.exit("qemu_smoke: --markq-test 1 to 5 goes with a marker image")
        MARKQ_TEST = int(args[i + 1])
        del args[i:i + 2]
    if "--markq-neg" in args:
        i = args.index("--markq-neg")
        if i + 1 >= len(args) or not re.fullmatch(r"[a-z0-9_]+", args[i + 1]) or not marker_image:
            sys.exit("qemu_smoke: --markq-neg NAME goes with a marker image")
        MARKQ_NEG = args[i + 1]
        if MARKQ_TEST == 1 and MARKQ_NEG not in MARKQ_NEG_LINE:
            sys.exit("qemu_smoke: with --markq-test 1, --markq-neg is list_no_tag or pool_no_return")
        del args[i:i + 2]
    if "--markq-stats-check" in args:
        if not marker_image:
            sys.exit("qemu_smoke: --markq-stats-check goes with a marker image")
        args.remove("--markq-stats-check")
        MARKQ_STATS_CHECK = True
    global MARKER_CENSUS
    if "--marker-census" in args:
        if "--gc-marker-image" not in args or not COLOURS:  # COLOURS: --colours, parsed above
            sys.exit("qemu_smoke: --marker-census goes with --gc-marker-image and --colours")
        args.remove("--marker-census")
        MARKER_CENSUS = True
    global MARKER_NEG18_GEN
    if "--marker-neg18-gen" in args:
        i = args.index("--marker-neg18-gen")
        if i + 1 >= len(args) or not args[i + 1].isdigit() or not 1 <= int(args[i + 1]) <= 99999 or MARKER_NEG != 18:
            sys.exit("qemu_smoke: --marker-neg18-gen 1-99999 goes with --marker-neg 18")
        MARKER_NEG18_GEN = int(args[i + 1])
        del args[i:i + 2]
    global MARKER_NEG18_RUN
    if "--marker-neg18-run" in args:
        if not MARKER_NEG18_GEN:
            sys.exit("qemu_smoke: --marker-neg18-run goes with --marker-neg18-gen")
        args.remove("--marker-neg18-run")
        MARKER_NEG18_RUN = True
    global CAS_UNIT
    if "--cas-unit" in args:
        i = args.index("--cas-unit")
        if i + 1 >= len(args) or args[i + 1] not in ("casx2", "casflip"):
            sys.exit("qemu_smoke: --cas-unit casx2 or casflip")
        CAS_UNIT = args[i + 1]
        del args[i:i + 2]
        if not PHASE or UNIT["end"] != ("exit", 7 if CAS_UNIT == "casx2" else 3):
            sys.exit("qemu_smoke: --cas-unit casx2 goes with --phase and --unit-end exit:7, casflip with --phase and "
                     "--unit-end exit:3")
        if CAS_UNIT == "casflip" and (MARKER_NEG != 10 or not TID_TEST):
            sys.exit("qemu_smoke: --cas-unit casflip goes with --marker-neg 10 and --tid-test")
    global MARKER_TAMS_GAP
    if "--marker-tams-gap" in args:
        i = args.index("--marker-tams-gap")
        if (i + 1 >= len(args) or not args[i + 1].isdigit() or not 1 <= int(args[i + 1]) <= 20000 or
                "--gc-marker-image" not in args or not COLOURS):  # COLOURS: --colours, parsed above
            sys.exit("qemu_smoke: --marker-tams-gap 1-20000 goes with --gc-marker-image and --colours")
        MARKER_TAMS_GAP = int(args[i + 1])
        del args[i:i + 2]
    global HEAL_TAG_PERIOD, HEAL_TAG_NEG
    if "--heal-tag-period" in args:
        i = args.index("--heal-tag-period")
        if (i + 1 >= len(args) or not args[i + 1].isdigit() or not 3 <= int(args[i + 1]) <= 65535 or
                "--gc-marker-image" not in args or not COLOURS):
            sys.exit("qemu_smoke: --heal-tag-period 3-65535 goes with --gc-marker-image and --colours")
        HEAL_TAG_PERIOD = int(args[i + 1])
        del args[i:i + 2]
    if "--heal-tag-neg" in args:
        if not HEAL_TAG_PERIOD:
            sys.exit("qemu_smoke: --heal-tag-neg goes with --heal-tag-period")
        args.remove("--heal-tag-neg")
        HEAL_TAG_NEG = True
    global MARK_TW_TIME
    if "--mark-tw-time" in args:
        if "--gc-marker-image" not in args or not COLOURS:
            sys.exit("qemu_smoke: --mark-tw-time goes with --gc-marker-image and --colours")
        args.remove("--mark-tw-time")
        MARK_TW_TIME = True
    global CPU_MASK_NEG, CPU_MASK_PROBE
    for flag in ("--cpu-mask-neg", "--cpu-mask-probe"):
        if flag in args:
            if "--gc-marker-image" not in args or not COLOURS or not PHASE:  # COLOURS, PHASE: parsed above
                sys.exit("qemu_smoke: %s goes with --gc-marker-image, --colours and --phase" % flag)
            args.remove(flag)
            if flag == "--cpu-mask-neg":
                CPU_MASK_NEG = True
            else:
                CPU_MASK_PROBE = True
    if CPU_MASK_NEG and CPU_MASK_PROBE:
        sys.exit("qemu_smoke: --cpu-mask-probe does not go with --cpu-mask-neg")
    global CLOSURE_CHECK, CLOSURE_CHECK_NEG
    if "--closure-check" in args:
        if "--gc-marker-image" not in args or not COLOURS:  # COLOURS: --colours, parsed above
            sys.exit("qemu_smoke: --closure-check goes with --gc-marker-image and --colours")
        args.remove("--closure-check")
        CLOSURE_CHECK = True
    if "--closure-check-neg" in args:
        if not CLOSURE_CHECK:
            sys.exit("qemu_smoke: --closure-check-neg goes with --closure-check")
        args.remove("--closure-check-neg")
        CLOSURE_CHECK_NEG = 1
    if "--closure-check-neg-pair" in args:
        if not CLOSURE_CHECK or CLOSURE_CHECK_NEG or not DOMAINS_ON:  # DOMAINS_ON: --domains, parsed above
            sys.exit("qemu_smoke: --closure-check-neg-pair goes with --closure-check and --domains, not --closure-check-neg")
        args.remove("--closure-check-neg-pair")
        CLOSURE_CHECK_NEG = 2
    if "--closure-check-neg-name" in args:
        if not CLOSURE_CHECK or CLOSURE_CHECK_NEG or not DOMAINS_ON:  # DOMAINS_ON: --domains, parsed above
            sys.exit("qemu_smoke: --closure-check-neg-name goes with --closure-check and --domains, not another --closure-check-neg*")
        args.remove("--closure-check-neg-name")
        CLOSURE_CHECK_NEG = 3
    if "--closure-check-neg-heap-pair" in args:
        if not CLOSURE_CHECK or CLOSURE_CHECK_NEG or not DOMAINS_ON:  # DOMAINS_ON: --domains, parsed above
            sys.exit("qemu_smoke: --closure-check-neg-heap-pair goes with --closure-check and --domains, not another --closure-check-neg*")
        args.remove("--closure-check-neg-heap-pair")
        CLOSURE_CHECK_NEG = 5
    global NAME_EDGE_NEG
    if "--name-edge-neg" in args:
        i = args.index("--name-edge-neg")
        if not CLOSURE_CHECK or not DOMAINS_ON or i + 1 >= len(args) or args[i + 1] not in ("1", "2", "3"):
            sys.exit("qemu_smoke: --name-edge-neg 1-3 goes with --closure-check and --domains")
        NAME_EDGE_NEG = int(args[i + 1])
        del args[i:i + 2]
    global HANDLE_NEG
    if "--handle-neg" in args:
        i = args.index("--handle-neg")
        if not DOMAINS_ON or i + 1 >= len(args) or args[i + 1] not in ("1", "2", "3", "4"):
            sys.exit("qemu_smoke: --handle-neg 1-4 goes with --domains")
        HANDLE_NEG = int(args[i + 1])
        del args[i:i + 2]
    if "--closure-check-neg-l" in args:
        if not CLOSURE_CHECK or CLOSURE_CHECK_NEG or not LOS:  # LOS: --los, parsed above
            sys.exit("qemu_smoke: --closure-check-neg-l goes with --closure-check and --los, not another --closure-check-neg")
        args.remove("--closure-check-neg-l")
        CLOSURE_CHECK_NEG = 6
    global RECLAIM
    if "--reclaim" in args:
        if "--gc-marker-image" not in args or not GC_VERIFY:  # GC_VERIFY: --gc-verify*, parsed above
            sys.exit("qemu_smoke: --reclaim goes with --gc-marker-image and --gc-verify")
        args.remove("--reclaim")
        RECLAIM = True
    global RECLAIM_EXPECT
    if "--reclaim-expect" in args:
        i = args.index("--reclaim-expect")
        if i + 1 >= len(args) or args[i + 1] not in ("s", "l", "both") or not RECLAIM or "--allthreads" in args:
            sys.exit("qemu_smoke: --reclaim-expect s|l|both goes with --reclaim, not --allthreads")
        RECLAIM_EXPECT = args[i + 1]
        del args[i:i + 2]
    global RECLAIM_PRODUCT
    if "--reclaim-product" in args:
        if not PHASE or "--gc-marker-image" not in args or not COLOURS or GC_VERIFY or RECLAIM:  # PHASE, COLOURS: parsed above
            sys.exit("qemu_smoke: --reclaim-product goes with --phase, --gc-marker-image and --colours, not with --gc-verify or --reclaim")
        if "--gc-driver-product" not in args:
            sys.exit("qemu_smoke: --reclaim-product goes with --gc-driver-product (GC_RECLAIM's flipper is the collection driver)")
        args.remove("--reclaim-product")
        RECLAIM_PRODUCT = True
    global GC_DRIVER_PRODUCT, GC_DRIVER_REMOTE_WAKES, GC_DRIVER_NEG, GC_DRIVER_END_MASKED, GC_DRIVER_PERMIT_HELD, GC_DRIVER_EMPTY_LIST, GC_DRIVER_UNRUN_INTERIOR
    global GC_DRIVER_UNRUN_REAL, GC_DRIVER_UNRUN_HOLD, GC_DRIVER_YIELD_HOLD, UNRUN_DATA
    if "--gc-driver-product" in args:
        if not RECLAIM_PRODUCT or PHASE_FLIPS != 64 or PHASE_FLIP_US != 1000:
            sys.exit("qemu_smoke: --gc-driver-product goes with --reclaim-product, not with --phase-flips or --phase-flip-us")
        args.remove("--gc-driver-product")
        GC_DRIVER_PRODUCT = True
    for flag, name, value in (("--gc-driver-remote-wakes", "GC_DRIVER_REMOTE_WAKES", True), ("--gc-driver-neg-no-pace", "GC_DRIVER_NEG", "no_pace"),
                              ("--gc-driver-neg-refuse", "GC_DRIVER_NEG", "refuse"), ("--gc-driver-end-masked", "GC_DRIVER_END_MASKED", True),
                              ("--gc-driver-permit-held", "GC_DRIVER_PERMIT_HELD", True),
                              ("--gc-driver-empty-list", "GC_DRIVER_EMPTY_LIST", True),
                              ("--gc-driver-neg-unrun-child", "GC_DRIVER_NEG", "unrun_child"),
                              ("--gc-driver-unrun-interior", "GC_DRIVER_UNRUN_INTERIOR", True),
                              ("--gc-driver-unrun-real", "GC_DRIVER_UNRUN_REAL", True),
                              ("--gc-driver-unrun-hold", "GC_DRIVER_UNRUN_HOLD", True),
                              ("--gc-driver-yield-hold", "GC_DRIVER_YIELD_HOLD", True),
                              ("--unrun-data", "UNRUN_DATA", True)):
        if flag in args:
            if not GC_DRIVER_PRODUCT or (name == "GC_DRIVER_NEG" and GC_DRIVER_NEG):
                sys.exit("qemu_smoke: %s goes with --gc-driver-product (one --gc-driver-neg-*)" % flag)
            args.remove(flag)
            globals()[name] = value
    global RECLAIM_PRODUCT_QUIET
    if "--reclaim-product-quiet" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --reclaim-product-quiet goes with --reclaim-product")
        args.remove("--reclaim-product-quiet")
        RECLAIM_PRODUCT_QUIET = True
    global ALLOC_WAITS
    if "--alloc-waits" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --alloc-waits goes with --reclaim-product")
        args.remove("--alloc-waits")
        ALLOC_WAITS = True
    global ALLOC_WAIT_FORCE_CAPPED
    if "--alloc-wait-force-capped" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --alloc-wait-force-capped goes with --reclaim-product")
        args.remove("--alloc-wait-force-capped")
        ALLOC_WAIT_FORCE_CAPPED = True
    global ALLOC_WAIT_SETTLE_CHECK
    if "--alloc-wait-settle-check" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --alloc-wait-settle-check goes with --reclaim-product")
        args.remove("--alloc-wait-settle-check")
        ALLOC_WAIT_SETTLE_CHECK = True
    global ALLOC_WAIT_EARLY_WAKE
    if "--alloc-wait-early-wake" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --alloc-wait-early-wake goes with --reclaim-product")
        args.remove("--alloc-wait-early-wake")
        ALLOC_WAIT_EARLY_WAKE = True
    global ALLOC_RETAKES
    if "--alloc-retakes" in args:
        if not RECLAIM_PRODUCT:
            sys.exit("qemu_smoke: --alloc-retakes goes with --reclaim-product")
        args.remove("--alloc-retakes")
        ALLOC_RETAKES = True
    global FRAG_TRACE
    if "--frag-trace" in args:
        if not RECLAIM:
            sys.exit("qemu_smoke: --frag-trace goes with --reclaim")
        args.remove("--frag-trace")
        FRAG_TRACE = True
    global COLOUR_ALLOC_FAST, ALLOC_FAST_NEG_SLOW
    for old in ("--alloc-fast-colours", "--alloc-fast-colours-neg"):
        if old in args:
            sys.exit("qemu_smoke: %s is removed: slot 0 under --colours is SccRtAllocFast; "
                     "--alloc-fast-neg names its test builds" % old)
    # all parsed above
    COLOUR_ALLOC_FAST = COLOURS and not GC_VERIFY and not SCHED_DRIVE and not ALLOC_TEST
    global ALLOC_FAST_DOM_NEG, DOM_ALLOC_AUDIT, ALLOC_LIM_NEG, ALLOC_LIM_NEG_RUN, DOM_SIDE_TEST, DOM_WAIT_NEG
    global DOM_AUDIT_NEG
    if "--alloc-fast-neg" in args:
        i = args.index("--alloc-fast-neg")
        v = args[i + 1] if i + 1 < len(args) else ""
        if v not in ("slow", "dom_wide") or not COLOUR_ALLOC_FAST:
            sys.exit("qemu_smoke: --alloc-fast-neg slow|dom_wide goes with --colours (slot 0 SccRtAllocFast)")
        if v != "slow" and not DOMAINS_ON:
            sys.exit("qemu_smoke: --alloc-fast-neg %s goes with --domains" % v)
        if v == "slow" and not PHASE:  # its tooth is the counts line, which PhaseReport prints
            sys.exit("qemu_smoke: --alloc-fast-neg slow goes with --phase")
        del args[i:i + 2]
        if v == "slow":
            ALLOC_FAST_NEG_SLOW = True
        else:
            ALLOC_FAST_DOM_NEG = v
    global NO_UNIT_ALLOC
    if "--no-unit-alloc" in args:
        if not COLOUR_ALLOC_FAST or not PHASE or ALLOC_FAST_NEG_SLOW:
            sys.exit("qemu_smoke: --no-unit-alloc goes with --colours and --phase (slot 0 SccRtAllocFast), "
                     "not with --alloc-fast-neg slow")
        args.remove("--no-unit-alloc")
        NO_UNIT_ALLOC = True
    if "--dom-side-test" in args:
        args.remove("--dom-side-test")
        DOM_SIDE_TEST = True
    if "--dom-wait-neg" in args:
        k = args.index("--dom-wait-neg")
        DOM_WAIT_NEG = int(args[k + 1])
        del args[k:k + 2]
        if not DOMAINS_ON:
            sys.exit("qemu_smoke: --dom-wait-neg goes with --domains")
    if "--dom-alloc-audit" in args:
        if not DOMAINS_ON:
            sys.exit("qemu_smoke: --dom-alloc-audit goes with --domains")
        args.remove("--dom-alloc-audit")
        DOM_ALLOC_AUDIT = True
    if "--alloc-lim-neg" in args:
        if not DOM_ALLOC_AUDIT:
            sys.exit("qemu_smoke: --alloc-lim-neg goes with --dom-alloc-audit")
        args.remove("--alloc-lim-neg")
        ALLOC_LIM_NEG = True
    if "--alloc-lim-neg-run" in args:
        if not DOM_ALLOC_AUDIT or ALLOC_LIM_NEG:
            sys.exit("qemu_smoke: --alloc-lim-neg-run goes with --dom-alloc-audit, not with --alloc-lim-neg")
        args.remove("--alloc-lim-neg-run")
        ALLOC_LIM_NEG_RUN = True
    if "--dom-audit-neg" in args:
        i = args.index("--dom-audit-neg")
        v = args[i + 1] if i + 1 < len(args) else ""
        if v not in ("abandon_uncounted", "unrecorded_uncounted") or not DOM_ALLOC_AUDIT:
            sys.exit("qemu_smoke: --dom-audit-neg abandon_uncounted|unrecorded_uncounted goes with --dom-alloc-audit")
        del args[i:i + 2]
        DOM_AUDIT_NEG = v
    global ALLTHREADS, ALLTHREADS_NEG
    if "--allthreads" in args:
        i = args.index("--allthreads")
        if i + 1 >= len(args) or args[i + 1] not in ("1", "2") or not RECLAIM:
            sys.exit("qemu_smoke: --allthreads 1|2 goes with --reclaim")
        ALLTHREADS = int(args[i + 1])
        del args[i:i + 2]
    if "--allthreads-neg" in args:
        if not ALLTHREADS:
            sys.exit("qemu_smoke: --allthreads-neg goes with --allthreads")
        args.remove("--allthreads-neg")
        ALLTHREADS_NEG = True
    for flag in ("--gc-marker-test", "--gc-marker-image", "--gc-loadpass-neg", "--gc-loadmaps-neg", "--kabi-nodom-neg",
                 "--gc-pairs-use-test"):
        if flag in args:
            args.remove(flag)
            if flag == "--gc-marker-test":
                GC_MARKER_TEST = 1
            elif flag == "--gc-marker-image":
                GC_MARKER_TEST = 2
            elif flag == "--gc-loadpass-neg":
                GC_LOADPASS_NEG = True
            elif flag == "--gc-loadmaps-neg":
                GC_LOADMAPS_NEG = True
            elif flag == "--gc-pairs-use-test":
                GC_PAIRS_USE_TEST = True
            else:
                KABI_NODOM_NEG = True
    if KABI_NODOM_NEG and not DOMAINS_ON:
        sys.exit("qemu_smoke: --kabi-nodom-neg needs --domains")
    if HEAL_NEG_RAW in (7, 8) and not (HEAL_TEST and LOS and (HEAL_NEG_RAW == 7 or GC_MARKER_TEST == 2)):
        sys.exit("qemu_smoke: --heal-neg-outside needs --heal-test and --los; --heal-neg-nohdr also --gc-marker-image")
    if GC_PAIRS_USE_TEST and not DOMAINS_ON:
        sys.exit("qemu_smoke: --gc-pairs-use-test needs --domains")
    global FLIP_LINES
    if "--flip-lines" in args:
        if GC_MARKER_TEST != 2:
            sys.exit("qemu_smoke: --flip-lines goes with a marker image (--marker-image or --gc-marker-image)")
        args.remove("--flip-lines")
        FLIP_LINES = True
    while "--want-line" in args:
        k = args.index("--want-line")
        WANT_LINES.append(args[k + 1])
        del args[k:k + 2]
    if "--unit-refused" in args:
        k = args.index("--unit-refused")
        UNIT_REFUSED = args[k + 1]
        del args[k:k + 2]
        if args and args != ["x64"]:
            sys.exit("qemu_smoke: --unit-refused is x64 only")
        sys.exit(0 if unit_refused_test(wait) else 1)
    if WANT_LINES:
        sys.exit("qemu_smoke: --want-line needs --unit-refused")
    which = args[0] if args else "all"
    isas = ["x64", "a64"] if which == "all" else [which]
    if (nic is not None or gc_dump or GC_VERIFY or board or IRQ_TEST or LINE_TEST) and \
            isas != ["x64"]:
        sys.exit("qemu_smoke: --nic, --nic-page-per-vq, --nic-root-port, --gc-dump, --gc-verify*, "
                 "--board-check, --devmem and --irq-test* are for x64 only")
    # A function handed out is run under both of intel-iommu's caching modes.
    cms = ["on", "off"] if nic in ("plain", "root-port", "devmem", "edu") else [None]
    runs = [(nic, cm) for cm in cms]
    if board:
        runs = [("board-shared", None), ("board-separate", "on"), ("board-separate", "off")]
    ok = all([run(i, wait, n, gc_dump, cm, reload_test) for i in isas for n, cm in runs])
    # 3: VOID, a row's premise unmet
    sys.exit(0 if ok and not LINE_HEAL_VOID and not DOM_PUB_VOID and not MARKQ_VOID else
             3 if ok or CAS_UNIT_VOID or STACKB_VOID or NE_STEP_VOID or STACKW_VOID or HBR_VOID or MARKQ_VOID else 1)


if __name__ == "__main__":
    if ACCEL != "kvm":
        main()
    else:
        print("qemu_smoke: " + KVM_TAG, flush=True)
        _code = 1
        try:
            main()
            _code = 0
        except SystemExit as e:
            _code = e.code
            raise
        finally:
            _rc = 0 if _code in (None, 0) else _code if isinstance(_code, int) else 1
            print("qemu_smoke result: %s (rc %d) [%s]" % ("PASS" if _rc == 0 else "FAIL", _rc, KVM_TAG), flush=True)

