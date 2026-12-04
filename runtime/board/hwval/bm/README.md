# Bare-metal memory-model kit (x86-64 UEFI)

UEFI images that test the x86-64 memory model with no operating system: all
CPUs, test memory mapped write-back (WB), write-through (WT), uncacheable (UC)
or write-combining (WC), and later device registers. Linux user-mode kits
(`../litmus`, `../litmus-extra`) can only test WB memory.

Everything runs **before ExitBootServices**. The firmware's
EFI_MP_SERVICES_PROTOCOL starts the other CPUs, and the firmware's file
protocol writes the results to **the stick the image was booted from**. The
board needs no serial port. A large-font digest on the screen is the
fallback.

Status:

- done:
  - P0: board facts and a write test;
  - M1: litmus tests on WB, WT, UC and WC memory;
  - P2: every x86-64 test of the Linux kits, the memory-type matrix, movnti
    on UC/WC, misaligned and split accesses;
  - P3a: device-ordering tests on the I/O APIC, a PCI function's Interrupt
    Line and the HPET;
  - P3b: the same rule on the GPU's GuC scratch registers (SOFT_SCRATCH),
    opt-in only.

## Build

On any x86-64 or Arm Linux machine with the GuC kit's tools (clang, lld-link,
python3, mkfs.fat), from this directory of the branch:

    make

This gives:

- `build/bm.efi`: the litmus runs, with the board facts reachable from its menu;
- `build/bm_facts.efi`: P0 only;
- `build/esp.img` and `build/esp_facts.img`: 32 MiB FAT images whose
  `/EFI/BOOT/BOOTX64.EFI` is `bm.efi` or `bm_facts.efi`.

`make` runs `gen/gen_bm.py`, which needs python3 only. It turns the litmus
files named in `tests_bm.txt` into C (`build/gen/x/t*.c`, one file per test)
with litmus-extra's generator: the same code the Linux extra kit compiles,
each thread's instructions verbatim in one asm block. `src/xshim.h` stands in
for the Linux harness and `src/xdesc.h` wraps each test. Kraken's allowed
states are embedded, and tests the generator cannot translate are listed in
`skipped.txt`. Currently one is skipped: corpus/x86_64-nt/hand/movntiq,
because of a negative value in its condition. Building takes about 30 s.

## P0: board facts (`bm_facts.efi`)

What it does:

- Reads the following on every CPU:
  - CPUID, including the hybrid core type (CPUID.1AH);
  - IA32_PAT, CR0, CR3 and CR4;
  - all MTRRs, and their differences between CPUs;
  - IA32_TSC_ADJUST;
  - IA32_CORE_CAPABILITIES and MSR_MEMORY_CTRL (the split-lock and UC-lock
    disables), each only where CPUID enumerates it. A read that faults
    anyway is recorded as `faulted` and does not stop the machine.
- Measures each AP's TSC offset from the BSP (ping-pong; the offset lies in
  the printed interval).
- Lists the MP services' processors.
- Reads the MADT, HPET and MCFG tables. If the HPET page is UC, it also reads
  the HPET capability register and the counter (both read-only).
- Builds the kit's own page tables, a copy of the firmware's. In them, 2 MiB
  of the kit's own RAM is mapped as WB, WT, UC and WC (PAT entries 0, 1, 3
  and 5 under the runtime's kKrakenPat value). Every CPU switches to these
  tables and to that PAT, with caches written back, and then switches back.
  The BSP times loads and stores to each type in between. This shows on the
  board that the types take effect: UC and WC loads should be much slower
  than WB loads.
- Writes `\kraken\bm-<date>-<time>\facts.txt` on the stick, reads it back
  and compares it with what it wrote. Writes `DIGEST.TXT` (the screen lines).
- Shows the digest in large letters and powers off on a key, or after 15
  minutes.

It writes no device register, no MTRR, no NVRAM and no other disk. It refuses
the page-table step, and says why in facts.txt, if:

- 5-level paging or PCIDs are on;
- a firmware mapping uses a PAT entry whose type would change;
- the window's MTRR type is not WB.

### Steps

1. `make` in `runtime/board/hwval/bm`.
2. Write the image to a USB stick (sdX = the stick, check with `lsblk`):
   `sudo dd if=build/esp.img of=/dev/sdX bs=1M conv=fsync`.
   Or copy `build/bm_facts.efi` to `EFI/BOOT/BOOTX64.EFI` on any FAT32 stick.
3. Secure Boot off, as for the GuC kit.
4. Boot the stick from the firmware's boot menu. A text screen says what the
   image will do. Press a key (Esc leaves without doing anything).
5. After a few seconds the screen shows the digest in large letters:
   - CPUs, and whether MP services are OK;
   - Atom/Core counts;
   - firmware PAT;
   - MTRR default and whether all CPUs agree;
   - invariant TSC, and the largest TSC offset outside its interval;
   - split-lock state;
   - load/store ticks per type;
   - ACPI tables found;
   - `FILE WRITE OK READBACK OK`;
   - the directory name, and the CRC32 and length of facts.txt.
6. Photograph the digest, then press a key: the board powers off.
7. Bring back the directory `kraken/bm-<date>-<time>/` from the stick
   (`facts.txt`, `DIGEST.TXT`), for example
   `tar czf bm-facts-<host>.tar.gz -C /media/<stick>/kraken bm-<date>-<time>`.
   `crc32 facts.txt` must match the digest's CRC.

If the write fails (`FILE ... FAILED` on the digest), the photograph is the
result. Please also note the firmware's name and version.

## M1 and P2: litmus tests on WB, WT, UC and WC (`bm.efi`)

The menu:

| Key | Runs | Time |
|---|---|---|
| `1` | the M1 tests (marked `m1` in `tests_bm.txt`), 0.4 s per test and type | about 1 min |
| `2` | the M1 tests, 20 s per test and type | about 15 min |
| `3`, `4`, `5` | every test, the time shared out evenly | about 15 min, 1 h, 3 h |
| `S` | every test, 50 ms each: checks that everything runs | about 1-2 min |
| `D` | the device tests (P3a, below), after a second confirmation | about 1 min |
| `G` | the GPU register tests (P3b, below): a warning screen, then a second confirmation | seconds |
| `F` | the board facts only | seconds |

The tests (`tests_bm.txt`, 489 test-and-type pairs from 241 generated tests):

- **M1**: SB, SB+mfences, MP, MP+sfence+po, MP+sfence+lfence, LB, R, 2+2W
  and IRIW, on WB, WT, UC and WC. MP+sfence+po and MP+sfence+lfence are the
  kit's own (`inputs/x86_64/`).
- **WB corpus**: every x86-64 test the Linux kits run.
  - The litmus kit's: corpus/x86_64, generated/x86_64, corpus/lowering/x64,
    corpus/x86_64-nt and its hand/ tests.
  - The extra kit's: the lock cmpxchg, cmpxchg16b and movdqa tests.
  - corpus/x86 is the 32-bit Intel dialect and is not translated; the same
    shapes are in corpus/x86_64 and generated/x86_64.
- **movnti**: the x86_64-nt tests also on UC and WC. On UC the memory type
  overrides the non-temporal hint (Intel SDM Vol. 1 10.4.6.2, p. 10-13).
- **Misaligned and split accesses**: litmus-extra's split/ tests.
  - Plain 8-byte accesses split across a line or a page, and within-line
    unaligned accesses.
  - Locked split RMWs, with litmus-extra's small caps.
  - The plain splits also run on UC and WC.
  - A locked split runs only if split-lock disable (MSR_MEMORY_CTRL[29]) is
    off; otherwise it is skipped and logged. A locked access on non-WB memory
    likewise needs UC-lock disable (bit 28) off.
- **Memory-type matrix** (scope B.2):
  - MP with x and y in one line, in different 8-byte chunks (`sameline`),
    on all types. On WC, partial writes of one buffer are unordered
    (Intel SDM 14.3.1, p. 14-8).
  - Mixed types in one test (`mixed-...`): the D16 shape (UC store then WB
    load), and WC data with a WB flag (MP, MP+sfence+po, MP+sfence+lfence).

How a test runs:

- Test thread k runs on CPU slot k; slot 0 is the BSP.
- Every iteration starts with a barrier, then a common TSC deadline plus
  0-255 ticks of random delay.
- Each run uses up to 1000 fresh iteration blocks inside the 512 KiB of the
  memory type.
- A watchdog stops a run that does not finish within 10 s. The run is marked
  `hung`, nothing more is started, and the files are written.

The tests run only if the window is WB by every CPU's MTRRs. Under a
hypervisor this is a warning instead. Otherwise `facts.txt` says why
(`run.refused`).

Results (on the stick, `kraken/bm-<date>-<time>/`):

- `facts.txt`: the P0 record;
- `logs/bm-wb.log`, `bm-wt.log`, `bm-uc.log`, `bm-wc.log`: litmus7 format,
  one per base type.
  - WB tests keep their corpus names (`corpus/x86_64/SB.litmus`).
  - The others are prefixed `bm-<type>/`; labelled variants are prefixed
    `bm-<label>/` (WB) or `bm-<label>-<type>/`.
- `MANIFEST.json`, `run_info.txt`, `skipped.txt`, `DIGEST.TXT`.

The logs are rewritten after each memory type and about every minute.

What counts:

- **WB, unprefixed**: Kraken's x86-TSO model covers write-back memory. A
  final state that Kraken forbids is a finding.
  - This includes the split/ tests. Kraken treats a misaligned or split
    access as one event, so a torn value is a finding against that
    assumption. The Linux extra kit already found tears on the AMD Zen 3 VM.
- **WT, UC, WC, mixed and labelled variants**: Kraken has no memory types for
  ordinary memory, so these are information.
  - WC is weakly ordered (Intel SDM Vol. 3A 14.3, Table 14-2, p. 14-6), so
    states outside TSO are expected there. They show that the kit can see
    weak behaviour.
  - On UC ("Strong Ordering") SB's relaxed outcome should not appear.
  - On WT the ordering is as on WB.

On the board, the image counts the states Kraken forbids, using Kraken's
states embedded at build time.

- Menus 1 and 2: one digest row per M1 test, with the count of the test's
  `exists` outcome per type; `!` marks a cell that had a state Kraken
  forbids.
- Menus 3-5 and S: per type, the pairs, the pairs run, the tests with states
  outside Kraken's, and SB's relaxed count; then up to 4 WB findings by name.

### Steps

1. `make`, then `sudo dd if=build/esp.img of=/dev/sdX bs=1M conv=fsync`.
   Secure Boot off.
2. Boot the stick. At the menu, press a key: `S` first, to check that
   everything runs (1-2 min). Then `1` for M1 (1 min), or `3`, `4` or `5`
   for everything (15 min, 1 h, 3 h). `F` gives the facts only.
3. The digest shows:
   - the per-test or per-type rows described above;
   - `KRAKEN-FORBIDDEN WB n OTHER m`;
   - the facts lines;
   - `FILES WRITTEN OK`;
   - the directory, and the CRC32s of `logs/bm-wb.log` and `facts.txt`.
   Photograph it, then press a key: the board powers off.
4. Bring back `kraken/bm-<date>-<time>/` from the stick, for example
   `tar czf <host>-<model>-x86_64-bm-<mode>-<date>.tar.gz -C /media/<stick>/kraken bm-<date>-<time>`.

At home:

    python3 runtime/board/hwval/bm/home/bm_compare.py <dir or tarball>

It prints the WB comparison (findings; exit status 1 if any), then WT, UC and
WC as information. `--selftest` injects a forbidden MP state into a copy of
the WB log and checks that it is reported.

Kraken's states come from:

- `../litmus/home/kraken_states.json` and `kraken_states_split.json` (the
  Linux kits');
- `home/kraken_states_bm.json`, for the kit's own tests.
`gen/kraken_bm.py KRAKENLITMUS_X64` remakes it from a Kraken build; the
image's build does not need one.

## P3a: device-ordering tests (`bm.efi`, key `D`)

Kraken's rule for device windows (`Views.pcoh`, Promising/Thread.lean) is
that every access of a thread to one peripheral arrives there in program
order. Kraken/Litmus/KNOWN_GAPS.md (f676c1f2) lists the conditions under
which hardware gives this, and says "none is checked". These tests check it
on real registers. Each one maps a test of Kraken's own
(Kraken/Promising/DevLitmusX64.lean at f676c1f2):

| Test | Register | Shape | Kraken | Class |
|---|---|---|---|---|
| `D2x-ioapic-cpuN` | I/O APIC IOREGSEL/IOWIN (MADT), on each CPU | write index 1, read IOWIN (must be the version register); write index 0, read (must be the ID register) | D2x "UC write then UC read, same peripheral": **Forbidden** | finding |
| `D17-pci` | Interrupt Line byte (config 3Ch, through ECAM) of the first bus-0 function with an interrupt pin | P0: UC write 1, WB store flag; P1: WB load flag, UC write 2. Final value 1 with the flag seen | D17 "UC write order": **Forbidden** | finding |
| `D16-pci` | the same byte | P0: UC store, WB load; P1: WB store, MFENCE, UC load. Both loads 0 | D16 "UC store -> WB load": Allowed (weaker than the SDM's UC "Strong Ordering", 14.3) | information |
| `HPET-mono` | HPET main counter (ACPI HPET table), all CPUs at once | a thread's later read smaller than its earlier one | derived from the same rule (the counter is monotonic: N-series datasheet vol. 1, 24.1.1) | finding (derived) |
| `HPET-cross` | the same | P0: read a, WB store flag; P1: sees the flag, reads b; b < a | derived: UC read, WB store, WB load, UC read in order | finding (derived) |
| `LFENCE-wait` | the same | rdtsc deltas around an HPET read, with and without LFENCE, against a WB read | not modelled (Kraken's `lfence` is `fence .ld`); Intel SDM Vol. 2A LFENCE, p. 3-552 | information (timing) |

Notes:

- Conditions: strong UC mappings (PAT entry 3, UC under every MTRR type),
  one peripheral per test, each test thread on its own CPU. The firmware is
  quiet: the BSP is at TPL_HIGH and the APs are in the kit's loop.
- Each D2x run also counts a fenced control (MFENCE between the write and
  the read).
- PCIe orders a write before a later write or read only within one traffic
  class (6.0 2.4.1, Table 2-42). The SoC paths to these registers are not
  documented here. That is exactly what these tests probe.
- AMD: LFENCE waits for an earlier load only with MSR C001_1029 bit 1 set
  (KNOWN_GAPS.md). The kit does not read or set it; the AMD manual is not
  checked.

Safety:

- Device addresses come only from ACPI (MADT, HPET, MCFG) at run time, and
  only those pages are mapped. Every page must be UC by MTRR, and the ECAM
  pages must be in the firmware's map.
- Only two registers are written:
  - IOREGSEL, selecting only the read-only ID and version registers;
  - one function's Interrupt Line byte. "The Function itself does not use
    this value" (PCIe 6.0 7.5.1.1.12, p. 926).
- Both are restored and read back at the end (`*_restored ... ok` in the
  log). The HPET is only read on hardware. Under a hypervisor (the QEMU
  smoke test) the kit starts the counter and stops it again, because OVMF
  leaves it off.
- A test is skipped, with the reason (`DEVSKIP`), if:
  - a table is missing;
  - the I/O APIC's ID and version registers read the same, unstably, or
    implausibly;
  - the Interrupt Line byte does not read back what was written;
  - the HPET counter is not running (the firmware left it off).
- Before anything is written, the screen lists the addresses, and you
  must press `D` again.

Results:

- `logs/bm-dev.log`: per test the counts, and a `DEVSUM` line with Kraken's
  verdict and the class.
- `bm_compare.py` prints them. A class=finding line with seen>0 is a
  finding (exit status 1).

Steps: boot the stick, press `D`, read the list of registers, press
`D` again. About a minute later the digest shows `DEVICE FINDINGS n` and
the names of any findings. Photograph it, press a key, and bring back
`kraken/bm-*/`.

## P3b: GPU register tests (`bm.efi`, key `G`, opt-in)

The same arrival-order rule on the posted MMIO write path of the integrated
GPU: two of the GuC's scratch registers, SOFT_SCRATCH(1) and (2) (BAR0 +
C184h and C188h), mapped strong UC. Nothing runs unless you press
`G`, read the warning, and press `G` again.

| Test | Shape | Kraken | Class |
|---|---|---|---|
| `GPU-WR` | one CPU: write SOFT_SCRATCH(1), read it back at once; an old value | D2x with the same register: **Forbidden** | finding |
| `GPU-D17` | P0: write 1 to SOFT_SCRATCH(1), WB store flag; P1: WB load flag, write 2. Final value 1 with the flag seen | D17: **Forbidden** | finding |
| `GPU-MP` | P0: write SOFT_SCRATCH(1) = 1, then SOFT_SCRATCH(2) = 1; P1: read (2), then (1). (2) = 1 and (1) = 0 | derived: one thread's writes arrive in order | finding (derived) |

Registers: only ones the GuC kit (`../../guc`) already reads or writes,
with its preconditions (`guc/efi.c` `look()`, `forcewake()`, `restore()`):

- read: PCI 00:02.0 vendor, class, BAR0 and command register (ports
  CF8h/CFCh); GUC_STATUS (C000h), GUC_WOPCM_SIZE (C050h),
  DMA_GUC_WOPCM_OFFSET (C340h), FORCEWAKE_ACK_GT (130044h);
- written: FORCEWAKE_GT (A188h, 00010001h on and 00010000h off, as the GuC
  kit); SOFT_SCRATCH(1) and (2), restored and read back at the end. The GuC
  kit writes SOFT_SCRATCH(0..14) with the GuC in reset before its load; the
  GuC reads them only when it boots, which this image never starts.
- not touched: PCI configuration (no write; the kit does not enable memory
  decode), GuC reset, WOPCM, GGTT, display.

The tests stop before any write, with the reason (`DEVSKIP GPU` in
`logs/bm-gpu.log`, `gpu.writes: none`), if:

- 00:02.0 is not an Intel display controller, BAR0 is unassigned, or the
  firmware left memory decode off;
- a BAR0 page is not UC or WC by MTRR, or not in the firmware's page
  tables;
- the WOPCM registers are locked: a GuC was loaded since the last cold boot.
  As for the GuC kit, **power off fully** (a warm reboot need not clear the
  lock) and boot the stick with no OS in between;
- GUC_STATUS reads all ones or shows a running GuC microkernel (bits 15:8).

They also stop if the forcewake acknowledge does not come or SOFT_SCRATCH(1)
does not read back two written values; the forcewake request is released and
the registers restored in every case. The GuC kit's note that these reads need
no forcewake ("RC6 is off until a driver enables it", `guc/efi.c`) is an
inference; this kit holds forcewake during the tests.

Steps: power the board off fully, boot the stick, press `G`, read the
warning and the values read, press `G` again. The digest shows
`GPU FINDINGS n`. Bring back `kraken/bm-*/` (`logs/bm-gpu.log`);
`bm_compare.py` counts its findings with the P3a ones.

## QEMU smoke test (mechanics only)

    KRAKEN_QEMU_DIR=<dir with qemu-system-x86_64 and fw/edk2-*.fd> ./qemu_bm.py [--mode quick|smoke|full|all15|dev|gpu|facts]

This boots `build/esp.img` (or `esp_facts.img` with `--mode facts`) under OVMF (q35, 4 CPUs, TCG, inside
`unshare -rn`), answers the key prompts through the QEMU monitor, takes a
screenshot of the digest (`build/qemu-out/screen.ppm`), reads the results
back out of the FAT image and checks them. In the litmus modes it also checks
three things: SB's relaxed outcome is seen on WB (TCG on an x86 host shows
it); `bm_compare.py` reports no WB finding outside split/; and the
injected-forbidden self-test is caught. `--mode dev` runs the device tests on QEMU's IOAPIC,
HPET and virtio function. It checks that the registers are restored, that
D2x and D17 ran, and that there is no finding (QEMU's devices are
synchronous, so this checks mechanics only). `--mode gpu` checks that the GPU
path stops before any write (QEMU has no Intel GPU at 00:02.0). TCG runs guest accesses on the host,
so the host's tearing of split accesses shows through. On this AMD host,
Page8 and Split8 tear under TCG; these split/ findings are reported but are
not a smoke failure. QEMU cannot check memory types
(TCG ignores PAT and MTRRs) or device behaviour. Under OVMF, the APs' MTRRs
read as all zero (`mtrr.diff` lines), which QEMU also ignores.

## Files

| File | What it is |
|---|---|
| `src/bm.h` | shared declarations |
| `src/lib.c` | memory, text, console and keys, files on the boot stick, CRC32, the large-font digest |
| `src/font5x7.h` | the digest's glyphs |
| `src/cpu.c` | CPUID facts; guarded RDMSR (a temporary IDT copy whose #GP handler skips a faulting RDMSR) |
| `src/mp.c` | MP services: one non-blocking StartupAllAPs, APs in a job loop |
| `src/acpi.c` | MADT, HPET and MCFG from the XSDT |
| `src/paging.c` | MTRR reading and evaluation; the kit's page tables and PAT; enter and leave on every CPU |
| `src/facts.c`, `src/facts.h` | the board facts (P0), shared by both images |
| `src/main_facts.c` | `bm_facts.efi` |
| `src/main_bm.c` | `bm.efi`: menu, runs per memory type, checkpoints, digest |
| `src/xrun.c`, `src/xrun.h` | the litmus harness (barrier, TSC deadline, watchdog, histogram, litmus7 output) |
| `src/devices.c`, `src/devices.h` | P3a: the device tests |
| `src/gpu.c`, `src/gpu.h` | P3b: the GPU register tests |
| `src/xtest.h`, `src/xshim.h`, `src/xdesc.h` | a generated test's descriptor; the stand-in for litmus-extra's harness.h; the wrapper |
| `tests_bm.txt` | the tests, their memory types and options (offsets, layout, mixed types, labels, M1) |
| `gen/gen_bm.py` | litmus files -> one C file per test with Kraken's states, via litmus-extra's generator (run by make) |
| `gen/kraken_bm.py` | Kraken's states for `inputs/` (needs a krakenlitmus_x64 binary) |
| `inputs/` | the kit's own litmus tests |
| `home/bm_compare.py`, `home/kraken_states_bm.json` | the comparison at home |
| `qemu_bm.py` | QEMU smoke test |
