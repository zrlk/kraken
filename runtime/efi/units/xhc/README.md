# xhc: the xHCI driver unit, its variants and negatives (untrusted test units)

Raw units for the xHCI QEMU rows: an xHCI driver written as an Scc unit (no xHCI knowledge in the runtime),
run with `RAW_UNIT_START=fnpkg` on one qemu-xhci function under intel-iommu with enforced lending.

- **xhc_q3** is the scc output for the compiler repository's xHCI test unit Scc/Test/xhc/q3/xhc_q3.u (source md5
  `7105c9d004297aa20f384f5deb7fe175`), in the compiler tree since commit bd2619c5 (on 6942dae6e; the directory as
  it is at 45f9a6ba, the FAT32-only change on ab5c9145). The scc of that tree, run in its root with
  `--host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 -o xhc_q3.s
  Scc/Test/xhc/q3/xhc_q3.u`, gives the committed text byte for byte (405 s, 184 MB). The text is committed as
  xhc_q3.s (md5 `929ab9c4acb9019cab039462080ebb4f`), so the rows and `mk.sh --check` never need the compiler.
  It was first compiled by scc a2fd3366 (d7a84f33 plus tool pins; 324 s, 191 MB) with the same argv, which also
  reproduced the previous text (ab5c9145's source, md5 `f645a0370d0b79a445c00de3275fe38e`) byte for byte; no
  tree here holds a2fd3366 now.
  - Its kabi calls: devmem_create (slot 14) x5, devmem_map (15) x5, devmem_unmap (16) x1, rebind (17) x2,
    ln_new (19) x3, ln_try x3, lend x3, take_back x7, park x5 (unchanged by the change).
  - The previous text's .text (ab5c9145) was byte-equal to the unit of the first passing QEMU run of this unit
    under DOMAINS (md5 b168f654); the new text's is not (its rows here are its QEMU evidence).
- **xhc_q3_evro** is xhc_q3.s with one edit (xhc_q3_evro.diff): the unit's build knob `q8()` returns 3
  instead of 0 (`wc_q8`: `movq $0, %rax` -> `movq $3, %rax`). That selects the unit's own IOMMU negative
  "evro" (xhc_q3.u, the q8 comment): the event ring segment is a lendable buffer mapped **read-only** for
  the controller (devMapO), printed as `q8ev <bus address>`. The controller's first event write must then be
  refused by the IOMMU at that page, and the No Op's completion never arrives: the unit ends with error 20
  (`err 14`, exit status 0x14). The unit's event waits are bounded by the timer line (1000 runs), not by the
  controller's interrupts, so the negative ends by itself.
  - In the first dry runs of these rows the fault line was `dmar: fault: source 0:5.0 reason 5 write
    <q8ev page>` (VT-d fault reason 5: a write to a page that is not write-enabled), then `err 14`, exit
    status 14 (hex) and `dmar: faults at the unit's end: 1`.
  - **What evro does not cover.** It shows a permission fault on a page the unit did map (read-only). The
    variant first proposed (a hand edit that deletes one devmem_map call) would
    have shown a DMA to a page with no mapping at all, i.e. a not-present translation fault (another fault
    reason). evro also leaves every devmem_map call in place, so it does not show that the row fails when
    the unit leaves out a mapping; the IOMMU's refusal of an unmapped page is shown elsewhere (the
    "nothing mapped" context entry here, and the devmem self-test rows). It was chosen because it is the
    unit's own designed negative (a one-instruction edit, with a known fault page and a known error code),
    whereas the deleted call changes the unit's control flow in a way no test of the unit has run.

- **xhc_q3_fat** is xhc_q3.s with three edits (xhc_q3_fat.diff): the build knobs `mscOn()`, `mscBig()` and
  `fatOn()` return 1 instead of 0 (`wc_mscOn`, `wc_mscBig`, `wc_fatOn`: `movq $0, %rax` -> `movq $1, %rax`), the
  same knobs the compiler repository's QEMU script edits in the source for its FAT cases. The unit then runs its
  bulk-only mass storage step (TEST UNIT READY, INQUIRY, READ CAPACITY, READ(10) of block 0 and blocks 2-7), the
  large step (two READ(10)s into a lent buffer) and the read-only FAT step (xhc_q3.u, the fatOn comment: FAT32
  only, bare or in GPT partition 1; FAT12 and FAT16 are refused at the type line, `fbad 09`, exFAT by its OEM
  name, `fbad 0a`, and a FAT32 BPB or FSInfo that is not consistent, `fbad 0b`; each ends the port with error
  50). A class-08h interface that is not bulk-only is refused with `mnob <port><subclass><protocol>` and the
  port-level error 52. Its SCSI opcodes are 00, 03, 12, 25 and 28 only: it has no write opcode.
- **xhc_q3_fat_wneg** is xhc_q3_fat with one more edit (a hand-edited unit text, like evro; xhc_q3_fat_wneg.diff
  holds all four edits): the FAT step's READ(10) opcode 28h becomes 2Ah, WRITE(10) (`wc_fCdb0`: `movq $40,
  %rax` -> `movq $42, %rax`). It exists only to show that the rows catch a write opcode: QEMU's read-only drive
  refuses it (DATA PROTECT, 07/27/00), the FAT step fails (`fbad 08`) and the unit ends with error 50 (`err 32`,
  the port's `sum 0c ... perr 32`).
- **mkfat.py** makes the disks (a port of the compiler repository's FAT disk maker, commit ab5c9145, with its own
  volume label): `mkfs.fat --invariant` and `sgdisk` with fixed GUIDs, then the directory KRAKEN and its files
  written directly, checked with `fsck.fat -n`; exFAT disks by `mkfs.exfat` with a fixed volume GUID, a fixed
  serial written by the script and both boot checksums recomputed, checked with `fsck.exfat -n`. The output is
  deterministic; the rows pin the sha256 of each GPT disk: FAT32 (48 MiB, 94680 clusters), FAT12 (32 MiB, 1978
  clusters), FAT16 (32 MiB, 15815 clusters), exFAT (32 MiB), five FAT32 disks with one BPB or FSInfo field
  changed (`--neg fsinfo`, `fsinfo_struct`, `fsinfo_trail`: FSInfo's lead, struct or trail signature cleared;
  `fsinfo_none`: the BPB's FSInfo sector 0; `bpb16`: a root entry count of 16; only the primary copies change,
  the backup boot sector and FSInfo stay valid and the unit never reads them), a 16 MiB disk formatted FAT32
  with 30152 clusters (`--neg fewclus`, FAT16 by the count), and two layouts of the FAT32 volume for the open
  layout question: in partition 1 of an MBR table (`mbr`) and bare from sector 0 (`none`).

**Read-only is a product constraint**: the driver must never issue a write opcode, and the rows' command-set
check enforces it (below). The disk rows attach the disk with `readonly=on` and pin its sha256 before and after.

**The decided boot-volume rule** (BOT + FAT32 only; FAT12, FAT16 and exFAT refused, and the refusal clear;
UAS out of scope): the unit refuses FAT12, FAT16, exFAT, an inconsistent FAT32 BPB or FSInfo, and a mass
storage interface that is not bulk-only, each with its own line, a port error and the summary `unit FAIL`;
the rows xhc12, xhc16, xhcx, xhcb (and xhcbs, xhcbt, xhcbn, xhcbr), xhcc and xhcu show each refusal. **Open:** which partition layouts carry the
volume (GPT only, GPT + MBR, or also a bare volume) is not decided yet; today the unit takes GPT partition 1 or a
bare volume from sector 0 and refuses an MBR partition table (`fbad 03`); the rows xhcs and xhcm record that. A
sector 0 with 55h AAh but no protective MBR is taken for a bare volume when its first byte is EBh or E9h, so an
MBR whose boot code starts with a jump is read as a boot sector (row xhcme: refused as `fbad 04`, for the wrong
reason). **Also open:** the FSInfo sector number is not checked against the reserved sectors (BPB 14); an
FSInfo number past them reads a FAT or data sector, and only the signatures refuse it. mscCls skips a class-08h
interface descriptor cut short by the configuration's length rather than refusing it (the length is at most 256
and QEMU's descriptors are complete).

## Rows (qemu_smoke.py `--xhc`)
The machine is fixed in the mode: q35, -smp 4, -m 256M, TCG, intel-iommu (caching mode on, interrupt
remapping on, snoop control on), qemu-xhci at 00:05.0 (msi=on, msix=off, p2=12, p3=4) with usb-kbd (USB 1),
usb-mouse and usb-tablet on root ports 5-7 (xHCI ports 9, 10, 11).
The xhc units are `--gc none`, so every row's image is the one that collects nothing (`NOCOLLECT_TEST=1`) and
qemu_smoke.py also gets `--nocollect-test`, except xhcd, which names DOMAINS in its place.
A harness that builds these rows from another tree (the compiler repository's xhc `*_qemu.sh`) names
`NOCOLLECT_TEST=1` too once its runtime pin is at or past this README's rows.

| row | image (build.sh) | qemu_smoke.py x64 | wanted |
|---|---|---|---|
| xhc | `NOCOLLECT_TEST=1 RAW_UNIT=runtime/efi/units/xhc/xhc_q3 RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000 FNPKG_FUNCTION=00:05.0` | `--xhc --nocollect-test` | PASS: halt, two resets (hwait >= 5), run, 20 No Ops, the ring wraps, the three devices enumerated and configured, `done 0`, the USB summary `unit ok`, exit status 0, MSI interrupts >= 20, lend mode enforced once, every dmar fault count 0 and no fault line, the threads line's `exits 0` |
| xhcd | the same without `NOCOLLECT_TEST`, + `DOMAINS=1 DOMAINS_K6=1 DOMAINS_OPASS=1` | `--xhc --domains` | as xhc, plus the K6 owners line (the root, 1 device) and K3's `HOME root set 2 (ok 2)` |
| xhcf | xhc's with `RAW_UNIT=runtime/efi/units/xhc/xhc_q3_fat` | `--xhc fat32 --nocollect-test` | as xhc with a fourth device, usb-storage on root port 8 (xHCI port 12, class 08) holding the GPT FAT32 disk read-only: the storage, large and FAT steps' lines equal to the disk's (every file's size, runs and checksum), the summary `storage 111 unit ok`, the disk's sha256 the pinned one before and after, and the SCSI trace with no write-type opcode, no to-device data phase, no bulk OUT data, the trace one firmware block then one unit block (each after device resets), the unit's commands in 00/03/12/25/28 and no Get Max LUN |
| xhc12 | xhcf's | `--xhc fat12 --nocollect-test` | a refusal: as xhcf (the four devices, the reads of block 0 and blocks 2-7 with their checksums, the large step's mbig lines, `mbdone`, the disk pin, the SCSI rules) with the GPT FAT12 disk, but the unit's type line `ftyp 0c0007ba` then `fbad 09` and `perr 0c32`, no file, directory or fdone line, the port's `sum 0c ... cls 08 perr 32`, `err 32` last, exit status 0x32 and the summary `storage 111 unit FAIL err 32` |
| xhc16 | xhcf's | `--xhc fat16 --nocollect-test` | a refusal as xhc12 (without its mbig lines: the other refusal rows check block 0, blocks 2-7 and `mbdone` only) with the GPT FAT16 disk: `ftyp 10003dc7`, `fbad 09` |
| xhcx | xhcf's | `--xhc exfat --nocollect-test` | a refusal as xhc12 with the GPT exFAT disk: `fbad 0a` and no ftyp line |
| xhcb | xhcf's | `--xhc fsinfo --nocollect-test` | a refusal as xhc12 with the FAT32 disk whose FSInfo lead signature is cleared: `ftyp 200171d8`, `fbad 0b` |
| xhcbs, xhcbt, xhcbn | xhcf's | `--xhc fsinfo_struct`, `fsinfo_trail`, `fsinfo_none`, each `--nocollect-test` | as xhcb with FSInfo's struct or trail signature cleared, or the BPB's FSInfo sector 0 |
| xhcbr | xhcf's | `--xhc bpb16 --nocollect-test` | as xhcb with a root entry count of 16 in the FAT32 BPB: `ftyp 200171d7` (one sector less of data), `fbad 0b` |
| xhcc | xhcf's | `--xhc fewclus --nocollect-test` | a refusal as xhc12 with the disk formatted FAT32 with 30152 clusters: `ftyp 100075c8`, `fbad 09` |
| xhcu | xhcf's | `--xhc uas --nocollect-test` | the FAT32 disk behind QEMU's usb-uas (scsi-hd on it, read-only): the unit refuses the interface, one `mnob 0c<subclass><protocol>` line (not 06/50), `perr 0c34`, no storage line, the disk pin, no SCSI command and no bulk OUT data in the trace, `sum 0c ... cls 08 perr 34`, exit status 0x34, the summary `storage 111 unit FAIL err 34`; the controller and HID-port checks of the other rows are not repeated |
| xhcm | xhcf's | `--xhc mbr --nocollect-test` | today's behaviour, for the layout decision: the FAT32 volume in partition 1 of an MBR table (type 0Ch, from LBA 2048, as a stock stick ships) is refused, `fbad 03` before any fpt or ftyp line, then as xhc12 |
| xhcme | xhcf's | `--xhc mbr_eb --nocollect-test` | today's behaviour, for the layout decision: xhcm's disk with sector 0 starting EBh 63h 90h (as common MBR boot code does) is taken for a bare volume, `fpt n 0`, and refused as a BPB the step does not read, `fbad 04`, then as xhc12 |
| xhcs | xhcf's | `--xhc bare --nocollect-test` | today's behaviour, for the layout decision: the FAT32 volume from sector 0 with no partition table ("superfloppy") is accepted, `fpt n 0`, `ftyp 200179f8`, all five files as xhcf, `unit ok` |
| xhcw | xhc's with `RAW_UNIT=runtime/efi/units/xhc/xhc_q3_fat_wneg` | `--xhc fat32 wneg --nocollect-test` | PASS when the negative holds: WRITE(10) (2a) among the unit's commands in the trace, QEMU's DATA PROTECT sense, the disk unchanged, no `fdone`, exit status 0x32 and the summary `unit FAIL err 32` |
| xhcn | xhc's with `RAW_UNIT=runtime/efi/units/xhc/xhc_q3_evro` | `--xhc evro --nocollect-test` | PASS when the negative holds: a write fault from 00:05.0 at the `q8ev` page, no `done 0`, `err 14` last, the summary `unit FAIL err 14`, exit status 0x14, lend mode enforced once |

## Build
`runtime/efi/units/xhc/mk.sh` assembles and links xhc_q3.s, and xhc_q3.s patched with each variant's diff,
with `as`, then `ld -static -T Scc/Test/rtl/board/raw.ld -z max-page-size=65536 -z noexecstack`.
`runtime/efi/units/xhc/mk.sh --check` relinks all four and compares them with the committed units.

sha256: `xhc_q3` e0f332b192b101bc7120e2d05bea35b078c08fb087edf8dd21657319a71e18db,
`xhc_q3_evro` faa9e935d4650b5a02629c21bc65e318d3d6cb473bfa665b11d4fa313d7d49e4,
`xhc_q3_fat` 508bef2d69af7991d670d7348096736b4df1657acbcff28af340e1e44abb92cd,
`xhc_q3_fat_wneg` 2f7d62d34f581bfb4deb9229fdfdd0d809307ea9cd7f01acef262d78a3d96d19.
