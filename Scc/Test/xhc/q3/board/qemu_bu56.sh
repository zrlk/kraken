#!/usr/bin/env bash
# QEMU rows of the USB storage kit (large reads, FAT walk): the board's own image E
# (build_units.sh's bu6 unit, FNPKG_FUNCTION=00:14.0) on q35 with the xHC at 00:14.0, a keyboard,
# a mouse and the disk as a usb-storage device (xHCI ports 9, 10, 11), checked by this directory's
# xhc_q3_qemu.py against the disk's .want file, with every SCSI command the device parsed traced.
# Rows (default: all, in this order):
#   bu4s       the HID run's unit (bu4.unit, mscOn 0) on this runtime, xHC at 14.0, kbd/mouse/storage, 8
#              inputs per HID device: PASS (8 reports each in order, the mouse prompt after its
#              "hidgo" line), and the unit sends no SCSI command and no Get Max LUN to the storage
#              device (it is only enumerated).
# Every row's checker (xhc_q3_qemu.py) also requires the unit's frame of lines: "usb: all numbers
# are hex" first, "usb: " on every line, and "KRAKEN USB SUMMARY: ..." last, matching its exit.
#   dplus      E from a virtio ESP, D+ attached (snapshot); caching mode on, then off: PASS.
#   dplus_fw   no ESP: the firmware boots BOOTX64.EFI from D+ on the usb-storage device and the unit
#              then reads that same disk (the board's shape): PASS.
#   dminus_fw  the same from D-: the run must fail on file 2 (FRAG.BIN's msum) and on nothing else.
#   ro_fw      dplus_fw with the disk read-only (readonly=on: the gadget's ro=1): PASS, and the disk
#              file's sha256 the same before and after.
#   rw_fw      dplus_fw with the disk written through to its file: PASS, and the sha256 the same
#              (the unit writes nothing even where the device would accept a write).
#   wr0_ro     NEG (needs SCC, UNIT, SRCROOT): a copy of the unit whose two TEST UNIT READYs are
#              WRITE(10) of 0 blocks from block 0 (2Ah, no data stage), E from the ESP, a D+ copy
#              read-only: the device refuses (CHECK CONDITION, sense 7/27/00 write protected):
#              "mtur 0101", "mbad 02"; the trace flags opcode 2a; the sha256 is unchanged.
#   wr0_rw     the same unit on a writable D+ copy: the device takes the command (status 0, "mtur
#              0000"), so the refusal in wr0_ro comes from the read-only drive; sha256 unchanged (0
#              blocks); the checker's trace check flags the WRITE(10) and nothing else.
#   scan_neg   scan_nowrite.py must fail on nine edited copies of UNIT (needs UNIT): a READ(10) opcode
#              28h made 2Ah; fCdb0's 28h made 2Ah; mscCmd's IN flag made 0; in mscCmd a second store of
#              dword 131 with opcode 2Ah and flags 0 (literal index, and as 130 + 1); the same store
#              in mscRun (outside the pinned functions); fl re-bound to 0; c0 re-bound to c0 | 2; a
#              call of mscCmd with other type arguments and opcode 2Ah; b2: a complete OUT CBW with
#              opcode 2Ah laid out at dword 384 by literal stores in a caller and the buffer argument
#              moved to it (da + 1024); the same move through a new binding da2; a new function that
#              stores through another array name; b3 (a helper outside the pins writes that CBW under
#              other parameter names, the signature as arithmetic); b4 (the device block re-bound as
#              blk and its dword 131 overwritten). The 14 edits are scan_negs.txt. Each must fail the
#              lint at C0 (the whole unit is the reviewed version) by construction; the other checks it
#              fails are listed for information.
# Usage: RT=<runtime tree at the kit's base> KRAKEN_QEMU_DIR=<dir> OUT=<fresh dir> [QEMU_GATE=cmd]
#        [SCC=<scc> UNIT=<xhc_q3_bu6.u> SRCROOT=<the unit's tree>] Scc/Test/xhc/q3/board/qemu_bu56.sh [ROW...]
# Run from the repository root. Prints one line per row (AS-WANTED or UNEXPECTED) into $OUT/summary.txt;
# exit 0 iff every row ran AS-WANTED.
set -uo pipefail
D=Scc/Test/xhc/q3/board
: "${RT:?set RT}" "${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR}" "${OUT:?set OUT}"
GATE=${QEMU_GATE:-}
ROWS=${*:-bu4s dplus dplus_fw dminus_fw ro_fw rw_fw wr0_ro wr0_rw scan_neg}
rm -rf "$OUT"; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); RT=$(cd "$RT" && pwd)
export PATH=$PATH:/usr/sbin:/sbin
S="$OUT/summary.txt"
echo "kit $(git rev-parse HEAD) dirty $(git status --short -uno | wc -l) RT $(git -C "$RT" rev-parse HEAD)" | tee "$S"
fail=0
img() { # name unit -> $OUT/efi_<name>/x64-tline-fn
  (cd "$RT" && env -i HOME="$HOME" PATH="$PATH" KRAKEN_EFI_OUT="$OUT/efi_$1" RAW_UNIT="$2" RAW_UNIT_START=fnpkg \
    RAW_UNIT_LINES=1 TIMER_LINE_US=1000 FNPKG_FUNCTION=00:14.0 bash runtime/efi/build.sh x64) > "$OUT/image_$1.log" 2>&1 \
    || { echo "FAIL: image build $1" | tee -a "$S"; exit 1; }
  awk '/^built /' "$OUT/image_$1.log" | tee -a "$S"
}
OUT="$OUT/unit" bash $D/build_units.sh | tee -a "$S" || { echo "FAIL: build_units.sh" | tee -a "$S"; exit 1; }
img e "$OUT/unit/bu6.unit"
E="$OUT/efi_e/x64-tline-fn"
OUT="$OUT/disks" bash $D/mkdisk_bu56.sh "$E/stub.efi" > "$OUT/mkdisk.log" 2>&1 || { tail "$OUT/mkdisk.log"; echo "FAIL: mkdisk" | tee -a "$S"; exit 1; }
cat "$OUT/disks/SHA256SUMS" | tee -a "$S"
DEV="usb-kbd,usb_version=1,bus=xa.0,port=5;usb-mouse,bus=xa.0,port=6;usb-storage,drive=st,bus=xa.0,port=7"
export XHC_ADDR=14.0 XHC_PORTS=9,10,11 XHC_DEVS=9,10,11 XHC_EVALCTX= XHC_MSC=11 XHC_MSC_BIG=1 XHC_SCSI_TRACE=1 \
  XHC_FAT_WANT="$OUT/disks/bu56.want"
q() { # name image-dir disk cm env...
  local n=$1 im=$2 dk=$3 cm=$4; shift 4
  cp "$dk" "$OUT/$n.disk.img"
  env XHC_MSC_IMG="$OUT/$n.disk.img" "$@" $GATE timeout 400 python3 $D/xhc_q3_qemu.py "$RT" "$im" "$OUT/$n" "$cm" on 12 4 240 \
    > "$OUT/$n.txt" 2>&1
}
verdict() { # name ok(0/1) detail
  local v=AS-WANTED; [ "$2" = 1 ] || { v=UNEXPECTED; fail=1; }
  echo "$1 $v | $3" | tee -a "$S"
}
has() { awk -v r="$2" '$0 ~ r {f = 1} END {exit !f}' "$1"; }
shaeq() { awk '/^disk sha256 [0-9a-f]{64} [0-9a-f]{64} / {n++; e += ($3 == $4)} END {exit !(n == 1 && e == 1)}' "$1"; }
fails() { awk '/^FAIL: /' "$1"; }
for r in $ROWS; do
  case $r in
    bu4s)
      [ -f "$OUT/efi_bu4/x64-tline-fn/stub.efi" ] || img bu4 "$OUT/unit/bu4.unit"
      q $r "$OUT/efi_bu4/x64-tline-fn" "$OUT/disks/bu56_dplus.img" on XHC_DEVICES="$DEV" XHC_MSC= XHC_MSC_BIG= XHC_FAT_WANT= \
        XHC_SCSI_UNIT_NONE=1 XHC_HID=9:1,10:2 XHC_HIDREPS=8 XHC_HID_ROUNDS=2; rc=$?
      verdict $r "$([ $rc = 0 ] && echo 1)" "rc=$rc $(tail -n 1 "$OUT/$r.txt") $(awk '/^scsi /' "$OUT/$r.txt" | tr '\n' ' ')$(awk '/^hrep/{n++} END{printf "hrep %d ", n}' "$OUT/$r/out.txt")" ;;
    dplus)
      for cm in on off; do
        q dplus_cm$cm "$E" "$OUT/disks/bu56_dplus.img" $cm XHC_DEVICES="$DEV"; rc=$?
        verdict dplus_cm$cm "$([ $rc = 0 ] && echo 1)" "rc=$rc $(tail -n 1 "$OUT/dplus_cm$cm.txt") $(awk '/^scsi /' "$OUT/dplus_cm$cm.txt" | tr '\n' ' ')"
      done ;;
    dplus_fw|ro_fw|rw_fw)
      m=snap; [ $r = ro_fw ] && m=ro; [ $r = rw_fw ] && m=rw
      q $r "$E" "$OUT/disks/bu56_dplus.img" on XHC_NO_ESP=1 XHC_MSC_MODE=$m XHC_DEVICES="$DEV,bootindex=0"; rc=$?
      ok=0; [ $rc = 0 ] && ok=1
      if [ $m != snap ]; then shaeq "$OUT/$r.txt" || ok=0; fi
      verdict $r $ok "rc=$rc $(tail -n 1 "$OUT/$r.txt") $(awk '/^scsi |^disk sha256/' "$OUT/$r.txt" | tr '\n' ' ')" ;;
    dminus_fw)
      q $r "$E" "$OUT/disks/bu56_dminus.img" on XHC_NO_ESP=1 XHC_DEVICES="$DEV,bootindex=0"; rc=$?
      ok=0
      if [ $rc != 0 ] && [ "$(fails "$OUT/$r.txt" | wc -l)" = 1 ] && fails "$OUT/$r.txt" | awk '/^FAIL: file 2 FRAG.BIN: /{f = 1} END {exit !f}' \
         && has "$OUT/$r/out.txt" '^ffil 0201000080$' && has "$OUT/$r/out.txt" '^fdone 0b$'; then ok=1; fi
      verdict $r $ok "rc=$rc $(fails "$OUT/$r.txt" | cut -c1-90 | tr '\n' ' ')$(tail -n 1 "$OUT/$r.txt")" ;;
    wr0_ro|wr0_rw)
      : "${SCC:?wr0 rows need SCC}" "${UNIT:?wr0 rows need UNIT}" "${SRCROOT:?wr0 rows need SRCROOT}"
      if [ ! -f "$OUT/efi_wr0/x64-tline-fn/stub.efi" ]; then
        mkdir -p "$OUT/wr0"
        sed 's/kk, 2, 0, 0, 6, 0, 0, 0, tk)$/kk, 2, 0, 0, 10, 42, 0, 0, tk)/; s/kk2, 4, 0, 0, 6, 0, 0, 0, tk)$/kk2, 4, 0, 0, 10, 42, 0, 0, tk)/' \
          "$UNIT" > "$OUT/wr0/wr0.u"
        [ "$(diff "$UNIT" "$OUT/wr0/wr0.u" | awk '/^>/' | wc -l)" = 2 ] || { echo "FAIL: wr0 edit is not 2 lines" | tee -a "$S"; exit 1; }
        (cd "$SRCROOT" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
          -o "$OUT/wr0/wr0.s" "$OUT/wr0/wr0.u" > "$OUT/wr0/scc.log" 2>&1) || { echo "FAIL: scc wr0" | tee -a "$S"; exit 1; }
        as -o "$OUT/wr0/u.o" "$OUT/wr0/wr0.s"
        ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/wr0/wr0.unit" "$OUT/wr0/u.o"
        img wr0 "$OUT/wr0/wr0.unit"
      fi
      m=${r#wr0_}
      q $r "$OUT/efi_wr0/x64-tline-fn" "$OUT/disks/bu56_dplus.img" on XHC_MSC_MODE=$m XHC_DEVICES="$DEV"; rc=$?
      ok=1
      shaeq "$OUT/$r.txt" || ok=0
      has "$OUT/$r.txt" '^scsi unit [0-9]+ opcodes [0-9a-f,]*2a' || ok=0
      has "$OUT/$r.txt" '^FAIL: scsi trace: write-type opcode[(]s[)] 2ah WRITE[(]10[)]$' || ok=0
      if [ $m = ro ]; then
        [ $rc != 0 ] || ok=0
        has "$OUT/$r/out.txt" '^mtur 0101$' || ok=0; has "$OUT/$r/out.txt" '^mbad 02$' || ok=0
        has "$OUT/$r.txt" '^scsi unit .* sense (.*,)?07/27/00' || ok=0
        has "$OUT/$r/out.txt" '^mbig ' && ok=0; has "$OUT/$r/out.txt" '^ffil ' && ok=0
      else
        has "$OUT/$r/out.txt" '^mtur 0000$' || ok=0
        [ "$(fails "$OUT/$r.txt" | sort)" = "$(printf '%s\n' 'FAIL: scsi trace: the unit'"'"'s opcodes [42] outside [0, 3, 18, 37, 40]' 'FAIL: scsi trace: write-type opcode(s) 2ah WRITE(10)' | sort)" ] || ok=0
      fi
      verdict $r $ok "rc=$rc $(awk '/^mtur|^mbad/' "$OUT/$r/out.txt" | tr '\n' ' ')$(awk '/^scsi |^disk sha256/' "$OUT/$r.txt" | tr '\n' ' ')$(fails "$OUT/$r.txt" | cut -c1-80 | tr '\n' ' ')" ;;
    scan_neg)
      : "${UNIT:?scan_neg needs UNIT}"
      ok=1; det=""
      n=$(awk '/^%%$/{n++} END{print n}' $D/scan_negs.txt)
      for k in $(seq 1 $n); do
        awk -v k=$k '/^%%$/{i++; next} i == k' $D/scan_negs.txt > "$OUT/scan_neg.sed"
        e=$(head -n 1 "$OUT/scan_neg.sed" | cut -c3-)
        sed -f "$OUT/scan_neg.sed" "$UNIT" > "$OUT/scan_neg.u"
        cmp -s "$UNIT" "$OUT/scan_neg.u" && { ok=0; det="$det [edit unchanged: $e]"; continue; }
        if python3 $D/scan_nowrite.py "$OUT/scan_neg.u" > "$OUT/scan_neg.txt" 2>&1; then ok=0; det="$det [$e: lint passed]"
        else
          awk '/^NOWRITE .*FAIL \[.C0./{f = 1} END {exit !f}' "$OUT/scan_neg.txt" || { ok=0; det="$det [$e: no C0]"; }
          det="$det $e:$(awk '/^NOWRITE/{sub(/.*FAIL /, ""); gsub(/[][\x27]/, ""); gsub(/, /, "+"); print}' "$OUT/scan_neg.txt")"
        fi
      done
      python3 $D/scan_nowrite.py "$UNIT" $D/bu6_x64.s > "$OUT/scan_pos.txt" 2>&1 || { ok=0; det="$det [the unit's own scan failed]"; }
      verdict scan_neg $ok "pos $(awk '/^NOWRITE/' "$OUT/scan_pos.txt"); negs $n:$det" ;;
    *) echo "unknown row $r" | tee -a "$S"; fail=1 ;;
  esac
done
exit $fail
