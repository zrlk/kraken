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
# B-U7 desk unit rows (not in the default list; bu7.unit from build_units.sh, the B-U7 unit: bu6 plus
# fatSha, each file's SHA-256 after its "msum" as "fsha <index> <sha256>"):
#   bu7_dplus     E7 (bu7's image) from the ESP, D+ attached: PASS, and its five "fsha" lines equal
#                 hashlib's sha256 of the files (mkfat_q6.py's .sha256 next to the disk).
#   bu7_vec       the same with the SHA-256 vector disk (mkfat_q6.py --vec: "abc", 55, 56 and 64
#                 bytes, and the empty file): PASS with the five hashes.
#   bu7_missing   a disk with BIG.BIN's entry deleted (--neg missing): the named refusal "fnof 03",
#                 exit status 50 (32h) as the summary's err, files 0-2 read and hashed first, no hash
#                 for file 3.
#   bu7_wr0_ro    wr0_ro with the same 2-line edit of the B-U7 unit's source (needs SCC, UNIT7,
#                 SRCROOT7 or SRCROOT): refused, sha256 unchanged.
#   bu7_scan_neg  scan_neg on UNIT7 under the lint's variant bu7 (its own C0 hashes and pins; text
#                 bu7_x64.s).
# B-U7b rows (not in the default list; bu7b.unit from build_units.sh: bu7 plus fatOne, UNIT.BIN read
# whole into the lendable buffer at each run's offset, hashed, copied into a pub LanesU8 array of
# ceil(size/8) words with the count its exact size, and the copy hashed; disks from mkfat_q6.py
# gpt 32 [--unit FILE], UNIT.BIN in three runs):
#   bu7b_unit     UNIT.BIN = this run's bu6.unit (a real unit, ~800 KB): PASS (the checker's
#                 XHC_FAT_PUB: "fsha 06", "fpub <size>" and "fpsh 06" equal hashlib's sha256 of the
#                 file), six "fsha" lines and one "fpub".
#   bu7b_zero     UNIT.BIN empty: the refusal "fone 01", err 32, files 0-4 hashed, no "ffil 06".
#   bu7b_big      UNIT.BIN 1.2 MiB, more than the buffer holds: "fone 02", err 32, no "ffil 06".
#   bu7b_missing  no UNIT.BIN: "fnof 06", err 32, files 0-4 hashed. The three refusals come from the
#                 directory entry before any READ of the file: bu7b_zero's and bu7b_big's device
#                 command counts ("scsi unit <n>") equal bu7b_missing's (run it first).
#   bu7b_cnt      NEG (needs SCC, UNIT7BN): the same source with fatOneNeg on (the count passed with
#                 the copy is the size + 1) on bu7b_unit's disk: the test's own check refuses it,
#                 "fone 03", err 32, after "fsha 06"; no "fpub".
#   bu7b_wr0_ro   wr0_ro with the same 2-line edit of UNIT7B (needs SCC, UNIT7B): refused.
#   bu7b_scan_neg scan_neg on UNIT7B under the lint's variant bu7b (text bu7b_x64.s).
# hidDesc row (not in the default list; bu4d.unit from build_units.sh: bu4 plus hidDesc):
#   bu4d       bu4s's run of the hidDesc unit, kbd/mouse/storage: PASS as bu4s, and hd_check.py pos:
#              each HID port prints hdlen/hdesc/hdsum before its "hidgo", the bytes equal QEMU's
#              dev-hid report descriptor for its protocol (kbd 63 bytes, mouse 52), the padding is
#              zero and hdsum matches. On a board, compare hdlen with the count of trailing zero
#              bytes: a short reply is not detected and its missing bytes read 0.
# Live touch-capture rows (not in the default list; bu4e0/bu4e2.unit from build_units.sh):
#   bu4e0      bu4d's run of the live unit with one TRB out: PASS as bu4d (hd_check.py pos), each HID port
#              ends in "hidend <pp>0008" after its 8 reports (the step runs its full ~120 s), and at least
#              two "bint" lines of an interrupt endpoint (bmAttributes 03). Waits up to 480 s.
#   bu4e2      the same for the unit with two TRBs out (hidQ 2); the same verdict.
# Usage: RT=<runtime tree at the kit's base> KRAKEN_QEMU_DIR=<dir> OUT=<fresh dir> [QEMU_GATE=cmd]
#        [SCC=<scc> UNIT=<xhc_q3_bu6.u> SRCROOT=<the unit's tree>]
#        [UNIT7=<xhc_q3_bu7.u> SRCROOT7=<its tree>]
#        [UNIT7B=<xhc_q3_bu7b.u> UNIT7BN=<xhc_q3_bu7bn.u> SRCROOT7B=<their tree>] Scc/Test/xhc/q3/board/qemu_bu56.sh [ROW...]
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
  # QW/QT (live rows only): the runner's wait and the timeout, default 240 and 400 s.
  env XHC_MSC_IMG="$OUT/$n.disk.img" "$@" $GATE timeout ${QT:-400} python3 $D/xhc_q3_qemu.py "$RT" "$im" "$OUT/$n" "$cm" on 12 4 ${QW:-240} \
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
    bu4d)
      [ -f "$OUT/efi_bu4d/x64-tline-fn/stub.efi" ] || img bu4d "$OUT/unit/bu4d.unit"
      q $r "$OUT/efi_bu4d/x64-tline-fn" "$OUT/disks/bu56_dplus.img" on XHC_DEVICES="$DEV" XHC_MSC= XHC_MSC_BIG= XHC_FAT_WANT= \
        XHC_SCSI_UNIT_NONE=1 XHC_HID=9:1,10:2 XHC_HIDREPS=8 XHC_HID_ROUNDS=2; rc=$?
      python3 -B $D/hd_check.py pos "$OUT/$r/out.txt" > "$OUT/$r.hd.txt" 2>&1; hc=$?
      verdict $r "$([ $rc = 0 ] && [ $hc = 0 ] && echo 1)" "rc=$rc $(tail -n 1 "$OUT/$r.txt") $(awk '/^scsi /' "$OUT/$r.txt" | tr '\n' ' ')$(awk '/^hrep/{n++} END{printf "hrep %d ", n}' "$OUT/$r/out.txt")$(tr '\n' ' ' < "$OUT/$r.hd.txt")" ;;
    bu4e0|bu4e2)
      [ -f "$OUT/efi_$r/x64-tline-fn/stub.efi" ] || img $r "$OUT/unit/$r.unit"
      QW=480 QT=640 q $r "$OUT/efi_$r/x64-tline-fn" "$OUT/disks/bu56_dplus.img" on XHC_DEVICES="$DEV" XHC_MSC= XHC_MSC_BIG= \
        XHC_FAT_WANT= XHC_SCSI_UNIT_NONE=1 XHC_HID=9:1,10:2 XHC_HIDREPS=8 XHC_HID_ROUNDS=2; rc=$?
      python3 -B $D/hd_check.py pos "$OUT/$r/out.txt" > "$OUT/$r.hd.txt" 2>&1; hc=$?
      he=$(awk '/^hidend (09|0a)0008$/{n++} END{print n+0}' "$OUT/$r/out.txt")
      bi=$(awk '/^bint [0-9a-f]{4}03[0-9a-f]{2}$/{n++} END{print n+0}' "$OUT/$r/out.txt")
      verdict $r "$([ $rc = 0 ] && [ $hc = 0 ] && [ $he = 2 ] && [ $bi -ge 2 ] && echo 1)" "rc=$rc $(tail -n 1 "$OUT/$r.txt") hidend $he bint03 $bi $(awk '/^hrep/{n++} END{printf "hrep %d ", n}' "$OUT/$r/out.txt")$(tr '\n' ' ' < "$OUT/$r.hd.txt")" ;;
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
    wr0_ro|wr0_rw|bu7_wr0_ro|bu7b_wr0_ro)
      # bu7_wr0_ro: the same edit of the B-U7 unit's source (UNIT7, compiled in SRCROOT7).
      wu=${UNIT:-}; ws=${SRCROOT:-}; wn=wr0
      [ $r = bu7_wr0_ro ] && { wu=${UNIT7:-}; ws=${SRCROOT7:-${SRCROOT:-}}; wn=wr07; }
      [ $r = bu7b_wr0_ro ] && { wu=${UNIT7B:-}; ws=${SRCROOT7B:-${SRCROOT7:-${SRCROOT:-}}}; wn=wr07b; }
      : "${SCC:?wr0 rows need SCC}" "${wu:?wr0 rows need UNIT (bu7_wr0_ro: UNIT7)}" "${ws:?wr0 rows need SRCROOT}"
      if [ ! -f "$OUT/efi_$wn/x64-tline-fn/stub.efi" ]; then
        mkdir -p "$OUT/$wn"
        sed 's/kk, 2, 0, 0, 6, 0, 0, 0, tk)$/kk, 2, 0, 0, 10, 42, 0, 0, tk)/; s/kk2, 4, 0, 0, 6, 0, 0, 0, tk)$/kk2, 4, 0, 0, 10, 42, 0, 0, tk)/' \
          "$wu" > "$OUT/$wn/wr0.u"
        [ "$(diff "$wu" "$OUT/$wn/wr0.u" | awk '/^>/' | wc -l)" = 2 ] || { echo "FAIL: $wn edit is not 2 lines" | tee -a "$S"; exit 1; }
        (cd "$ws" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
          -o "$OUT/$wn/wr0.s" "$OUT/$wn/wr0.u" > "$OUT/$wn/scc.log" 2>&1) || { echo "FAIL: scc $wn" | tee -a "$S"; exit 1; }
        as -o "$OUT/$wn/u.o" "$OUT/$wn/wr0.s"
        ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/$wn/wr0.unit" "$OUT/$wn/u.o"
        img $wn "$OUT/$wn/wr0.unit"
      fi
      m=${r#*wr0_}
      q $r "$OUT/efi_$wn/x64-tline-fn" "$OUT/disks/bu56_dplus.img" on XHC_MSC_MODE=$m XHC_DEVICES="$DEV"; rc=$?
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
    scan_neg|bu7_scan_neg|bu7b_scan_neg)
      # bu7_scan_neg: the B-U7 unit's source (UNIT7) under the lint's variant bu7 (its text bu7_x64.s).
      su=${UNIT:-}; vf=""; tx=bu6_x64.s
      [ $r = bu7_scan_neg ] && { su=${UNIT7:-}; vf="--variant bu7"; tx=bu7_x64.s; }
      [ $r = bu7b_scan_neg ] && { su=${UNIT7B:-}; vf="--variant bu7b"; tx=bu7b_x64.s; }
      : "${su:?scan rows need UNIT (bu7_scan_neg: UNIT7)}"
      ok=1; det=""
      n=$(awk '/^%%$/{n++} END{print n}' $D/scan_negs.txt)
      for k in $(seq 1 $n); do
        awk -v k=$k '/^%%$/{i++; next} i == k' $D/scan_negs.txt > "$OUT/scan_neg.sed"
        e=$(head -n 1 "$OUT/scan_neg.sed" | cut -c3-)
        sed -f "$OUT/scan_neg.sed" "$su" > "$OUT/scan_neg.u"
        cmp -s "$su" "$OUT/scan_neg.u" && { ok=0; det="$det [edit unchanged: $e]"; continue; }
        if python3 $D/scan_nowrite.py $vf "$OUT/scan_neg.u" > "$OUT/scan_neg.txt" 2>&1; then ok=0; det="$det [$e: lint passed]"
        else
          awk '/^NOWRITE .*FAIL \[.C0./{f = 1} END {exit !f}' "$OUT/scan_neg.txt" || { ok=0; det="$det [$e: no C0]"; }
          det="$det $e:$(awk '/^NOWRITE/{sub(/.*FAIL /, ""); gsub(/[][\x27]/, ""); gsub(/, /, "+"); print}' "$OUT/scan_neg.txt")"
        fi
      done
      python3 $D/scan_nowrite.py $vf "$su" $D/$tx > "$OUT/scan_pos.txt" 2>&1 || { ok=0; det="$det [the unit's own scan failed]"; }
      verdict $r $ok "pos $(awk '/^NOWRITE/' "$OUT/scan_pos.txt"); negs $n:$det" ;;
    bu7_dplus|bu7_vec|bu7_missing)
      # The B-U7 desk unit (bu7: fatSha 1) from the ESP, the disk on usb-storage: its "fsha" lines
      # against the disk's .sha256 (hashlib, mkfat_q6.py). bu7_vec: the SHA-256 vector disk (--vec:
      # "abc", 55, 56 and 64 bytes, and the empty file). bu7_missing: BIG.BIN's entry deleted (--neg
      # missing): the named refusal "fnof 03", exit status 50 (32h), files 0-2 read and hashed first.
      [ -f "$OUT/efi_bu7/x64-tline-fn/stub.efi" ] || img bu7 "$OUT/unit/bu7.unit"
      mkdir -p "$OUT/disks7"
      case $r in
        bu7_dplus) dk="$OUT/disks/bu56_dplus.img"; wt="$OUT/disks/bu56.want"; sh="$OUT/disks/bu56.sha256" ;;
        bu7_vec|bu7_missing)
          a=--vec; [ $r = bu7_missing ] && a="--neg missing"
          dk="$OUT/disks7/${r#bu7_}.img"; wt="$dk.want"; sh="$dk.sha256"
          [ -f "$dk" ] || python3 $D/mkfat_q6.py "$dk" gpt 32 $a > "$dk.log" 2>&1 || { echo "FAIL: mkfat $r" | tee -a "$S"; exit 1; } ;;
      esac
      q $r "$OUT/efi_bu7/x64-tline-fn" "$dk" on XHC_DEVICES="$DEV" XHC_FAT_WANT="$wt" XHC_FAT_SHA="$sh"; rc=$?
      if [ $r = bu7_missing ]; then
        ok=1
        [ $rc != 0 ] || ok=0
        has "$OUT/$r/out.txt" '^fnof 03$' || ok=0
        has "$OUT/$r/out.txt" '^err 32$' || ok=0
        has "$OUT/$r/raw_out.txt" '^KRAKEN USB SUMMARY: hid 00 storage 111 unit FAIL err 32$' || ok=0
        has "$OUT/$r.txt" '^scc_rt_exit_process|exit status 32' || ok=0
        for i in 0 1 2; do h=$(awk -v i=$i '$2 == i {print $4}' "$sh"); has "$OUT/$r/out.txt" "^fsha 0$i $h\$" || ok=0; done
        has "$OUT/$r/out.txt" '^fsha 03 ' && ok=0
        verdict $r $ok "rc=$rc $(awk '/^fnof|^err/' "$OUT/$r/out.txt" | tr '\n' ' ')$(awk '/^fsha lines/' "$OUT/$r.txt")"
      else
        ok=0; [ $rc = 0 ] && ok=1
        [ "$(awk '/^fsha /' "$OUT/$r/out.txt" | wc -l)" = 5 ] || ok=0
        verdict $r $ok "rc=$rc $(tail -n 1 "$OUT/$r.txt") $(awk '/^fsha lines|^scsi unit/' "$OUT/$r.txt" | tr '\n' ' ')"
      fi ;;
    bu7b_unit|bu7b_zero|bu7b_big|bu7b_missing|bu7b_cnt)
      # B-U7b (bu7b: fatOne 1; bu7b_cnt: bu7bn, fatOneNeg 1, compiled here from UNIT7BN).
      un=bu7b
      if [ $r = bu7b_cnt ]; then
        un=bu7bn
        : "${SCC:?bu7b_cnt needs SCC}" "${UNIT7BN:?bu7b_cnt needs UNIT7BN}"
        if [ ! -f "$OUT/efi_bu7bn/x64-tline-fn/stub.efi" ]; then
          mkdir -p "$OUT/bu7bn"
          (cd "${SRCROOT7B:-${SRCROOT7:-${SRCROOT:-}}}" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
            -o "$OUT/bu7bn/u.s" "$UNIT7BN" > "$OUT/bu7bn/scc.log" 2>&1) || { echo "FAIL: scc bu7bn" | tee -a "$S"; exit 1; }
          as -o "$OUT/bu7bn/u.o" "$OUT/bu7bn/u.s"
          ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu7bn/bu7bn.unit" "$OUT/bu7bn/u.o"
          echo "bu7bn $(md5sum < "$OUT/bu7bn/bu7bn.unit" | cut -c1-32)" | tee -a "$S"
          img bu7bn "$OUT/bu7bn/bu7bn.unit"
        fi
      else
        [ -f "$OUT/efi_bu7b/x64-tline-fn/stub.efi" ] || img bu7b "$OUT/unit/bu7b.unit"
      fi
      mkdir -p "$OUT/disks7b"
      case $r in
        bu7b_unit|bu7b_cnt) dn=unit; uf="$OUT/unit/bu6.unit" ;;
        bu7b_zero) dn=zero; uf="$OUT/disks7b/zero.bin"; : > "$uf" ;;
        bu7b_big) dn=big; uf="$OUT/disks7b/big.bin"
          python3 -c 'import sys; sys.stdout.buffer.write(bytes(((i * 13) + (i >> 11) + 5) & 255 for i in range(1258291)))' > "$uf" ;;
        bu7b_missing) dn=missing; uf= ;;
      esac
      dk="$OUT/disks7b/$dn.img"; wt="$dk.want"; sh="$dk.sha256"
      [ -f "$dk" ] || python3 $D/mkfat_q6.py "$dk" gpt 32 ${uf:+--unit "$uf"} > "$dk.log" 2>&1 || { echo "FAIL: mkfat $r" | tee -a "$S"; exit 1; }
      pub=; [ $r = bu7b_unit ] && pub=1
      q $r "$OUT/efi_$un/x64-tline-fn" "$dk" on XHC_DEVICES="$DEV" XHC_FAT_WANT="$wt" XHC_FAT_SHA="$sh" XHC_FAT_PUB=$pub; rc=$?
      o="$OUT/$r/out.txt"
      if [ $r = bu7b_unit ]; then
        ok=0; [ $rc = 0 ] && ok=1
        [ "$(awk '/^fsha /' "$o" | wc -l)" = 6 ] || ok=0
        [ "$(awk '/^fpub /' "$o" | wc -l)" = 1 ] || ok=0
        verdict $r $ok "rc=$rc $(tail -n 1 "$OUT/$r.txt") $(awk '/^fpub |^fpsh /' "$o" | tr '\n' ' ')$(awk '/^fsha lines|^fpub lines|^scsi unit/' "$OUT/$r.txt" | tr '\n' ' ')"
      else
        case $r in bu7b_zero) want='^fone 01$' ;; bu7b_big) want='^fone 02$' ;; bu7b_missing) want='^fnof 06$' ;; bu7b_cnt) want='^fone 03$' ;; esac
        ok=1
        [ $rc != 0 ] || ok=0
        has "$o" "$want" || ok=0
        has "$o" '^err 32$' || ok=0
        has "$OUT/$r/raw_out.txt" '^KRAKEN USB SUMMARY: hid 00 storage 111 unit FAIL err 32$' || ok=0
        has "$OUT/$r.txt" '^scc_rt_exit_process|exit status 32' || ok=0
        for i in 0 1 2 3 4; do h=$(awk -v i=$i '$2 == i {print $4}' "$sh"); has "$o" "^fsha 0$i $h\$" || ok=0; done
        has "$o" '^fpub ' && ok=0
        if [ $r = bu7b_cnt ]; then
          h=$(awk '$2 == 6 {print $4}' "$sh"); has "$o" "^fsha 06 $h\$" || ok=0
        else
          has "$o" '^ffil 06' && ok=0; has "$o" '^fsha 06' && ok=0
        fi
        n=$(awk '/^scsi unit / {print $3}' "$OUT/$r.txt")
        case $r in
          bu7b_missing) nmiss=$n ;;
          bu7b_zero|bu7b_big) [ -n "${nmiss:-}" ] && [ "$n" = "$nmiss" ] || ok=0 ;;
        esac
        verdict $r $ok "rc=$rc $(awk '/^fone|^fnof|^err/' "$o" | tr '\n' ' ')$(awk '/^fsha lines|^scsi unit/' "$OUT/$r.txt" | tr '\n' ' ')(missing's count ${nmiss:-none})"
      fi ;;
    *) echo "unknown row $r" | tee -a "$S"; fail=1 ;;
  esac
done
exit $fail
