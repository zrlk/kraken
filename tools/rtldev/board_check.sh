#!/usr/bin/env bash
# tools/rtldev/board_check.sh: the board IOMMU check (runtime/efi, built
# with BOARD_IOMMU_CHECK=1 and the default device 10ec:8168) under QEMU
# with rtldev as the board's Realtek NIC, attached through vfio-user-pci.
#
#   KRAKEN_QEMU_DIR=DIR tools/rtldev/board_check.sh [BOARD_TREE]
#
# BOARD_TREE is a checkout holding runtime/efi/build.sh with the board check
# (default: this repository). The image is built there into .lake/efi/x64
# (BOARD_IOMMU_CHECK=1 BOARD_COUNTDOWN_S=2, everything else default), unless
# NO_BUILD=1. QEMU firmware comes from BOARD_TREE/.lake/efi/fw, as for
# runtime/efi/qemu_smoke.py.
#
# Three machines, the same as qemu_smoke.py --board-check but with rtldev
# in place of virtio-net:
#   shared:   q35, rtldev behind a pcie-root-port and qemu-xhci on the root
#             bus, all under QEMU's one remapping unit (the display's too):
#             the check must refuse at I6, and neither DMA test may run.
#   separate: q35 with the root bus bypassing the IOMMU, rtldev and
#             qemu-xhci behind root ports of a pxb-pcie host bridge (a unit
#             of their own): I18 PASS, C10 PASS and C14 PASS (the xHCI
#             through the runtime's device memory, then blocked after the
#             unmap), in both caching modes.
#             With caching-mode=off QEMU cannot map DMA for a VFIO device
#             behind intel-iommu: when the check turns translation on, QEMU
#             stops with "device ... requires caching mode" (QEMU 11.0.5
#             hw/i386/intel_iommu.c:4107-4112). That run is reported as
#             QEMU-LIMIT when everything before it (A1-A14, the trace up to
#             the unit's setup) is right; it does not fail the script.
# Every run also needs the read-outs A1-A7 to show the values rtldev holds
# at reset, and rtldev (--strict) to see no access outside its envelope.
# Prints the A/I/C lines of each run; exit status 0 when all three pass.
set -uo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
TREE=$(cd "${1:-$HERE/../..}" && pwd)
QDIR=${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR to the directory holding qemu-system-x86_64}
EFI=$TREE/.lake/efi
T=$(mktemp -d "${TMPDIR:-/tmp}/rtldev-board.XXXXXX")
WAIT_S=${WAIT_S:-300}
MAC=02:00:00:81:68:00

make -s -C "$HERE" build/rtldev || exit 2
if [ "${NO_BUILD:-0}" != 1 ]; then
    BOARD_IOMMU_CHECK=1 BOARD_COUNTDOWN_S=2 "$TREE/runtime/efi/build.sh" x64 \
        > "$T/build.log" 2>&1 || { tail -20 "$T/build.log"; exit 2; }
fi
for f in "$EFI/x64/esp.img" "$EFI/fw/edk2-x86_64-code.fd" "$EFI/fw/edk2-i386-vars.fd"; do
    [ -f "$f" ] || { echo "board_check: missing $f" >&2; exit 2; }
done

# run NAME MACHINE CACHING-MODE DEVICES...: one QEMU under rtldev; leaves
# $T/NAME/serial.txt and $T/NAME/rtldev.log, and rtldev's exit status in
# $T/NAME/status.
run() {
    local name=$1 machine=$2 cm=$3 d=$T/$1
    shift 3
    mkdir -p "$d"
    cp "$EFI/fw/edk2-i386-vars.fd" "$d/vars.fd"
    local dev="{\"driver\":\"vfio-user-pci\",\"bus\":\"rp1\",\"socket\":{\"type\":\"unix\",\"path\":\"$d/s.sock\"}}"
    local iommu=intel-iommu
    [ -n "$cm" ] && iommu=intel-iommu,caching-mode=$cm
    "$HERE/build/rtldev" --strict --socket "$d/s.sock" --mac "$MAC" -- \
        "$QDIR/qemu-system-x86_64" -M "$machine,memory-backend=m0" -cpu max -smp 4 \
        -object memory-backend-memfd,id=m0,size=256M,share=on \
        -device "$iommu" -device VGA \
        -drive "if=pflash,format=raw,readonly=on,file=$EFI/fw/edk2-x86_64-code.fd" \
        -drive "if=pflash,format=raw,file=$d/vars.fd" \
        -L "$QDIR/fw" -nodefaults -nic none -accel tcg -display none \
        -serial "file:$d/serial.txt" -m 256M -no-user-config \
        -monitor "unix:$d/mon.sock,server,nowait" \
        -drive "if=none,id=esp,format=raw,snapshot=on,file=$EFI/x64/esp.img" \
        -device virtio-blk-pci,drive=esp \
        "$@" -device "$dev" > "$d/rtldev.log" 2>&1 &
    local pid=$! i
    for ((i = 0; i < WAIT_S; i++)); do
        sleep 1
        kill -0 "$pid" 2>/dev/null || break
        if [ -f "$d/serial.txt" ] && awk '/^C14 M-RESULT/{f=1} END{exit !f}' "$d/serial.txt"; then
            sleep 1
            break
        fi
    done
    # The check halts; stop QEMU through its monitor (rtldev then exits
    # with QEMU's status), or rtldev itself if that does not work.
    if kill -0 "$pid" 2>/dev/null; then
        python3 - "$d/mon.sock" << 'PY' || true
import socket, sys
s = socket.socket(socket.AF_UNIX)
s.settimeout(5)
try:
    s.connect(sys.argv[1]); s.sendall(b"quit\n"); s.recv(4096)
except OSError:
    pass
PY
        for ((i = 0; i < 20; i++)); do kill -0 "$pid" 2>/dev/null || break; sleep 0.5; done
        kill -0 "$pid" 2>/dev/null && kill "$pid"
    fi
    wait "$pid"
    echo $? > "$d/status"
}

# check NAME KIND: KIND shared or separate. Prints the lines; returns 0 on PASS.
check() {
    local name=$1 kind=$2 d=$T/$1
    python3 - "$d/serial.txt" "$d/rtldev.log" "$(cat "$d/status")" "$kind" "$MAC" << 'PY'
import re, sys
serial = open(sys.argv[1], errors="replace").read() if sys.argv[1] else ""
log = open(sys.argv[2], errors="replace").read()
status, kind, mac = int(sys.argv[3]), sys.argv[4], sys.argv[5]
lines = re.findall(r"^(?:KRAKEN BOARD (?:IOMMU CHECK|READ-OUTS|DMA TEST).*|[IAC]\d+ .*)$", serial, re.M)
text = "\n".join(lines)
bad = []
def need(rx, what):
    if re.search(rx, text, re.M) is None:
        bad.append(what)
codes = [int(l.split()[0][1:]) for l in lines if l[0] == "I"]
reads = [int(l.split()[0][1:]) for l in lines if l[0] == "A"]
dma = [int(l.split()[0][1:]) for l in lines if l[0] == "C"]
limit = kind == "separate" and "requires caching mode" in log and \
    "hardware error: vfio: DMA mapping failed" in log
if limit:
    kind = "limit"
    if not re.search(r"^dmar: setting up the unit at ", serial, re.M):
        bad.append("QEMU stopped before the unit's setup")
elif codes != list(range(1, 19)): bad.append("I1-I18 not once each in order")
# Screen A ends with A14; checks that read the plane registers print
# A15-A18 between A13 and A14 (as tools/gfxdev/board_check.sh expects).
if reads not in (list(range(1, 15)), list(range(1, 14)) + [15, 16, 17, 18, 14]):
    bad.append("A1-A14 (with A15-A18 before A14, if present) not once each in order")
if dma != list(range(1, 15)) and not limit: bad.append("C1-C14 not once each in order")
# Counts: older board checks print them in hex, newer ones in decimal; the only count checked here is the C12 event type,
# 33, which reads 21 in hex. Both forms are accepted.
# A1-A7: the values rtldev holds (its reset state, cfg_board.h and regs.c).
m = re.search(r"^A1  function / command: 10ec:8168 at [0-9a-f:.]+ / ([0-9a-f]{4})$", text, re.M)
if m is None:
    bad.append("A1")
else:
    on = int(m.group(1), 16) & 2
    if on:
        need(r"^A2  MAC: %s$" % mac, "A2 MAC")
        need(r"^A3  ChipCmd / IntrMask / IntrStatus: 00 / 0000 / 00[02]0$", "A3")
        need(r"^A4  TxConfig / RxConfig: 54100800 \(XID 541\) / 00000000$", "A4")
        need(r"^A5  PHYstatus: (00|13)$", "A5")
    else:
        need(r"^A2  MAC: memory decoding off: skipped$", "A2 (decoding off)")
need(r"^A6  MSI-X ctl / table / PBA: 0003 \(size 4, off\) / 00000004 / 00000804$", "A6")
need(r"^A7  PCIe link control: 0140 \(ASPM 0\)$", "A7")
if not limit:
    need(r"^I2  function 10ec:8168 at ", "I2")
if kind == "limit":
    pass
elif kind == "shared":
    need(r"SAME AS DISPLAY: not enabled", "I6 refusal")
    need(r"^I12 .* translation off$", "I12 off")
    need(r"^I18 RESULT: FAIL at I6: the function shares the display's unit$", "I18 FAIL at I6")
    need(r"^C10 C-RESULT: NOT RUN at C2: the IOMMU check set up no unit$", "C10 NOT RUN")
    need(r"^C11 device memory: ring / events / scratchpads: not run$", "C11 not run")
    need(r"^C14 M-RESULT: NOT RUN: the first part did not run$", "C14 NOT RUN")
else:
    need(r"^I12 .* translation ON$", "I12 ON")
    need(r"^I13 .*: 0007 / 1$", "I13")
    need(r"^I14 PCIe device control before -> after: 2010 -> 2000 RO was 1, NS was 0$", "I14")
    need(r"^I16 faults / first \(hi lo\): 0$", "I16")
    need(r"^I18 RESULT: PASS$", "I18 PASS")
    need(r"^C10 C-RESULT: PASS: the unmapped read was blocked$", "C10 PASS")
    # C11-C14: the controller again, through the runtime's device memory.
    need(r"^C11 device memory: ring / events / scratchpads: [0-9a-f]{12} / [0-9a-f]{12} / 0$", "C11")
    need(r"^C12 mapped No Op: event type / code / faults: (?:33|21) / 1 / 0 \(completed\)$", "C12")
    need(r"^C13 after the ring's unmap, first xHCI fault: [0-9a-f]{12} read \(command ring\)$", "C13")
    need(r"^C14 M-RESULT: PASS: mapped DMA worked, and the unmap blocked it$", "C14 PASS")
if "REFUSED" in log or "strict violation" in log or status == 3:
    bad.append("rtldev refused an access (see rtldev.log)")
print("\n".join(lines))
for l in log.splitlines():
    if re.search(r"listening on|summary|REFUSED|link up|link down|reset \(type", l):
        print("  rtldev: " + l.split(": ", 1)[1])
    elif re.search(r"^qemu.*(requires caching mode|hardware error)", l):
        print("  qemu: " + l)
if limit and not bad:
    last = [l for l in serial.splitlines() if l.startswith(("board check:", "dmar:"))][-2:]
    print("\n".join("  serial: " + l for l in last))
    print("RESULT: QEMU-LIMIT (caching-mode=off with a VFIO device; everything before it as expected)")
    sys.exit(0)
print("RESULT: %s%s" % ("PASS" if not bad else "FAIL", "" if not bad else " (" + "; ".join(bad) + ")"))
sys.exit(1 if bad else 0)
PY
}

rc=0
run shared q35 "" -device pcie-root-port,id=rp1,chassis=1,slot=1 -device qemu-xhci
run separate-cm-on q35,default-bus-bypass-iommu=on on \
    -device pxb-pcie,id=pxb1,bus_nr=128,bus=pcie.0 \
    -device pcie-root-port,id=rp1,bus=pxb1,chassis=1,slot=1 \
    -device pcie-root-port,id=rp2,bus=pxb1,chassis=2,slot=2 -device qemu-xhci,bus=rp2
run separate-cm-off q35,default-bus-bypass-iommu=on off \
    -device pxb-pcie,id=pxb1,bus_nr=128,bus=pcie.0 \
    -device pcie-root-port,id=rp1,bus=pxb1,chassis=1,slot=1 \
    -device pcie-root-port,id=rp2,bus=pxb1,chassis=2,slot=2 -device qemu-xhci,bus=rp2
for r in shared:shared separate-cm-on:separate separate-cm-off:separate; do
    echo "=== ${r%%:*} ==="
    check "${r%%:*}" "${r##*:}" || rc=1
done
echo "logs: $T"
exit $rc
