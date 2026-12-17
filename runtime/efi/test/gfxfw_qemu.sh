#!/bin/sh
# QEMU run of the GFX forcewake-page image (BOARD_GFX_READOUT=2): q35 with
# intel-iommu and a standard VGA function placed at 00:02.0 (vendor 1234),
# so the image takes its "not an ADL-N GPU" path: no store, nothing read;
# it holds the page and halts on the final page.
# Launch through the machine-wide slot gate: QSLOT=<gate script> (required).
# Build first: BOARD_GFX_READOUT=2 GFXRO_HOLD_S=1 GFXRO_CYCLES=1 runtime/efi/build.sh x64
set -u
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
QD=${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR to the QEMU directory}
QSLOT=${QSLOT:?set QSLOT to the QEMU slot gate script}
IMG=$ROOT/.lake/efi/x64-gfxfw/esp.img
FW=$ROOT/.lake/efi/fw
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp "$FW/edk2-i386-vars.fd" "$T/vars.fd"
# Synchronous, inside the gate: the image halts on its final page, so QEMU
# never exits by itself; `timeout` ends it (status 124 is the normal end).
"$QSLOT" timeout "${GFXFW_QEMU_S:-150}" "$QD/qemu-system-x86_64" -L "$QD/fw" -M q35 -cpu max -smp 2 -accel tcg -m 256M \
  -nodefaults -no-user-config -nic none -display none -serial "file:$T/serial.txt" \
  -device intel-iommu,intremap=on,eim=off -device VGA,bus=pcie.0,addr=0x2 \
  -drive "if=pflash,format=raw,readonly=on,file=$FW/edk2-x86_64-code.fd" \
  -drive "if=pflash,format=raw,file=$T/vars.fd" \
  -drive "if=none,id=esp,format=raw,snapshot=on,file=$IMG" -device virtio-blk-pci,drive=esp
echo "gfxfw_qemu: qemu ended with status $? (124 = the timeout, expected)"
touch "$T/serial.txt"
tr -d '\r' <"$T/serial.txt" >"$T/s.txt"
awk '/^GB-1b page|^G1\.[0-9]|^final page|^hold/' "$T/s.txt" | sed 's/.*\r//' | tail -40
fail=0
want() { grep -q "$1" "$T/s.txt" || { echo "gfxfw_qemu: MISSING: $1"; fail=1; }; }
want "GB-1b: GFX forcewake-page read-out (one request and its release)"
want "GB-1b page 01/01 digest"
want "00:02.0 id 1234:1111 cmd"
want "not an ADL-N GPU at 00:02.0: no store, nothing read"
want "final page: stays up; nothing else runs; power off"
grep -q "request a188" "$T/s.txt" && { echo "gfxfw_qemu: a store was made on a non-ADL-N function"; fail=1; }
[ -n "${GFXFW_SERIAL_OUT:-}" ] && cp "$T/s.txt" "$GFXFW_SERIAL_OUT"
echo "gfxfw_qemu: $([ $fail = 0 ] && echo PASS || echo FAIL)"
exit $fail
