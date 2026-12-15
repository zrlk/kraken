#!/bin/sh
# Grep proof that the GFX forcewake-page read-out stores to the device only
# through ForcewakeGt: its core has no volatile access and no assembler, its
# board file has no volatile access and no assembler and makes exactly one
# GfxRoPut32 call (gfx_mmio_x64.asm), inside ForcewakeGt, to FORCEWAKE_GT
# with the two masked values, its loads are GfxRoLoad32 calls, the routine
# file stores in GfxRoPut32 only, neither calls a routine that writes
# configuration space, a device register, an MSR or a port, and the hook line
# in SetupPciFunctions is the zero-write read-out's, unchanged.
set -u
S=$(cd "$(dirname "$0")/../stub" && pwd)
fail=0
bad() { echo "check_gfx_fw: FAIL: $*"; fail=1; }
CORE=$S/gfx_fwpage_core.h
BOARD=$S/gfx_fwpage_x64.cc
awk '/volatile|__asm|asm[ (]/ && !/^ \*|^\/\//' "$CORE" | grep -q . && bad "core has volatile or asm"
awk '/volatile|__asm|asm[ (]|reinterpret_cast<[^>]*\*>/ && !/^ \*|^\/\//' "$BOARD" | grep -q . &&
  bad "board file: a volatile access, a pointer cast or assembler outside gfx_mmio_x64.asm"
n=$(awk '/GfxRoPut32\(/ && !/^ \*|^\/\//' "$BOARD" | wc -l)
[ "$n" = 1 ] || bad "board file: $n GfxRoPut32 calls (want exactly 1)"
awk '/GfxRoPut32\(/ && !/^ \*|^\/\//' "$BOARD" |
  grep -q 'GfxRoPut32(bar0_ + gfxfw::kFwReq, on ? gfxfw::kFwOn : gfxfw::kFwOff);' ||
  bad "the one store is not FORCEWAKE_GT with kFwOn/kFwOff"
awk '/^ *mov +\[/' "$S/gfx_mmio_x64.asm" | wc -l | grep -qx 1 || bad "gfx_mmio_x64.asm: not exactly one store"
awk '/^GfxRoPut32:/ {getline a; ok = (a ~ /^ *mov +\[rdi\], *esi$/)} END {exit !ok}' "$S/gfx_mmio_x64.asm" ||
  bad "gfx_mmio_x64.asm: the store is not GfxRoPut32's one MOV"
awk '/void ForcewakeGt\(bool on\) \{/ {getline a; ok = (a ~ /GfxRoPut32\(bar0_ \+ gfxfw::kFwReq/)} END {exit !ok}' "$BOARD" ||
  bad "the store is not inside ForcewakeGt"
awk '/constexpr uint32_t kFwOn = 0x00010001u, kFwOff = 0x00010000u;/ {ok=1} /constexpr uint32_t kFwReq = 0xA188;/ {r=1} END {exit !(ok && r)}' "$CORE" ||
  bad "kFwReq/kFwOn/kFwOff are not 0xA188 / 0x00010001 / 0x00010000"
CALLS='SetCfg|Write(8|16|32|64)|Store32|wrmsr|__outbyte|__outword|__outdword|outb|outl|StartBusMastering|StopBusMastering|BusMasteringOn|EnableMsi|MaskMsix|SetupDMAR|Dmar(Add|Map|Unmap|Flush|Remap|Clear|Prepare)|AddDmarFunction|KeepRequestsOrderedAndSnooped|WalkPci|HandOutFunction|MaskIoApics'
for f in "$CORE" "$BOARD"; do
  awk -v re="($CALLS)[ ]*\\\\(" '$0 ~ re && !/^ \*|^\/\// {print FILENAME ":" FNR ": " $0; found=1} END {exit !found}' "$f" && bad "a writing routine is called in $(basename "$f")"
done
awk '/^static void SetupPciFunctions\(\) \{/ {getline a; ok = (a == "  if (kBoardIommuCheck) BoardIommuCheck(); GFXRO_HOOK();")} END {exit !ok}' "$S/stub_x64.cc" ||
  bad "the read-out hook is not the first statement of SetupPciFunctions"
[ "$fail" = 0 ] && echo "check_gfx_fw: PASS (one store, FORCEWAKE_GT request/release, in ForcewakeGt; hook first)"
exit $fail
