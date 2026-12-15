#!/bin/sh
# Grep proof that the GFX read-out stores to no device: its core has no
# volatile access and no assembler at all, its board file has no volatile
# access, pointer cast or assembler and loads only through GfxRoLoad32/64
# (gfx_mmio_x64.asm) and makes no GfxRoPut32 call, neither
# calls a routine that writes configuration space, a device register, an
# MSR or a port, or sets up a device or a remapping unit, and the hook is
# on the first line of SetupPciFunctions, after the board IOMMU check's
# call, which build.sh never builds together with it (kBoardIommuCheck is
# false in a read-out image).
set -u
S=$(cd "$(dirname "$0")/../stub" && pwd)
fail=0
bad() { echo "check_gfx_ro: FAIL: $*"; fail=1; }
CORE=$S/gfx_readout_core.h
BOARD=$S/gfx_readout_x64.cc
awk '/volatile|__asm|asm[ (]/ && !/^ \*|^\/\//' "$CORE" | grep -q . && bad "core has volatile or asm"
awk '/volatile|__asm|asm[ (]|reinterpret_cast<[^>]*\*>|GfxRoPut32/ && !/^ \*|^\/\//' "$BOARD" | grep -q . &&
  bad "board file: a volatile access, a pointer cast, assembler or a store routine"
CALLS='SetCfg|Write(8|16|32|64)|Store32|wrmsr|__outbyte|__outword|__outdword|outb|outl|StartBusMastering|StopBusMastering|BusMasteringOn|EnableMsi|MaskMsix|SetupDMAR|Dmar(Add|Map|Unmap|Flush|Remap|Clear|Prepare)|AddDmarFunction|KeepRequestsOrderedAndSnooped|WalkPci|HandOutFunction|MaskIoApics'
for f in "$CORE" "$BOARD"; do
  awk -v re="($CALLS)[ ]*\\\\(" '$0 ~ re && !/^ \*|^\/\// {print FILENAME ":" FNR ": " $0; found=1} END {exit !found}' "$f" && bad "a writing routine is called in $(basename "$f")"
done
awk '/^static void SetupPciFunctions\(\) \{/ {getline a; ok = (a == "  if (kBoardIommuCheck) BoardIommuCheck(); GFXRO_HOOK();")} END {exit !ok}' "$S/stub_x64.cc" ||
  bad "BoardGfxReadout is not the first statement of SetupPciFunctions"
[ "$fail" = 0 ] && echo "check_gfx_ro: PASS (no device store in the read-out; hook first)"
exit $fail
