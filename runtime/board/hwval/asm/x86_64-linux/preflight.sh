#!/bin/sh
# Checks that the tools the kit needs exist and that the CPU runs the probe
# instructions. Needs no root and no network. Exit status 0 when all required
# tools are present (probe SIGILLs are reported, they are data, not errors).
cd "$(dirname "$0")"
AS_CMD=${AS:-as}
LD_CMD=${LD:-ld}
missing=""
for t in python3 $(echo "$AS_CMD" | cut -d' ' -f1) $(echo "$LD_CMD" | cut -d' ' -f1); do
  if command -v "$t" >/dev/null 2>&1; then echo "found:   $t -> $(command -v "$t")"; else echo "MISSING: $t"; missing="$missing $t"; fi
done
for t in gcc make lscpu; do
  if command -v "$t" >/dev/null 2>&1; then echo "found:   $t (optional)"; else echo "absent:  $t (optional, only used for the system report)"; fi
done
if [ -n "$missing" ]; then echo "PREFLIGHT FAILED, missing:$missing"; exit 1; fi
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3, 6) else 1)' || { echo "PREFLIGHT FAILED: python3 >= 3.6 needed"; exit 1; }
arch=$(uname -m)
kit_isa=$(python3 -c 'import json; print(json.load(open("kit.json"))["isa"])')
echo "machine: $arch, kit isa: $kit_isa"
case "$kit_isa:$arch" in
  x64:x86_64|a64:aarch64|a64:arm64) ;;
  *) echo "WARNING: this kit is for $kit_isa but the machine is $arch (only fine with --runner, e.g. qemu)";;
esac
# CPU features: which the kit's tests need, which this CPU has, what is skipped.
python3 - <<'PY'
import json, os
kit = json.load(open("kit.json"))
feats = set()
for line in open("/proc/cpuinfo"):
    k = line.split(":", 1)[0].strip()
    if k in ("flags", "Features"):
        feats = set(line.split(":", 1)[1].split()); break
if os.environ.get("KIT_FEATURES") is not None:
    feats = set(os.environ["KIT_FEATURES"].split())
elif os.environ.get("RUNNER"):
    feats = set(f for e in kit["entries"] for f in e.get("needs", [])) | {"avx"}
    print("RUNNER set: assuming the emulator has every feature")
need = {}
for e in kit["entries"]:
    for f in e.get("needs", []):
        need.setdefault(f, set()).add(e["test"])
anyway = set(kit.get("run_anyway", []))
if kit["isa"] == "x64":
    if "avx" in feats:
        print("feature avx: present (the gate's ymm dump is used)")
    else:
        print("WARNING: no AVX: the xmm-only dump (gen_sse/) is used; tests needing AVX are skipped")
for f in sorted(need):
    tests = sorted(need[f])
    if f in feats:
        print("feature %-8s present  (%d tests)" % (f, len(tests)))
    elif f in anyway:
        print("WARNING: feature %s MISSING: %d tests run anyway (tzcnt/lzcnt then execute as bsf/bsr; that result is wanted): %s"
              % (f, len(tests), " ".join(tests)))
    else:
        print("WARNING: feature %s MISSING: %d tests will be SKIPPED: %s" % (f, len(tests), " ".join(tests)))
if kit["isa"] == "x64":
    for f in ("avx2", "avx512f", "bmi2", "lzcnt", "split_lock_detect"):
        print("info    %-8s %s" % (f, "present" if f in feats else "absent"))
PY
mkdir -p build
if [ "$kit_isa" = x64 ]; then
  cat > build/probe.s <<'P'
.globl _start
_start:
    movq $0x55, %rbx
    movq $0x1111, %rax
    tzcntq %rax, %rax      # 0 with BMI1; BSF also gives 0 for a nonzero source
    xorl %ecx, %ecx
    movq $0x77, %rdx
    tzcntq %rcx, %rdx      # zero source: 64 with BMI1, rdx unchanged (0x77) as BSF
    popcntq %rbx, %rsi
    cmpq $64, %rdx
    jne 1f
    movq $60, %rax
    xorl %edi, %edi
    syscall
1:  movq $60, %rax
    movq $3, %rdi
    syscall
P
else
  cat > build/probe.s <<'P'
.globl _start
_start:
    sub sp, sp, #16
    mov x1, #5
    str x1, [sp]
    mov x2, #2
    ldaddal x2, x3, [sp]      // FEAT_LSE
    ldapr x4, [sp]            // FEAT_LRCPC
    mov x5, #7
    casal x4, x5, [sp]
    ldar x6, [sp]
    add sp, sp, #16
    cmp x6, #7
    b.ne 1f
    mov x0, #0
    mov x8, #93
    svc #0
1:  mov x0, #3
    mov x8, #93
    svc #0
P
fi
ASFLAGS=$(python3 -c 'import json; print(" ".join(json.load(open("kit.json")).get("as_flags", [])))')
echo "assembler: $AS_CMD $ASFLAGS, linker: $LD_CMD"
if $AS_CMD $ASFLAGS -o build/probe.o build/probe.s && $LD_CMD -o build/probe build/probe.o; then
  ${RUNNER:-} ./build/probe; rc=$?
  case "$kit_isa:$rc" in
    x64:0) echo "probe: tzcnt of 0 gave 64 (BMI1 TZCNT, not BSF); popcnt ran";;
    x64:3) echo "probe: tzcnt of 0 left the destination unchanged: executes as BSF (no BMI1)";;
    x64:132) echo "probe: SIGILL (popcnt unsupported?); record anyway, the tests needing it are skipped";;
    a64:0) echo "probe: LSE ldaddal/casal, LRCPC ldapr and ldar ran with the expected values";;
    *) echo "probe: exit status $rc (132 = SIGILL: an instruction is not supported); record anyway";;
  esac
else
  echo "PREFLIGHT FAILED: the assembler/linker could not build the probe (see above)"; exit 1
fi
echo "PREFLIGHT OK"
