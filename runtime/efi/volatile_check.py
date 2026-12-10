#!/usr/bin/env python3
"""Lists every compound assignment and increment or decrement of a volatile object in the stub.

Usage: runtime/efi/volatile_check.py [ROOT]   (ROOT: the tree, default this one)

C++20 deprecates `v op= x`, `++v` and `--v` on a volatile object v, and some
compilers reject them under -Werror while others (clang 21, g++ 15) accept
them in silence. The stub writes device registers through volatile
pointers, so such a line builds here and fails elsewhere; the fix is an
explicit read and then a write, which makes the same accesses. This script
asks clang for each stub source's syntax tree (clang++, or $CLANG; -fsyntax-only,
nothing is built) in several sets of the build's switches, so that code under
a switch is seen too, and prints file:line for every such operator whose left
operand is a volatile lvalue. Arithmetic on a pointer to volatile (`p += n`
with p a `volatile T*`) is not one. Exit status 0 when there is none, 1
otherwise, 2 when clang fails on a source in every set.
"""
import os
import re
import subprocess
import sys

# build.sh's defaults for the switches the sources test.
BASE = [
    "KRAKEN_DEVMEM_SELFTEST=0",
    "KRAKEN_DEVMEM_TIMING=0",
    "KRAKEN_IRQ_SELFTEST=0",
    "KRAKEN_IR_SELFTEST=0",
    "KRAKEN_DMAR_RMRR_PROBE=0",
    "KRAKEN_DMAR_PROBE_RESET=0",
    "KRAKEN_DMAR_ALL_UNITS=0",
    "KRAKEN_DMAR_RMRR_WRITABLE=0",
    "KRAKEN_DMAR_FORCE_REGISTER_INVAL=0",
    "KRAKEN_LINE_SELFTEST=0",
    "KRAKEN_THREAD_SELFTEST=0",
    "KRAKEN_THREAD_NEG=0",
    "KRAKEN_THREAD_COMPUTE=0",
    "KRAKEN_PARK_TEST_TICKS=0",
    "KRAKEN_RAW_UNIT_START=0",
    "KRAKEN_RTL_FUNCTION=0",
    "KRAKEN_RTL_FUNCTION_BUS=0",
    "KRAKEN_RTL_FUNCTION_DEV=0",
    "KRAKEN_RTL_FUNCTION_FN=0",
    "KRAKEN_RTL_MSIX=0",
    "KRAKEN_RTL_CHIP=0x8168",
    "KRAKEN_RAW_UNIT_LINES=0",
    "KRAKEN_LEND_MODE=0",
    "KRAKEN_GC_DUMP=0",
    "KRAKEN_RAW_UNIT_RELOAD_TEST=0",
    "KRAKEN_GC_VERIFY=0",
    "KRAKEN_GC_VERIFY_EVERY=1",
    "KRAKEN_DEVMEM_POOL_MB=4",
    "KRAKEN_HEAP_MB=64",
    "KRAKEN_BOARD_IOMMU_CHECK=0",
    "KRAKEN_BOARD_IOMMU_VENDOR=0x10ec",
    "KRAKEN_BOARD_IOMMU_DEVICE=0x8168",
    "KRAKEN_BOARD_READOUTS=1",
    "KRAKEN_BOARD_COUNTDOWN_S=60",
    "KRAKEN_BOARD_DMA_TEST=1",
    "KRAKEN_DB_SELFTEST=0",
    "KRAKEN_DB_SELFTEST_ROUNDS=1000000",
    "KRAKEN_GROW_REPORT=0",
    "KRAKEN_DMAR_AWAIT_TEST=0",
    "KRAKEN_TSC_CHECK_TEST=0",
    "KRAKEN_TSC_CHECK_SKEW=0LL",
    "KRAKEN_TSC_HOOK(x)=",
]

# Sets of switches beyond the defaults, each turning on code the others leave
# out (build.sh: one image per set would build).
EXTRA = [
    [],
    ["KRAKEN_IR_SELFTEST=2", "KRAKEN_DMAR_ALL_UNITS=1", "KRAKEN_RAW_UNIT_START=2",
     "KRAKEN_RTL_CHIP=0x8125"],
    ["KRAKEN_RTL_MSIX=1", "KRAKEN_RAW_UNIT_START=2", "KRAKEN_BOARD_IOMMU_CHECK=1",
     "KRAKEN_DEVMEM_SELFTEST=1", "KRAKEN_DEVMEM_TIMING=1", "KRAKEN_IRQ_SELFTEST=1",
     "KRAKEN_LINE_SELFTEST=1", "KRAKEN_PARK_TEST_TICKS=100", "KRAKEN_DMAR_RMRR_PROBE=1",
     "KRAKEN_RAW_UNIT_RELOAD_TEST=1", "KRAKEN_GC_DUMP=1", "KRAKEN_DB_SELFTEST=1",
     "KRAKEN_DB_SELFTEST_ROUNDS=1000", "KRAKEN_GROW_REPORT=1", "KRAKEN_FB_SELFTEST=1"],
    ["KRAKEN_IR_SELFTEST=1", "KRAKEN_GC_VERIFY=1", "KRAKEN_IRQ_SELFTEST=2",
     "KRAKEN_THREAD_SELFTEST=2", "KRAKEN_THREAD_NEG=1"],
    ["KRAKEN_THREAD_SELFTEST=1", "KRAKEN_UNPARK_SELFTEST=1"],
    ["KRAKEN_THREAD_SELFTEST=3", "KRAKEN_PARK_TEST_TICKS=5", "KRAKEN_THREAD_COMPUTE=1"],
]

# A node's first location: a file and line, a line in the same file, or a
# column on the same line.
LOC = re.compile(r"<(?:line:(\d+):\d+|col:\d+|([^<>:]+\.(?:cc|h)):(\d+):\d+)")
COMPOUND = re.compile(r"CompoundAssignOperator .*?'(volatile [^']*)' lvalue .*?'([^']*=)'")
STEP = re.compile(r"UnaryOperator .*?'(volatile [^']*)' lvalue (?:prefix|postfix) '(\+\+|--)'")


def defines(extra):
    d = dict(x.split("=", 1) for x in BASE)
    d.update(x.split("=", 1) for x in extra)
    return ["-D%s=%s" % kv for kv in d.items()]


def scan(root, name, clang):
    a64 = name.endswith("_a64.cc")
    arch = "aa64" if a64 else "x86_64"
    target = "aarch64-windows-gnu" if a64 else "x86_64-w64-windows-gnu"
    resource = subprocess.run([clang, "-print-resource-dir"], capture_output=True,
                              text=True, check=True).stdout.strip()
    hits, parsed = {}, False
    for extra in EXTRA:
        cmd = [clang, "--target=" + target, "-std=c++20", "-fsyntax-only", "-ffreestanding",
               "-fno-exceptions", "-fno-rtti", "-fshort-wchar", "-nostdinc",
               "-isystem", resource + "/include",
               "-I", os.path.join(root, "third_party/gnu-efi/inc"),
               "-I", os.path.join(root, "third_party/gnu-efi/inc", arch),
               '-DKRAKEN_FONT_OFFSETS="/dev/null"', '-DKRAKEN_FONT_BITS="/dev/null"',
               '-DKRAKEN_AP_ENTRY="/dev/null"', '-DKRAKEN_RAW_UNIT="/dev/null"',
               "-Xclang", "-ast-dump", "-fno-color-diagnostics"] + defines(extra) + [
               os.path.join(root, "runtime/efi/stub", name)]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0:
            parsed = True
        f, line = None, None
        for text in r.stdout.splitlines():
            m = LOC.search(text)
            if m:
                if m.group(2):
                    f, line = m.group(2), int(m.group(3))
                elif m.group(1):
                    line = int(m.group(1))
            if f is None or "/runtime/efi/" not in f:
                continue
            m = COMPOUND.search(text) or STEP.search(text)
            # A pointer to volatile ('volatile T *') is not itself volatile.
            if m and ("*" not in m.group(1) or m.group(1).rstrip().endswith("volatile")):
                hits[(os.path.relpath(f, root), line)] = m.group(2)
    return hits, parsed


def main():
    root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else
                           os.path.join(os.path.dirname(__file__), "../.."))
    clang = os.environ.get("CLANG", "clang++")
    stub = os.path.join(root, "runtime/efi/stub")
    hits, failed = {}, []
    for name in sorted(os.listdir(stub)):
        if not name.endswith(".cc"):
            continue
        h, parsed = scan(root, name, clang)
        hits.update(h)
        if not parsed:
            failed.append(name)
    for (f, line), op in sorted(hits.items()):
        with open(os.path.join(root, f)) as src:
            text = src.read().splitlines()[line - 1].strip()
        print("%s:%d: %s on a volatile object: %s" % (f, line, op, text))
    for name in failed:
        print("runtime/efi/stub/%s: clang failed in every set of switches" % name)
    print("volatile check: %d found%s" % (len(hits), ", %d not parsed" % len(failed) if failed else ""))
    sys.exit(1 if hits else 2 if failed else 0)


if __name__ == "__main__":
    main()
