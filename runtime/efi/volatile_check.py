#!/usr/bin/env python3
"""Lists every compound assignment and increment or decrement of a volatile object in the stub.

Usage: runtime/efi/volatile_check.py [ROOT]   (ROOT: the tree, default this one)
       runtime/efi/volatile_check.py --self-test [ROOT]

C++20 deprecates `v op= x`, `++v` and `--v` on a volatile object v, and some
compilers reject them under -Werror while others (clang 21, g++ 15) accept
them in silence. The stub writes device registers through volatile
pointers, so such a line builds here and fails elsewhere; the fix is an
explicit read and then a write, which makes the same accesses. This script
asks clang for each stub source's syntax tree (clang++, or $CLANG; -fsyntax-only,
nothing is built) in several sets of the build's switches, so that code under
a switch is seen too, and prints file:line for every such operator whose left
operand is a volatile lvalue. Arithmetic on a pointer to volatile (`p += n`
with p a `volatile T*`) is not one; arithmetic on a volatile pointer
(`T* volatile`) is. Exit status 0 when there is none, 1 otherwise, 2 when
clang fails on a source in every set.

clang types a prefix ++/-- and a compound assignment as an lvalue of the
operand's type, volatile included, but a postfix ++/-- as a prvalue of the
unqualified type (`'unsigned int' postfix '++'`), so for a postfix one the
type read is its operand's: the node on the next line of the dump.

--self-test scans volatile_check_cases.cc (beside this script), whose lines
marked `// hit` must be found and no other, with each set of switches as
above; exit status 0 when they match.
"""
import os
import re
import subprocess
import sys
import tempfile

# runtime_x64.h includes scc_abi.h, which build.sh generates (runtime/efi/scc_abi.py header);
# main() writes it into a temporary directory and scan() adds that directory to the include path.
SCC_ABI_INC = []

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
    "KRAKEN_TIMER_LAPIC=0",
    "KRAKEN_TIMER_SELFTEST=0",
    "KRAKEN_TIMER_LINE_US=0",
    "KRAKEN_PARK_BOUND_US=0",
    "KRAKEN_LINE_SLOTS=5",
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
    # stub/image_id.h: placeholders for build.sh's image identity.
    'KRAKEN_IMAGE_REV="00000000"',
    "KRAKEN_IMAGE_DIRTY=0",
    'KRAKEN_IMAGE_UNIT="none"',
    'KRAKEN_IMAGE_ENV="00000000"',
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
    "KRAKEN_TRAP_IST1=0",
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
    ["KRAKEN_THREAD_SELFTEST=4", "KRAKEN_THREAD_NEG=2"],
    ["KRAKEN_THREAD_SELFTEST=5", "KRAKEN_THREAD_NEG=3", "KRAKEN_TIMER_LAPIC=1"],
    ["KRAKEN_TIMER_SELFTEST=1"],
    ["KRAKEN_THREAD_SELFTEST=6"],
    ["KRAKEN_THREAD_SELFTEST=6", "KRAKEN_THREAD_NEG=4", "KRAKEN_RQ_MUTANT=2"],
    ["KRAKEN_THREAD_SELFTEST=6", "KRAKEN_THREAD_NEG=5", "KRAKEN_RQ_MUTANT=7"],
    ["KRAKEN_TIMER_SELFTEST=2", "KRAKEN_TIMER_LINE_US=1000"],
    ["KRAKEN_TIMER_SELFTEST=3", "KRAKEN_PARK_BOUND_US=20000"],
    # atomic16_selftest.cc compiles only into the ATOMIC16_SELFTEST images (it refuses otherwise).
    ["KRAKEN_ATOMIC16_SELFTEST=1", "KRAKEN_ATOMIC16_MODE=1"],
]

# A node's first location: a file and line, a line in the same file, or a
# column on the same line.
LOC = re.compile(r"<(?:line:(\d+):\d+|col:\d+|([^<>:]+\.(?:cc|h)):(\d+):\d+)")
# A node's type: its first quoted type, or the canonical one after it when
# the type is a typedef ('u32_reg':'volatile unsigned int'), then lvalue.
TYPE = r"'([^']*)'(?::'([^']*)')? lvalue"
COMPOUND = re.compile(r"CompoundAssignOperator 0x[0-9a-f]+ <[^>]*> " + TYPE + r" '([^']*=)'")
PREFIX = re.compile(r"UnaryOperator 0x[0-9a-f]+ <[^>]*> " + TYPE + r" prefix '(\+\+|--)'")
POSTFIX = re.compile(r"UnaryOperator 0x[0-9a-f]+ <[^>]*> '[^']*'(?::'[^']*')? postfix '(\+\+|--)'")
OPERAND = re.compile(r"^[ |`-]*[A-Za-z]+ 0x[0-9a-f]+ <[^>]*>[^']*" + TYPE)


def volatile_object(m):
    """Whether the type matched by TYPE (groups 1, 2) is a volatile object:
    a volatile scalar, struct or volatile pointer, not a pointer to volatile."""
    t = (m.group(2) or m.group(1)).strip()
    if "*" in t:
        return t.endswith("volatile")
    return "volatile" in t.replace("(", " ").split()


def defines(extra):
    d = dict(x.split("=", 1) for x in BASE)
    d.update(x.split("=", 1) for x in extra)
    return ["-D%s=%s" % kv for kv in d.items()]


def scan(root, path, clang):
    """file:line -> operator for every hit in the source at path."""
    name = os.path.basename(path)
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
               "-I", os.path.join(root, "third_party/gnu-efi/inc", arch)] + SCC_ABI_INC + [
               '-DKRAKEN_FONT_OFFSETS="/dev/null"', '-DKRAKEN_FONT_BITS="/dev/null"',
               '-DKRAKEN_AP_ENTRY="/dev/null"', '-DKRAKEN_RAW_UNIT="/dev/null"',
               "-Xclang", "-ast-dump", "-fno-color-diagnostics"] + defines(extra) + [path]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0:
            parsed = True
        f, line = None, None
        postfix = None  # (file, line, op) of a postfix ++/-- on the line before
        for text in r.stdout.splitlines():
            m = LOC.search(text)
            if m:
                if m.group(2):
                    f, line = m.group(2), int(m.group(3))
                elif m.group(1):
                    line = int(m.group(1))
            if postfix is not None:
                # The postfix operator's operand, its only child.
                m = OPERAND.search(text)
                if m and volatile_object(m):
                    hits[postfix[:2]] = postfix[2]
                postfix = None
            if f is None or "/runtime/efi/" not in f:
                continue
            key = (os.path.relpath(f, root), line)
            m = POSTFIX.search(text)
            if m:
                postfix = key + (m.group(1),)
                continue
            m = COMPOUND.search(text) or PREFIX.search(text)
            if m and volatile_object(m):
                hits[key] = m.group(3)
    return hits, parsed


def self_test(root, clang):
    """Scans volatile_check_cases.cc: its `// hit` lines, and no other."""
    path = os.path.join(root, "runtime/efi/volatile_check_cases.cc")
    rel = os.path.relpath(path, root)
    with open(path) as src:
        want = {i + 1 for i, text in enumerate(src.read().splitlines())
                if text.rstrip().endswith("// hit")}
    hits, parsed = scan(root, path, clang)
    got = {line for (f, line) in hits if f == rel}
    for line in sorted(want - got):
        print("%s:%d: not found" % (rel, line))
    for line in sorted(got - want):
        print("%s:%d: found, not a hit" % (rel, line))
    ok = parsed and want and got == want
    print("volatile check self-test: %d hits expected, %d found: %s"
          % (len(want), len(got), "ok" if ok else "FAILED"))
    sys.exit(0 if ok else 1)


def main():
    args = sys.argv[1:]
    test = args[:1] == ["--self-test"]
    if test:
        args = args[1:]
    root = os.path.abspath(args[0] if args else
                           os.path.join(os.path.dirname(__file__), "../.."))
    clang = os.environ.get("CLANG", "clang++")
    tmp = tempfile.TemporaryDirectory()
    r = subprocess.run([sys.executable, os.path.join(root, "runtime/efi/scc_abi.py"), "header",
                        os.path.join(tmp.name, "scc_abi.h")])
    if r.returncode != 0:
        print("volatile check: runtime/efi/scc_abi.py header failed (above)")
        sys.exit(2)
    SCC_ABI_INC.extend(["-I", tmp.name])
    if test:
        self_test(root, clang)
    stub = os.path.join(root, "runtime/efi/stub")
    hits, failed = {}, []
    for name in sorted(os.listdir(stub)):
        if not name.endswith(".cc"):
            continue
        h, parsed = scan(root, os.path.join(stub, name), clang)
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
