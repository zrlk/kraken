#!/usr/bin/env python3
"""Runs the EFI stub image with the device-memory raw unit under QEMU and checks it.

Usage: run_qemu.py QEMU_SMOKE [--wait SECONDS] [--line TEXT]

QEMU_SMOKE is the runtime tree's runtime/efi/qemu_smoke.py; its image is that
tree's .lake/efi/x64/esp.img (runtime/efi/build.sh x64 with RAW_UNIT set to
devmem_qemu and RAW_UNIT_START=virtio-net). One run on qemu_smoke's --nic
machine (one modern virtio-net function, iommu_platform=on, no network).

PASS is qemu_smoke's PASS for --nic (the stub's virtio-net, IOMMU, package,
GC table, mirror and device-memory pool lines, the CPU idle in the stub) with
one change: the unit's output, in its serial out frames, must be its line
(--line, default "devmem ok"), instead of hello1's, and it must end with an
exit frame of status 0 (qemu_smoke.UNIT, as its --unit-out and --unit-end
set it).

Policy as qemu_smoke: TCG only, inside `unshare -rn`, no host network.
"""
import importlib.util
import re
import sys


def load(path):
    spec = importlib.util.spec_from_file_location("qemu_smoke", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    qs = load(args.pop(0))
    wait = 20.0
    if "--wait" in args:
        k = args.index("--wait")
        wait = float(args[k + 1])
        del args[k:k + 2]
    line = "devmem ok"
    if "--line" in args:
        k = args.index("--line")
        line = args[k + 1]
        del args[k:k + 2]
    if args:
        sys.exit(__doc__)
    if not qs.QDIR:
        sys.exit("run_qemu: set KRAKEN_QEMU_DIR (see qemu_smoke.py)")
    # What the unit must print (its out frames, joined) and how it must end.
    qs.UNIT["out"] = re.escape(line).encode() + rb"\n"
    qs.UNIT["end"] = ("exit", 0)
    ok = qs.run("x64", wait, nic="plain", cm="on")
    print("%s: %s" % (line.split()[0], "PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
