#!/usr/bin/env python3
"""Self-test of `litmus_tests.py`'s handling of herd's `Flag` lines.

Usage:
  Kraken/Litmus/selftest/check_flag.py

Runs `litmus_tests.py -v` on `selftest/flag/` (needs `krakenlitmus_aarch64`)
and checks its rows. Each test there is `corpus/lowering/aarch64`'s
`MP+dmb.sy+poap` with `DMB SY` spelt `DMB ISH` and the test name changed;
the oracles are herd's output on it, one line apart:

- `FlagShareability`: herd 7.58+1 (rev 9574394) with the Arm ARM M.d model,
  as printed (`Flag Shareability-argument-for-DMB-is-deprecated`): must
  match.
- `FlagInnerShareable`: herd 7.58 with its default (Arm ARM L.b/M.a) model,
  as printed (`Flag Assuming-common-inner-shareable-domain`): must match.
- `FlagUnknown`: doctored, the flag replaced by `Warning-BBM-expected` (a
  flag of herd's VMSA rules, not in `ALLOWED_FLAGS`): must be a mismatch
  whose row names the flag.

So an allowed flag is never read as a state, and any other flag is an error
for its test. Exit status is non-zero on a failed check.
"""
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
SCRIPT = HERE.parent / "litmus_tests.py"

EXPECT = {
    "FlagShareability.litmus": ("match", []),
    "FlagInnerShareable.litmus": ("match", []),
    "FlagUnknown.litmus": ("MISMATCH", ["oracle flag not in ALLOWED_FLAGS: Warning-BBM-expected"]),
}


def main():
    proc = subprocess.run([sys.executable, str(SCRIPT), "-v", str(HERE / "flag")],
                          capture_output=True, text=True)
    print(proc.stdout, end="")
    rows = {}
    for line in proc.stdout.split("\n"):
        m = re.match(r"^(\S+)\s+(\S+\.litmus)\s*(.*)$", line)
        if m:
            rows[m.group(2)] = (m.group(1), m.group(3))
    failed = 0
    for name, (status, needles) in EXPECT.items():
        got = rows.get(name)
        if got is None:
            print(f"FAIL {name}: no row")
            failed += 1
            continue
        if got[0] != status or any(n not in got[1] for n in needles):
            print(f"FAIL {name}: expected {status} with {needles}, got {got[0]} {got[1]!r}")
            failed += 1
    if "2 match, 1 mismatch, 0 unsupported, of 3" not in proc.stdout:
        print("FAIL summary line")
        failed += 1
    if proc.returncode != 1:
        print(f"FAIL exit status {proc.returncode} (expected 1: there is a mismatch)")
        failed += 1
    print("check_flag: " + ("OK" if not failed else f"{failed} check(s) failed"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
