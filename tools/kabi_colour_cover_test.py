#!/usr/bin/env python3
"""Host test of kabi_colour_cover.py's rows past the published lists (slots 24-54).

The published compiler lists stop below these slots, so the oracle does not read their KINDS
rows yet. This test hands the oracle a mock Core.lean whose lists run to slot 54 (names in
runtime_x64.h's slot order) and checks: the real header passes; a header whose colour macro
disagrees with a row fails, naming the slot; a renamed slot fails both ways (no KINDS row,
and a KINDS row for no slot); and lists that stop at 23 still pass (the rows are inert).
Usage: kabi_colour_cover_test.py [HEADER] (default runtime/efi/stub/runtime_x64.h).
"""
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ORACLE = os.path.join(HERE, "kabi_colour_cover.py")
NAMES = (
    "alloc alloc_tcb print park unpark abort exit_thread exit_process stack_take stack_release "
    "grow thread_reserve thread_init spawn devmem_create devmem_map devmem_unmap rebind ln_try "
    "ln_new lend lend_try take_back devmap_o counter devmem_map_read dom_new dom_new_here "
    "dom_kill dom_grow dom_give dom_isdead dom_isdeadp dom_mine dom_spawn dom_build_enter "
    "dom_build_exit dom_refill_try dom_heal_barrier dom_pass_n dom_accept_vol dom_unpass "
    "dom_release dom_kdecl dom_accept_own dom_handback dom_reclaim ln_new_v take_back_v "
    "alarm_arm alarm_cancel home_core alarm_register spawn_flags alarm_rearm").split()


def core(names):
    """A Core.lean with the three lists: 0-13, 14-23, and the rest."""
    def lst(name, part, base):
        items = ", ".join('("scc_rt_%s", %d)' % (s, base + i) for i, s in enumerate(part))
        return "def %s : List (String × Nat) :=\n  [%s]\n" % (name, items)
    return lst("kabiSlots", names[:14], 0) + lst("kabiSlotsDev", names[14:24], 14) + \
        (lst("kabiSlotsDomExtra", names[24:], 24) if len(names) > 24 else "")


def run(tmp, names, header):
    c = os.path.join(tmp, "Core.lean")
    h = os.path.join(tmp, "h.h")
    open(c, "w").write(core(names))
    open(h, "w").write(header)
    p = subprocess.run([sys.executable, ORACLE, c, h], capture_output=True, text=True)
    return p.returncode, p.stdout


def main():
    hp = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "runtime", "efi", "stub", "runtime_x64.h")
    hdr = open(hp).read()
    assert len(NAMES) == 55
    fails = 0

    def case(what, names, header, rc, *want):
        nonlocal fails
        with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp:
            got_rc, out = run(tmp, names, header)
        ok = got_rc == rc and all(w in out for w in want)
        fails += not ok
        print("%s: %s" % (what, "ok" if ok else "FAILED (rc %d)\n%s" % (got_rc, out)))

    def set_macro(h, kind, n, v):
        h2, k = re.subn(r"^#define KRAKEN_KABI_%s_%d \d+" % (kind, n), "#define KRAKEN_KABI_%s_%d %d" % (kind, n, v), h,
                        count=1, flags=re.M)
        assert k == 1
        return h2

    case("p0 lists to 23 (as published): ok, the rows past 23 unread", NAMES[:24], hdr, 0, "24 slots, ok")
    case("p1 lists to 54: the real header agrees with every row", NAMES, hdr, 0, "55 slots, ok")
    case("n1 DC_43 cleared: slot 43 (dom_kdecl) fails", NAMES, set_macro(hdr, "DC", 43, 0), 1,
         "slot 43 scc_rt_dom_kdecl: KRAKEN_KABI_DC_43 is 0, the kinds give 1")
    case("n2 REFS_53 cleared: slot 53 (spawn_flags) fails", NAMES, set_macro(hdr, "REFS", 53, 0), 1,
         "slot 53 scc_rt_spawn_flags: KRAKEN_KABI_REFS_53 is 0, the kinds give 1")
    case("n3 DC_40 set: slot 40 (dom_accept_vol) fails", NAMES, set_macro(hdr, "DC", 40, 1), 1,
         "slot 40 scc_rt_dom_accept_vol: KRAKEN_KABI_DC_40 is 1, the kinds give 0")
    renamed = NAMES[:51] + ["home_core_x"] + NAMES[52:]
    case("n4 slot 51 renamed: no KINDS row, and a row for no slot", renamed, hdr, 1,
         "slot 51 scc_rt_home_core_x: no KINDS row", "KINDS rows for no slot: scc_rt_home_core")
    print("kabi_colour_cover_test: %s" % ("PASS" if fails == 0 else "%d FAILED" % fails))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
