#!/usr/bin/env python3
"""Checks the x86-64 kernel's colour tables against the routine list.

The routine table's slots come from scc (Scc/IR/Core.lean: kabiSlots,
kabiSlotsDev, kabiSlotsDomExtra), from a compiler tree that has all three
lists; a tree with fewer lists checks the slots it has. For each routine, KINDS below gives the
kind of each argument register (rdi, rsi, rdx, rcx, r8, r9):
  h  a heap reference or ThreadId the entry strips (KRAKEN_KABI_REFS_<n>)
  d  a device address that must carry no colour (KRAKEN_KABI_DC_<n>)
  .  anything else (an integer, a record word, a word stored or handed back
     with its colour)
KINDS is written from the argument comments of runtime_x64.h's slot enum
and the routines' own comments; those comments are the weaker part of this
oracle (the names and slot numbers come from the compiler's lists).

Fails (exit 1) when a slot in the compiler's lists has no KINDS row or no
REFS/DC macros, when the slots' order differs, or when a macro's mask is not
the one KINDS gives. Usage: kabi_colour_cover.py CORE_LEAN HEADER [--need N]
(--need N: fail unless the compiler's lists give at least N slots).
"""
import re
import sys

KINDS = {
    "scc_rt_alloc": "...", "scc_rt_alloc_tcb": "...", "scc_rt_print": "h.",
    "scc_rt_park": "", "scc_rt_unpark": "h", "scc_rt_abort": ".",
    "scc_rt_exit_thread": "", "scc_rt_exit_process": ".", "scc_rt_stack_take": ".",
    "scc_rt_stack_release": ".", "scc_rt_grow": ".", "scc_rt_thread_reserve": "",
    "scc_rt_thread_init": "h", "scc_rt_spawn": "h.....",
    "scc_rt_devmem_create": "d..", "scc_rt_devmem_map": "dd", "scc_rt_devmem_unmap": "dd",
    "scc_rt_rebind": "....", "scc_rt_ln_try": "d.", "scc_rt_ln_new": "d.",
    "scc_rt_lend": "dd", "scc_rt_lend_try": "d.", "scc_rt_take_back": "d.",
    "scc_rt_devmap_o": "dd",
    "scc_rt_counter": "", "scc_rt_devmem_map_read": "",
    "scc_rt_dom_new": "...", "scc_rt_dom_new_here": "..", "scc_rt_dom_kill": ".",
    "scc_rt_dom_grow": "..", "scc_rt_dom_give": "..", "scc_rt_dom_isdead": ".",
    "scc_rt_dom_isdeadp": "..", "scc_rt_dom_mine": ".", "scc_rt_dom_spawn": ".....",
    "scc_rt_dom_build_enter": "..", "scc_rt_dom_build_exit": "..",
    "scc_rt_dom_refill_try": "", "scc_rt_dom_heal_barrier": "",
    # 39-48, the pass slots, and 51-54, the alarm slots, written from each routine's code
    # (devmem_x64.cc, thread_x64.cc, dom_k10_x64.cc) rather than its comments. Lend cells (q, w)
    # are ".": a coloured one fails the routine's own pool-range test, so the routine refuses it.
    # Handles are ".": a record word, which DomRecordOfHandle strips, never a heap reference.
    # Device handles and take_back_v's token are "d", as for ln_new and
    # take_back. 49 and 50 have no routine (withdrawn; alarm_rearm, 54, replaces both), so there
    # is no argument to strip. The names follow runtime_x64.h's slot enum. Until the compiler's
    # lists reach these slots, the rows are not read (the "no slot" check waits for that too).
    "scc_rt_dom_pass_n": "...", "scc_rt_dom_accept_vol": "..", "scc_rt_dom_unpass": "..",
    "scc_rt_dom_release": ".", "scc_rt_dom_kdecl": "d..", "scc_rt_dom_accept_own": "..",
    "scc_rt_dom_handback": ".", "scc_rt_dom_reclaim": "..", "scc_rt_ln_new_v": "d.",
    "scc_rt_take_back_v": "d.", "scc_rt_alarm_arm": "", "scc_rt_alarm_cancel": "",
    "scc_rt_home_core": "", "scc_rt_alarm_register": ".", "scc_rt_spawn_flags": "h..",
    "scc_rt_alarm_rearm": ".",
}
LISTS = ("kabiSlots", "kabiSlotsDev", "kabiSlotsDomExtra")


def lean_slots(core):
    out = []
    for name in LISTS:
        m = re.search(r"^def %s : List \(String × Nat\) :=\s*\[(.*?)\]" % name, core, re.M | re.S)
        if m:
            out += [(s, int(n)) for s, n in re.findall(r'\("([a-z_0-9]+)", (\d+)\)', m.group(1))]
    return out


def mask(kinds, c):
    return sum(1 << i for i, k in enumerate(kinds) if k == c)


def main():
    args = sys.argv[1:]
    need = 1
    if "--need" in args:
        k = args.index("--need")
        need = int(args[k + 1])
        del args[k:k + 2]
    if len(args) != 2:
        sys.exit(__doc__)
    slots = lean_slots(open(args[0]).read())
    h = open(args[1]).read()
    # The first definition of each: a later one redefines it for a negative test build.
    macros = {}
    for k, n, v in re.findall(r"^#define KRAKEN_KABI_(REFS|DC)_(\d+) (\d+)\b", h, re.M):
        macros.setdefault((k, int(n)), int(v))
    bad = []
    if len(slots) < need:
        bad.append("the compiler's lists give %d slots, fewer than %d" % (len(slots), need))
    if [n for _, n in slots] != list(range(len(slots))):
        bad.append("the compiler's slots are not 0..%d in order" % (len(slots) - 1))
    for sym, n in slots:
        if sym not in KINDS:
            bad.append("slot %d %s: no KINDS row" % (n, sym))
            continue
        for k, c in (("REFS", "h"), ("DC", "d")):
            if (k, n) not in macros:
                bad.append("slot %d %s: no KRAKEN_KABI_%s_%d" % (n, sym, k, n))
            elif macros[(k, n)] != mask(KINDS[sym], c):
                bad.append("slot %d %s: KRAKEN_KABI_%s_%d is %d, the kinds give %d"
                           % (n, sym, k, n, macros[(k, n)], mask(KINDS[sym], c)))
    if len(slots) >= len(KINDS):
        extra = sorted(set(KINDS) - {s for s, _ in slots})
        if extra:
            bad.append("KINDS rows for no slot: " + " ".join(extra))
    for b in bad:
        print("kabi_colour_cover: FAIL: " + b)
    print("kabi_colour_cover: %d slots, %s" % (len(slots), "ok" if not bad else "%d failures" % len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
