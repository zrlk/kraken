#!/usr/bin/env python3
"""Checks a binding unit's checked program and text before it is committed (untrusted).

Usage: check_bind_unit.py UNIT.w UNIT.s
Fails unless:
  - the .w has exactly one `def wakeH(` block (restricted), whose body has exactly one `unpark` and no other
    kernel routine call (park, take_back, lend, rebind, alloc, spawn);
  - main binds it: exactly one `fnptr wakeH` and exactly one `rebind{` call in the .w, and no
    `rebindU` anywhere (the stand-in is gone);
  - the .s function wc_wakeH calls exactly one routine, scc_rt_unpark, once; it jumps only to its
    own local labels, has no indirect call or jump, and returns with ret.
Prints the md5 of both files, for the run logs. A wrong handler variant (one that unparks nobody,
or calls take_back) or a leftover stand-in stops here.
"""
import hashlib
import re
import sys


def fail(msg):
  sys.exit("check_bind_unit: FAIL: " + msg)


def block(text, name):
  m = re.search(r"^(?:\S[^\n]* )?def %s\b.*?(?=^(?:\S[^\n]* )?def |\Z)" % re.escape(name), text,
                re.M | re.S)
  return m.group(0) if m else None


def main():
  wp, sp = sys.argv[1], sys.argv[2]
  w = open(wp, encoding="utf-8").read()
  s = open(sp, encoding="utf-8").read()
  if len(re.findall(r"^(?:restricted\[[^\]]*\] )?def wakeH\b", w, re.M)) != 1:
    fail("not exactly one def wakeH in %s" % wp)
  h = block(w, "wakeH")
  if not h.startswith("restricted["):
    fail("wakeH is not restricted")
  if len(re.findall(r"\bunpark\b", h)) != 1:
    fail("wakeH does not call unpark exactly once")
  bad = re.findall(r"\b(park|takeBack|take_back|lend|lnNew|rebind|alloc|spawn)\b", h)
  if bad:
    fail("wakeH calls %s" % ", ".join(sorted(set(bad))))
  if "rebindU" in w:
    fail("the stand-in rebindU is still in %s" % wp)
  if w.count("fnptr wakeH") != 1 or len(re.findall(r"\brebind\{", w)) != 1:
    fail("main does not bind wakeH with exactly one rebind")
  m = re.search(r"^wc_wakeH:\n(.*?)^\t\.size wc_wakeH,", s, re.M | re.S)
  if not m:
    fail("no function wc_wakeH in %s" % sp)
  body = m.group(1)
  calls = re.findall(r"^\tcall\s+(\S+)", body, re.M)
  if calls != ["scc_rt_unpark"]:
    fail("wc_wakeH calls %s, not exactly [scc_rt_unpark]" % calls)
  # Every other control transfer must stay inside the function: a jump only to its own local
  # labels (.Lwc_wakeH.*), no indirect jump or call, and at least one ret.
  for j in re.findall(r"^\t(j[a-z]*)\s+(\S+)", body, re.M):
    if not j[1].startswith(".Lwc_wakeH."):
      fail("wc_wakeH jumps out of itself: %s %s" % j)
  if re.search(r"^\t(call|j[a-z]*)\s+\*", body, re.M):
    fail("wc_wakeH has an indirect call or jump")
  if not re.search(r"^\tret\b", body, re.M):
    fail("wc_wakeH has no ret")
  for p in (wp, sp):
    print("check_bind_unit: ok  %s  %s" % (hashlib.md5(open(p, "rb").read()).hexdigest(), p))


if __name__ == "__main__":
  main()
