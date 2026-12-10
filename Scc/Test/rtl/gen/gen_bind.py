#!/usr/bin/env python3
"""Rebind stand-in removal: a generation step, outside the board build (untrusted).

Usage: gen_bind.py ELAB.w OUT.w CALLS
Removes the one stand-in block STANDIN (byte-equal, else FAIL), renames exactly CALLS
`rebindU{` calls to `rebind{` (else FAIL), checks that no other line differs, and writes
OUT.w and OUT.w.diff (elab vs final, unified).  WeakCore's .u elaboration does not know the
binding start's routines (gap reported); the committed .w is the checked program.
"""
import difflib
import sys

STANDIN = """def rebindU{r, l}(a : (Ptr pub (Word[r, Mutex] * Ptr[r] (exists (\u03b1 : {share, noOwn}). Code(Ptr pub \u03b1, Unit; restricted 8 4) * Ptr pub \u03b1) * Ptr pub ThreadId * Line[l]) * Line[l]) * (exists (\u03b1 : {share, noOwn}). Code(Ptr pub \u03b1, Unit; restricted 8 4) * Ptr pub \u03b1)) : Line[l] * (exists (\u03b1 : {share, noOwn}). Code(Ptr pub \u03b1, Unit; restricted 8 4) * Ptr pub \u03b1) =
  let (mg, h) = a
  let (m, g) = mg
  let \u00ab%0\u00bb = (g, h)
  ret \u00ab%0\u00bb

"""
CALL, REAL = "rebindU{", "rebind{"


def fail(msg):
  sys.exit("gen_bind: FAIL: " + msg)


def main():
  elab_p, out_p, want = sys.argv[1], sys.argv[2], int(sys.argv[3])
  elab = open(elab_p, encoding="utf-8").read()
  if elab.count(STANDIN) != 1:
    fail("the stand-in block is not present exactly once, byte for byte")
  body = elab.replace(STANDIN, "")
  if "def rebindU" in body:
    fail("another rebindU definition remains")
  n = body.count(CALL)
  if n != want:
    fail("%d %s calls, expected %d" % (n, CALL, want))
  out = body.replace(CALL, REAL)
  # Every line of out must equal the elab line, or be that line with the call renamed.
  a, b = elab.splitlines(True), out.splitlines(True)
  sa = STANDIN.splitlines(True)
  i = elab[:elab.index(STANDIN)].count("\n")
  rest = a[:i] + a[i + len(sa):]
  if len(rest) != len(b):
    fail("line count differs outside the stand-in")
  changed = [k for k, (x, y) in enumerate(zip(rest, b)) if x != y]
  for k in changed:
    if rest[k].replace(CALL, REAL) != b[k]:
      fail("line %d differs beyond the rename" % (k + 1))
  open(out_p, "w", encoding="utf-8").write(out)
  open(out_p + ".diff", "w", encoding="utf-8").writelines(
      difflib.unified_diff(a, b, elab_p, out_p))
  print("gen_bind: stand-in removed (%d lines); %d calls renamed; %d lines changed" %
        (len(sa), n, len(changed)))


if __name__ == "__main__":
  main()
