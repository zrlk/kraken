#!/usr/bin/env python3
"""Sets the two addresses of a committed rtl_p/rtl_ps/rtl_pp/rtl_p8125 text without a compiler (untrusted).

Usage: setaddr.py IN OUT MY_IP PEER_IP

IN is board/rtl_p_x64.s, board/rtl_ps_x64.s, board/rtl_pp_x64.s or board/rtl_p8125_x64.s,
the text the compiler of its header gives for the unit with the default addresses (myIp()
10.0.2.15, peerIp() 10.0.2.2): scc --start for rtl_ps and rtl_p8125, the quality back end
at level 5 with --be-noinline wc_myIp,wc_peerIp for rtl_p and rtl_pp (myIp() and peerIp() stay functions; their entry
blocks are scc's), or board/rtl_p_tsc_x64.s or board/rtl_pp_tsc_x64.s, the same with
--be-tsc wc_rxOne (the probes are placed around the calls of wc_rxOne only, with the size
of their placeholders, so the reasoning below holds for them unchanged). OUT receives the text that compiler gives with myIp() and peerIp() set
to MY_IP and PEER_IP (dotted quads), or the script stops with a message and status 1,
writing nothing.

What changes, and why nothing else does:

* myIp() and peerIp() each compile to one function whose entry block loads the constant
  into %rax: `movq $N, %rax` when N is a sign-extended 32-bit value (N < 2^31 here), else
  `movabsq $N, %rax` (scc's printer, needsMovabs).  movq is 7 bytes (48 c7 c0 imm32),
  movabsq 10 (48 b8 imm64).  The line is found by the function's label (`wc_myIp:`,
  `wc_peerIp:`) and the shape of its entry block, never by line number.
* The text is cut into granules of 64 KiB.  The last 8 bytes of each granule hold a
  descriptor word (label `.Lgw<n>`, `.quad scc_gc_desc - .`) and the bytes between the
  last block placed in a granule and its word are zero filler (`.zero K`).  The pass
  places whole blocks greedily, in order, and a block goes to the next granule only when
  it does not fit the rest of the current one.  When a constant line grows by d bytes,
  every byte after it up to the granule's filler moves by d, so the filler of that granule
  becomes K - d: the blocks placed in the granule still fit as long as K - d >= 0, the
  first block of the next granule still does not fit (it did not fit with more room), and
  nothing after the word moves.  K - d = 0 drops the filler line (the pass writes no
  `.zero 0`).  K - d < 0 means a block moves to the next granule: that layout is not
  derived here, and the script stops (compile with SCC instead).  A line that shrinks
  (movabsq in IN) is refused too, since a block of the next granule might then fit.
* A branch whose displacement crosses a changed line could be relaxed differently by the
  assembler.  So the result is assembled with IN (as --keep-locals) and every label of the
  text is compared: a label between a changed line and its granule's filler must move by
  exactly the growth before it, every other label must not move, every descriptor word
  must sit at an offset of 64 KiB - 8 modulo 64 KiB, and the text size must be equal.
  Any difference stops the script.
"""
import os
import re
import subprocess
import sys
import tempfile

GRANULE = 65536
FUNCS = ("wc_myIp", "wc_peerIp")
MOV = re.compile(r"\t(movq|movabsq) \$(\d+), %rax")
ZERO = re.compile(r"\t\.zero (\d+)")
GW = re.compile(r"\.Lgw\d+:")
LABEL = re.compile(r"([A-Za-z_.$][A-Za-z0-9_.$]*):")


def die(msg):
    sys.exit("setaddr: " + msg)


def quad(name, v):
    f = v.split(".")
    if len(f) != 4 or not all(x.isdigit() and int(x) <= 255 for x in f):
        die("%s: not a dotted quad (four fields 0..255): %r" % (name, v))
    n = 0
    for x in f:
        n = n * 256 + int(x)
    return n


def mov_line(n):
    """scc's line for loading n (0 <= n < 2^32) into %rax, and its size."""
    if n < 2 ** 31:
        return "\tmovq $%d, %%rax" % n, 7
    return "\tmovabsq $%d, %%rax" % n, 10


def const_line(lines, fn):
    """The index of the constant line of function fn: the shape `fn:` (once, after its
    .type line), then its stack check, `.Lfn.entry:`, the move, `movq %rbp, %rsp`,
    `popq %rbp`, `.Lfn.x0:`, `ret`."""
    at = [i for i, l in enumerate(lines) if l == fn + ":"]
    if len(at) != 1:
        die("%s: %d definitions of the label (want 1)" % (fn, len(at)))
    i = at[0]
    if i == 0 or lines[i - 1] != "\t.type %s, @function" % fn:
        die("%s: no .type line before the label" % fn)
    e = ".L%s.entry:" % fn
    end = [j for j in range(i, min(i + 40, len(lines))) if lines[j] == e]
    if len(end) != 1:
        die("%s: no single %s within the function's first lines" % (fn, e))
    j = end[0] + 1
    want = ["\tmovq %rbp, %rsp", "\tpopq %rbp", ".L%s.x0:" % fn, "\tret"]
    if MOV.fullmatch(lines[j]) is None or lines[j + 1:j + 5] != want:
        die("%s: the entry block is not `mov $N, %%rax; movq %%rbp, %%rsp; popq %%rbp; "
            "ret`: %r" % (fn, lines[j:j + 5]))
    return j


def labels(path):
    """Label -> offset in .text, and the size of .text, of an object assembled from path."""
    with tempfile.TemporaryDirectory() as d:
        o = os.path.join(d, "x.o")
        r = subprocess.run(["as", "--keep-locals", "-o", o, path], capture_output=True,
                           text=True)
        if r.returncode != 0:
            die("as failed on %s: %s" % (path, r.stderr[:500]))
        nm = subprocess.run(["nm", "--defined-only", o], capture_output=True, text=True)
        sz = subprocess.run(["size", "-A", o], capture_output=True, text=True)
        if nm.returncode != 0 or sz.returncode != 0:
            die("nm or size failed: %s %s" % (nm.stderr[:300], sz.stderr[:300]))
    syms = {}
    for l in nm.stdout.splitlines():
        f = l.split()
        if len(f) == 3 and f[1] in "tT":
            syms[f[2]] = int(f[0], 16)
    text = [l.split() for l in sz.stdout.splitlines() if l.startswith(".text ")]
    if len(text) != 1:
        die("no single .text section in the object")
    return syms, int(text[0][1])


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    src, out, my_s, peer_s = sys.argv[1:]
    want = {"wc_myIp": quad("MY_IP", my_s), "wc_peerIp": quad("PEER_IP", peer_s)}
    lines = open(src).read().split("\n")
    new = list(lines)
    grow = {}  # filler line index -> growth of its granule
    moved = []  # (line index, growth) of each changed line
    for fn in FUNCS:
        j = const_line(lines, fn)
        m = MOV.fullmatch(lines[j])
        old_n = int(m.group(2))
        old_line, old_size = mov_line(old_n)
        if old_line != lines[j]:
            die("%s: %r is not scc's line for %d" % (fn, lines[j], old_n))
        line, size = mov_line(want[fn])
        d = size - old_size
        if d < 0:
            die("%s: the line would shrink (IN has movabsq); start from the committed text" % fn)
        new[j] = line
        if d == 0:
            continue
        g = next((k for k in range(j + 1, len(lines)) if GW.fullmatch(lines[k])), None)
        if g is None:
            die("%s: no descriptor word after the constant" % fn)
        if ZERO.fullmatch(lines[g - 1]) is None:
            die("%s: no filler before %s: the granule is full" % (fn, lines[g][:-1]))
        grow[g - 1] = grow.get(g - 1, 0) + d
        moved.append((j, d))
    for z, d in sorted(grow.items(), reverse=True):
        k = int(ZERO.fullmatch(lines[z]).group(1)) - d
        if k < 0:
            die("the filler before %s is %s bytes, the growth %d: a block would move to the "
                "next granule; compile with SCC" % (lines[z + 1][:-1], lines[z][7:], d))
        if k == 0:
            del new[z]
        else:
            new[z] = "\t.zero %d" % k
    fillers = sorted(grow)
    with tempfile.TemporaryDirectory() as d:
        tmp = os.path.join(d, "new.s")
        open(tmp, "w").write("\n".join(new))
        if moved:
            a, asz = labels(src)
            b, bsz = labels(tmp)
            if asz != bsz:
                die("the text size changed (%d -> %d)" % (asz, bsz))
            if asz % GRANULE:
                die("the text does not end on a granule boundary (%d)" % asz)
            pos = {}
            for i, l in enumerate(lines):
                m = LABEL.fullmatch(l)
                if m:
                    pos[m.group(1)] = i
            for s, v in a.items():
                if s not in b:
                    die("label %s is gone" % s)
                i = pos.get(s)
                if i is None:
                    exp = 0
                else:
                    z = next((f for f in fillers if f >= i), None)
                    exp = sum(dd for (j, dd) in moved
                              if j < i and z is not None and
                              next(f for f in fillers if f > j) == z)
                if b[s] - v != exp:
                    die("label %s moved by %d, not %d (an instruction changed its size)"
                        % (s, b[s] - v, exp))
                if s.startswith(".Lgw") and b[s] % GRANULE != GRANULE - 8:
                    die("descriptor word %s at %d, not at granule - 8" % (s, b[s]))
            if set(b) - set(a):
                die("new labels: %s" % sorted(set(b) - set(a))[:5])
        data = open(tmp).read()
    open(out, "w").write(data)


if __name__ == "__main__":
    main()
