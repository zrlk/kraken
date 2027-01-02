#!/usr/bin/env bash
# The rtl_pl unit's texts from rtl_pl.w.in (README.md). Usage, from the repository root:
#   SCC=<scc-x64 named in README.md> runtime/efi/units/rtl_pl/mk.sh
#       writes rtl_pl_<v>.w for every variant below, compiles them with scc --host raw --gc lvb --start rtl8168,
#       assembles and links them (raw.ld);
#   runtime/efi/units/rtl_pl/mk.sh --check
#       relinks the committed rtl_pl_<v>.s and compares the results with the committed rtl_pl_<v>, byte
#       for byte, and regenerates rtl_pl_<v>.w from rtl_pl.w.in and compares them (no compiler needed);
#       with SCC set it also recompiles them and compares the .s texts.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
# variant: nThr warmIters coldDepth maxReplies servePolls ack rxRing quiet gc
#   ack 1: serve acknowledges IntrStatus before its scan (rtl_pi's rule); 0: never (the negative
#   control: after the first event the status stays set, so no further interrupt comes and the
#   driver, parked with the ring empty, is never woken again).
#   rxRing: the RX ring has rxRing + 1 descriptors. The QEMU texts use 15 (16 descriptors, as rtl_pi):
#   QEMU's vfio-user device (tools/rtldev on libvfio-user, MAX_DMA_REGIONS 16) cannot map the 128
#   buffer pages of a 256-descriptor ring behind the IOMMU. The board text uses 255.
#   quiet 1: serve prints no line per frame ("rx skip", "rx drop", "rx peer", "tx arp", "tx echo": each
#   such call becomes the unit value); the end lines and "count" stay. A print per frame is a serial
#   frame and screen glyphs (scc_rt_print), so a loaded run without it measures the ring, not the port.
#   gc 1: the warm threads allocate: each iteration of their round drops four new cells (warmGc, in
#   warmIn's place), so the heap's pace asks the collector for cycles while serve runs; 0: they only add.
VARIANTS="q q4 qnoack b qq bq b1kq q4g q1000g"
CONSTS_q="4 20000 60000 10001 1000000 1 15 0 0"  # a loaded run: the ARP reply + up to 10000 echo replies
CONSTS_q4="4 20000 60000 4 240 1 15 0 0"         # QEMU, qemu.py's ping (the ARP reply and three echoes)
CONSTS_qnoack="4 20000 60000 4 240 0 15 0 0"     # QEMU, the no-acknowledgement negative control
CONSTS_b="4 20000 60000 10001 1000000 1 255 0 0"  # the board: rtl_pl_q with the 256-descriptor ring (that constant only)
CONSTS_qq="4 20000 60000 10001 1000000 1 15 1 0"    # rtl_pl_q, quiet: QEMU, and the board's 16-descriptor loaded rows
CONSTS_bq="4 20000 60000 10001 1000000 1 255 1 0"   # the board, loaded rows: rtl_pl_b, quiet
CONSTS_b1kq="4 20000 60000 10001 1000000 1 1023 1 0"  # the board, the 1024-descriptor probe: rtl_pl_bq with that ring
CONSTS_q4g="4 20000 60000 4 240 1 15 0 1"      # rtl_pl_q4 with allocating warm threads: the collector cycles under serve
CONSTS_q1000g="4 20000 60000 1001 1000000 1 15 0 1"  # rtl_pl_q4g for QEMU's peer at RTL_PINGS=1000 (the ARP reply + 1000 echo replies)
gen() {
  set -- $2
  python3 - "$D/rtl_pl.w.in" "$1" "$2" "$3" "$4" "$5" "$6" "$7" "$8" "$9" << 'PY'
import sys
p, nthr, warm, cold, maxr, polls, ack, rxr, quiet, gc = sys.argv[1:]
L = open(p).read().split("\n")
def setc(name, v):
    i = L.index("def %s(u : Unit) : Int =" % name)
    assert L[i + 1].startswith("  ret ")
    L[i + 1] = "  ret " + v
for n, v in (("nThr", nthr), ("warmIters", warm), ("coldDepth", cold), ("maxReplies", maxr), ("servePolls", polls), ("rxRing", rxr)):
    setc(n, v)
if ack == "0":
    # serve's acknowledgement (the first write after "def serve{d}(", four lines in scc's text)
    # becomes is2 = is1: no write of IntrStatus.
    s0 = [j for j, l in enumerate(L) if l.startswith("def serve{d}(")]
    assert len(s0) == 1
    k = next(j for j in range(s0[0], len(L)) if L[j] == "    let is2 = mmioWriteD[d, 16, rw, rel] \u00ab%11\u00bb")
    assert L[k - 3] == "    let \u00ab%9\u00bb = cvt U16 63" and L[k - 2] == "    let \u00ab%10\u00bb = (is1, \u00ab%9\u00bb)"
    assert L[k - 1] == "    let \u00ab%11\u00bb = (dv, \u00ab%10\u00bb)"
    L[k - 3:k + 1] = ["    let is2 = is1"]
def body(name):
    s0 = [j for j, l in enumerate(L) if l.startswith("def %s{d}(" % name)]
    assert len(s0) == 1
    e = next(j for j in range(s0[0] + 1, len(L)) if L[j].startswith("def "))
    return range(s0[0], e)
if quiet == "1":
    # the per-frame lines: serve2's "rx skip" and "rx drop" (pLine after their tags) and "rx peer"
    # (kindLine), serveTx's "tx arp" / "tx echo" (kindLine); the call becomes ().
    hits = {"serve2": 0, "serveTx": 0}
    for fn, tags in (("serve2", ("31641107605518450", "31647734488397938")), ("serveTx", ())):
        for j in body(fn):
            l = L[j]
            if " = kindLine(" in l or (" = pLine(" in l and any("(%s, " % t in L[j - 1] for t in tags)):
                L[j] = l[:l.index(" = ") + 3] + "()"
                hits[fn] += 1
    assert hits == {"serve2": 3, "serveTx": 1}, hits
if gc == "1":
    # warmGc (warmIn's signature, four dropped cells per iteration) goes before coldSum, and spin's
    # warm round calls it instead of warmIn.
    i = L.index("def coldSum(n : Int) : Int =")
    L[i:i] = ["def warmGc(a : Int * Int) : Int =", "  let (i, x) = a", "  if i = 0 then", "    ret x", "  else",
              "    let z = zero[Int]", "    let g0 = new[Int] z", "    let g1 = new[Int] z", "    let g2 = new[Int] z",
              "    let g3 = new[Int] z", "    let \u00ab%0\u00bb = bits wsub i 1", "    let \u00ab%1\u00bb = (\u00ab%0\u00bb, x)",
              "    tail warmGc(\u00ab%1\u00bb)", ""]
    s0 = L.index("def spin(a : (Ptr pub Int * Int) * Int) : Int =")
    e0 = next(j for j in range(s0 + 1, len(L)) if L[j].startswith("def "))
    k = [j for j in range(s0, e0) if L[j] == "      let v = warmIn(\u00ab%1\u00bb)"]
    assert len(k) == 1, k
    L[k[0]] = "      let v = warmGc(\u00ab%1\u00bb)"
sys.stdout.write("\n".join(L))
PY
}
link() { as -o "$2.o" "$1" && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o "$2" "$2.o" && rm -f "$2.o"; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  for v in $VARIANTS; do
    c=CONSTS_$v; gen $v "${!c}" > "$T/rtl_pl_$v.w"
    cmp -s "$T/rtl_pl_$v.w" "$D/rtl_pl_$v.w" && echo "same     rtl_pl_$v.w" || { echo "differs  rtl_pl_$v.w"; bad=1; }
    link "$D/rtl_pl_$v.s" "$T/rtl_pl_$v"
    cmp -s "$T/rtl_pl_$v" "$D/rtl_pl_$v" && echo "same     rtl_pl_$v (relinked)" || { echo "differs  rtl_pl_$v (relinked; toolchain drift?)"; bad=1; }
    if [ -n "${SCC:-}" ]; then
      "$SCC" --host raw --gc lvb --start rtl8168 -o "$T/rtl_pl_$v.s" "$D/rtl_pl_$v.w"
      cmp -s "$T/rtl_pl_$v.s" "$D/rtl_pl_$v.s" && echo "same     rtl_pl_$v.s (recompiled)" || { echo "differs  rtl_pl_$v.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-x64 named in README.md}"
for v in $VARIANTS; do
  c=CONSTS_$v; gen $v "${!c}" > "$D/rtl_pl_$v.w"
  "$SCC" --host raw --gc lvb --start rtl8168 -o "$D/rtl_pl_$v.s" "$D/rtl_pl_$v.w"
  link "$D/rtl_pl_$v.s" "$D/rtl_pl_$v"
done
(cd "$D" && sha256sum $(for v in $VARIANTS; do echo rtl_pl_$v; done))
