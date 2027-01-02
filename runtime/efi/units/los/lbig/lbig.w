-- lbig: one large object of 10485759 Ints (80 MiB with the header: 40 pages of 2 MiB), more than L's promise at
-- HEAP_MB 64 (P = 32 pages), so scc_rt_alloc's large-object path refuses it before any charge: abort 2, cause
-- heap.l_too_big. Placed (a defect), its last element is exchanged with 9 and loaded back: exit 9.
def main(u : Unit) : Int =
  let b = newBuf[Int] 10485759
  let o = xchg b[10485758] 9
  let x = load b[10485758]
  ret x
