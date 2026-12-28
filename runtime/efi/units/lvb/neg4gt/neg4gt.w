-- The trace-region refusal: one buffer of 178956971 three-pointer elements, whose trace region
-- (24 x 178956971 = 4294967304 bytes) is 4 GiB or more; the kernel's scc_rt_alloc refuses it (the heap abort,
-- code 2, with its line). The length is computed, so the frontend's literal check does not see it.
def main(u : Unit) : Int =
  let a = 178956970
  let n = a + 1
  let b = newBuf[(Ptr pub Int * Ptr pub Int) * Ptr pub Int] n
  ret 7
