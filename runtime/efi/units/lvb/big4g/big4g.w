-- One object of 178956970 three-word scalar elements, whose scalar region (24 x 178956970 = 4294967280 bytes)
-- is just below 4 GiB, so the kernel's scc_rt_alloc takes it; it takes 4 GiB of the heap budget, its 16-rounded
-- size. It loads the first and the last element (the last one through a byte offset above 2^31, so through
-- registers, not a disp32) and exits 0x4b1 (both are zero).
def main(u : Unit) : Int =
  let b = newBuf[(Int * Int) * Int] 178956970
  let x = load b[0]
  let (xa, xr) = x
  let (xp, xq) = xa
  let y = load b[178956969]
  let (ya, yr) = y
  let (yp, yq) = ya
  let s0 = xp + yr
  let s = s0 + 1201
  ret s
