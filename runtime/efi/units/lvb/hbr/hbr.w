-- hbr: the heap's last bytes while other CPUs hold allowances. main spawns three workers; each allocates one Int
-- cell, its CPU's first take (an allowance of up to a block, 256 KiB), and returns, so that its CPU goes idle
-- holding the allowance. main then holds 8 KiB buffers (1023 Ints, 8 (n + 1) bytes), one per frame, until the heap
-- refuses one; the unit ends in the heap abort (code 2). The bytes bumped at the refusal tell whether the idle
-- CPUs' allowances were given back first (qemu_smoke --hbr, with --smp 4). The depth bound (2^20 buffers, 8 GiB)
-- is above any HEAP_MB it runs at; reaching it returns 0.
def worker(n : U64) : Unit =
  let z = zero[Int]
  let c0 = new[Int] z
  let kv = toInt n
  let s0 = store c0 kv
  ret ()

-- hold(k): a buffer held in this frame across the deeper ones; the sum of their last elements (zero)
def hold(k : U64) : Int =
  let lim = cvt U64 1048576
  let c = fcmp eq k lim
  if c = 1 then
    let z = zero[Int]
    ret z
  else
    let b = newBuf[Int] 1023
    let one = cvt U64 1
    let k1 = fop add k one
    let r = hold(k1)
    let x = load b[1022]
    let t = r + x
    ret t

def main(u : Unit) : Int =
  let n = cvt U64 1
  let t1 = spawn worker n : U64
  let t2 = spawn worker n : U64
  let t3 = spawn worker n : U64
  let z = cvt U64 0
  tail hold(z)
