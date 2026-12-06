-- A device start (WeakCore's board start): `setup` on the start argument, one device
-- declaration, `main` on `(ca, d)`. Accepted by the frontend; lowered for --host raw only
-- (Scc/Test/devpage/board.sh, Scc/Test/BoardLowerTest.lean), and not certified (`scc --cert`
-- refuses a program with a device declaration).
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) : (exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) * Int =
  let z = 0
  let r = (a, z)
  ret r

def main(m : (exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) * ThreadId) : Int =
  let z = 0
  ret z
