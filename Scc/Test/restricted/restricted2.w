-- A restricted function called at the bottom of a deep plain recursion (`Scc.Lower.Restricted`):
-- `down` recurses 3000 levels, past the initial 16 KiB stack, so its prologue checks (each for its
-- own frame and, at the bottom, for the restricted `chain`'s stack as well) grow the stack; the
-- restricted `chain` itself has no check. Exit status: 30.
restricted[fuel 64, stack 8] def chain(x : Int) : Int =
  let one = 1
  let x1 = x + one
  let x2 = x1 + one
  let x3 = x2 + one
  let x4 = x3 + one
  let x5 = x4 + one
  let x6 = x5 + one
  let x7 = x6 + one
  let x8 = x7 + one
  let x9 = x8 + one
  let x10 = x9 + one
  let x11 = x10 + one
  let x12 = x11 + one
  let x13 = x12 + one
  let x14 = x13 + one
  let x15 = x14 + one
  let x16 = x15 + one
  let x17 = x16 + one
  let x18 = x17 + one
  let x19 = x18 + one
  let x20 = x19 + one
  let x21 = x20 + one
  let x22 = x21 + one
  let x23 = x22 + one
  let x24 = x23 + one
  let x25 = x24 + one
  let x26 = x25 + one
  let x27 = x26 + one
  let x28 = x27 + one
  let x29 = x28 + one
  let x30 = x29 + one
  ret x30

def down(n : U64) : Int =
  let z = cvt U64 0
  let c = fcmp eq n z
  if c = 1 then
    let y = 0
    let r = chain(y)
    ret r
  else
    let one = cvt U64 1
    let m = fop sub n one
    let r = down(m)
    ret r

def main(u : Unit) : Int =
  let n = cvt U64 3000
  let r = down(n)
  ret r
