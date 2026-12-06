-- Rejected: a compiled block calls a device declaration, which is not compiled.
device def blink(u : Unit) : Unit =
  ret ()

def main(u : Unit) : Int =
  let x = blink(u)
  ret 0
