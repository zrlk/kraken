-- Accepted with a warning: a device declaration is not compiled (the hardware stands for it);
-- `main` does not reach it, and returns 0. Not certified (`scc --cert` refuses it).
device def blink(u : Unit) : Unit =
  ret ()

def main(u : Unit) : Int =
  ret 0
