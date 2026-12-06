-- Parks five times: the kernel's timer path unparks the main thread.

def loop(n : Int) : Int =
  if n = 5 then
    ret 0
  else
    let p = park ()
    let n1 = n + 1
    tail loop(n1)

def main(a : Ptr pub Void) : Int =
  let z = 0
  tail loop(z)
