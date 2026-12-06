-- sce: from Scc/Test/units/ring.unit
def _8RingImpl_step(x : Int) : Int =
  let «%0» = x + 1
  ret «%0»

def _4Ring_inc(x : Int) : Int =
  tail _8RingImpl_step(x)

def _4Ring_twice(x : Int) : Int =
  let y = _4Ring_inc(x)
  tail _4Ring_inc(y)

def main(u : Unit) : Int =
  let a = _4Ring_twice(40)
  ret a
