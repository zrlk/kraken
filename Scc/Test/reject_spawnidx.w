-- Rejected by WeakCore's checker: a plain spawn with index arguments (use spawnI).
def kid(a : Int) : Unit = ret ()

def par{i, j}(n : Int) : Int =
  let t = spawn kid{i, j} n : Int
  ret 0

def main(u : Unit) : Int =
  ret 0
