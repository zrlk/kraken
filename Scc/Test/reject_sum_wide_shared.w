-- Rejected: a wide sum inline in a shared cell.  `Int + Unit` is one 16-byte single-copy-atomic
-- unit (WeakCore's `TermRun.accs`); the lowering has no 16-byte access yet, so a racing reader
-- could pair the tag of one write with the payload of another.
def main(u : Unit) : Int =
  let z = zero[Int]
  let k = z + 3
  let a = inl[Unit] k
  let c = new[Int + Unit] a
  let p = publish c
  ret 0
