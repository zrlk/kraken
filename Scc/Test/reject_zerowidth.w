-- Rejected: an array of zero-width elements. Its header with no elements would be below 2^8
-- and fail the header test (Scc/LAYOUT.md section 8); the lowering refuses it (Obj.header0),
-- and the front end refuses every array of non-one-word elements before that.
def main(u : Unit) : Int =
  let b = newBuf[Unit] 0
  ret 0
