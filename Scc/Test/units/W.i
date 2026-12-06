interface W
def worker(a : (Ptr pub Int * Ptr pub Int) * ThreadId) : Unit
def wait(a : Ptr pub Int * Ptr pub Int) : Int
