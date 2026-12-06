import WeakCore.S4Call
/-! The start condition gives `CallQ` at every start thread and `FrQ (CallQ p) 0` on its stack. The start
condition's definitions (`startNames`, `startSelf`, `startCodeOK`, `startThOK`, `StartCallsOK`). -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- The names a start thread's piece of code `e` counts as bound, for the call-site rule's "bound exactly once" test:
the names `vs` bound around it (the thread's environment; for a frame, also the name it binds on return), the checker's
own index names, and the binders and index binders of `e` (as `Decl.allNames` does for a declaration). -/
def startNames (vs : List String) (e : Expr) : List String :=
  vs ++ checkerIdxNames ++ e.binders ++ e.idxBinders

/-- The `self` name for start code: longer than every declaration name of `p`, so no tail call counts as a self tail. -/
def startSelf (p : Prog) : String := String.join (p.map (·.name)) ++ "#"

/-- The call-site rule (`loopCallBad`) on one piece of start code `e`, with the names `vs` bound around it. -/
def startCodeOK (p : Prog) (vs : List String) (e : Expr) : Bool :=
  (loopCallBad p (startSelf p) (startNames vs e) [] [] e).isNone &&
    (loopArgBad p (startSelf p) (startNames vs e) [] [] e).isNone

/-- The call-site rule on a start thread: its term, and the body of every frame on its stack. -/
def startThOK (p : Prog) (th : TTh) : Bool :=
  startCodeOK p (th.env.map (·.1)) th.term &&
    th.stack.all fun fr => startCodeOK p (fr.x :: fr.env.map (·.1)) fr.body

/-- **The start condition for restricted functions.** Every thread of the start configuration `c0` obeys the checker's
call-site rule for batch loops (`loopCallBad`, which `loopCallsOK` applies to every declaration body) in its own term and
in the body of every frame on its stack: each `call`, and each tail call, of a function declared `loop B` gives its loop
index as a name bound in that code by `nameI` of a literal of at most `B` (directly, or through `let c = v`), bound
exactly once. A start thread's code is not a declaration body, so the checker does not see it; this condition takes the
place of that check. "Bound exactly once" counts the thread's environment names (for a frame, also the name it binds on
return), the checker's own index names, and the code's binders and index binders (`startNames`). No tail call counts as
a self tail (`startSelf`). Each frame body is checked on its own, so a frame whose loop index was bound before the frame
is refused (conservative; the shipped starts have empty stacks). Decidable. The shipped starts satisfy it when `main`
and `setup` are not `loop` functions (`startCallsOK_startW`, `startCallsOK_startD`, `startCallsOK_startDI`); for
checked programs that rests on `noLoopFn_of_checked`. A start whose threads each tail-call the same function, which
is not a `loop` function, with no index arguments and an empty stack, satisfies it too (`startCallsOK_of_entry`; for
checked programs `startCallsOK_of_entry_of_check`). -/
def StartCallsOK (p : Prog) (c0 : Cfg) : Prop := c0.ths.all (startThOK p) = true

/-- start code obeying the call-site rule runs under a call-site state, for ANY env. -/
theorem callD_start {p : Prog} {vs : List String} {e : Expr} (h : startCodeOK p vs e = true) (env : Env) :
    CallD p (startSelf p) (startNames vs e) [] [] e env := by
  refine ⟨by simp only [startCodeOK, Bool.and_eq_true] at h; simpa using h.1,
    fun z => ?_, fun c v hv => by simp at hv, fun c v hv => by simp at hv⟩
  simp only [startNames, List.append_assoc, List.count_append]
  omega

/-- **(iv)(b)**: a thread passing `startThOK` satisfies the ghost part of `ThInvSX (CallQ p)` (any frame names). -/
theorem startThOK_callQ {p : Prog} {th : TTh} (h : startThOK p th = true) (fn : String) :
    FrQ (CallQ p) (th.stack.map (fn, ·)) ∧ CallQ p th.stack.length fn th.term th.env := by
  simp only [startThOK, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun pre f rest he t ws => ⟨_, _, _, _, callD_start (h.2 f.2 ?_) _⟩, ⟨_, _, _, _, callD_start h.1 _⟩⟩
  have hm : f ∈ th.stack.map (fn, ·) := by simp [he]
  obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hm; exact hfr

/-- every thread of a start configuration with `StartCallsOK`. -/
theorem startCallsOK_callQ {p : Prog} {c0 : Cfg} (h : StartCallsOK p c0) (fn : String) :
    ∀ th ∈ c0.ths, FrQ (CallQ p) (th.stack.map (fn, ·)) ∧ CallQ p th.stack.length fn th.term th.env := fun th hth => by
  simp only [StartCallsOK, Array.all_eq_true_iff_forall_mem] at h; exact startThOK_callQ (h th hth) fn

end TermSound

#print axioms TermSound.startCallsOK_callQ
