import WeakCore.S4StartLem
/-! # S4StartEntry: entry-call starts satisfy `StartCallsOK` (separate from the docstring-named lemmas)

A start whose every thread is a tail call `tail f [] a ts` with an empty stack (the entry-call shape, e.g. a start
running `main` directly) satisfies the start condition when `f` is not a `loop` function; for checked programs, when
that tail call is checked. -/

namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun

/-- **An entry-call start satisfies the start condition**: every thread is `tail f [] a ts` with an empty stack, and
`f` is not a `loop` function. -/
theorem startCallsOK_of_entry {p : Prog} {c0 : Cfg} {f : String} (hf : NoLoopFn p f)
    (h : ∀ th ∈ c0.ths, (∃ a ts, th.term = .tail f [] a ts) ∧ th.stack = []) : StartCallsOK p c0 := by
  simp only [StartCallsOK, Array.all_eq_true_iff_forall_mem]
  intro th hth
  obtain ⟨⟨a, ts, ht⟩, hs⟩ := h th hth
  simp [startThOK, startCodeOK, ht, hs, loopCallBad, loopArgBad, callBad_noLoop hf, argBad_noLoop hf]

/-- A checked tail call with no index arguments is of a declaration with no index parameters (`tailCheck`'s
`instantiate` arity check). -/
theorem idx_nil_of_check_tail {p : Prog} {cx : Cx} {f : String} {a : At} {ts : List Ty}
    (hc : check p cx (.tail f [] a ts) = .ok ()) {d : Decl} (hd : p.find? (·.name == f) = some d) : d.idx = [] := by
  rw [check_tail] at hc
  unfold tailCheck at hc
  simp only [Prog.find, hd] at hc
  obtain ⟨d', hd', hc'⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hd'
  subst hd'
  obtain ⟨r, hi, -⟩ := bind_ok hc'
  unfold instantiate at hi
  simp only [bind, Except.bind] at hi
  split at hi
  · simp at hi
  · rename_i hlen
    cases hl : d.idx with
    | nil => rfl
    | cons i is => simp [hl] at hlen

/-- A function tail-called with no index arguments by checked start code of a checked program is not a `loop`
function. `hc` is the start term's own shape. -/
theorem noLoopFn_of_check_tail {p : Prog} {f : String} (hP : checkProg p = .ok ()) {cx : Cx} {a : At} {ts : List Ty}
    (hc : check p cx (.tail f [] a ts) = .ok ()) : NoLoopFn p f := by
  intro d hd fu s ro B hk
  have hmem : d ∈ p := List.mem_of_find?_eq_some hd
  have hR : RestrictedProg p := Complete.checkProg_restricted hP ⟨d, hmem, fu, s, ro, some B, hk⟩
  exact S4Core.not_loop_of_idx_nil (checkProg_sound p hP) (S4Core.RestrictedProg.shape hR) hmem
    (idx_nil_of_check_tail hc hd) fu s ro B hk

/-- **An entry-call start of a checked program satisfies the start condition** when the entry tail call is checked. -/
theorem startCallsOK_of_entry_of_check {p : Prog} {c0 : Cfg} {f : String} (hP : checkProg p = .ok ()) {cx : Cx}
    {a : At} {ts : List Ty} (hc : check p cx (.tail f [] a ts) = .ok ())
    (h : ∀ th ∈ c0.ths, (∃ a ts, th.term = .tail f [] a ts) ∧ th.stack = []) : StartCallsOK p c0 :=
  startCallsOK_of_entry (noLoopFn_of_check_tail hP hc) h

end TermSound

#print axioms TermSound.startCallsOK_of_entry
#print axioms TermSound.idx_nil_of_check_tail
#print axioms TermSound.noLoopFn_of_check_tail
#print axioms TermSound.startCallsOK_of_entry_of_check
