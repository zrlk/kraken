import WeakCore.S4Inv
/-! The call-site half of `Q`. `CallQ` = some call-site state (`CallD`) holds; it satisfies `QStep` under the
checker's call-site rule for every declaration. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- the call-site part of `Q`: the code runs under SOME call-site state (decl: `d.allNames`; start: `startNames`). -/
def CallQ (p : Prog) (_n : Nat) (_fn : String) (e : Expr) (env : Env) : Prop := ∃ self bs lits nam, CallD p self bs lits nam e env

/-- a declaration body starts a call-site state (the `loopCallsOK` instance, empty `lits`/`nam`). -/
theorem callD_decl {p : Prog} {d : Decl} (h : loopCallsOK p d = true) (env : Env) :
    CallD p d.name d.allNames [] [] d.body env := by
  refine ⟨by simp only [loopCallsOK, Bool.and_eq_true] at h; simpa using h.1,
    fun z => ?_, fun c v hv => by simp at hv, fun c v hv => by simp at hv⟩
  simp only [Decl.allNames, List.cons_append, List.append_assoc, List.count_cons, List.count_append]
  omega

/-- entering any declaration starts its call-site state. -/
theorem callQ_enter {p : Prog} (hp : ∀ d ∈ p, loopCallsOK p d = true) {g : G} {th th' : TTh} {f : String}
    {ts : List Ty} {a : At} {n : Nat} {fn : String} (hg : g.p = p) (hen : enter g th f ts a = some th') :
    CallQ p n fn th'.term th'.env := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hen
  obtain ⟨d, hd, ⟨_, _⟩, -, rfl⟩ := hen
  exact ⟨_, _, _, _, callD_decl (hp d (hg ▸ List.mem_of_find?_eq_some hd)) _⟩

theorem callQ_step {p : Prog} (hp : ∀ d ∈ p, loopCallsOK p d = true) : QStep p (CallQ p) where
  let_ := fun _ ht hc hcc hq r hr => by
    obtain ⟨_, _, _, _, h⟩ := hq
    obtain ⟨_, _, h'⟩ := tstep_callD_let ht hc hcc h r hr; exact ⟨_, _, _, _, h'⟩
  frame := fun hop hq t ws => by
    obtain ⟨_, _, _, _, h⟩ := hq
    rcases hop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨_, _, _, _, callD_let_gen h (fun v he => by cases he) (fun a he => by cases he) t ws⟩
  enterT := fun hg _ _ _ hen => callQ_enter hp hg hen
  enterC := fun hg _ _ _ _ hen => callQ_enter hp hg hen
  child := fun hnl hnr hnt hq r hr => by
    obtain ⟨_, _, _, _, h⟩ := hq
    obtain ⟨new, he, hc, -⟩ := tstep_child hnl hnr hnt r hr
    rw [he]; exact ⟨_, _, _, _, callD_child h hc⟩

end TermSound

#print axioms TermSound.callQ_step
