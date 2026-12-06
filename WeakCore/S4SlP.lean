import WeakCore.S4SlO
/-! For every `callc`, whatever the code value's origin (fnptr, a start env, an argument), the typed caller's
`VarsOK` forces the block's `idx = []` (`VR` at `.code`), so it is not a `loop` function. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- **(iv)(d), all origins**: a `callc f a` step of a typed thread enters a declaration that is not `loop B`. -/
theorem callc_not_loop {p : Prog} {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {σs : List Ty} {env : Env} {f : At}
    {tf : Ty} {w : Word} {ca : WeakMem.Address} {t : Nat} {d : Decl} (hT : ProgT p) (hR : S4Core.LoopShapeOK p)
    (hE : η.prog = p)
    (hpk : cx.peek f = .ok tf) (hcd : (codeOf tf).isSome) (hV : VarsOK ρ η σs cx.vars env)
    (hev : evalAt env f = some (tf, [w])) (hw : w.val = .loc ca t) (hd : p[ca.label]? = some d) :
    ∀ fu s ro B, d.kind ≠ .restricted fu s ro (some B) := by
  cases f with
  | lit n => simp [Cx.peek, pure, Except.pure] at hpk; subst hpk; simp [codeOf] at hcd
  | unit => simp [Cx.peek, pure, Except.pure] at hpk; subst hpk; simp [codeOf] at hcd
  | var y =>
    obtain ⟨rt, ws, hl, hvr, -⟩ := hV y _ (peek_var hpk)
    simp only [evalAt] at hev
    rw [hev] at hl; cases hl
    cases tf with
    | code σ τ k =>
      obtain ⟨i', d', hws, hd', -, -, hidx, -⟩ := hvr
      simp only [List.map_cons, List.map_nil, hw, List.cons.injEq, and_true, WeakMem.Val.loc.injEq] at hws
      obtain ⟨rfl, rfl⟩ := hws
      have hd0 : p[i']? = some d := hd
      rw [hE, hd0] at hd'; cases hd'
      exact S4Core.not_loop_of_idx_nil hT hR (List.mem_of_getElem? hd0) hidx
    | _ => simp [codeOf] at hcd

end TermSound

#print axioms TermSound.callc_not_loop
