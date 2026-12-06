import WeakCore.RSkelBr3
import WeakCore.TermCkL

/-!
# RSkelLet — `let` steps (ordinary operations, and the frame a call returns into) keep `St`
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-- The `let` rule's continuation: if every checker step of `op` is an `OpRes` for the run-time type `rty`, the
continuation is in `St` with `x` bound at `rty`. -/
theorem st_bindRes {p : Prog} {tbl : Tbl} {σs : List Ty} {env : Env} {x : String} {op : Op} {e : Expr} {rty : Ty}
    {ws : List Word} (hS : St p tbl σs (.let_ x op e) env)
    (hres : ∀ cx cx', OpT p cx x op cx' → SkC cx σs env → KindsOK cx.ke σs → OpRes cx cx' σs x rty) :
    St p tbl σs e ((x, rty, ws) :: env) := by
  obtain ⟨cx, l, hc, hl, hSk, hK, hk, hlen⟩ := hS
  simp only [checkBinders, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
  obtain ⟨cx', hco, l', hcb, rfl⟩ := hc
  have hT := checkOp_sound p cx x op cx' hco
  have hR := hres cx cx' hT hSk hk
  have hke := (TermA4.OpT_ke_opq hT).1
  exact ⟨cx', l', hcb, fun z hz => hl z (by simp [hz]), skc_opRes hR hSk,
    kt_opRes hR hK (fun z hz => hl z (by simp [hz])), hke ▸ hk, hke ▸ hlen⟩

/-- A non-call, non-allocating `let` step: `evalOp`'s result is bound, nothing else moves. -/
theorem tstep_let_ev {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {op : Op}
    {e : Expr} (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a)
    (hna : opAllocates op = false) :
    ∀ r ∈ tstep g mem pairs th, ∃ s' t ws, (s', t, ws) ∈ evalOp g th.env th.σs (stOf mem pairs th) op ∧
      r.2.2.term = e ∧ r.2.2.env = (x, t, ws) :: th.env ∧ r.2.2.σs = th.σs := by
  intro r hr
  cases op <;> first
    | exact absurd rfl (hc _ _ _ _) | exact absurd rfl (hcc _ _) | (simp [opAllocates] at hna; done)
    | (simp only [tstep, hterm, List.mem_map] at hr
       obtain ⟨⟨s', t, ws⟩, hm, rfl⟩ := hr
       exact ⟨s', t, ws, hm, rfl, rfl, rfl⟩)

theorem st_let {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {tbl : Tbl}
    {x : String} {op : Op} {e : Expr} (hP : ProgT p) (hg : g.p = p) (ht : th.term = .let_ x op e)
    (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a) (hna : opAllocates op = false)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨s', t, ws, hm, h1, h2, h3⟩ := tstep_let_ev ht hc hcc hna r hr
  rw [h1, h2, h3]
  rw [ht] at hS
  exact st_bindRes hS fun cx cx' hT hSk hk => op_res hT hSk hk hP hg hna hm

end RSkel
