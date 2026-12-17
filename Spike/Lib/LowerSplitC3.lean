/-
**The split pass leaves a tail block as it is** (`Accepted3a`'s bound `blocksOk3`): `Spike/Lib/LowerSplitC2.lean`'s weights
with `openW3`/`armsW3`, a tail call of at most one word (`TailsLe`).

- `extCallsOk3`: `extCallsOk` admitting tail calls;
- `TailsLe`: every tail call of a closed form passes at most one word;
- `lowerC2_weight3`, `blocksOk_func3`, `splitFuncMarks_func3`;
- `tailsLe_of_walk`: `TailsLe` from the walk's tail calls.
-/
import Spike.Lib.LowerSplitC2Of
import Scc.Lower.Spec3

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerNode (lowerEnvs2 flatL IsReg)

/-- **`extCallsOk` admitting tail calls.** -/
def extCallsOk3 (isExt : String → Bool) (ext : Bool) : Expr → Bool
  | .let_ _ (.call g ..) e => (!isExt g || (ext && g == "print")) && extCallsOk3 isExt ext e
  | .let_ _ _ e => extCallsOk3 isExt ext e
  | .split _ _ _ e => extCallsOk3 isExt ext e
  | .unpack _ _ _ e => extCallsOk3 isExt ext e
  | .ifeq _ _ y n => extCallsOk3 isExt ext y && extCallsOk3 isExt ext n
  | _ => true

/-- **Every tail call of a closed form passes at most one word**: its open
block's terminator and every later block's. -/
def TailsLe (r : Res2) : Prop :=
  (∀ g ws, r.term = .tail g ws → ws.length ≤ 1) ∧ ∀ b ∈ r.blocks, ∀ g ws, b.term = .tail g ws → ws.length ≤ 1

/-- **The weights of `lowerC2`'s output with tail calls** (`lowerC2_weight`
at `openW3`/`armsW3`). -/
theorem lowerC2_weight3 (cx : Scc.Lower.Ctx) (ext : Bool) (rw : Nat) :
    ∀ (e : Expr) (env : Env) (n : Nat) (l : Label) (k : Nat) (r : Res2),
      extCallsOk3 (fun g => (cx.externs.find? (·.1 == g)).isSome) ext e = true →
      lowerC2 cx env n l k e = some r → RetsLe rw r → TailsLe r →
        instsWeight r.insts + termWeight r.term ≤ openW3 ext rw e ∧
          ∀ b ∈ r.blocks, blockWeight b ≤ armsW3 ext rw e := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro env n l k r hx hr hR hT
    cases op with
    | add a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_add_inv hr
      obtain ⟨h1, h2⟩ := ih _ _ _ _ r' (by simpa [extCallsOk3] using hx) hr' hR hT
      refine ⟨?_, by simpa [armsW3] using h2⟩
      simp only [instsWeight_cons, openW3, instWeight] at h1 ⊢
      omega
    | sub a b =>
      obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_sub_inv hr
      obtain ⟨h1, h2⟩ := ih _ _ _ _ r' (by simpa [extCallsOk3] using hx) hr' hR hT
      refine ⟨?_, by simpa [armsW3] using h2⟩
      simp only [instsWeight_cons, openW3, instWeight] at h1 ⊢
      omega
    | call g is a ts =>
      simp only [extCallsOk3, Bool.and_eq_true] at hx
      rcases lowerC2_call_inv hr with ⟨_, _, _, r', hn, -, -, -, hr', rfl⟩ |
        ⟨_, _, _, _, _, _, _, r', hs, -, -, -, hr', rfl⟩
      · obtain ⟨h1, h2⟩ := ih _ _ _ _ r' hx.2 hr' hR hT
        refine ⟨?_, by simpa [armsW3] using h2⟩
        simp only [instsWeight_cons, openW3, instWeight, List.length_singleton] at h1 ⊢
        split <;> omega
      · obtain ⟨h1, h2⟩ := ih _ _ _ _ r' hx.2 hr' hR hT
        refine ⟨?_, by simpa [armsW3] using h2⟩
        have he : (ext && g == "print") = true := by
          have := hx.1
          simp only [hs, Option.isSome_some, Bool.not_true, Bool.false_or] at this
          exact this
        simp only [instsWeight_append, instsWeight_printInsts, openW3, he, ite_true] at h1 ⊢
        omega
    | newBuf c τ =>
      obtain ⟨_, _, _, _, _, _, _, r', -, -, -, -, -, hr', rfl⟩ := lowerC2_newBuf_inv hr
      obtain ⟨h1, h2⟩ := ih _ _ _ _ r' (by simpa [extCallsOk3] using hx) hr' hR hT
      refine ⟨?_, by simpa [armsW3] using h2⟩
      simp only [instsWeight_cons, openW3, newBufCall, instWeight, List.length_cons, List.length_nil] at h1 ⊢
      omega
    | xchgAt b i v =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r', -, -, -, -, -, -, -, -, hr', rfl⟩ :=
        lowerC2_xchg_inv hr
      obtain ⟨h1, h2⟩ := ih _ _ _ _ r' (by simpa [extCallsOk3] using hx) hr' hR hT
      refine ⟨?_, by simpa [armsW3] using h2⟩
      simp only [instsWeight_cons, openW3, xchgLoad, xchgStore, instWeight] at h1 ⊢
      omega
    | _ =>
      first
      | (obtain ⟨_, _, _, _, r', -, -, hr', rfl⟩ := lowerC2_pure_inv rfl hr
         obtain ⟨h1, h2⟩ := ih _ _ _ _ r' (by simpa [extCallsOk3] using hx) hr' hR hT
         exact ⟨by simpa [openW3] using h1, by simpa [armsW3] using h2⟩)
      | simp [lowerC2, pureOp] at hr
  | split a x y e ih =>
    intro env n l k r hx hr hR hT
    obtain ⟨_, _, _, _, _, -, -, -, hr'⟩ := lowerC2_split_inv hr
    obtain ⟨h1, h2⟩ := ih _ _ _ _ r (by simpa [extCallsOk3] using hx) hr' hR hT
    exact ⟨by simpa [openW3] using h1, by simpa [armsW3] using h2⟩
  | unpack a i x e ih =>
    intro env n l k r hx hr hR hT
    obtain ⟨_, _, -, hr'⟩ := lowerC2_unpack_inv hr
    obtain ⟨h1, h2⟩ := ih _ _ _ _ r (by simpa [extCallsOk3] using hx) hr' hR hT
    exact ⟨by simpa [openW3] using h1, by simpa [armsW3] using h2⟩
  | ifeq a b yes no ihy ihn =>
    intro env n l k r hx hr hR hT
    simp only [extCallsOk3, Bool.and_eq_true] at hx
    obtain ⟨_, _, _, _, ry, rn, -, -, hy, hn, rfl⟩ := lowerC2_ifeq_inv hr
    obtain ⟨-, hRb⟩ := hR
    have hRy : RetsLe rw ry := ⟨fun ws h => hRb ⟨labName "then" n, ry.insts, ry.term⟩ (by simp) ws h,
      fun b hb ws h => hRb b (by simp [hb]) ws h⟩
    have hRn : RetsLe rw rn := ⟨fun ws h => hRb ⟨labName "else" (n + 1), rn.insts, rn.term⟩ (by simp) ws h,
      fun b hb ws h => hRb b (by simp [hb]) ws h⟩
    obtain ⟨-, hTb⟩ := hT
    have hTy : TailsLe ry := ⟨fun g ws h => hTb ⟨labName "then" n, ry.insts, ry.term⟩ (by simp) g ws h,
      fun b hb g ws h => hTb b (by simp [hb]) g ws h⟩
    have hTn : TailsLe rn := ⟨fun g ws h => hTb ⟨labName "else" (n + 1), rn.insts, rn.term⟩ (by simp) g ws h,
      fun b hb g ws h => hTb b (by simp [hb]) g ws h⟩
    obtain ⟨hy1, hy2⟩ := ihy _ _ _ _ ry hx.1 hy hRy hTy
    obtain ⟨hn1, hn2⟩ := ihn _ _ _ _ rn hx.2 hn hRn hTn
    refine ⟨by simp [instsWeight, termWeight, openW3], ?_⟩
    intro bl hbl
    simp only [List.mem_cons, List.mem_append] at hbl
    simp only [armsW3]
    rcases hbl with (rfl | hbl) | rfl | hbl
    · simp only [blockWeight]; omega
    · have := hy2 bl hbl; omega
    · simp only [blockWeight]; omega
    · have := hn2 bl hbl; omega
  | ret a =>
    intro env n l k r _ hr hR _
    obtain ⟨_, ws, -, rfl⟩ := lowerC2_ret_inv hr
    have := hR.1 ws rfl
    simp only [instsWeight, List.map_nil, List.sum_nil, termWeight, openW3, armsW3, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    omega
  | tail f is a ts =>
    intro env n l k r _ hr _ hT
    obtain ⟨-, t, ws, -, -, rfl⟩ := lowerC2_tail_inv hr
    have := hT.1 _ ws rfl
    simp only [instsWeight, List.map_nil, List.sum_nil, termWeight, openW3, armsW3, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    omega
  | _ => intro env n l k r _ hr; simp [lowerC2] at hr

theorem blocksOk_func3 (cx : Scc.Lower.Ctx) (ext : Bool) {d : Decl} {na nr : Nat} (name : Sym) (sc hp : List Reg)
    (hna : Scc.Obj.valWords d.argTy = some na) (hnr : Scc.Obj.valWords d.retTy = some nr)
    (hb : decide ((Scc.Obj.valWords d.argTy).getD 0 + openW3 ext ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤
        maxBlockLen) && decide (armsW3 ext ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤ maxBlockLen) = true)
    (hx : extCallsOk3 (fun g => (cx.externs.find? (·.1 == g)).isSome) ext d.body = true)
    {r : Res2} (hr : lowerC2 cx (env2 d na) 0 "entry" 0 d.body = some r) (hR : RetsLe nr r) (hT : TailsLe r) :
    blocksOk (func2 name (paramsR d na) sc hp r) = true := by
  obtain ⟨h1, h2⟩ := lowerC2_weight3 cx ext nr d.body (env2 d na) 0 "entry" 0 r hx hr hR hT
  simp only [hna, hnr, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [blocksOk, func2, blockWeight, paramsR_length, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨by omega, fun b hb' => ?_⟩
  have := h2 b hb'
  simp only [blockWeight] at this
  exact decide_eq_true (by omega)

/-- **`split_id` for `func2`** (tail blocks): under `blocksOk_func3`'s premises, the
split leaves the lowering of the code block and its trace unchanged. -/
theorem splitFuncMarks_func3 (cx : Scc.Lower.Ctx) (ext : Bool) {d : Decl} {na nr : Nat} (name : Sym)
    (sc hp : List Reg) (hna : Scc.Obj.valWords d.argTy = some na) (hnr : Scc.Obj.valWords d.retTy = some nr)
    (hb : decide ((Scc.Obj.valWords d.argTy).getD 0 + openW3 ext ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤
        maxBlockLen) && decide (armsW3 ext ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤ maxBlockLen) = true)
    (hx : extCallsOk3 (fun g => (cx.externs.find? (·.1 == g)).isSome) ext d.body = true)
    {r : Res2} (hr : lowerC2 cx (env2 d na) 0 "entry" 0 d.body = some r) (hR : RetsLe nr r) (hT : TailsLe r) :
    splitFuncMarks (func2 name (paramsR d na) sc hp r, marks2 d na r) =
      (func2 name (paramsR d na) sc hp r, marks2 d na r) :=
  splitFuncMarks_id (blocksOk_func3 cx ext name sc hp hna hnr hb hx hr hR hT)

/-- **`TailsLe` from the walk**: every tail call on the lowering's walk passes at most one word. -/
theorem tailsLe_of_walk (cx : Scc.Lower.Ctx) (hf : cx.frames = none) :
    ∀ (e : Expr) (env : Env) (n : Nat) (l : Label) (k : Nat) (r : Res2), lowerC2 cx env n l k e = some r →
      (∀ q ∈ lowerEnvs2 cx env n e, ∀ f is a ts, q.1 = .tail f is a ts → ∀ t ws, atomV q.2.1 a = some (t, ws) →
        ws.length ≤ 1) →
        TailsLe r := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro env n l k r hr hW
    by_cases hp : isPure op = true
    · obtain ⟨t, ws, sc, hq, r', hpo, hm, hr', rfl⟩ := lowerC2_pure_inv hp hr
      exact ih _ _ _ _ r' hr' (walk2_tail_pure hp hpo hm hW)
    cases op with
    | add a b =>
      obtain ⟨_, _, _, _, r', ha, hb, hr', rfl⟩ := lowerC2_add_inv hr
      exact ih _ _ _ _ r' hr' (walk2_tail_add ha hb hW)
    | sub a b =>
      obtain ⟨_, _, _, _, r', ha, hb, hr', rfl⟩ := lowerC2_sub_inv hr
      exact ih _ _ _ _ r' hr' (walk2_tail_sub ha hb hW)
    | call g is a ts =>
      rcases lowerC2_call_inv hr with ⟨dg, t, w, r', hx, hdg, hrt, ha, hr', rfl⟩
          | ⟨xe, dg, t, b, o, m, c, r', hx, hdg, hrt, ha, hr', rfl⟩
      · exact ih _ _ _ _ r' hr' (walk2_tail_call hf hx hdg hrt ha hW)
      · exact ih _ _ _ _ r' hr' (walk2_tail_print hx hdg hrt ha hW)
    | newBuf c τ =>
      obtain ⟨tk, kv, en, em, h, sc, hq, r', ha, hc, hh, hw, hm, hr', rfl⟩ := lowerC2_newBuf_inv hr
      exact ih _ _ _ _ r' hr' (walk2_tail_newBuf ha hc hh hw (Spike.Lib.LowerShape.lowerC2_newBuf_zero hr) hm hW)
    | xchgAt b j v =>
      obtain ⟨t, bw, rb, o, tj, iv, μ, u, nu, mu, tv, w, s1, sc, hq, r', hb, hrf, hj, he, hg, hv, hs, hm, hr', rfl⟩ :=
        lowerC2_xchg_inv hr
      exact ih _ _ _ _ r' hr' (walk2_tail_xchg hb hrf hj he (Spike.Lib.LowerShape.lowerC2_xchg_mode hr hb he) hg hv hs
        (Spike.Lib.LowerShape.lowerC2_xchg_fit hr hb hrf hj he hg hs) hm hW)
    | _ => first | exact absurd rfl hp | simp [lowerC2, pureOp] at hr
  | split a x y e ih =>
    intro env n l k r hr hW
    obtain ⟨t, ws, u, w, nu, ha, hpr, hv, hr'⟩ := lowerC2_split_inv hr
    exact ih _ _ _ _ r hr' (walk2_tail_split ha hpr hv hW)
  | unpack a i x e ih =>
    intro env n l k r hr hW
    obtain ⟨b, ws, ha, hr'⟩ := lowerC2_unpack_inv hr
    exact ih _ _ _ _ r hr' (walk2_tail_unpack ha hW)
  | ifeq a b yes no ihy ihn =>
    intro env n l k r hr hW
    obtain ⟨ta, pa, tb, pb, ry, rn, ha, hb, hy, hn, rfl⟩ := lowerC2_ifeq_inv hr
    have hRy := ihy _ _ _ _ ry hy (walk2_tail_yes ha hb hW)
    have hRn := ihn _ _ _ _ rn hn (walk2_tail_no hf ha hb hy hW)
    unfold TailsLe
    refine ⟨fun g ws h => by simp at h, ?_⟩
    intro bl hbl g ws h
    simp only [List.mem_cons, List.mem_append] at hbl
    rcases hbl with (rfl | hbl) | rfl | hbl
    · exact hRy.1 g ws h
    · exact hRy.2 bl hbl g ws h
    · exact hRn.1 g ws h
    · exact hRn.2 bl hbl g ws h
  | ret a =>
    intro env n l k r hr hW
    obtain ⟨t, ws, ha, rfl⟩ := lowerC2_ret_inv hr
    exact ⟨fun g ws' h => by simp at h, fun b hb => by simp at hb⟩
  | tail f is a ts =>
    intro env n l k r hr hW
    obtain ⟨-, t, ws, ha, -, rfl⟩ := lowerC2_tail_inv hr
    refine ⟨fun g ws' h => ?_, fun b hb => by simp at hb⟩
    simp only [Term.tail.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hW _ (Spike.Lib.LowerNode.mem_lowerEnvs2_head cx env n _) f is a ts rfl t ws ha
  | _ => intro env n l k r hr; simp [lowerC2] at hr

end Spike.Lib.LowerShape
