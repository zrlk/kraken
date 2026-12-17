/-
**The closed form of a tail block exists** (`Accepted3a`):
`lowerC2_isSome` for `body3`, the tail call's arm included.

- `let_step3`: `let_step` at `body3`;
- `tailQ`: a tail call's operand layout against its callee's parameter
  layout (`tailsOk3`'s check at one point);
- `lowerC2_isSome3`: where `lowerExpr` succeeds on a `body3` body with the
  walk's layout, call and tail checks, `lowerC2` has a closed form.
-/
import Spike.Lib.LowerShapeC2Some
import Scc.Lower.Spec3

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower (B BState Env LitV shapeOf simpleTy litAt opLit litWalk2 lowerOp evalAt evalOne lookupV one
  needSome words prodOf Cx2 body2 unbuf elem2 retShape litWalks2 wordLit imms2Of immsCoherent2 layoutOk2
  params2 callBlock)
open Scc.Lower (Cx3 body3)

theorem let_step3 {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p) {cx2 : Cx3} {cs bufs : List (String × Nat)}
    {scope : List String} {x : String} {op : Op} {e : Expr} {env : Env} {lits : List (String × LitV)}
    (hb : body3 cx2 cs bufs scope (.let_ x op e) = true) (hR : Rel env lits scope) (hB : BufInv env bufs)
    (hL : layQ (.let_ x op e, lits) = true) :
    ∃ cs' bufs', body3 cx2 cs' bufs' (x :: scope) e = true ∧
      Post (lowerOp cx env x op) (OpQ p lits env bufs' x op) := by
  cases op <;> try (simp [body3] at hb; done)
  case atom a =>
    simp only [body3, Bool.and_eq_true] at hb
    exact ⟨_, _, hb.2, Post.mono (post_evalAt hR (atom1_var hb.1)) fun r hr => ⟨hr, hB.cons x _ _⟩⟩
  case nameI a =>
    simp only [body3, Bool.and_eq_true] at hb
    exact ⟨_, _, hb.2, Post.mono (post_evalAt hR (atom1_var hb.1)) fun r hr => ⟨hr, hB.cons x _ _⟩⟩
  case add a b =>
    simp only [body3, Bool.and_eq_true] at hb
    exact ⟨_, _, hb.2, Post.mono (post_add cx env x a b) fun r ⟨d, hd⟩ => by
      subst hd; exact ⟨inv_reg d, hB.cons x _ _⟩⟩
  case sub a b =>
    simp only [body3, Bool.and_eq_true] at hb
    exact ⟨_, _, hb.2, Post.mono (post_sub cx env x a b) fun r ⟨d, hd⟩ => by
      subst hd; exact ⟨inv_reg d, hB.cons x _ _⟩⟩
  case pair a b =>
    simp only [body3, Bool.and_eq_true] at hb
    refine ⟨_, _, hb.2, ?_⟩
    simp only [lowerOp]
    refine Post.bind (post_evalAt hR (atom1_var hb.1.1)) fun r1 h1 => ?_
    refine Post.bind (post_evalAt hR (atom1_var hb.1.2)) fun r2 h2 => ?_
    refine Post.pure ⟨⟨?_, h1.2.append h2.2⟩, hB.cons x _ _⟩
    simp only [opLit, Compat, h1.1, h2.1, Bool.and_self]
  case pack a i τ =>
    simp only [body3, Bool.and_eq_true] at hb
    simp only [layQ, Bool.and_eq_true, beq_iff_eq] at hL
    refine ⟨_, _, hb.2, ?_⟩
    simp only [lowerOp]
    refine Post.bind (post_evalAt hR (atom1_var hb.1)) fun r h => Post.pure ⟨⟨?_, h.2⟩, hB.cons x _ _⟩
    show Compat τ (litAt lits a) = true
    rw [← compat_erase, hL.1.1]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hL.2
    exact compat_shapeOf τ 0 0 hL.1.2 (slots_of_valWords hk)
  case asLanes sg w a =>
    simp only [body3, Bool.and_eq_true] at hb
    refine ⟨_, _, hb.2, ?_⟩
    simp only [layQ] at hL
    split at hL
    · rename_i o hla
      simp only [lowerOp]
      refine Post.bind (post_evalOne hR (atom1_var hb.1) _) fun w' hw => Post.pure ⟨⟨rfl, ?_⟩, hB.cons x _ _⟩
      show AgreeW [w'] (flatL (.leaf (litAt lits a).one))
      rw [hla] at hw ⊢
      exact hw
    · cases hL
  case call g is a ts =>
    simp only [body3, Bool.and_eq_true] at hb
    -- the callee is not `rebind` (`callee1`), nor is `print`
    have hgr : g ≠ "rebind" := by
      have h1 := hb.1.1
      intro h
      subst h
      simp [Scc.Lower.callee2, Scc.Lower.callee1] at h1
    refine ⟨_, _, hb.2, ?_⟩
    simp only [lowerOp]
    split
    case h_2 =>
      rw [if_neg (by simpa using hgr)]
      exact Post.throw
    rename_i d hd
    refine Post.bind' fun r => ?_
    refine Post.bind (post_words _) fun k hk => Post.bind (post_callBlock cx g _ k) fun rs hrs =>
      Post.pure ⟨?_, hB.cons x _ _⟩
    rw [hcx.prog] at hd
    have hm := List.mem_of_find?_eq_some hd
    have hn : d.name = g := by simpa using List.find?_some hd
    show Inv d.retTy rs (retShape p g)
    simp only [retShape, hd]
    rcases hrs with ⟨rfl, hx⟩ | ⟨hl, hr⟩
    · rw [hcx.ext d hm (hn ▸ hx)]; exact ⟨rfl, trivial⟩
    · have hc := compat_shapeOf d.retTy 0 0 (hcx.ret d hm) (slots_of_valWords hk)
      refine ⟨hc, agreeW_regs hr ?_⟩
      have := valWords_compat hc
      rw [hk] at this
      rw [hl]; exact Option.some.inj this
  case newBuf n τ =>
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, _⟩, hτ⟩, hm⟩ := hb
    split at hm
    · rename_i k _
      simp only [Bool.and_eq_true] at hm
      exact ⟨_, _, hm.2, Post.mono (post_newBuf cx env x n τ hτ) fun r ⟨q, hq⟩ => by
        subst hq
        exact ⟨⟨by simp [Compat, opLit, bufTy, elem2_notMixed hτ], by simp [AgreeW, flatL, opLit]⟩,
          hB.new x hτ _ k⟩⟩
    · cases hm
  case xchgAt b i v =>
    rcases b with b | b | _ <;> rcases i with i | i | _ <;> try (simp [body3] at hb; done)
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, hk⟩, _⟩, hb⟩ := hb
    split at hk
    · rename_i k hbk
      obtain ⟨e0, τ, he0, ht0, hτ⟩ := hB b k hbk
      refine ⟨_, _, hb, Post.mono (post_xchgAt cx x b i v he0 ht0 hτ) fun r ⟨h1, h2, h3⟩ => ⟨⟨?_, ?_⟩, hB.cons x _ _⟩⟩
      · show Compat r.1 (.leaf none) = true
        rw [h1]; cases τ <;> simp [elem2] at hτ <;> rfl
      · exact agreeW_regs h3 (by rw [h2]; rfl)
    · cases hk

end Spike.Lib.LowerNode

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerNode (Post Post.bind Post.bind' Post.pure Post.throw Post.mono Post.and post_needSome post_words
  post_lookupV post_one post_cellAddrs post_loadAt IsReg flatL Compat AgreeW AgreeW.length AgreeW.take_drop
  compat_prodOf valWords_compat Rel RelE BufInv bufTy find?_cons_name lookup_cons_name lookup_unbuf
  post_evalAt atom1_var let_step3 layQ CxOK OpQ bind_ok_inv)

/-- A tail call's operand layout against its callee's parameter layout
(`tailsOk3`'s layout check at one point). -/
def tailQ (p : Prog) (q : Expr × List (String × LitV)) : Bool :=
  match q.1 with
  | .tail g _ a _ => (litAt q.2 a).erase == argShape p g
  | _ => true

theorem lowerC2_isSome3 {cx : Scc.Lower.Ctx} (hf : cx.frames = none) {p : Prog} (hcx : CxOK cx p) {cx2 : Cx3}
    (hU : ∀ g, callee2 cx2.toCx2 g = true → cx.externs.find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.retTy = .int ∧ dg.argTy = .int)
    (hP : cx2.ext = true → cx2.earlier.contains "print" = true → cx2.alloc = false ∧
      (cx.externs.find? (·.1 == "print")).isSome = true ∧
      ∃ dp, p.find? (·.name == "print") = some dp ∧ dp.retTy = .unit ∧ dp.argTy = Scc.Frontend.ownSliceTy)
    (hTl : ∀ g, cx2.tails.contains g = true → cx.externs.find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.argTy = .int) :
    ∀ (e : Expr) (cs bufs : List (String × Nat)) (scope : List String) (env : Env)
      (lits : List (String × LitV)) (s s' : BState),
      body3 cx2 cs bufs scope e = true → Rel env lits scope → BufInv env bufs → BufW env bufs → CsW env cs →
      (cx2.alloc = false → LocR env lits) → (∀ q ∈ litWalk2 p lits e, layQ q = true ∧ callQ p q = true ∧ tailQ p q = true) →
      s.cur.isSome = true → lowerExpr cx env e s = .ok ((), s') →
      ∀ l k, (lowerC2 cx env s.next l k e).isSome = true := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    obtain ⟨⟨l0, is0⟩, hc⟩ := Option.isSome_iff_exists.1 hcur
    have hW0 := hW _ (by rw [litWalk2]; exact List.mem_cons_self ..)
    have hWt : ∀ q ∈ litWalk2 p ((x, opLit p lits op) :: lits) e, layQ q = true ∧ callQ p q = true ∧ tailQ p q = true :=
      fun q hq => hW q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)
    obtain ⟨_, _, -, hpost⟩ := let_step3 hcx hb hR hB hW0.1
    have hc1 : ({ s with here := some (env, Expr.let_ x op e) } : BState).cur = some (l0, is0) := hc
    cases op with
    | add a b =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      obtain ⟨ta, pa, tb, qb, ha, hb'⟩ := post_add2 cx env x a b _ _ _ h1
      have hf1 := lowerOp_add cx env x ha hb' hc1
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1, bind_ok (markWords_scalar1 rfl _)] at h
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
        (fun h0 => (hLoc h0).cons (locW_of_regs (by simp [IsReg]) hQ.1.2)) hWt (by simp [hc]) h l (k + 1)
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      simp [lowerC2, ha, hb', hr']
    | sub a b =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      obtain ⟨ta, pa, tb, qb, ha, hb'⟩ := post_sub2 cx env x a b _ _ _ h1
      have hf1 := lowerOp_sub cx env x ha hb' hc1
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1, bind_ok (markWords_scalar1 rfl _)] at h
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
        (fun h0 => (hLoc h0).cons (locW_of_regs (by simp [IsReg]) hQ.1.2)) hWt (by simp [hc]) h l (k + 1)
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      simp [lowerC2, ha, hb', hr']
    | call g is' a ts =>
      simp only [body3, Bool.and_eq_true] at hb
      obtain ⟨⟨hsel, ha1⟩, hbe⟩ := hb
      have hcq : (litAt lits a).erase = argShape p g := by simpa [callQ] using hW0.2.1
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      obtain ⟨⟨t, ws⟩, hav, hInv⟩ := post_call_arg cx env x g is' a ts
        (Post.and (post_evalAtV env a) (post_evalAt hR (atom1_var ha1))) _ _ _ h1
      split at hsel
      · rename_i hpr
        simp only [Bool.and_eq_true] at hsel
        simp only [Bool.and_eq_true, beq_iff_eq] at hpr
        obtain ⟨hext, rfl⟩ := hpr
        obtain ⟨halloc, hxs, dp, hdp, hrt, hat⟩ := hP hext hsel.1.1
        obtain ⟨xe, hx⟩ := Option.isSome_iff_exists.1 hxs
        have hdp' : cx.prog.find? (·.name == "print") = some dp := by rw [hcx.prog]; exact hdp
        have hsh : (litAt lits a).erase = shapeOf Scc.Frontend.ownSliceTy := by
          rw [hcq, ← hat]; simp [argShape, hdp]
        obtain ⟨b, o, m, c, rfl⟩ := slice_words hsh hInv.2 (locW_atom hR (hLoc halloc) (atom1_var ha1) hav)
        have hf1 := lowerOp_print cx env x "print" is' ts hx hdp' hrt hav hc1 rfl
        rw [hf1] at h1; cases h1
        rw [bind_ok hf1] at h
        simp only [hx, Option.isNone_some, Bool.false_eq_true, ite_false] at h
        have hmw : ∀ s : BState, markWords .unit [] s = .ok ((), s) := fun _ => rfl
        rw [bind_ok (hmw _)] at h
        have hI := ih _ _ _ _ _ _ _ hbe (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
          (fun h0 => (hLoc h0).cons (locW_of_regs (by simp) hQ.1.2)) hWt (by simp [hc]) h l (k + 5)
        dsimp only at hI
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
        simp [lowerC2, hx, hdp', hrt, hav, hr']
      · simp only [Bool.and_eq_true] at hsel
        obtain ⟨hx, dg, hdg, hrt, hat⟩ := hU g hsel.1.1
        have hdg' : cx.prog.find? (·.name == g) = some dg := by rw [hcx.prog]; exact hdg
        have hsh : (litAt lits a).erase = .leaf none := by rw [hcq]; simp [argShape, hdg, hat, shapeOf]
        obtain ⟨w, rfl⟩ := one_word hsh hInv.2
        have hf1 := lowerOp_call (is' := is') (ts := ts) env x g hdg' hrt hav (callBlock_none g w hf hx hc1 rfl)
        rw [hf1] at h1; cases h1
        rw [bind_ok hf1] at h
        simp only [hx, Option.isNone_none, ite_true] at h
        rw [get_bind] at h
        simp only [markOp_back] at h
        rw [bind_ok (markAt_eq _ _ _), bind_ok (markWords_scalar1 rfl _)] at h
        have hI := ih _ _ _ _ _ _ _ hbe (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
          (fun h0 => (hLoc h0).cons (locW_of_regs (by simp [IsReg]) hQ.1.2)) hWt (by simp [hc]) h l (k + 1)
        dsimp only at hI
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
        simp [lowerC2, hx, hdg', hrt, hav, hr']
    | newBuf c τ =>
      simp only [body3, Bool.and_eq_true] at hb
      obtain ⟨⟨⟨halloc, -⟩, hτ⟩, hm⟩ := hb
      split at hm
      · rename_i kk hkk
        simp only [Bool.and_eq_true] at hm
        rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
        obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
        have hQ := hpost _ _ _ h1
        obtain ⟨tk, w, en, em, hh, hcv, hcn, hhh, hw, hz⟩ := post_newBuf2 cx env x c τ _ _ _ h1
        obtain ⟨kv, hkv⟩ := atomV_const hCs hkk hcv
        simp only [List.cons.injEq, and_true] at hkv
        subst hkv
        have hf1 := lowerOp_newBuf cx env x hcv hcn hhh hw hz (elem2_notMixed hτ) hc1 rfl
        rw [hf1] at h1; cases h1
        rw [bind_ok hf1] at h
        obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
        obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
        rw [bind_ok (markWords_eq hmr _)] at h
        have hI := ih _ _ _ _ _ _ _ hm.2 (hR.cons hQ.1) (hB.new x hτ _ kk) (hBW.new x _ _ (of_decide_eq_true hm.1.2)) (hCs.cons x _ _)
          (fun h0 => by rw [halloc] at h0; cases h0) hWt (by simp [hc]) h l (k + 1)
        dsimp only at hI
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
        simp [lowerC2, hz, hcv, hcn, hhh, hw, hmr, hr']
      · cases hm
    | xchgAt b i v =>
      rcases b with b | b | _ <;> rcases i with i | i | _ <;> try (simp [body3] at hb; done)
      simp only [body3, Bool.and_eq_true] at hb
      obtain ⟨⟨⟨-, hk⟩, -⟩, hbc⟩ := hb
      split at hk
      · rename_i kk hbk
        obtain ⟨e0, τ, he0, ht0, hτ⟩ := hB b kk hbk
        obtain ⟨hk28, e1, q, he1, hw1⟩ := hBW b kk hbk
        rw [he0] at he1; cases he1
        rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
        obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
        have hQ := hpost _ _ _ h1
        obtain ⟨t, bw, tj, j, μ, u, r, sl, tv, vs, hbv, hiv, hbe, hr, hsl, hvv, hlen⟩ :=
          post_xchg2 cx env x _ _ v _ _ _ h1
        obtain ⟨b0, hb0, hbt⟩ := atomV_var hbv
        rw [he0] at hb0; cases hb0
        simp only [Prod.mk.injEq] at hbt
        obtain ⟨rfl, rfl⟩ := hbt
        rw [ht0] at hbe
        simp only [bufTy, bufElem, Option.some.injEq, Prod.mk.injEq] at hbe
        obtain ⟨rfl, rfl⟩ := hbe
        have hj := atomV_lit hiv
        simp only [Prod.mk.injEq, List.cons.injEq, and_true] at hj
        obtain ⟨rfl, rfl⟩ := hj
        have hs1 : sl = [(false, 0)] := by
          cases τ <;> simp [elem2] at hτ <;> simp [Scc.Obj.slots] at hsl <;> first | exact hsl.symm | exact hsl
        subst hs1
        obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
          rcases vs with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hlen
          exact ⟨w, rfl⟩
        obtain ⟨nu, mu⟩ := r
        have hbe' : bufElem e0.2.1 = some (.own, τ) := by rw [ht0]; rfl
        have hrf : refO e0.2.2 = some (.reg q, .imm (UInt64.ofNat 0)) := by rw [hw1]; rfl
        have hfit : disp32 (slotAddr cx.obj q (UInt64.ofNat 0 + UInt64.ofNat i * UInt64.ofNat (Scc.Obj.stride nu mu))
            (false, 0)).disp = true :=
          slotAddr_fit2 cx.obj q (i := i) hsl hr (by simp only [decide_eq_true_eq] at hk; omega)
        have hf1 := lowerOp_xchg cx env x hbv hrf hiv hbe' (by decide) hr hvv hsl hfit hc1
        rw [hf1] at h1; cases h1
        rw [bind_ok hf1] at h
        obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
        obtain ⟨sc, hq', hmr⟩ := post_markWords _ _ _ _ _ hmw
        rw [bind_ok (markWords_eq hmr _)] at h
        have hI := ih _ _ _ _ _ _ _ hbc (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
          (fun h0 => (hLoc h0).cons (locW_of_regs (by simp [IsReg]) hQ.1.2)) hWt (by simp [hc]) h l (k + 2)
        dsimp only at hI
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
        -- stepwise: a plain `simp` with the `disp32` test in the goal runs out of memory
        simp only [lowerC2, hbv, hrf, hiv, hbe', hr, hvv, hsl]
        dsimp only [bind, Option.bind, imm]
        simp only [hrf, hbe', hr, hsl, hfit, hmr, hr', Bool.not_true, Bool.false_eq_true, ite_false]
        rfl
      · cases hk
    | atom a =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      have hv : atomV env a = some (t0, ws0) := post_pureOp cx env x (op := .atom a) rfl _ _ _ h1
      have hf1 := lowerOp_pure cx env x (op := .atom a) rfl hv { s with here := some (env, .let_ x (.atom a) e) }
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1] at h
      obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
      obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
      rw [bind_ok (markWords_eq hmr _)] at h
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _)
        (hCs.bind x _ fun _ hk => atomV_const hCs hk hv)
        (fun h0 => (hLoc h0).cons (locW_atom hR (hLoc h0) (atom1_var hb.1) hv)) hWt (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      rw [lowerC2_let_pure rfl]
      simp [pureOp, hv, hmr, hr']
    | nameI a =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      have hv : atomV env a = some (t0, ws0) := post_pureOp cx env x (op := .nameI a) rfl _ _ _ h1
      have hf1 := lowerOp_pure cx env x (op := .nameI a) rfl hv { s with here := some (env, .let_ x (.nameI a) e) }
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1] at h
      obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
      obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
      rw [bind_ok (markWords_eq hmr _)] at h
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _)
        (hCs.bind x _ fun _ hk => atomV_const hCs hk hv)
        (fun h0 => (hLoc h0).cons (locW_atom hR (hLoc h0) (atom1_var hb.1) hv)) hWt (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      rw [lowerC2_let_pure rfl]
      simp [pureOp, hv, hmr, hr']
    | pack a i' τ =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      have hv := post_pureOp cx env x (op := .pack a i' τ) rfl _ _ _ h1
      have hf1 := lowerOp_pure cx env x (op := .pack a i' τ) rfl hv
        { s with here := some (env, .let_ x (.pack a i' τ) e) }
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1] at h
      obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
      obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
      rw [bind_ok (markWords_eq hmr _)] at h
      obtain ⟨ta, wa, hav, hvv⟩ := pureOp_pack hv
      simp only [Prod.mk.injEq] at hvv
      obtain ⟨rfl, rfl⟩ := hvv
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
        (fun h0 => (hLoc h0).cons (locW_atom hR (hLoc h0) (atom1_var hb.1) hav)) hWt (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      rw [lowerC2_let_pure rfl]
      simp [hv, hmr, hr']
    | pair a b =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      have hv := post_pureOp cx env x (op := .pair a b) rfl _ _ _ h1
      have hf1 := lowerOp_pure cx env x (op := .pair a b) rfl hv { s with here := some (env, .let_ x (.pair a b) e) }
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1] at h
      obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
      obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
      rw [bind_ok (markWords_eq hmr _)] at h
      obtain ⟨ta, wa, tb, wb, hav, hbv, hvv⟩ := pureOp_pair hv
      simp only [Prod.mk.injEq] at hvv
      obtain ⟨rfl, rfl⟩ := hvv
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
        (fun h0 => (hLoc h0).cons ((locW_atom hR (hLoc h0) (atom1_var hb.1.1) hav).append
          (locW_atom hR (hLoc h0) (atom1_var hb.1.2) hbv))) hWt (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      rw [lowerC2_let_pure rfl]
      simp [hv, hmr, hr']
    | asLanes sg w a =>
      simp only [body3, Bool.and_eq_true] at hb
      rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
      obtain ⟨⟨t0, ws0⟩, s2, h1, -⟩ := bind_ok_inv h
      have hQ := hpost _ _ _ h1
      have hv := post_pureOp cx env x (op := .asLanes sg w a) rfl _ _ _ h1
      have hf1 := lowerOp_pure cx env x (op := .asLanes sg w a) rfl hv
        { s with here := some (env, .let_ x (.asLanes sg w a) e) }
      rw [hf1] at h1; cases h1
      rw [bind_ok hf1] at h
      obtain ⟨_, _, hmw, -⟩ := bind_ok_inv h
      obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ hmw
      rw [bind_ok (markWords_eq hmr _)] at h
      obtain ⟨ta, o, hav, hvv⟩ := pureOp_asLanes hv
      simp only [Prod.mk.injEq] at hvv
      obtain ⟨rfl, rfl⟩ := hvv
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hQ.1) (hB.cons x _ _) (hBW.cons x _ _) (hCs.cons x _ _)
        (fun h0 => (hLoc h0).cons ⟨fun h => (by cases h), trivial⟩) hWt (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      rw [lowerC2_let_pure rfl]
      simp [hv, hmr, hr']
    | _ => simp [body3] at hb
  | split a x y e ih =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    obtain ⟨⟨l0, is0⟩, hc⟩ := Option.isSome_iff_exists.1 hcur
    simp only [body3, Bool.and_eq_true] at hb
    rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
    obtain ⟨⟨t, ws⟩, s2, h1, h⟩ := bind_ok_inv h
    have hI0 := post_evalAt hR (atom1_var hb.1) _ _ _ h1
    obtain ⟨hav, rfl⟩ := evalAt_inv h1
    obtain ⟨⟨u, w⟩, s3, h2, h⟩ := bind_ok_inv h
    obtain ⟨hpu, rfl⟩ := needSome_inv h2
    obtain ⟨nu, s4, h3, h⟩ := bind_ok_inv h
    obtain ⟨hnu, rfl⟩ := words_inv h3
    obtain ⟨L1, L2, hla, hc1, hc2⟩ := compat_prodOf hpu hI0.1
    have hk : nu = (flatL L1).length := by
      have := valWords_compat hc1
      rw [hnu] at this
      exact Option.some.inj this
    have hA := hI0.2
    simp only at hA
    rw [hla] at hA
    obtain ⟨hA1, hA2⟩ := AgreeW.take_drop (c := flatL L1) (d := flatL L2) hA
    subst hk
    have hlw : litWalk2 p lits (.split a x y e) =
        (.split a x y e, lits) :: litWalk2 p ((y, L2) :: (x, L1) :: lits) e := by
      rw [litWalk2, hla]
    have hI := ih _ _ _ _ _ _ _ hb.2 ((hR.cons ⟨hc1, hA1⟩).cons ⟨hc2, hA2⟩) ((hB.cons x _ _).cons y _ _)
      ((hBW.cons x _ _).cons y _ _) ((hCs.cons x _ _).cons y _ _)
      (fun h0 => by
        have hl := locW_atom hR (hLoc h0) (atom1_var hb.1) hav
        rw [hla] at hl
        obtain ⟨hl1, hl2⟩ := LocW.take_drop (c := flatL L1) (d := flatL L2) hl
        exact ((hLoc h0).cons hl1).cons hl2)
      (fun q hq => hW q (by rw [hlw]; exact List.mem_cons_of_mem _ hq)) (by simp [hc]) h l k
    dsimp only at hI
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
    simp [lowerC2, hav, hpu, hnu, hr']
  | unpack a i x e ih =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    obtain ⟨⟨l0, is0⟩, hc⟩ := Option.isSome_iff_exists.1 hcur
    simp only [body3, Bool.and_eq_true] at hb
    rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
    obtain ⟨⟨t, ws⟩, s2, h1, h⟩ := bind_ok_inv h
    have hI0 := post_evalAt hR (atom1_var hb.1) _ _ _ h1
    obtain ⟨hav, rfl⟩ := evalAt_inv h1
    cases t with
    | iex b =>
      have hIb : Spike.Lib.LowerNode.Inv b ws (litAt lits a) := ⟨by
        have := hI0.1; simp only [Compat, Bool.and_eq_true] at this; exact this.2, hI0.2⟩
      have hI := ih _ _ _ _ _ _ _ hb.2 (hR.cons hIb) ((hB.sub i).cons x _ _) ((hBW.sub i).cons x _ _)
        ((hCs.sub i).cons x _ _) (fun h0 => (hLoc h0).cons (locW_atom hR (hLoc h0) (atom1_var hb.1) hav))
        (fun q hq => hW q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) (by simp [hc]) h l k
      dsimp only at hI
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hI
      simp [lowerC2, hav, hr']
    | _ => exact (throw_ok h).elim
  | ifeq a b yes no ihy ihn =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    obtain ⟨⟨l0, is0⟩, hc⟩ := Option.isSome_iff_exists.1 hcur
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨ha1, hb1⟩, hby⟩, hbn⟩ := hb
    rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
    obtain ⟨pa, _, h1, h'⟩ := bind_ok_inv h
    obtain ⟨⟨ta, hpa⟩, rfl⟩ := evalOne_inv h1
    obtain ⟨qb, _, h2, -⟩ := bind_ok_inv h'
    obtain ⟨⟨tb, hqb⟩, -⟩ := evalOne_inv h2
    rw [bind_ok (evalOne_eq hpa _ _), bind_ok (evalOne_eq hqb _ _), bind_ok (freshLabel_eq _ _),
      bind_ok (freshLabel_eq _ _), bind_ok (terminate_eq _ (by simpa using hc)),
      bind_ok (startBlock_eq _ rfl rfl), bind_ok (markAt_eq _ _ _)] at h
    obtain ⟨_, s5, hy, h⟩ := bind_ok_inv h
    have hWy : ∀ q ∈ litWalk2 p lits yes, layQ q = true ∧ callQ p q = true ∧ tailQ p q = true := fun q hq =>
      hW q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hWn : ∀ q ∈ litWalk2 p lits no, layQ q = true ∧ callQ p q = true ∧ tailQ p q = true := fun q hq =>
      hW q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hq))
    have hIy := ihy cs bufs scope env lits _ _ hby hR hB hBW hCs hLoc hWy (by simp) hy
      (labName "then" s.next) 0
    obtain ⟨ry, hry⟩ := Option.isSome_iff_exists.1 hIy
    have hye := lowerExpr_lowerC2 cx hf yes env _ (labName "then" s.next) #[] ry rfl hry
    rw [hye] at hy; cases hy
    rw [bind_ok (startBlock_eq _ rfl rfl), bind_ok (markAt_eq _ _ _)] at h
    have hIn := ihn cs bufs scope env lits _ _ hbn hR hB hBW hCs hLoc hWn (by simp) h
      (labName "else" (s.next + 1)) 0
    dsimp only at hIn
    obtain ⟨rn, hrn⟩ := Option.isSome_iff_exists.1 hIn
    have hry' : lowerC2 cx env (s.next + 2) (labName "then" s.next) 0 yes = some ry := by
      simpa [Nat.add_assoc] using hry
    simp [lowerC2, hpa, hqb, hry', hrn]
  | ret a =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
    obtain ⟨⟨t, ws⟩, s2, h1, -⟩ := bind_ok_inv h
    obtain ⟨hav, -⟩ := evalAt_inv h1
    simp [lowerC2, hav]
  | tail f is' a ts =>
    intro cs bufs scope env lits s s' hb hR hB hBW hCs hLoc hW hcur h l k
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨hx, dg, hdg, hat⟩ := hTl f hb.1.1.1
    have hW0 := hW (.tail f is' a ts, lits) (by simp [litWalk2])
    have hcq : (litAt lits a).erase = argShape p f := by simpa [tailQ] using hW0.2.2
    rw [lowerExpr] at h; simp only [setHere] at h; rw [bind_ok (modify_eq _ _)] at h
    obtain ⟨⟨t, ws⟩, s2, h1, -⟩ := bind_ok_inv h
    have hI0 := post_evalAt hR (atom1_var hb.2) _ _ _ h1
    obtain ⟨hav, rfl⟩ := evalAt_inv h1
    have hsh : (litAt lits a).erase = .leaf none := by rw [hcq]; simp [argShape, hdg, hat, shapeOf]
    obtain ⟨w, rfl⟩ := one_word hsh hI0.2
    simp [lowerC2, hx, hav]
  | _ =>
    intro cs bufs scope env lits s s' hb
    simp [body3] at hb
/-- **The closed form of a tail block from its body's facts** (the core of
`accepted2_lowerC2`, at `body3`): a block whose `lowerDeclMarks` succeeds,
with a `body3` body from its parameters at a context `cx2` whose plain
callees, extern and tail callees are as the lowering expects (`hU`, `hP`,
`hTl`), its argument `Unit` or simple, and the walk's layout, call and
tail checks (`hW`): the hypotheses of `lowerDeclMarks_lowerC2`. -/
theorem lowerC2_ofBody3 {p : Prog} {d : Decl} {cx2 : Cx3} {obj : Scc.ObjLayout}
    (hcx : CxOK { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj := obj } p)
    (hb : body3 cx2 [] [] (params2 d) d.body = true) (harg : d.argTy = .unit ∨ simpleTy d.argTy = true)
    (hU : ∀ g, callee2 cx2.toCx2 g = true → (Scc.Frontend.externs p).find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.retTy = .int ∧ dg.argTy = .int)
    (hP : cx2.ext = true → cx2.earlier.contains "print" = true → cx2.alloc = false ∧
      ((Scc.Frontend.externs p).find? (·.1 == "print")).isSome = true ∧
      ∃ dp, p.find? (·.name == "print") = some dp ∧ dp.retTy = .unit ∧ dp.argTy = Scc.Frontend.ownSliceTy)
    (hTl : ∀ g, cx2.tails.contains g = true → (Scc.Frontend.externs p).find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.argTy = .int)
    (hW : ∀ q ∈ litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body,
      layQ q = true ∧ callQ p q = true ∧ tailQ p q = true)
    {fm : Func × Array (Node × Point)} (hl : lowerDeclMarks p (Scc.Frontend.externs p) d obj = .ok fm) :
    ∃ na nr sc hq r, Scc.Obj.valWords d.argTy = some na ∧ na ≤ maxArgs ∧ Scc.Obj.valWords d.retTy = some nr ∧
      nr ≤ maxRets ∧ markR d.argTy ((paramsR d na).map .reg) = some (sc, hq) ∧
      lowerC2 { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } (env2 d na) 0 "entry" 0 d.body =
        some r := by
  unfold lowerDeclMarks at hl
  rcases hv : Scc.Obj.valWords d.argTy with _ | na <;> simp only [hv] at hl
  · cases hl
  simp only [pure, Except.pure, bind, Except.bind] at hl
  split at hl
  · cases hl
  rename_i hna
  split at hl
  · rename_i nr hnr
    split at hl
    · cases hl
    rename_i hnr'
    obtain ⟨s', hs', -⟩ := Spike.Lib.LowerNode.buildFuncMarks_ok hl
    obtain ⟨_, s1, h1, h⟩ := bind_ok_inv hs'
    obtain ⟨_, s2, h2, h⟩ := bind_ok_inv h
    obtain ⟨sc, hq, hmr⟩ := post_markWords _ _ _ _ _ h1
    rw [markWords_eq hmr] at h1; cases h1
    rw [markAt_eq] at h2; cases h2
    have hps : ∀ o ∈ (paramsR d na).map Operand.reg, IsReg o := fun o ho => by
      simp only [List.mem_map] at ho; obtain ⟨r, -, rfl⟩ := ho; exact ⟨r, rfl⟩
    have hpl : Scc.Obj.valWords d.argTy = some ((paramsR d na).map Operand.reg).length := by
      simp [hv, paramsR]
    have hR : Rel (env2 d na) ((params2 d).map (·, shapeOf d.argTy)) (params2 d) := by
      by_cases hu : d.argTy = .unit
      · have hp0 : params2 d = [] := by simp [params2, hu]
        have h0 : (paramsR d na).map Operand.reg = [] := by
          rw [hu] at hpl
          simp only [Scc.Obj.valWords, Scc.Obj.slots, Option.map_some, Option.some.injEq] at hpl
          exact List.length_eq_zero_iff.1 hpl.symm
        rw [hp0]
        refine ⟨fun x b hb => ⟨fun L hL => (by simp at hL), fun _ => ?_⟩, fun x hx => (by simp at hx)⟩
        simp only [env2] at hb
        rw [find?_cons_name] at hb
        split at hb
        · cases hb; exact ⟨hu, h0⟩
        · cases hb
      · have hs : simpleTy d.argTy = true := harg.resolve_left hu
        have hp1 : params2 d = [d.arg] := by simp [params2, hu]
        rw [hp1]
        have hcp := Spike.Lib.LowerNode.compat_shapeOf d.argTy 0 0 hs (Spike.Lib.LowerNode.slots_of_valWords hpl)
        have hi : Spike.Lib.LowerNode.Inv d.argTy ((paramsR d na).map Operand.reg) (shapeOf d.argTy) :=
          ⟨hcp, Spike.Lib.LowerNode.agreeW_regs hps (by
            have := valWords_compat hcp; rw [hpl] at this; exact Option.some.inj this)⟩
        refine ⟨Spike.Lib.LowerNode.relE_nil.cons hi, fun x hx => ?_⟩
        simp only [List.mem_singleton] at hx
        subst hx
        simp
    have hLoc : LocR (env2 d na) ((params2 d).map (·, shapeOf d.argTy)) := by
      intro y b L hb hL
      have hb' := hb
      simp only [env2] at hb'
      rw [find?_cons_name] at hb'
      split at hb'
      · cases hb'; exact locW_of_regs hps ((hR.1 y _ hb).1 L hL).2
      · cases hb'
    have hsome := lowerC2_isSome3 rfl hcx hU hP hTl d.body [] [] (params2 d) (env2 d na) _ _ _ hb hR
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ => hLoc) hW rfl h
      "entry" 0
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨na, nr, sc, hq, r, rfl, by omega, hnr, by omega, hmr, hr⟩
  · cases hl

end Spike.Lib.LowerShape
