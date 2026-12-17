/-
**The walks' facts of an `Accepted3a` program's compiled blocks**: the body-dependent
lemmas of `ImmIn2`, `NJLW`, `XchgB`, `Walk2Of`, `AbortImm2` and
`Walk2Facts` at `body3` (a tail call is a leaf of the walks), in the
namespace `W3` so that each unchanged lemma is the original's; ending in
`walk2_srcA`, `walk2Facts_ofAccepted2` and `callLk_ofAccepted2` at
`Accepted3a` (`fnCode3_ofPlaceOKR`'s `hsrc`).
-/
import Spike.Lib.Src.Walk2Facts
import Spike.Lib.Src.AbortImm2
import Spike.Lib.LowerC3Accepted

namespace Spike.Lib.LowerNode.W3

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower (B BState Env LitV shapeOf simpleTy litAt opLit litWalk2 lowerOp evalAt evalOne lookupV one
  needSome words prodOf Cx3 body3 unbuf elem2 retShape litWalks2 wordLit imms2Of immsCoherent2 layoutOk2
  params2 callBlock)
open Scc.Lower (B Env LitV litAt lowerOp evalAt evalOne Cx3 body3 litWalk2 litWalks2 layoutOk2 refOk2
  noRefProd prodOf words needSome atom1 retShape)
open Scc.Lower.Inv (atomV)
open Spike.Lib.Form (sevalAt)
open Scc.Lower (csAfter bufsAfter unbuf constOf bindC body3 Cx3)
open Scc.Lower (Env)
open Spike.Lib.Form (SEnv lookupS WordPl)
open Scc.Lower (Env LitV litAt shapeOf params2 litWalk2 callsOk2 argShape body3 Cx3 layoutOk2 refOk2)
open Spike.Lib.Form (group grp WordPl lookupS)
open Scc.Lower (Env LitV litAt shapeOf params2 litWalk2)
open Scc.Lower.Inv (regName)
open Scc.Lower (Cx3 body3)
open Spike.Lib.LowerNode

theorem let_step {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p) {cx2 : Cx3} {cs bufs : List (String × Nat)}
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

/-- **The lowering's walk against the source's**: at each point of
`lowerEnvs2` on an `Accepted2` body, the walk `litWalk2` has the same term
with literal words that the lowering's environment agrees with. -/
theorem walk_inv {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p) (cx2 : Cx3) (e : Expr) :
    ∀ (cs bufs : List (String × Nat)) (scope : List String) (env : Env) (lits : List (String × LitV)) (n : Nat),
      body3 cx2 cs bufs scope e = true → Rel env lits scope → BufInv env bufs →
      (∀ q ∈ litWalk2 p lits e, layQ q = true) →
      ∀ q ∈ lowerEnvs2 cx env n e, ∃ lits', (q.1, lits') ∈ litWalk2 p lits e ∧ RelE q.2.1 lits' := by
  induction e
  case let_ x op e ih =>
    intro cs bufs scope env lits n hb hR hB hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, by rw [litWalk2]; exact List.mem_cons_self .., hR.1⟩
    · obtain ⟨cs', bufs', hb', hop⟩ := let_step hcx hb hR hB (hL _ (by rw [litWalk2]; exact List.mem_cons_self ..))
      split at hq
      · rename_i hr
        have hQ := post_runB (post_letStep (e := e) hop) hr
        obtain ⟨lits', h1, h2⟩ := ih cs' bufs' (x :: scope) _ _ _ hb' (hR.cons hQ.1) hQ.2
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', by rw [litWalk2]; exact List.mem_cons_of_mem _ h1, h2⟩
      · simp at hq
  case split a x y e ih =>
    intro cs bufs scope env lits n hb hR hB hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, by rw [litWalk2]; exact List.mem_cons_self .., hR.1⟩
    · simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rename_i hr
        obtain ⟨l, rr, hla, h1, h2⟩ := post_runB (post_splitStep hR (atom1_var hb.1)) hr
        have hlw : litWalk2 p lits (.split a x y e) =
            (.split a x y e, lits) :: litWalk2 p ((y, rr) :: (x, l) :: lits) e := by
          rw [litWalk2, hla]
        obtain ⟨lits', h1', h2'⟩ := ih _ _ (y :: x :: scope) _ _ _ hb.2 ((hR.cons h1).cons h2)
          ((hB.cons x _ _).cons y _ _) (fun q hq => hL q (by rw [hlw]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', by rw [hlw]; exact List.mem_cons_of_mem _ h1', h2'⟩
      · simp at hq
  case unpack a i x e ih =>
    intro cs bufs scope env lits n hb hR hB hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, by rw [litWalk2]; exact List.mem_cons_self .., hR.1⟩
    · simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rename_i hr
        have hI := post_runB (post_evalAt hR (atom1_var hb.1)) hr
        have hI' : Inv _ _ (litAt lits a) := ⟨by
          have := hI.1; simp only [Compat, Bool.and_eq_true] at this; exact this.2, hI.2⟩
        obtain ⟨lits', h1, h2⟩ := ih _ _ (x :: scope) _ _ _ hb.2 (hR.cons hI') ((hB.sub i).cons x _ _)
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', by rw [litWalk2]; exact List.mem_cons_of_mem _ h1, h2⟩
      · simp at hq
  case ifeq a b yes no ihy ihn =>
    intro cs bufs scope env lits n hb hR hB hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, by rw [litWalk2]; exact List.mem_cons_self .., hR.1⟩
    · simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rw [List.mem_append] at hq
        rcases hq with hq | hq
        · obtain ⟨lits', h1, h2⟩ := ihy _ _ _ _ _ _ hb.1.2 hR hB
            (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hq))) q hq
          exact ⟨lits', by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h1), h2⟩
        · split at hq
          · obtain ⟨lits', h1, h2⟩ := ihn _ _ _ _ _ _ hb.2 hR hB
              (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hq))) q hq
            exact ⟨lits', by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h1), h2⟩
          · simp at hq
      · simp at hq
  all_goals
    intro cs bufs scope env lits n hb hR hB hL q hq
    first
      | (simp [body3] at hb; done)
      | (simp only [lowerEnvs2, List.mem_singleton] at hq
         subst hq
         exact ⟨lits, by simp [litWalk2], hR.1⟩)

/-- **At each point of the lowering's walk of an `Accepted2` body, the
lowering's environment has its immediates in `imms2Of p`**: `d` a block of
`p` with a `body3` body from its parameters, the parameter `Unit` or of a
`simpleTy` type and bound to registers `ps`, the context `CxOK`. -/
theorem immIn_lowerEnvs2 {p : Prog} (hc : immsCoherent2 p = true) (hlay : layoutOk2 p = true)
    {cx : Scc.Lower.Ctx} (hcx : CxOK cx p) {d : Decl} (hd : d ∈ p) {cx2 : Cx3}
    (hb : body3 cx2 [] [] (params2 d) d.body = true) (harg : d.argTy = .unit ∨ simpleTy d.argTy = true)
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body, ImmIn2 (imms2Of p) q.2.1 q.1 := by
  intro q hq
  have hR : Rel [(d.arg, d.argTy, ps)] ((params2 d).map (·, shapeOf d.argTy)) (params2 d) := by
    by_cases hu : d.argTy = .unit
    · have hp : params2 d = [] := by simp [params2, hu]
      have h0 : ps = [] := by
        rw [hu] at hpl
        simp only [Scc.Obj.valWords, Scc.Obj.slots, Option.map_some, List.length_nil, Option.some.injEq] at hpl
        exact List.length_eq_zero_iff.1 hpl.symm
      rw [hp]
      refine ⟨fun x b hb => ⟨fun L hL => (by simp at hL), fun _ => ?_⟩, fun x hx => (by simp at hx)⟩
      rw [find?_cons_name] at hb
      split at hb
      · cases hb; exact ⟨hu, h0⟩
      · cases hb
    · have hs : simpleTy d.argTy = true := harg.resolve_left hu
      have hp : params2 d = [d.arg] := by simp [params2, hu]
      rw [hp]
      have hcp := compat_shapeOf d.argTy 0 0 hs (slots_of_valWords hpl)
      have hi : Inv d.argTy ps (shapeOf d.argTy) := ⟨hcp, agreeW_regs hps (by
        have := valWords_compat hcp; rw [hpl] at this; exact Option.some.inj this)⟩
      refine ⟨relE_nil.cons hi, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      simp
  obtain ⟨lits', h1, h2⟩ := walk_inv hcx cx2 d.body [] [] _ _ _ n hb hR (fun b k h => by cases h)
    (fun q hq => List.all_eq_true.mp hlay q (List.mem_flatMap.2 ⟨d, hd, hq⟩)) q hq
  exact immIn2_of_rel hc (List.mem_flatMap.2 ⟨d, hd, h1⟩) h2

/-- **The lowering of a `let` keeps `TyOK`**: its type is an atom's, a pair
of atoms', a package's (`refQ`), a callee's result (`hret`), a buffer's, an
element's, or a number's. -/
theorem post_lowerOp_ty {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p)
    (hret : ∀ d ∈ p, noRefProd d.retTy = true) {cx2 : Cx3} {cs bufs : List (String × Nat)}
    {scope : List String} {x : String} {op : Op} {e : Expr} {env : Env} {lits : List (String × LitV)}
    (hb : body3 cx2 cs bufs scope (.let_ x op e) = true) (hT : TyOK env) (hB : BufInv env bufs)
    (hq : refQ (.let_ x op e, lits) = true) :
    Post (lowerOp cx env x op) fun r => noRefProd r.1 = true := by
  cases op <;> try (simp [body3] at hb; done)
  case atom a => exact post_evalAt_ty hT a
  case nameI a => exact post_evalAt_ty hT a
  case add a b => exact Post.mono (post_add cx env x a b) fun r ⟨d, hd⟩ => by subst hd; rfl
  case sub a b => exact Post.mono (post_sub cx env x a b) fun r ⟨d, hd⟩ => by subst hd; rfl
  case pair a b =>
    simp only [lowerOp]
    refine Post.bind (post_evalAt_ty hT a) fun r1 h1 => Post.bind (post_evalAt_ty hT b) fun r2 h2 => ?_
    exact Post.pure (by simp [noRefProd, h1, h2])
  case pack a i τ =>
    simp only [refQ] at hq
    simp only [lowerOp]
    exact Post.bind' fun _ => Post.pure hq
  case asLanes sg w a =>
    simp only [lowerOp]
    exact Post.bind' fun _ => Post.pure rfl
  case call g is a ts =>
    -- the callee is not `rebind` (`callee1`)
    have hgr : g ≠ "rebind" := by
      intro h
      subst h
      simp [body3, Scc.Lower.callee2, Scc.Lower.callee1] at hb
    simp only [lowerOp]
    split
    case h_2 =>
      rw [if_neg (by simpa using hgr)]
      exact Post.throw
    rename_i d hd
    refine Post.bind' fun r => ?_
    refine Post.bind' fun k => Post.bind' fun rs => Post.pure ?_
    rw [hcx.prog] at hd
    exact hret d (List.mem_of_find?_eq_some hd)
  case newBuf n τ =>
    exact Post.mono (post_newBuf cx env x n τ (by simp only [body3, Bool.and_eq_true] at hb; exact hb.1.2)) fun r ⟨q, hq⟩ => by
      subst hq; simp [bufTy, noRefProd, prodOf]
  case xchgAt b i v =>
    rcases b with b | b | _ <;> rcases i with i | i | _ <;> try (simp [body3] at hb; done)
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, hk⟩, _⟩, _⟩ := hb
    split at hk
    · rename_i k hbk
      obtain ⟨e0, τ, he0, ht0, hτ⟩ := hB b k hbk
      exact Post.mono (post_xchgAt cx x b i v he0 ht0 hτ) fun r ⟨h1, _, _⟩ => by
        rw [h1]; cases τ <;> simp [Scc.Lower.elem2] at hτ <;> rfl
    · cases hk

/-- **An `Accepted2` body's lane stores are in range**: `body3` with
buffers of counts below `2^28` is `xchgsB`. -/
theorem xchgsB_of_body2 {cx : Cx3} (e : Expr) : ∀ (cs bufs : List (String × Nat)) (scope : List String),
    (∀ b n, bufs.lookup b = some n → n < 2 ^ 28) → body3 cx cs bufs scope e = true → xchgsB cs bufs e = true := by
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope hs h
    cases op with
    | newBuf n τ =>
      simp only [body3, Bool.and_eq_true] at h
      obtain ⟨⟨⟨-, -⟩, -⟩, h⟩ := h
      cases hc : constOf cs n with
      | none => simp [hc] at h
      | some k =>
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨-, hk⟩, h⟩ := h
        simp only [xchgsB, xchgOk, bufsAfter, hc, Bool.true_and]
        refine ih _ _ _ (fun b m hb => ?_) h
        simp only [List.lookup] at hb
        split at hb
        · cases hb; exact hk
        · exact small_unbuf hs x b m hb
    | xchgAt b j v =>
      cases b <;> cases j <;> simp only [body3] at h <;> try cases h
      rename_i b' k
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨-, hb⟩, -⟩, h⟩ := h
      cases hl : bufs.lookup b' with
      | none => simp [hl] at hb
      | some n =>
        simp only [hl, decide_eq_true_eq] at hb
        simp only [xchgsB, xchgOk, hl, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hb, hs b' n hl⟩, ih _ _ _ (small_unbuf hs x) h⟩
    | pair a b =>
      simp only [body3, Bool.and_eq_true] at h
      have hok : xchgOk bufs (.pair a b) = true := by
        cases a with
        | var y =>
          simp only [xchgOk]
          cases hl : bufs.lookup y with
          | none => rfl
          | some n => simpa using hs y n hl
        | _ => rfl
      simp only [xchgsB, hok, bufsAfter, Bool.true_and]
      exact ih _ _ _ (small_unbuf hs x) h.2
    | _ =>
      first
        | (simp only [body3] at h; cases h)
        | (simp only [body3, Bool.and_eq_true] at h
           simp only [xchgsB, xchgOk, bufsAfter, Bool.true_and]
           first
             | exact ih _ _ _ (small_unbuf hs x) h.2
             | exact ih _ _ _ (small_unbuf hs x) h.2.2
             | exact ih _ _ _ (small_unbuf hs x) h.2.2.2)
  | split a x y e ih =>
    intro cs bufs scope hs h
    simp only [body3, Bool.and_eq_true] at h
    exact ih _ _ _ (small_unbuf (small_unbuf hs x) y) h.2
  | unpack a i x e ih =>
    intro cs bufs scope hs h
    simp only [body3, Bool.and_eq_true] at h
    exact ih _ _ _ (small_unbuf (small_unbuf hs i) x) h.2
  | ifeq a b y n ihy ihn =>
    intro cs bufs scope hs h
    simp only [body3, Bool.and_eq_true] at h
    simp only [xchgsB, Bool.and_eq_true]
    exact ⟨ihy _ _ _ hs h.1.2, ihn _ _ _ hs h.2⟩
  | _ => intros; simp [xchgsB]


/-- **What a compiled block of an `Accepted3a` program starts from**
(`decl2_setup` at `decl3`). -/
theorem decl2_setup {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {cx : Scc.Lower.Ctx} (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : Scc.Lower.isPrintExt d = false)
    (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL")) :
    CxOK cx p ∧ layoutOk2 p = true ∧ refOk2 p = true ∧ callsOk2 p = true ∧
      ∃ cx2 : Cx3, body3 cx2 [] [] (params2 d) d.body = true ∧
        (d.argTy = .unit ∨ Scc.Lower.simpleTy d.argTy = true) := by
  obtain ⟨-, hn, hds, hsp, hlay, hcalls, -, href, -, -, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  have hcx : CxOK cx p := ⟨hprog, fun d' hd' => by
    obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d' hd'
    exact Spike.Lib.LowerShape.retTy_decl3 hE, hext⟩
  obtain ⟨E, hE, hEn, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hd
  obtain ⟨cx2, hb, harg, -⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  exact ⟨hcx, hlay, href, hcalls, cx2, hb, harg⟩

/-- **What a compiled block of an `Accepted3a` program has in its source
alone** (`decl2_src` at `decl3`). -/
theorem decl2_src {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hne : Scc.Lower.isPrintExt d = false) (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL")) :
    layoutOk2 p = true ∧ Scc.Lower.countsOk2 p = true ∧ ∃ cx2 : Cx3, body3 cx2 [] [] (params2 d) d.body = true := by
  obtain ⟨-, hn, hds, hsp, hlay, -, -, -, hcnt, -, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE, hEn, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hd
  obtain ⟨cx2, hb, -⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  exact ⟨hlay, hcnt, cx2, hb⟩

/-- **The immediates at every point of an `Accepted3a` block's walk**
(`immIn_imms2Of` at `decl3`). -/
theorem immIn_imms2Of {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {cx : Scc.Lower.Ctx} (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : Scc.Lower.isPrintExt d = false)
    (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL"))
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body, ImmIn2 (Scc.Lower.imms2Of p) q.2.1 q.1 := by
  obtain ⟨-, -, -, -, hlay, -, -, -, -, -, hc⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hcx, -, -, -, cx2, hb, harg⟩ := decl2_setup hp hprog hext hd hne hnl
  exact immIn_lowerEnvs2 hc hlay hcx hd hb harg hps hpl n


/-- **At each point of a compiled block's walk** (`Accepted2`, not the
output extern or its loop) the lowering's environment has its immediates in
`imms2Of p` (at `ofEnv2`), and the point is in the walk. -/
theorem walk_imms2Of {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {cx : Scc.Lower.Ctx} (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : Scc.Lower.isPrintExt d = false)
    (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL"))
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body,
      ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ InWalk2 cx [(d.arg, d.argTy, ps)] n d.body q.1 :=
  fun q hq => ⟨immIn_ofEnv2 (immIn_imms2Of (p := p) hp hprog hext hd hne hnl hps hpl n q hq), q, hq, rfl⟩

/-- **The lowering of a `let` gives a `simpleTy` type with register bases.** -/
theorem post_lowerOp_ok {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p) {cx2 : Cx3}
    {cs bufs : List (String × Nat)} {scope : List String} {x : String} {op : Op} {e : Expr} {env : Env}
    {lits : List (String × LitV)} (hb : body3 cx2 cs bufs scope (.let_ x op e) = true) (hR : Rel env lits scope)
    (hB : BufInv env bufs) (hE : EnvBOk env) (hL : layQ (.let_ x op e, lits) = true) :
    Post (Scc.Lower.lowerOp cx env x op) fun r => Scc.Lower.simpleTy r.1 = true ∧ LocRegs r.1 r.2 := by
  cases op <;> try (simp [body3] at hb; done)
  case atom a => exact Post.mono (post_evalAtV env a) fun r hr => ⟨(atomV_bOk hE hr).1, (atomV_bOk hE hr).2.2.2⟩
  case nameI a => exact Post.mono (post_evalAtV env a) fun r hr => ⟨(atomV_bOk hE hr).1, (atomV_bOk hE hr).2.2.2⟩
  case add a b =>
    exact Post.mono (post_add cx env x a b) fun r ⟨d, hd⟩ => by
      subst hd; exact ⟨rfl, locRegs_regs (by simp [IsReg])⟩
  case sub a b =>
    exact Post.mono (post_sub cx env x a b) fun r ⟨d, hd⟩ => by
      subst hd; exact ⟨rfl, locRegs_regs (by simp [IsReg])⟩
  case pair a b =>
    simp only [Scc.Lower.lowerOp]
    refine Post.bind (post_evalAtV env a) fun r1 h1 => Post.bind (post_evalAtV env b) fun r2 h2 => Post.pure ?_
    obtain ⟨s1, -, g1, l1⟩ := atomV_bOk hE h1
    obtain ⟨s2, -, g2, l2⟩ := atomV_bOk hE h2
    refine ⟨by simp [Scc.Lower.simpleTy, s1, s2], fun pls hg b o hm => ?_⟩
    obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.1 g1
    obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.1 g2
    rw [group_pair hp1 hp2] at hg
    cases hg
    rcases List.mem_append.1 hm with hm | hm
    · exact l1 _ hp1 b o hm
    · exact l2 _ hp2 b o hm
  case pack a i τ =>
    simp only [body3, Bool.and_eq_true] at hb
    have hs : Scc.Lower.simpleTy τ = true := by
      simp only [layQ, Bool.and_eq_true] at hL; exact hL.1.2
    have hg := group_pack_of_layQ hL hR.1 (fun y hy => hR.2 y (atom1_var hb.1 y hy))
    simp only [Scc.Lower.lowerOp]
    refine Post.bind (post_evalAtV env a) fun r h => Post.pure ⟨hs, fun pls hp => ?_⟩
    rw [hg _ _ h] at hp
    exact (atomV_bOk hE h).2.2.2 pls hp
  case asLanes sg w a =>
    simp only [Scc.Lower.lowerOp]
    exact Post.bind' fun _ => Post.pure ⟨rfl, fun pls hp b o hm => by
      simp only [group, grp, Option.some.injEq] at hp; subst hp; simp at hm⟩
  case call g is a ts =>
    -- the callee is not `rebind` (`callee1`)
    have hgr : g ≠ "rebind" := by
      intro h
      subst h
      simp [body3, Scc.Lower.callee2, Scc.Lower.callee1] at hb
    simp only [Scc.Lower.lowerOp]
    split
    case h_2 =>
      rw [if_neg (by simpa using hgr)]
      exact Post.throw
    rename_i d hd
    refine Post.bind' fun r => ?_
    refine Post.bind' fun k => Post.bind (post_callBlock cx g _ k) fun rs hrs => Post.pure ⟨?_, ?_⟩
    · rw [hcx.prog] at hd; exact hcx.ret d (List.mem_of_find?_eq_some hd)
    · rcases hrs with ⟨rfl, -⟩ | ⟨-, hr⟩
      · exact locRegs_regs (by simp)
      · exact locRegs_regs hr
  case newBuf n τ =>
    have hτ : Scc.Lower.elem2 τ = true := by simp only [body3, Bool.and_eq_true] at hb; exact hb.1.2
    have hmx := Spike.Lib.LowerNode.elem2_notMixed hτ
    exact Post.mono (post_newBuf cx env x n τ hτ) fun r ⟨q, hq⟩ => by
      subst hq
      refine ⟨by simp [Scc.Lower.simpleTy, bufTy, hmx], fun pls hp b o hm => ?_⟩
      simp only [group, grp, bufTy, hmx, Bool.false_eq_true, ite_false, Option.some.injEq] at hp
      subst hp
      simp only [List.mem_singleton, WordPl.loc.injEq] at hm
      exact ⟨q, hm.1⟩
  case xchgAt b i v =>
    rcases b with b | b | _ <;> rcases i with i | i | _ <;> try (simp [body3] at hb; done)
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨_, hk⟩, _⟩, _⟩ := hb
    split at hk
    · rename_i k hbk
      obtain ⟨e0, τ, he0, ht0, hτ⟩ := hB b k hbk
      exact Post.mono (post_xchgAt cx x b i v he0 ht0 hτ) fun r ⟨h1, _, h3⟩ =>
        ⟨by rw [h1]; cases τ <;> simp [Scc.Lower.elem2] at hτ <;> rfl, locRegs_regs h3⟩
    · cases hk

/-- **`walk_rel` keeping `EnvBOk` and `LitsIn`.** -/
theorem walk_relB {cx : Scc.Lower.Ctx} {p : Prog} (hcx : CxOK cx p) (hret : ∀ d ∈ p, Scc.Lower.noRefProd d.retTy = true)
    (cx2 : Cx3) (e : Expr) :
    ∀ (cs bufs : List (String × Nat)) (scope : List String) (env : Env) (lits : List (String × LitV)) (n : Nat),
      body3 cx2 cs bufs scope e = true → Rel env lits scope → BufInv env bufs → TyOK env → EnvBOk env →
      LitsIn env lits → (∀ q ∈ litWalk2 p lits e, layQ q = true ∧ refQ q = true) →
      ∀ q ∈ lowerEnvs2 cx env n e, ∃ lits' cs' bufs' scope', (q.1, lits') ∈ litWalk2 p lits e ∧
        Rel q.2.1 lits' scope' ∧ body3 cx2 cs' bufs' scope' q.1 = true ∧ BufInv q.2.1 bufs' ∧ TyOK q.2.1 ∧
        EnvBOk q.2.1 ∧ LitsIn q.2.1 lits' := by
  induction e
  case let_ x op e ih =>
    intro cs bufs scope env lits n hb hR hB hT hE hLi hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, cs, bufs, scope, by rw [litWalk2]; exact List.mem_cons_self .., hR, hb, hB, hT, hE, hLi⟩
    · have hL0 := hL _ (by rw [litWalk2]; exact List.mem_cons_self ..)
      obtain ⟨cs', bufs', hb', hop⟩ := let_step hcx hb hR hB hL0.1
      have hty := post_lowerOp_ty hcx hret hb hT hB hL0.2
      have hok := post_lowerOp_ok hcx hb hR hB hE hL0.1
      split at hq
      · rename_i hr
        have hQ := post_runB (post_letStep (e := e) (Post.and (Post.and hop hty) hok)) hr
        obtain ⟨lits', c', b', s', h1, h2⟩ := ih cs' bufs' (x :: scope) _ _ _ hb' (hR.cons hQ.1.1.1) hQ.1.1.2
          (hT.cons hQ.1.2) (hE.cons (bOk_of hQ.2.1 hQ.2.2 hQ.1.1.1)) (hLi.cons _ _ _ _)
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', c', b', s', by rw [litWalk2]; exact List.mem_cons_of_mem _ h1, h2⟩
      · simp at hq
  case split a x y e ih =>
    intro cs bufs scope env lits n hb hR hB hT hE hLi hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, cs, bufs, scope, by rw [litWalk2]; exact List.mem_cons_self .., hR, hb, hB, hT, hE, hLi⟩
    · have hb0 := hb
      simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rename_i hr
        obtain ⟨l, rr, hla, h1, h2⟩ := post_runB (post_splitStep hR (atom1_var hb.1)) hr
        obtain ⟨-, hu, hw⟩ := post_runB (post_splitStep_ty hT a) hr
        have hv := post_runB (post_splitStep_v hT a) hr
        have hbo := bOk_split (atomV_bOk hE hv) h1 h2
        have hlw : litWalk2 p lits (.split a x y e) =
            (.split a x y e, lits) :: litWalk2 p ((y, rr) :: (x, l) :: lits) e := by
          rw [litWalk2, hla]
        obtain ⟨lits', c', b', s', h1', h2'⟩ := ih _ _ (y :: x :: scope) _ _ _ hb.2 ((hR.cons h1).cons h2)
          ((hB.cons x _ _).cons y _ _) ((hT.cons hu).cons hw) ((hE.cons hbo.1).cons hbo.2)
          ((hLi.cons _ _ _ _).cons _ _ _ _)
          (fun q hq => hL q (by rw [hlw]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', c', b', s', by rw [hlw]; exact List.mem_cons_of_mem _ h1', h2'⟩
      · simp at hq
  case unpack a i x e ih =>
    intro cs bufs scope env lits n hb hR hB hT hE hLi hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, cs, bufs, scope, by rw [litWalk2]; exact List.mem_cons_self .., hR, hb, hB, hT, hE, hLi⟩
    · have hb0 := hb
      simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rename_i hr
        have hI := post_runB (post_evalAt hR (atom1_var hb.1)) hr
        have hty := post_runB (post_evalAt_ty hT a) hr
        have hv := post_runB (post_evalAtV env a) hr
        have hI' : Inv _ _ (litAt lits a) := ⟨by
          have := hI.1; simp only [Compat, Bool.and_eq_true] at this; exact this.2, hI.2⟩
        obtain ⟨lits', c', b', s', h1, h2⟩ := ih _ _ (x :: scope) _ _ _ hb.2 (hR.cons hI') ((hB.sub i).cons x _ _)
          (hT.cons (noRefProd_iex hty)) (hE.cons (bOk_iex (atomV_bOk hE hv) hI')) (hLi.cons _ _ _ _)
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
        exact ⟨lits', c', b', s', by rw [litWalk2]; exact List.mem_cons_of_mem _ h1, h2⟩
      · simp at hq
  case ifeq a b yes no ihy ihn =>
    intro cs bufs scope env lits n hb hR hB hT hE hLi hL q hq
    simp only [lowerEnvs2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨lits, cs, bufs, scope, by rw [litWalk2]; exact List.mem_cons_self .., hR, hb, hB, hT, hE, hLi⟩
    · have hb0 := hb
      simp only [body3, Bool.and_eq_true] at hb
      split at hq
      · rw [List.mem_append] at hq
        rcases hq with hq | hq
        · obtain ⟨lits', c', b', s', h1, h2⟩ := ihy _ _ _ _ _ _ hb.1.2 hR hB hT hE hLi
            (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hq))) q hq
          exact ⟨lits', c', b', s', by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h1), h2⟩
        · split at hq
          · obtain ⟨lits', c', b', s', h1, h2⟩ := ihn _ _ _ _ _ _ hb.2 hR hB hT hE hLi
              (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hq))) q hq
            exact ⟨lits', c', b', s', by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h1),
              h2⟩
          · simp at hq
      · simp at hq
  all_goals
    intro cs bufs scope env lits n hb hR hB hT hE hLi hL q hq
    first
      | (simp [body3] at hb; done)
      | (simp only [lowerEnvs2, List.mem_singleton] at hq
         subst hq
         exact ⟨lits, cs, bufs, scope, by simp [litWalk2], hR, hb, hB, hT, hE, hLi⟩)

/-- **`walk_relB` at a compiled block of an `Accepted2` program.** -/
theorem walk_relB_decl {p : Prog} (hlay : layoutOk2 p = true) (href : refOk2 p = true)
    {cx : Scc.Lower.Ctx} (hcx : CxOK cx p) {d : Decl} (hd : d ∈ p) {cx2 : Cx3}
    (hb : body3 cx2 [] [] (params2 d) d.body = true)
    (harg : d.argTy = .unit ∨ Scc.Lower.simpleTy d.argTy = true)
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body, ∃ lits' cs' bufs' scope',
      (q.1, lits') ∈ litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body ∧
      Rel q.2.1 lits' scope' ∧ body3 cx2 cs' bufs' scope' q.1 = true ∧ BufInv q.2.1 bufs' ∧ TyOK q.2.1 ∧
      EnvBOk q.2.1 ∧ LitsIn q.2.1 lits' := by
  intro q hq
  obtain ⟨hsig, hpk⟩ := refOk2_parts href
  have hT : TyOK [(d.arg, d.argTy, ps)] := TyOK.cons (fun _ h => by cases h) (hsig d hd).1
  exact walk_relB hcx (fun d hd => (hsig d hd).2) cx2 d.body [] [] _ _ _ n hb
    (rel_entry harg hps hpl) (fun b k h => by cases h) hT (envBOk_entry harg hps hpl) (litsIn_entry d ps)
    (fun q hq => ⟨List.all_eq_true.mp hlay q (List.mem_flatMap.2 ⟨d, hd, hq⟩),
      hpk q (List.mem_flatMap.2 ⟨d, hd, hq⟩)⟩) q hq

/-- **A `body3` `let`'s body is `body3`** with the buffers against the
literal walk. -/
theorem body2_let_lits {cx2 : Cx3} {cs bufs : List (String × Nat)} {scope : List String} {x : String} {op : Op}
    {e : Expr} {lits : List (String × LitV)} (hb : body3 cx2 cs bufs scope (.let_ x op e) = true)
    (hB : BufLits bufs lits) (L : LitV) :
    ∃ cs' bufs', body3 cx2 cs' bufs' (x :: scope) e = true ∧ BufLits bufs' ((x, L) :: lits) := by
  cases op with
  | newBuf n τ =>
    simp only [body3, Bool.and_eq_true] at hb
    obtain ⟨-, hm⟩ := hb
    split at hm
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      exact ⟨_, _, hm.2, hB.new x L hm.1.2⟩
    · cases hm
  | xchgAt b i v =>
    cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb <;>
      exact ⟨_, _, hb.2, hB.unbuf x L⟩
  | _ => simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb <;> exact ⟨_, _, hb.2, hB.unbuf x L⟩

/-- **`LitPt` at the head of a `body3` body**: its atoms in scope, a
buffer's lane index below its count, the layout checks (`layQ`). -/
theorem litPt_head {cx2 : Cx3} {cs bufs : List (String × Nat)} {scope : List String} {e : Expr}
    {lits : List (String × LitV)} (hb : body3 cx2 cs bufs scope e = true)
    (hS : ∀ y ∈ scope, (lits.lookup y).isSome = true) (hB : BufLits bufs lits) (hL : layQ (e, lits) = true) :
    LitPt (e, lits) := by
  have hA : ∀ a, Scc.Lower.atom1 scope a = true → InLits lits a ∧ ∀ n, a = .lit n → n < 2 ^ 64 := by
    intro a ha
    cases a with
    | var y => exact ⟨fun z hz => (by cases hz; exact hS y (atom1_var ha y rfl)), fun n h => (by cases h)⟩
    | lit n =>
      refine ⟨fun z hz => (by cases hz), fun m hm => ?_⟩
      cases hm
      have : n < 2 ^ 63 := by simpa [Scc.Lower.atom1, Scc.Lower.atom0] using ha
      omega
    | unit => simp [Scc.Lower.atom1, Scc.Lower.atom0] at ha
  have hH : ∀ a ∈ headAtoms e, InLits lits a ∧ ∀ n, a = .lit n → n < 2 ^ 64 := by
    intro a ha
    cases e with
    | let_ x op e' =>
      cases op <;> try (simp [body3] at hb; done)
      case xchgAt b i v =>
        rcases b with b | b | _ <;> rcases i with i | i | _ <;> try (simp [body3] at hb; done)
        simp only [body3, Bool.and_eq_true] at hb
        obtain ⟨⟨⟨_, hk⟩, hv⟩, _⟩ := hb
        split at hk
        · rename_i n hbn
          simp only [decide_eq_true_eq] at hk
          obtain ⟨hn, hl⟩ := hB b n hbn
          simp only [headAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨fun z hz => (by cases hz; exact hl), fun m h => (by cases h)⟩
          · exact ⟨fun z hz => (by cases hz), fun m h => (by cases h; omega)⟩
          · exact hA _ hv
        · cases hk
      all_goals
        simp only [body3, Bool.and_eq_true] at hb
        simp only [headAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        first
          | (subst ha
             first | exact hA _ hb.1 | exact hA _ hb.1.2 | exact hA _ hb.1.1.2)
          | (rcases ha with rfl | rfl
             · exact hA _ hb.1.1
             · exact hA _ hb.1.2)
    | split a x y e' =>
      simp only [body3, Bool.and_eq_true] at hb
      simp only [headAtoms, List.mem_singleton] at ha
      subst ha; exact hA _ hb.1
    | unpack a i x e' =>
      simp only [body3, Bool.and_eq_true] at hb
      simp only [headAtoms, List.mem_singleton] at ha
      subst ha; exact hA _ hb.1
    | ret a =>
      simp only [body3] at hb
      simp only [headAtoms, List.mem_singleton] at ha
      subst ha; exact hA _ hb
    | ifeq a b y n =>
      simp only [body3, Bool.and_eq_true] at hb
      simp only [headAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hA _ hb.1.1.1
      · exact hA _ hb.1.1.2
    | tail g is a' ts =>
      simp only [body3, Bool.and_eq_true] at hb
      simp only [headAtoms, List.mem_singleton] at ha
      subst ha; exact hA _ hb.2
    | _ => first | (simp [body3] at hb; done) | simp [headAtoms] at ha
  refine ⟨fun a h => (hH a h).1, ?_, ?_, fun n h => (hH _ h).2 n rfl⟩
  · intro x a w τ e' he
    simp only at he
    subst he
    simp only [layQ, Bool.and_eq_true, beq_iff_eq] at hL
    show Compat τ (litAt lits a) = true
    rw [← compat_erase, hL.1.1]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hL.2
    exact compat_shapeOf τ 0 0 hL.1.2 (slots_of_valWords hk)
  · intro x sg w a e' he
    simp only at he
    subst he
    simp only [layQ] at hL
    split at hL
    · exact ⟨_, ‹_›⟩
    · cases hL

/-- **`LitPt` along the literal walk of a `body3` body.** -/
theorem litPts_walk {p : Prog} (cx2 : Cx3) (e : Expr) :
    ∀ (cs bufs : List (String × Nat)) (scope : List String) (lits : List (String × LitV)),
      body3 cx2 cs bufs scope e = true → (∀ y ∈ scope, (lits.lookup y).isSome = true) → BufLits bufs lits →
      (∀ q ∈ litWalk2 p lits e, layQ q = true) → ∀ q ∈ litWalk2 p lits e, LitPt q := by
  induction e
  case let_ x op e ih =>
    intro cs bufs scope lits hb hS hB hL q hq
    rw [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact litPt_head hb hS hB (hL _ (by rw [litWalk2]; exact List.mem_cons_self ..))
    · obtain ⟨cs', bufs', hb', hB'⟩ := body2_let_lits hb hB (Scc.Lower.opLit p lits op)
      exact ih _ _ _ _ hb' (litsScope_cons hS x _) hB'
        (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
  case split a x y e ih =>
    intro cs bufs scope lits hb hS hB hL q hq
    have hb0 := hb
    obtain ⟨l, r, hlw⟩ : ∃ l r, litWalk2 p lits (.split a x y e) =
        (.split a x y e, lits) :: litWalk2 p ((y, r) :: (x, l) :: lits) e := by
      rw [litWalk2]; split <;> exact ⟨_, _, rfl⟩
    rw [hlw, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact litPt_head hb hS hB (hL _ (by rw [hlw]; exact List.mem_cons_self ..))
    · simp only [body3, Bool.and_eq_true] at hb
      exact ih _ _ _ _ hb.2 (litsScope_cons (litsScope_cons hS x l) y r) ((hB.unbuf x l).unbuf y r)
        (fun q hq => hL q (by rw [hlw]; exact List.mem_cons_of_mem _ hq)) q hq
  case unpack a i x e ih =>
    intro cs bufs scope lits hb hS hB hL q hq
    rw [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact litPt_head hb hS hB (hL _ (by rw [litWalk2]; exact List.mem_cons_self ..))
    · simp only [body3, Bool.and_eq_true] at hb
      exact ih _ _ _ _ hb.2 (litsScope_cons hS x _) ((hB.sub i).unbuf x _)
        (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ hq)) q hq
  case ifeq a b yes no ihy ihn =>
    intro cs bufs scope lits hb hS hB hL q hq
    rw [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact litPt_head hb hS hB (hL _ (by rw [litWalk2]; exact List.mem_cons_self ..))
    · simp only [body3, Bool.and_eq_true] at hb
      rcases List.mem_append.1 hq with hq | hq
      · exact ihy _ _ _ _ hb.1.2 hS hB
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hq))) q hq
      · exact ihn _ _ _ _ hb.2 hS hB
          (fun q hq => hL q (by rw [litWalk2]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hq))) q hq
  all_goals
    intro cs bufs scope lits hb hS hB hL q hq
    first
      | (simp [body3] at hb; done)
      | (simp only [litWalk2, List.mem_singleton] at hq
         subst hq
         exact litPt_head hb hS hB (hL _ (by simp [litWalk2])))

/-- **The walk facts of an `Accepted2` block**: the immediates, the point
in the walk, the bindings' types (`EnvTy2`), grouping (`GrpL`) and register
bases (`LocBaseRegAt`). -/
theorem walk2_ofAccepted2 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {cx : Scc.Lower.Ctx}
    (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : Scc.Lower.isPrintExt d = false)
    (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL"))
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body,
      ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ InWalk2 cx [(d.arg, d.argTy, ps)] n d.body q.1 ∧
        EnvTy2 q ∧ GrpL q.2.1 ∧ LocBaseRegAt (ofEnv2 q.2.1) q.1 := by
  intro q hq
  obtain ⟨hI, hW⟩ := walk_imms2Of hp hprog hext hd hne hnl hps hpl n q hq
  obtain ⟨hcx, hlay, href, -, cx2, hb, harg⟩ := decl2_setup hp hprog hext hd hne hnl
  obtain ⟨_, _, _, _, _, _, _, _, hT, hE, _⟩ := walk_relB_decl hlay href hcx hd hb harg hps hpl n q hq
  exact ⟨hI, hW, fun b hb => ⟨(hE b hb).1, (hE b hb).2.1, hT b hb⟩,
    fun x b hb => (hE b (List.mem_of_find?_eq_some hb)).2.2.1,
    fun y _ ty pls h => locBase_of_envBOk hE y ty pls h⟩

/-- **`LitPt` at every point of an `Accepted2` block's literal walk.** -/
theorem litPts_ofAccepted2 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hne : Scc.Lower.isPrintExt d = false) (hnl : ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL")) :
    ∀ q ∈ litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body, LitPt q := by
  obtain ⟨hlay, -, cx2, hb⟩ := decl2_src hp hd hne hnl
  refine litPts_walk cx2 d.body [] [] _ _ hb (fun y hy => ?_) (fun b n h => by cases h)
    (fun q hq => List.all_eq_true.mp hlay q (List.mem_flatMap.2 ⟨d, hd, hq⟩))
  by_cases hu : d.argTy = .unit
  · simp [params2, hu] at hy
  · have hp2 : params2 d = [d.arg] := by simp [params2, hu]
    rw [hp2] at hy ⊢
    simp only [List.mem_singleton] at hy
    subst hy
    simp

/-- **A compiled block of an `Accepted3a` program** (`compiled2_facts`). -/
theorem compiled2_facts {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) :
    d ∈ p ∧ Scc.Lower.isPrintExt d = false ∧ ¬(Scc.Lower.hasPrint p = true ∧ d.name = "printL") := by
  simp only [compiled2, List.mem_filter, Bool.not_eq_true'] at hd
  obtain ⟨hd, hc⟩ := hd
  have hne := isPrintExt_false_of_compiled hd hc
  refine ⟨hd, hne, ?_⟩
  obtain ⟨-, -, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  rintro ⟨hpr, hnm⟩
  obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d hd
  unfold Scc.Lower.decl3 at hE
  simp only [hne, hpr, hnm, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_self_eq_true] at hE
  have hx : Scc.Frontend.externOf d = some .print := by
    unfold Scc.Frontend.externOf
    simp [hnm, hE]
  have : ((Scc.Frontend.externs p).any (·.1 == d.name)) = true :=
    List.any_eq_true.2 ⟨(d.name, .print), List.mem_filterMap.2 ⟨d, hd, by rw [hx]; rfl⟩, by simp⟩
  rw [hc] at this; cases this

/-- **A compiled block's source code facts** (`FnCode2`'s `hWk`, `hcnt`,
`hxchg`) from `Accepted2` and `Walk2Facts`: the immediates `imms2Of p`
(`immIn_imms2Of`), the walk predicate `TailOf · d.body`
(`lowerEnvs2_tail`), the pairs' counts (`countsOk2_decl`) and the lane
stores' range (`xchgsB_of_body2`). -/
theorem walk2_src {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {obj : Scc.ObjLayout} {d : Decl}
    (hd : d ∈ compiled2 p) {w : Low2} (hL : LowC2 p obj d w) (hW : Walk2Facts p obj d w.na) :
    (∀ q ∈ lowerEnvs2 (lcx2 p obj d) (Spike.Lib.LowerShape.env2 d w.na) 0 d.body,
      ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ TailOf q.1 d.body ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
        LocBaseRegAt (ofEnv2 q.2.1) q.1) ∧
    Scc.Lower.countsB p [] [] (lits2 d) d.body = true ∧ xchgsB [] [] d.body = true := by
  obtain ⟨hdp, hne, hnl⟩ := compiled2_facts hp hd
  have hext := externs_unit ((Spike.Lib.LowerShape.acc3_parts hp).2.1)
  have hps : ∀ o ∈ (Spike.Lib.LowerShape.paramsR d w.na).map Operand.reg, IsReg o := by
    intro o ho
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho
    exact ⟨r, rfl⟩
  have hpl : Scc.Obj.valWords d.argTy = some ((Spike.Lib.LowerShape.paramsR d w.na).map Operand.reg).length := by
    rw [hL.1]; simp [Spike.Lib.LowerShape.paramsR]
  have himm := immIn_imms2Of hp (cx := lcx2 p obj d) rfl hext hdp hne hnl hps hpl 0
  obtain ⟨-, -, -, -, cx2, hb, -⟩ := decl2_setup hp (cx := lcx2 p obj d) rfl hext hdp hne hnl
  have hcnt := (Spike.Lib.LowerShape.acc3_parts hp).2.2.2.2.2.2.2.2.1
  refine ⟨fun q hq => ⟨immIn_ofEnv2 (himm q hq), lowerEnvs2_tail _ _ _ q hq, hW.1 q hq⟩,
    countsOk2_decl hcnt hdp hne hnl, xchgsB_of_body2 _ [] [] _ (fun _ _ h => by cases h) hb⟩

/-- **`Walk2Facts` of a compiled block of an `Accepted2` program**: the
bindings' facts (`walk2_ofAccepted2`), the literal walk's `LitPt`
(`litPts_ofAccepted2`) and its `ret`s' layouts (`ret_layout`, `callsOk2`). -/
theorem walk2Facts_ofAccepted2 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {obj : Scc.ObjLayout}
    {d : Decl} (hd : d ∈ compiled2 p) {na : Nat} (hna : Scc.Obj.valWords d.argTy = some na) :
    Walk2Facts p obj d na := by
  obtain ⟨hdp, hne, hnl⟩ := compiled2_facts hp hd
  have hext := externs_unit ((Spike.Lib.LowerShape.acc3_parts hp).2.1)
  have hps : ∀ o ∈ (Spike.Lib.LowerShape.paramsR d na).map Operand.reg, IsReg o := by
    intro o ho
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho
    exact ⟨r, rfl⟩
  have hpl : Scc.Obj.valWords d.argTy = some ((Spike.Lib.LowerShape.paramsR d na).map Operand.reg).length := by
    rw [hna]; simp [Spike.Lib.LowerShape.paramsR]
  have hc : Scc.Lower.callsOk2 p = true := (Spike.Lib.LowerShape.acc3_parts hp).2.2.2.2.2.1
  refine ⟨fun q hq => ?_, litPts_ofAccepted2 hp hdp hne hnl, fun a lits' hq => ret_layout hc hdp hq⟩
  obtain ⟨-, -, hT, hG, hB⟩ := walk2_ofAccepted2 hp (cx := lcx2 p obj d) rfl hext hdp hne hnl hps hpl 0 q hq
  exact ⟨hT, hG, hB⟩

/-- **The literal walk's calls of a compiled block of an `Accepted2`
program** at their callees' parameter layouts (`CallLk`, `callsOk2`). -/
theorem callLk_ofAccepted2 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) :
    ∀ q ∈ litWalk2 p (lits2 d) d.body, CallLk p q := by
  obtain ⟨hdp, -, -⟩ := compiled2_facts hp hd
  exact callLk_of (Spike.Lib.LowerShape.acc3_parts hp).2.2.2.2.2.1 hdp

/-- **The literal walk's tail calls of a compiled block of an `Accepted3a`
program** at their callees' parameter layouts, the operand in the walk's
layouts (`TailLk`: `tailsOk3`, and `LitPt`'s head atoms). -/
theorem tailLk_ofAccepted3a {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) :
    ∀ q ∈ litWalk2 p (lits2 d) d.body, TailLk p q := by
  obtain ⟨hdp, hne, hnl⟩ := compiled2_facts hp hd
  have ht : Scc.Lower.tailsOk3 p = true := by
    simp only [Scc.Lower.Accepted3a, Bool.and_eq_true] at hp
    exact hp.1.1.1.2
  intro q hq g is a ts he
  have hpt := litPts_ofAccepted2 hp hdp hne hnl q hq
  refine ⟨hpt.1 a (by rw [he]; simp [headAtoms]), ?_⟩
  have h1 := List.all_eq_true.mp ht d hdp
  have h2 := List.all_eq_true.mp h1 q hq
  rw [he] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact h2.1

/-- **A compiled block's source code facts from `Accepted2` alone**:
`walk2_src` at `walk2Facts_ofAccepted2`. -/
theorem walk2_srcA {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {obj : Scc.ObjLayout} {d : Decl}
    (hd : d ∈ compiled2 p) {w : Low2} (hL : LowC2 p obj d w) :
    (∀ q ∈ lowerEnvs2 (lcx2 p obj d) (Spike.Lib.LowerShape.env2 d w.na) 0 d.body,
      ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ TailOf q.1 d.body ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
        LocBaseRegAt (ofEnv2 q.2.1) q.1) ∧
    Scc.Lower.countsB p [] [] (lits2 d) d.body = true ∧ xchgsB [] [] d.body = true :=
  walk2_src hp hd hL (walk2Facts_ofAccepted2 hp hd hL.1)

end Spike.Lib.LowerNode.W3

/-- info: 'Spike.Lib.LowerNode.W3.tailLk_ofAccepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.W3.tailLk_ofAccepted3a
