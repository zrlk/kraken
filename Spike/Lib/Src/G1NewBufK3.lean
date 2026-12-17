/-
**A compiled block's allocation's count for an `Accepted3a` program**
(the twins of `Spike/Lib/Src/G1NewBufK.lean`'s `newBufK_of_accepted2`,
`newBufKv_of_accepted2`): only the setup block allocates (`main2` and
`plain3` check their bodies at a context without allocations), and `decl3`
checks it by `setup2`, a `body2` body, so `newBufK_walk` applies as for
`Accepted2`.

- `newBuf_rodata3`: an allocating compiled block is the setup block, a
  `setup2` body;
- `newBufK_of_accepted3a`, `newBufKv_of_accepted3a`: the count's facts.
-/
import Spike.Lib.Src.G1NewBufK
import Spike.Lib.Src.ImmsMeTail3
import Spike.Lib.Src.MainNoBuf3
import Spike.Lib.LowerC3IR

namespace Spike.Lib.LowerNode

set_option autoImplicit false

open CoreLang CoreTerm
open Scc.Lower (LitV litWalk2 litWalks2 body2 Cx2 elem2 params2 shapeOf wordLit imms2Of immsCoherent2)
open Scc.Lower.Inv (atomV)

/-- **An allocating compiled block of an `Accepted3a` program is the setup
block**: at an allocation on the `j`th compiled block's walk, the program has
a setup block and the block's body passes `body2` at a context (`setup2`'s). -/
theorem newBuf_rodata3 {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {x : String} {cn : At} {τ : Ty} {e : Expr}
    (ht : TailAt2 p j (.let_ x (.newBuf cn τ) e)) :
    ∃ cx2 : Cx2, body2 cx2 [] [] [] d.body = true := by
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 (List.mem_of_getElem? hd)
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hnd, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) d hdp
  by_cases hn : d.name = "main"
  · exact absurd ht (main_noNewBufT3 hp hd hn _ _ _ _)
  have hx : (Scc.Lower.hasPrint p && d.name == "printL") = false := by
    cases hh : Scc.Lower.hasPrint p <;> simp_all
  have hm : (d.name == "main") = false := by simpa using hn
  unfold Scc.Lower.decl3 at hE
  simp only [hne, hx, hm, Bool.false_eq_true, ↓reduceIte] at hE
  have hplain : ∀ {E' excl : List String} {ext : Bool} {T : List String},
      Scc.Lower.plain3 E' excl ext T d = true → False := by
    intro E' excl ext T h
    simp only [Scc.Lower.plain3, Bool.and_eq_true] at h
    exact body3_noNewBuf rfl (ht d hd) h.2
  split at hE
  · split at hE
    · simp only [Scc.Lower.setup2, Bool.and_eq_true] at hE
      exact ⟨_, hE.2⟩
    · exact (hplain hE).elim
  · exact (hplain hE).elim

/-- **A compiled block's allocation's count** in an `Accepted3a` program
(`newBufK_of_accepted2`'s statement): the element one word and the count a
literal or an immediate of `imms2Of p` in `[1, 2 ^ 28)` (`newBuf_rodata3`,
`newBufK_walk`, `immsCoherent2`). -/
theorem newBufK_of_accepted3a {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {x : String} {cn : At} {τ : Ty} {e : Expr}
    (ht : TailAt2 p j (.let_ x (.newBuf cn τ) e)) :
    elem2 τ = true ∧ ∃ k, 1 ≤ k ∧ k < 2 ^ 28 ∧
      (cn = .lit k ∨ ∃ y, cn = .var y ∧ imms2Of p (.let_ x (.newBuf cn τ) e) y 0 = some k) := by
  have hdp := (List.mem_filter.1 (List.mem_of_getElem? hd)).1
  obtain ⟨cx2, hb⟩ := newBuf_rodata3 hp hd ht
  obtain ⟨lits', k, hm, hel, hk1, hk2, hc⟩ :=
    newBufK_walk p cx2 (ht d hd) [] [] _ ((params2 d).map (·, shapeOf d.argTy)) hb (fun _ _ h => by cases h)
  refine ⟨hel, k, hk1, hk2, ?_⟩
  rcases hc with hc | ⟨y, rfl, hy⟩
  · exact .inl hc
  · refine .inr ⟨y, rfl, ?_⟩
    have hco : immsCoherent2 p = true := (Spike.Lib.LowerShape.acc3_parts hp).2.2.2.2.2.2.2.2.2.2
    have hw : (Expr.let_ x (.newBuf (.var y) τ) e, lits') ∈ litWalks2 p := List.mem_flatMap.2 ⟨d, hdp, hm⟩
    have hq := List.all_eq_true.mp (List.all_eq_true.mp hco _ hw) _ (lookup_mem' hy)
    have := List.all_eq_true.mp hq 0 (List.mem_range.2 (by simp [LitV.words]))
    have hwl : wordLit lits' y 0 = some k := by simp [wordLit, hy, LitV.words]
    simp only [hwl, beq_iff_eq] at this
    exact this

/-- **The lowering's immediate count at a compiled block's allocation** in
an `Accepted3a` program (`newBufKv_of_accepted2`'s statement:
`newBufK_of_accepted3a`, the theorem's table `imms2Of p` there by
`imms2Me_tailAt3`). -/
theorem newBufKv_of_accepted3a {p : Prog} (hp : Scc.Lower.Accepted3a p = true) {Λ : Scc.Sem.Layout}
    {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {x : String} {cn : At} {τ : Ty} {e : Expr}
    (ht : TailAt2 p j (.let_ x (.newBuf cn τ) e)) {env : Scc.Lower.Env} (hg : GrpL env)
    (hi : ImmIn (imms2Me Λ p) (ofEnv2 env) (.let_ x (.newBuf cn τ) e))
    {tk : Ty} {kv : UInt64} (hat : atomV env cn = some (tk, [.imm kv])) :
    1 ≤ kv.toNat ∧ kv.toNat < 2 ^ 28 := by
  obtain ⟨-, k, hk1, hk2, hc⟩ := newBufK_of_accepted3a hp hd ht
  suffices kv.toNat = k by omega
  rcases hc with rfl | ⟨y, rfl, hy⟩
  · have h0 := Spike.Lib.LowerShape.atomV_lit hat
    obtain ⟨-, h2⟩ := Prod.mk.inj h0
    obtain ⟨h3, -⟩ := List.cons.inj h2
    have hk : kv = UInt64.ofNat k := Scc.IR.Operand.imm.inj h3
    subst hk
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨b, hb, hv⟩ := Spike.Lib.LowerShape.atomV_var hat
    obtain ⟨rfl, hw⟩ := Prod.mk.inj hv.symm
    obtain ⟨pls, hpl⟩ := Option.isSome_iff_exists.mp (hg _ _ hb)
    rw [hw] at hpl
    have h1 := group_one hpl
    have hl : Spike.Lib.Form.lookupS (ofEnv2 env) y = some (b.2.1, [.one (.imm kv)]) := by
      rw [lookupS_ofEnv2, hb]; simp [hw, hpl, h1]
    have h2 := hi y 0 kv (by rw [hl]; rfl)
    rw [imms2Me_tailAt3 hp hd ht, hy] at h2
    exact (Option.some.inj h2).symm

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.newBuf_rodata3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.newBuf_rodata3

/-- info: 'Spike.Lib.LowerNode.newBufK_of_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.newBufK_of_accepted3a

/-- info: 'Spike.Lib.LowerNode.newBufKv_of_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.newBufKv_of_accepted3a
