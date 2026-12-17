import WeakCore.TermAllocX
import WeakCore.TermAllocTOutT
import WeakCore.TermAllocStepR
import WeakCore.TermFootNF

/-! # TermAllocXN (Lend): the footprint X-chain at an alloc move, `FootNCE` producers

Alloc twins of the `FootNCE` producers: `allocRes_N` (`TermFootNF.tstepM_newBufN`, from
`allocRes_footprint`) and `allocRes_MRN` (`TermFootNP.tstepMR_newBufN`, from `allocRes_MR`). Each adds the
`FootNCE` proof `footNCE_of_efoot` at whatever witness the base lemma gives: the old memory has no message at the fresh
label (no promise is outstanding) and the new cells hold numbers, so `allocBufL` writes no pointer.
-/

namespace TermAllocX
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermPlant TermFootNC
open TermFootNP TermFootNF TermAllocStep
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- `allocBufL` grows memory at `lbl` only (`allocBuf_grows`' twin). -/
theorem allocBufL_growsX (lbl : AllocLabel) (n : Nat) (vals : List WeakMem.Val) (s : St) :
    GrowsAt s.mem (allocBufL lbl n vals s).1.mem lbl ∧ (allocBufL lbl n vals s).1.promises = s.promises ∧
      (allocBufL lbl n vals s).1.nalloc = s.nalloc + 1 := by
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, vals.getD j .undef, 0⟩
  have hM : (allocBufL lbl n vals s).1.mem = (List.range n).foldl (fun m j => m.push (f j)) s.mem := rfl
  refine ⟨⟨?_, fun t ht => ?_, fun t m ht hm => ?_⟩, rfl, rfl⟩
  · rw [hM, fold_size]; omega
  · rw [hM, fold_get]; simp [ht]
  · rw [hM, fold_get] at hm
    have h0 : ¬ t < s.mem.size := by omega
    simp only [h0, ite_false] at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; rfl
    · cases hm

/-- `allocBufL` writes only values naming labels in `L` (`TermBNamed.allocBuf_wrV`'s twin). -/
theorem allocBufL_wrV {L : AllocLabel → Prop} (lbl : AllocLabel) (n : Nat) (vals : List WeakMem.Val) (s : St)
    (hz : ∀ v ∈ vals, TermBNamed.NV L v) : TermBNamed.WrV L s (allocBufL lbl n vals s).1 := by
  unfold allocBufL
  refine TermBNamed.WrVM.fold n _ fun j => ?_
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases hg : vals[j]? with
  | none => exact TermBNamed.nv_undef _
  | some v => exact hz v (List.mem_of_getElem? hg)

/-- **`FootNCE` at any footprint witness of an alloc move**: before the move no message sits at the fresh
label (`FreshLP`: such messages are promises, and there are none), and every message the move pushes holds a number
(`allocVals_num`), so `allocBufL` writes no pointer; the only new cell of `E'` is the fresh label (`EFootB`). -/
theorem footNCE_of_efoot {W : Ty → Prop} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {r : Memory × List Ts × TTh} {E E' : TEnv}
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) (hF : EFootB W g E E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2))
    (hm : MemInv g E (stOf mem pairs th)) : FootNCE E E' r := by
  have hlab : ∀ l, E'.sto l ≠ none → E.sto l = none → l = freshLabel g.lbase g.n g.i th.nalloc := by
    intro l h1 h0
    rcases hF.2.2.1 l with e | ⟨⟨j, hj1, hj2, hl⟩, -⟩
    · exact absurd (e.trans h0) h1
    · have hn : r.2.2.nalloc = th.nalloc + 1 := TermAllocTOut.allocRes_nalloc hA
      have : j = th.nalloc := by
        have h2 : j < r.2.2.nalloc := hj2
        have h1' : th.nalloc ≤ j := hj1
        omega
      rw [hl, this]
  obtain ⟨hmo, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨-, hfresh, -, -, -⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  obtain ⟨x, nm, a, e, τ, m, us, vals, -, -, hp, rfl, hV⟩ := hA
  have hw := allocBufL_wrV (L := fun _ => False) (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals
    (stOf mem pairs th) (fun v hv => by obtain ⟨q, rfl⟩ := allocVals_num hV v hv; exact TermBNamed.nv_num _ q)
  have hg := (allocBufL_growsX (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1
  have hold : ∀ (t : Nat) (m0 : Msg), mem[t]? = some m0 → m0.loc.label ≠ freshLabel g.lbase g.n g.i th.nalloc := by
    intro t m0 h0 hl
    have := hfresh t m0 h0 hl
    rw [show (stOf mem pairs th).promises = th.promises from rfl, hp] at this
    exact List.not_mem_nil this
  refine ⟨fun q hq m0 cl h0 hc hn => ?_, fun v mv cl o hv hP hc hn ho hT => ?_⟩
  · have hlt : q < mem.size := Nat.lt_of_succ_lt (hmo.2.2 q hq)
    dsimp only at h0
    rw [hg.2.1 q hlt] at h0
    exact absurd (hlab _ (by rw [hc]; exact Option.some_ne_none _) hn) (hold q m0 h0)
  · rcases hw v mv hv hP with ⟨h1, -⟩ | h1
    · exact absurd (hlab _ (by rw [hc]; exact Option.some_ne_none _) hn) (hold v mv h1)
    · exact Or.inl fun a g h => h1 a g h

/-- (X) **`tstepM_newBufN`'s alloc twin**: an alloc move's result keeps `ThInvMF`, with `FootNCE` on the witness
(`allocRes_footprint`, plus `footNCE_of_efoot`). The arguments are `allocRes_footprint`'s, in its order. -/
theorem allocRes_N {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {cx : Cx} {ρ : Nat → Nat}
    {η : TEnv} {r : Memory × List Ts × TTh}
    (hp : g.p = p)
    (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hRP : RetPw th.σs th.stack cx.ret) (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ThInvMFQ (fun E' => FootNCE (CE η) E' r) p g (CE η) (stOf mem pairs th) r.1 r.2.1 r.2.2 := by
  obtain ⟨E', hF, -, hT', hm', -⟩ := allocRes_footprint hp hT hi hE htv hm hbf hRP hTy hDy hA
  exact ⟨E', footNCE_of_efoot hA hF.1 hm, hF.1, hT', hm'⟩

/-- (X) **`tstepMR_newBufN`'s alloc twin**: `allocRes_MR` with `FootNCE` on the witness
(`footNCE_of_efoot`). The arguments are `allocRes_MR`'s, in its order. -/
theorem allocRes_MRN {Sp : AllocLabel → List Res} {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs H : Res} {r : Memory × List Ts × TTh}
    (hp : g.p = p)
    (hT : TypedK p η cx th.term) (hi : FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hH : MemHeldL (CE η) (stOf mem pairs th) H Sp) (hRP : RetPw th.σs th.stack cx.ret)
    (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ Tot H', ThInvMKQ (fun E' => FootNCE (CE η) E' r) p g (CE η) (stOf mem pairs th) Sp r.1 r.2.1 r.2.2 Tot H' ∧
      FreshIn g (stOf mem pairs th).nalloc (stOf r.1 r.2.1 r.2.2).nalloc (freshLabel g.lbase g.n g.i th.nalloc) ∧
      Tot + H' ≤ Rf + Rs + H + Res.one (.own (freshLabel g.lbase g.n g.i th.nalloc)) := by
  obtain ⟨Tot, H', ⟨E', hK⟩, h2, h3⟩ := TermAllocStepR.allocRes_MR hp hT hi hE htv hm hbf hH hRP hTy hDy hA
  exact ⟨Tot, H', ⟨E', footNCE_of_efoot hA hK.1 hm, hK⟩, h2, h3⟩

end TermAllocX

#print axioms TermAllocX.allocBufL_growsX
#print axioms TermAllocX.allocBufL_wrV
#print axioms TermAllocX.footNCE_of_efoot
#print axioms TermAllocX.allocRes_N
#print axioms TermAllocX.allocRes_MRN
