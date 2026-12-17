import WeakCore.TermAllocTOutT
import WeakCore.TermFootBPKB
import WeakCore.TermMainDefs
import WeakCore.TermAllocXN

/-! # TermAllocTOut (Lend): the stepper output at an alloc move

The alloc twin of the stepper export that `TermMain.stepAtCrS` reads
(`TermFootBPKB.tstepMCF_stepTKA_zfNBBN`'s per-result conclusion).  It is the allocating branch of
`TermFootBPK.tstepMCF_stepTKA_zfNBCN` on the `newBuf` producer chain of `tstepMCF_stepKAB`
(`cNQ ∘ addB1 ∘ mc_liftFN ∘ tstepMR_newBufN`), with the producer (`allocRes_MRN`) for an
`AllocRes` result in place of `r ∈ tstep …`.  At an alloc term there is no `bufInit`, `publish`,
`region`, `intoRgn`, `new` or op atom, so `BiOut`, `KeepQRSB`'s cover, `FootBP`'s publish clause and
`NewCellSto` hold outright; the drop list is `[]` and the plant credit `plh` is `0`. -/

namespace TermAllocTOut
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermPiece TermPlant TermFootNC
  TermFootNP TermFootNK TermFootBP0 TermFootBPP
open TermOwnG0Defs TermMain TermPtrRts
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- (twin of `TermFootBP0.footB1_newBuf`) An alloc result binds an `own` buffer locative, which counts no
word. -/
theorem footB1_alloc {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh} {E' : TEnv}
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) : FootB1 g th.nalloc th.env r E' := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, -, -, -, rfl, -⟩ := hA
  refine footB1_cons (b0 := (x, _, _)) rfl fun l _ w hw _ => ?_
  simp [pubWords, sNo, mPub] at hw

/-- The term shape of an alloc result rules out every non-allocating stepper case. -/
theorem allocRes_term {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) :
    (∀ x b i v e, th.term ≠ .let_ x (.bufInit b i v) e) ∧ (∀ x a e, th.term ≠ .let_ x (.publish a) e) ∧
      (∀ a rn pn tn e, th.term ≠ .region a rn pn tn e) ∧ (∀ x r a e, th.term ≠ .let_ x (.intoRgn r a) e) ∧
      (∀ x a T e, th.term ≠ .let_ x (.new a (some T)) e) ∧ opAtomP th.term = none ∧
      ∀ cx, ¬ PubShape cx th := by
  obtain ⟨_, _, _, _, _, _, _, _, hterm, -⟩ := hA
  refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_,
    fun _ _ _ _ h => ?_, by rw [hterm]; rfl, fun cx hq => ?_⟩
  all_goals first
    | (rw [hterm] at h; cases h)
    | exact hq.elim (fun ⟨_, _, _, _, _, _, _, h, _⟩ => by rw [hterm] at h; cases h)
        (fun ⟨_, _, _, _, _, _, h, _⟩ => by rw [hterm] at h; cases h)

/-- An alloc result keeps the thread's promises. -/
theorem allocRes_promSub {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : ∀ t, t ∈ r.2.2.promises → t ∈ (stOf mem pairs th).promises := by
  obtain ⟨-, -, hp, -⟩ := allocRes_shapeT hA
  intro t ht
  rw [hp] at ht
  exact ht

/-- (twin of the allocating branch of `TermFootBPK.tstepMCF_stepTKA_zfNBCN`, at `KP := KeepQRSB`, as
`TermFootBPKB.tstepMCF_stepTKA_zfNBBN` instantiates it) **The stepper output at an alloc result**, from the
`TermFootNP` producer's per-result output `hK` (`tstepMR_newBufN`'s shape; `allocRes_MRN`) at the
`zf`-extended `G` and the split holding `Sp` of `hH`. -/
theorem allocMCF_of {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {Rf Rs H : Res} {cr db : Ts → Res} {r : Memory × List Ts × TTh}
    {Sp : AllocLabel → List Res} {l : AllocLabel}
    (hm : MemInv g (CE η) (stOf mem pairs th)) (hC : PromCrK (CE η) (stOf mem pairs th) cr db)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hK : ∃ Tot H', ThInvMKQ (fun E' => FootNCE (CE η) E' r) p
        { g with zf := fun l => (CE η).pfr l ≠ none ∧ (CE η).ini l ≤ (CE η).rini l } (CE η) (stOf mem pairs th) Sp
        r.1 r.2.1 r.2.2 Tot H' ∧
      FreshIn { g with zf := fun l => (CE η).pfr l ≠ none ∧ (CE η).ini l ≤ (CE η).rini l }
        (stOf mem pairs th).nalloc (stOf r.1 r.2.1 r.2.2).nalloc l ∧
      Tot + H' ≤ Rf + Rs + H + Res.one (.own l))
    (hz0 : ∀ l, ¬ g.zf l := by exact fun _ h => h) :
    ∃ Tot H' C F cr' db' Gd plh,
      ThInvMCFQK (fun E' => BiOut th E' ∧ KeepQRSB (CE η) E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) th cr cr' plh ∧
          IniFixZ { g with zf := fun l => (CE η).pfr l ≠ none ∧ (CE η).ini l ≤ (CE η).rini l } (CE η) E'
            (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧ FootNCE (CE η) E' r ∧ FootBP g E' th r ∧ NewCellSto g ρ η th E')
        p g (CE η) (stOf mem pairs th) r.1 r.2.1 r.2.2 Tot H' cr' db' ∧
      MintStep g η (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) C F ∧ ClaimAtP th C F ∧
      Drop (CE η) (stOf mem pairs th) Gd ∧
      Tot + H' + pSum (stOf r.1 r.2.1 r.2.2) cr' + pSum (stOf mem pairs th) db + C + Res.sum (Gd.map GdE.R) +
          pSum (stOf r.1 r.2.1 r.2.2) plh ≤
        Rf + Rs + H + pSum (stOf mem pairs th) cr + pSum (stOf r.1 r.2.1 r.2.2) db' + F ∧
      (PubShape cx th → GdCovT (CE η) (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) Gd th) ∧
        (¬ PubShape cx th → Gd = []) := by
  obtain ⟨hnb, hnp, hnrg, hni, hnw, hnopA, hps0⟩ := allocRes_term hA
  have hps : ¬ PubShape cx th := hps0 cx
  have hC' := PromCrP_drop hC.toP
  obtain ⟨Tot0, H0, hK1, hf, hle⟩ := hK
  obtain ⟨Tot, H', C, F, h1, h2N, h3⟩ :=
    mc_ofKFQ (g := { g with zf := fun l => (CE η).pfr l ≠ none ∧ (CE η).ini l ≤ (CE η).rini l })
      hm hC' hK1 (.alloc hf (FreshIn_sto hm.2.2.2.1 hf)) hle
  have h2 := h2N.toM
  have hcl := h2N.claimAt th.term
  have h1' := ThInvMCFSQ.mono (Q' := fun E' => (FootNCE (CE η) E' r ∧ FootB1 g th.nalloc th.env r E') ∧
      NewCellSto g ρ η th E') (fun E' hq => ⟨⟨hq, footB1_alloc (E' := E') hA⟩,
    NewCellSto_vac (g := g) (ρ := ρ) (η := η) (E' := E') hnw⟩) h1
  obtain ⟨cr', hA', hsw, -⟩ := ThInvMCFSQ.toKA (th0 := th) h1' (allocRes_promSub hA)
  obtain ⟨E', hq, hF, hR⟩ := (ThInvMCFSQK.mono (Q' := fun E' => BiOut th E' ∧
    KeepQRSB (CE η) E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) th cr cr' (fun _ => .zero) ∧
      ((FootNCE (CE η) E' r ∧ FootB1 g th.nalloc th.env r E') ∧ NewCellSto g ρ η th E'))
    (fun E' hk => ⟨biOut_nb hnb, keepQRSB_of_nb hnb (keepQRS_of_keepQ hk.2 (covS_nil (RepinCovU_nop hnopA))
      (fulP_nop hnopA) (rcKeepP_nop hnopA) (pubKeep_np hnp hnrg hni)), hk.1⟩) hA').toFQK
  refine ⟨Tot, H', C, F, cr', db, [], fun _ => .zero, ⟨E', ⟨hq.1, hq.2.1, hF.iniFixZ, hq.2.2.1.1,
      ⟨hq.2.2.1.2, fun l hl => absurd hl (pubAt_nopub hnp hnrg hni)⟩, hq.2.2.2⟩, efootDrop hz0 hF, hR⟩,
    mintStepDrop h2, ClaimAtP.of_not hcl (fun x a e h => hnp x a e h) hnrg hni, Drop_nil,
    le_plh0 (G_nil (Res.le_def.2 fun k => ?_)), fun h => absurd h hps, fun _ => rfl⟩
  have e1 := h3 k
  have e2 := hsw k
  simp only [Res.add_apply] at e1 e2 ⊢
  omega

/-- (twin of `WrIniC.wrA`'s conclusion) An alloc result writes only cells at its fresh label: an old message is
kept and is no promise (the mover has none). -/
theorem wrSiteA_alloc {g : G} {E : TEnv} {mem : Memory} {pairs : List Ts} {th : TTh}
    {r : Memory × List Ts × TTh} (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    TermTyped.WrSiteA g E mem pairs th r := by
  obtain ⟨-, -, -, hp, hold, -⟩ := allocRes_shapeT hA
  intro t m _ hm
  by_cases hlt : t < mem.size
  · refine .inl ⟨by rw [hp]; simp, ?_⟩
    rw [← hold t hlt]
    exact hm
  · exact .inr (.inl (allocRes_freshT hA t m (Nat.le_of_not_lt hlt) hm))

/-- (twin of `TermMain.sysInv_threadRPW`'s `hWL`: `wrLocA2_of ∘ WrIniC.wrA`) **`WrLocA2` at an alloc result**,
at every anchor (no `bufInit`). -/
theorem allocWLT {g : G} {E E' : TEnv} {mem : Memory} {pairs : List Ts} {th : TTh}
    {r : Memory × List Ts × TTh} (hA : AllocRes g.lbase g.n g.i mem pairs th r) (E0 : TEnv) :
    TermTyped.WrLocA2 E0 g E E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) :=
  TermTyped.wrLocA2_of (wrSiteA_alloc hA) (fun x bb ib v e ht => absurd ht ((allocRes_term hA).1 x bb ib v e)) E0

/-- (twin of `TermPromNU.promNU_thread`) **An alloc move keeps `PromNotUndef`**: old messages are kept and the
mover has no promise. -/
theorem promNU_alloc {c c' : Cfg} {i : Nat} (h : PromNotUndef c) (hplt : TermSys.AllPromLt c) (hc : AllocMove c i c') :
    PromNotUndef c' := by
  obtain ⟨th, r, hth, hA, e1, -, e3, ho⟩ := allocMove_upd hc
  obtain ⟨-, -, hpr, -, hold, -⟩ := allocRes_shapeT hA
  have old : ∀ (q : Nat) (thq : TTh) (t : Ts) (m : Msg), c.ths[q]? = some thq → t ∈ thq.promises →
      c'.mem[t]? = some m → m.val ≠ .undef := by
    intro q thq t m hq ht hm
    have hlt : t < c.mem.size := hplt q thq t hq ht
    rw [e1, hold t hlt] at hm
    exact h q thq t m hq ht hm
  intro q thq t m hq ht hm
  by_cases hqi : q = i
  · subst hqi
    rw [e3] at hq; cases hq
    exact old q th t m hth (by rw [hpr] at ht; exact ht) hm
  · rw [ho q hqi] at hq
    exact old q thq t m hq ht hm

end TermAllocTOut

#print axioms TermAllocTOut.footB1_alloc
#print axioms TermAllocTOut.allocMCF_of
#print axioms TermAllocTOut.allocWLT
#print axioms TermAllocTOut.promNU_alloc
