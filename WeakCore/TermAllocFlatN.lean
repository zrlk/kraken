import WeakCore.NLayer
import WeakCore.TermAllocFlatE
set_option autoImplicit false
set_option maxErrors 100000
/-! (Lend) `allocRes_ABN`: the alloc twin of `tstepM_newBufABN` (NLayer :2903), by the N-transform of
`allocRes_AB` (RetPw ↦ RetPwN, ResumeB ↦ ResumeBN, ThInvMFB ↦ ThInvMFBN, `cnF` on the footprint).
-/

-- (Lend) alloc twin of NLayer tstepM_newBufABN
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat TermCut.Flat TermTyped.Flat TermBlkZ.Flat TermInterf.Flat TermPubW.Flat TermOwnX2.Flat TermOwnHeldQ.Flat TermOwnK1.Flat TermOwnK2.Flat TermOwnK3.Flat TermOwnK4.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
/-- (Lend) **An alloc move keeps the ♭N thread invariant**: the alloc twin of `tstepM_newBufABN` (twin argument
order; `hA : AllocRes …` in place of `hterm`/`hniA`; `hn` dropped, `hP`/`hPS` too, unused
once the return link is `hret ▸ hRP`).  Memory half: `allocRes_coreB`; typing: `allocExt_invB`; the
handle: as `tstepM_newBufAB`'s with `iv = m`: every cell holds a number (zero fill or take-back words,
`TermAllocStep.allocVals_num`), so all `m` slots are initialised for `lnNew` and `takeBack` alike.  The conclusion is `ThInvMFBN` (newBufBN's shape), not
`ThInvMFAB`: `FreshArr` names only `newBuf`/`devNew` terms (TermStep :3257). -/
theorem allocRes_ABN {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {r : Memory × List Ts × TTh}
    (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hT : Typed p cx th.term) (hCk : TermA4.CkW p η.wit cx th.term) (hi : FInvB g.lbase g.n g.i ρ η th.σs (ResumeBN g.lbase g.n g.i p th.stack) cx th.env)
    (hE : EnvOKB p η) (htv : TvOK cx) (hm : MemInvB g (CE η) (stOf mem pairs th)) (hRP : RetPwN th.σs th.stack cx.ret) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) :
    ThInvMFBN p g (CE η) (stOf mem pairs th) th r.1 r.2.1 r.2.2 := by
  have hA0 := hA
  obtain ⟨x, nm, a, e, τ, K, us, vals, hterm, hal, hpr, hr, hV, hx, hF, hM, -⟩ := allocRes_coreB hE hm hA0
  subst hr
  have hV' := hV
  obtain ⟨_, _, _, _, -, -, hd, hus, -, -⟩ := hV'
  obtain ⟨t, c₁, c', d, kI, hu, hsub, hb, hret, ⟨he, hck⟩, hsig2, hK, -, hnm⟩ :=
    allocExt_invB hT hCk hi hterm hal hV
  have htv1 := use_TvOK hu htv
  have htv' := (bind_TvOK hb htv1.1 (TermTv.extSig_tb _ _ (TermTv.ok_of_alloc hnm hd)) (TermTv.extSig_mg _ (TermTv.ok_of_alloc hnm hd))).1
  obtain ⟨hi1, -⟩ := use_FInvB (bkG := False) hu hi
  have hcl := (lendCell_groundF τ hd).2.1
  have hsubτ : ∀ (σs : List Ty) (c d : Nat), substTs σs c d τ = τ := (lendCell_groundF τ hd).2.2.2.2.2
  let lbl := freshLabel g.lbase g.n g.i th.nalloc
  let T := Ty.array (.lit K) τ
  let E' := allocEnvB η lbl K T
  let η' := η.withStoB E'.sto (bumpIni η.ini lbl K) (Ri := bumpIni η.rini lbl K)
  let R := allocBufL lbl (K * nWords us) vals (stOf mem pairs th)
  have hpw : R.2 = cst (.loc ⟨lbl, 0⟩ 0) := rfl
  have hpw' : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (K * nWords us) vals (stOf mem pairs th)).2
      = cst (.loc ⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩ 0) := rfl
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, -, hi0, hr0, hpf0⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hnone0 : (CE (η.withStoB η.sto (bumpIni η.ini lbl K) (Ri := bumpIni η.rini lbl K))).sto lbl = none := hnone
  refine ⟨E', cnF (fun l hl _ => have hne : l ≠ lbl := fun e => hl (by subst e; exact hnone0)
      ⟨Nat.le_of_eq (bumpIni_other _ _ _ _ hne), Nat.le_of_eq (bumpIni_other _ _ _ _ hne)⟩) hF, ⟨ρ, η', c', rfl, ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.extB hx⟩, ⟨he, hck⟩, htv',
    bind_FInvB hb (FInv_extB hE.2.1 hx hi1) ?_ ?_, by rw [hret]; exact hRP, hDy.letW hterm rfl⟩, hM⟩
  · -- the handle: a locative to the whole new buffer, all `K` slots initialised (tstepM_newBufAB's, iv = K)
    rw [hsig2]
    simp only [VRF, VRb2]
    refine ⟨Or.inr ⟨⟨lbl, 0⟩, ⟨T, some η.tid⟩, _, by first | rfl | simp [hpw, hpw', cst, Promises.TVal.mk0],
      (show E'.sto lbl = _ from allocE_eq), ?_, .refl, rfl, ?_⟩, ?_⟩
    · simp only [cl, clI_zero, hK, hcl]; exact AtOff.here (Or.inr ⟨K, _, rfl, by simp [hus]⟩)
    · intro N' e' h; left; exact ⟨by first | rfl | (simp only [cl, clI_zero, hK, hcl]; first | done | rfl), rfl⟩
    · refine ⟨fun a ha => ?_, fun hp => hp.elim (fun hp => by obtain ⟨_, _, h⟩ := hp; simp [pp] at h) (fun hq => by simp [RgnOwnE, TEnv.rgnTop, Ty.rgnLocHead] at hq)⟩
      have hav : a = ⟨lbl, 0⟩ := by
        simp [hpw, hpw', cst, Promises.TVal.mk0] at ha
        first | exact ha.symm | exact ha | simp_all
      subst hav
      show ev ρ _ ≤ min (bumpIni η.ini lbl K lbl) (bumpIni η.rini lbl K lbl)
      rw [bumpIni_self, bumpIni_self, show η.ini lbl = 0 from hi0, show η.rini lbl = 0 from hr0, hK]
      exact Nat.le_min.2 ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  · -- the layout of the handle (tstepM_newBufAB's last bullet)
    rw [hsig2]
    refine ⟨fun us' h => by simp [accs] at h; subst h; rfl, ?_, by simp [wc, accs], ?_, ?_⟩
    · first | (simp [skel, close, substTs, skelM, rf, hsubτ]; done) | (simp [skel, close, substTs, skelM, rf, hsubτ]; rfl)
    · simp only [Valid]; exact Or.inr ⟨⟨lbl, 0⟩, by first | rfl | simp [hpw, hpw', cst, Promises.TVal.mk0]⟩
    · first | (simp [close, substTs, lyt, anyB_zero, idxC, ofMs, modeC, hsubτ]; done) | (simp [close, substTs, lyt, anyB_zero, idxC, ofMs, modeC, hsubτ]; rfl)
end
end TermStep.Flat
