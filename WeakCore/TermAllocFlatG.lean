import WeakCore.GenLayer
import WeakCore.TermAllocStep
variable {glb gnum gi : Nat}  -- the ♭ layers' free supply geometry (as GenLayer/ELayer)
set_option autoImplicit false
set_option maxErrors 100000
/-! (Lend) ♭ twins for own take-back via `HavocStep.alloc`.
* `allocBufL_okPB`, `allocBufL_newOKB`, `PrivCoh_allocBufLB`, `memInv_allocBufLB`: ♭ ports of the base `allocBufL`
  lemmas (`TermAllocStep`), exactly as GenLayer's `allocBuf_okPB`/`allocBuf_newOKB`/
  `PrivCoh_allocBufB`/`memInv_allocBufZB` port TermStep's `allocBuf_*`.
* `takeW_VRF`, `takeW_ValOfB`, `allocVals_ValOfB`: the cell values of an alloc are ♭ memory values in every env.
* `allocExt_invB`: ♭ twin of `TermAllocStep.allocExt_inv` (Typed + CkW, `FInvB` at any continuation).
Imports only GenLayer + TermAllocStep, so KLayer-level ♭ modules (ShadowPubStep, BornU) can use it.
-/

-- ♭ port of TermAllocStep allocBufL_okP
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem allocBufL_okPB {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us)
    (hv : vals.length = N * nWords us ∧ ∀ j, j < N →
      ValOfB (allocE η lbl (.array (.lit N) e)) e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (hini : η.ini lbl ≤ N)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label = lbl → t ∈ s.promises)
    (hnone : η.sto lbl = none) (hpl : PromLt s) (hpp : ∀ t, t ∈ s.promises → t ∉ s.pairs)
    (hm : MemOKPB η s.mem s.pairs s.promises) (ho : OwnOKPFB η s.mem s.pairs s.vs s.promises)
    (hpf0 : η.pfr lbl = none) :
    MemOKPB (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.pairs s.promises ∧
      OwnOKPFB (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.pairs (allocBufL lbl (N * nWords us) vals s).1.vs s.promises ∧
      (allocBufL lbl (N * nWords us) vals s).2 = cst (.loc ⟨lbl, 0⟩ 0) := by
  generalize hw : nWords us = w at hv ⊢
  let n := N * w
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩
  have hM : (allocBufL lbl n vals s).1.mem = (List.range n).foldl (fun m j => m.push (f j)) s.mem :=
    allocBufL_mem lbl n vals s
  have hP : (allocBufL lbl n vals s).1.pairs = s.pairs := rfl
  have hV : (allocBufL lbl n vals s).1.vs.coh =
      fun b => if b.label = lbl ∧ b.offset < n then s.mem.size + b.offset else s.vs.coh b := rfl
  show MemOKPB _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs s.promises ∧
    OwnOKPFB _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs (allocBufL lbl n vals s).1.vs s.promises ∧
    (allocBufL lbl n vals s).2 = cst (.loc ⟨lbl, 0⟩ 0)
  have hget : ∀ t : Nat, (allocBufL lbl n vals s).1.mem[t]? =
      if t < s.mem.size then s.mem[t]? else if t < s.mem.size + n then some (f (t - s.mem.size)) else none := by
    intro t; rw [hM]; exact fold_get f n s.mem t
  have hsz : (allocBufL lbl n vals s).1.mem.size = s.mem.size + n := by rw [hM]; exact fold_size f n s.mem
  have hold : ∀ t, t < s.mem.size → (allocBufL lbl n vals s).1.mem[t]? = s.mem[t]? := fun t ht => by
    rw [hget t]; simp [ht]
  have hmono : ∀ {U : Ty} {vs : List Word}, ValOfB η U vs → ValOfB (allocE η lbl (.array (.lit N) e)) U vs :=
    fun h => ValOf_monoB (η₁ := η) (η₂ := allocE η lbl (.array (.lit N) e)) rfl rfl
      (fun _ _ h' => allocE_sub hnone h') (fun _ => Nat.le_refl _) h
  have hMem : MemOKPB (allocE η lbl (.array (.lit N) e)) (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs
      s.promises := by
    obtain ⟨h1, h2, h3⟩ := hm
    rw [hP]
    refine ⟨fun t m c hn ht hc => ?_, fun t m0 m1 c hp h0 h1' hc => ?_, fun t hp => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
      rw [hget t] at ht
      by_cases hlt : t < s.mem.size
      · simp only [hlt, ite_true] at ht
        rw [allocE_ne (fun e => hn (hfresh t m ht e))] at hc
        rcases h1 t m c hn ht hc with hu | hw'
        · exact Or.inl hu
        · exact Or.inr (WordOK_mapB hmono hw')
      · simp only [hlt, ite_false] at ht
        split at ht
        · rename_i hlt2
          simp only [Option.some.injEq] at ht; subst ht
          simp [f, offs, allocE] at hc; subst hc
          have hn0 : 0 < n := by omega
          have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => by simp [n, h] at hn0)
          have htn : t - s.mem.size < N * w := by omega
          have hj : (t - s.mem.size) / w < N := (Nat.div_lt_iff_lt_mul hw0).2 htn
          refine Or.inr ⟨(t - s.mem.size) / w * w, e, ((vals.map cst).drop ((t - s.mem.size) / w * w)).take w,
            (t - s.mem.size) % w, cst (bufValL vals (t - s.mem.size)),
            Or.inr ⟨N, us, (t - s.mem.size) / w, rfl, hus, hj, by rw [hw]⟩,
            ⟨hv.2 _ hj, ShapeC_of_wc (wc_of_accs hus)
              (by rw [hw]; exact slice_lenL (by rw [List.length_map]; exact hv.1) hj)⟩,
            slice_cellL hv.1 htn hw0, ⟨rfl, fun _ _ _ => Nat.zero_le _⟩, ?_⟩
          simp only [f, offs, Nat.zero_add]; exact Nat.div_add_mod' _ _
        · cases ht
    · have hl := h3 t hp
      rw [hold t (Nat.lt_of_succ_lt hl)] at h0
      rw [hold (t + 1) hl] at h1'
      rw [allocE_ne (fun e => hpp t (hfresh t m0 h0 e) hp)] at hc
      exact PairOK_mapB hmono (h2 t m0 m1 c hp h0 h1' hc)
    · rw [hsz]; exact Nat.lt_of_lt_of_le (h3 t hp) (Nat.le_add_right _ _)
  refine ⟨hMem, fun l' c' hc' hown' => ?_, rfl⟩
  by_cases hl : l' = lbl
  · subst hl
    rw [allocE_eq] at hc'; cases hc'
    have hrc : (allocE η l' (.array (.lit N) e)).rc l' ≤ (allocE η l' (.array (.lit N) e)).ini l' :=
      TEnv.rc_le_ini _ _
    refine ⟨(List.range n).map (fun j => cst (bufValL vals j)), Or.inr ?_, fun o v hov => LatestSF_of_LatestSB ?_,
      fun h => absurd hpf0 h⟩
    · refine ⟨N, e, us, rfl, hus, Nat.le_trans hrc hini, by simp [n, hw], fun j hj => ?_⟩
      have hjN : j < N := by have : (allocE η l' (.array (.lit N) e)).ini l' = η.ini l' := rfl; omega
      rw [range_map_bufValL (n := n) hv.1, hw]; exact hv.2 j hjN
    · obtain ⟨o, rfl⟩ : ∃ o' : Nat, o' = o := ⟨o, rfl⟩
      have ho' : o < n := by
        have := (List.getElem?_eq_some_iff.1 hov).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range ho'] at hov
      simp only [Option.map_some, Option.some.injEq] at hov; subst hov
      refine ⟨⟨f o, ?_, by simp [f, offs], rfl, fun _ _ _ => Nat.zero_le _⟩, fun hp => ?_,
        fun t m ht hm' hlo => ?_⟩
      · rw [hV, hget]; simp [ho']
      · rw [hV] at hp; simp [ho'] at hp
        exact Nat.not_lt.2 (Nat.le_add_right _ _) (hpl _ hp)
      · exfalso
        obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
        rw [hV] at ht; simp [ho'] at ht
        replace ht : s.mem.size + o < (t : Nat) := ht
        rw [hget t] at hm'
        have h0 : ¬ t < s.mem.size := by omega
        simp only [h0, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          revert hlo; simp [f, offs]; intro h; replace h : (t : Nat) - s.mem.size = o := h; omega
        · cases hm'
  · rw [allocE_ne hl] at hc'
    exact OwnCellF_frameB (ho l' c' hc' hown') hmono rfl rfl hold
      (fun t m ht hm' => by
        rw [hget t] at hm'
        simp only [Nat.not_lt.2 ht, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          intro e; apply hl; simpa [f, offs] using e.symm
        · cases hm')
      (fun o => by rw [hV]; simp [hl]) (fun _ h => h) (fun _ _ h _ _ => h) (fun _ h => h) hm.2.2
end
end TermStep.Flat

-- ♭ port of TermAllocStep allocBufL_newOK
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem allocBufL_newOKB {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us)
    (hv : vals.length = N * nWords us ∧ ∀ j, j < N →
      ValOfB (allocE η lbl (.array (.lit N) e)) e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (t : Nat) (m : Msg) (ht : s.mem.size ≤ t)
    (hm : (allocBufL lbl (N * nWords us) vals s).1.mem[t]? = some m) :
    WordOKB (allocE η lbl (.array (.lit N) e)) (.array (.lit N) e) m.loc.offset (mw m) := by
  generalize hw : nWords us = w at hv hm
  let n := N * w
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩
  have hM : (allocBufL lbl n vals s).1.mem = (List.range n).foldl (fun m j => m.push (f j)) s.mem :=
    allocBufL_mem lbl n vals s
  have hget : (allocBufL lbl n vals s).1.mem[t]? =
      if t < s.mem.size then s.mem[t]? else if t < s.mem.size + n then some (f (t - s.mem.size)) else none := by
    rw [hM]; exact fold_get f n s.mem t
  change (allocBufL lbl n vals s).1.mem[t]? = some m at hm
  rw [hget] at hm
  have h0 : ¬ t < s.mem.size := by omega
  simp only [h0, ite_false] at hm
  split at hm
  · rename_i hlt2
    simp only [Option.some.injEq] at hm; subst hm
    have hn0 : 0 < n := by omega
    have hw0 : 0 < w := Nat.pos_of_ne_zero (fun h => by simp [n, h] at hn0)
    have htn : t - s.mem.size < N * w := by omega
    have hj : (t - s.mem.size) / w < N := (Nat.div_lt_iff_lt_mul hw0).2 htn
    refine ⟨(t - s.mem.size) / w * w, e, ((vals.map cst).drop ((t - s.mem.size) / w * w)).take w,
      (t - s.mem.size) % w, cst (bufValL vals (t - s.mem.size)),
      Or.inr ⟨N, us, (t - s.mem.size) / w, rfl, hus, hj, by rw [hw]⟩,
      ⟨hv.2 _ hj, ShapeC_of_wc (wc_of_accs hus)
        (by rw [hw]; exact slice_lenL (by rw [List.length_map]; exact hv.1) hj)⟩,
      slice_cellL hv.1 htn hw0, ⟨rfl, fun _ _ _ => Nat.zero_le _⟩, ?_⟩
    simp only [f, offs, Nat.zero_add]; exact Nat.div_add_mod' _ _
  · cases hm
end
end TermStep.Flat

-- ♭ port of TermAllocStep PrivCoh_allocBufL
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem PrivCoh_allocBufLB {E E' : TEnv} {s : St} {lbl : AllocLabel} {n : Nat} {vals : List WeakMem.Val}
    (h : PrivCoh E s) (hU : ∀ a, PrivU E' a → a.label ≠ lbl → PrivU E a)
    (hO : OwnOKPFB E' (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs (allocBufL lbl n vals s).1.vs
      (allocBufL lbl n vals s).1.promises)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label = lbl → t ∈ s.promises)
    (hz : ∀ a, PrivU E' a → a.label = lbl → False) : PrivCoh E' (allocBufL lbl n vals s).1 := by
  obtain ⟨hg, hpr, -⟩ := allocBufL_grows lbl n vals s
  refine PrivCoh_growsAtB h hU hO hg (fun t h1 h2 => absurd (hpr ▸ h1) h2) fun t m ht hm hu hl => ?_
  have hget := fold_get (fun j => (⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩ : Msg)) n s.mem t
  rw [← allocBufL_mem] at hget
  rw [hget] at hm
  by_cases h1 : t < s.mem.size
  · simp only [h1, ↓reduceIte] at hm
    exact absurd (hpr ▸ hfresh t m hm hl) ht
  · by_cases h2 : t < s.mem.size + n
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact (hz _ hu hl).elim
    · simp only [h1, h2, ↓reduceIte] at hm; cases hm
end
end TermStep.Flat

-- ♭ port of TermAllocStep memInv_allocBufL
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem memInv_allocBufLB {g : G} {η : TEnv} {s : St} {K : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    (hm : MemInvB g (CE η) s) (hus : accs e = some us)
    (hv : vals.length = K * nWords us ∧ ∀ (E : TEnv) j, j < K →
      ValOfB E e (((vals.map cst).drop (j * nWords us)).take (nWords us))) :
    MemInvB g (allocE (CE (η.withStoB η.sto (bumpIni η.ini (freshLabel g.lbase g.n g.i s.nalloc) K)
        (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i s.nalloc) K)))
        (freshLabel g.lbase g.n g.i s.nalloc) (.array (.lit K) e))
      (allocBufL (freshLabel g.lbase g.n g.i s.nalloc) (K * nWords us) vals s).1 := by
  let lbl := freshLabel g.lbase g.n g.i s.nalloc
  let ini' := bumpIni η.ini lbl K
  let rini' := bumpIni η.rini lbl K
  let E0 := CE (η.withStoB η.sto ini' (Ri := rini'))
  let T := Ty.array (.lit K) e
  let E' := allocE E0 lbl T
  let R := allocBufL lbl (K * nWords us) vals s
  show MemInvB g E' R.1
  obtain ⟨hmo, hoo, hpl, hfr, hsn, hoh, hpd, hopub, hpi, hbi, hpo⟩ := id hm
  obtain ⟨hnone, hfresh, hi0, -, hpf0⟩ := hfr.1 s.nalloc (Nat.le_refl _)
  have hnone0 : E0.sto lbl = none := hnone
  have hsub0 : ∀ l c, (CE η).sto l = some c → E0.sto l = some c := fun l c h => h
  have hile0 : ∀ l, (CE η).ini l ≤ E0.ini l := bumpIni_le η.ini lbl K
  have hmo0 : MemOKPB E0 s.mem s.pairs s.promises :=
    MemOKP_monoB hmo rfl rfl hsub0 hile0 (fun t m c h hc => hc) (hri := fun l => bumpIni_le η.rini lbl K l)
  have hmono0 : ∀ {U : Ty} {vs : List Word}, ValOfB (CE η) U vs → ValOfB E0 U vs :=
    fun h => ValOf_monoB (η₁ := CE η) (η₂ := E0) rfl rfl hsub0 hile0 h (hri := fun l => bumpIni_le η.rini lbl K l)
  have hoo0 : OwnOKPFB E0 s.mem s.pairs s.vs s.promises := by
    intro l c hc ho
    have hne : l ≠ lbl := fun h => by rw [h] at hc; rw [hnone0] at hc; cases hc
    exact OwnCellF_envB (hoo l c hc ho) hmono0 (bumpIni_other _ _ _ _ hne) rfl hmo.2.2 (bumpIni_other _ _ _ _ hne)
  have hi0' : η.ini lbl = 0 := hi0
  have hini : E0.ini lbl ≤ K := by
    show bumpIni η.ini lbl K lbl ≤ K
    rw [bumpIni_self, hi0']
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩
  have hvE : vals.length = K * nWords us ∧ ∀ j, j < K →
      ValOfB E' e (((vals.map cst).drop (j * nWords us)).take (nWords us)) :=
    ⟨hv.1, fun j hj => hv.2 _ j hj⟩
  have hab := allocBufL_okPB (lbl := lbl) (N := K) (e := e) (us := us) (vals := vals)
    (s := s) (η := E0) hus hvE hini hfresh hnone0 hpl hpo.2.1 hmo0 hoo0 hpf0
  obtain ⟨hmo', hoo', -⟩ := hab
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows lbl (K * nWords us) vals s
  have hwE : ∀ T o w, WordOKB (CE η) T o w → WordOKB E' T o w := fun T o w h =>
    WordOK_monoB (η₁ := CE η) (η₂ := E') rfl rfl (fun l c h' => allocE_sub (η := E0) hnone0 h')
      (bumpIni_le _ _ _) (fun _ _ h' => h') (fun _ h' => h') h (hri := fun l => bumpIni_le η.rini lbl K l)
  have hiniE : ∀ l c o, l ≠ lbl → InitR E' c l o → InitR (CE η) c l o := fun l c o hl hi N1 e1 us1 h1 h2 => by
    have := hi N1 e1 us1 h1 h2
    rw [show E'.ini l = η.ini l from bumpIni_other _ _ _ _ hl] at this; exact this
  have hoh' : OwnHidPB E' R.1.mem R.1.vs R.1.promises := by
    refine ⟨?_, ?_⟩
    · intro l c hc ho o hi
      by_cases hl : l = lbl
      · rw [hl] at hc hi
        have hcT : c = ⟨T, some η.tid⟩ := by
          have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
          rw [h2] at hc; exact (Option.some.inj hc).symm
        subst hcT
        rw [hl]
        unfold HiddenPB
        intro t m hP hm' hloc hnok
        exfalso
        -- a zero: no placeholder (tstepM_newBufA :12767–12774)
        apply hnok
        by_cases hlt : t < s.mem.size
        · rw [hg.2.1 t hlt] at hm'
          exact (hP (hfresh t m hm' (by rw [hloc]))).elim
        · have hw := allocBufL_newOKB (lbl := lbl) (N := K) (e := e) (us := us) (vals := vals)
            (s := s) (η := E0) hus hvE t m (by omega) hm'
          rw [hloc] at hw; exact hw
      · rw [allocE_ne hl] at hc
        have hrc : E'.rc l = (CE η).rc l := TEnv.rc_congr (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl)
        exact HiddenP_growsAtB (hoh.1 l c hc ho o (fun N1 e1 us1 h1 h2 => by
            have := hi N1 e1 us1 h1 h2; rw [hrc] at this; exact this))
          (hwE _ _) (allocBufL_vWr_le _ _ _ _) hg hl
          (fun t h1 h2 => absurd h1 h2)
    · intro l c hc ho hlt
      by_cases hl : l = lbl
      · exfalso
        have h1 : E'.ini lbl ≤ E'.rini lbl := by
          show bumpIni η.ini lbl K lbl ≤ bumpIni η.rini lbl K lbl
          rw [bumpIni_self, bumpIni_self, hi0']; omega
        have h2 : E'.rc lbl = E'.ini lbl := Nat.min_eq_left h1
        rw [hl] at hlt; omega
      · rw [allocE_ne hl] at hc
        have hrc : E'.rc l = (CE η).rc l := TEnv.rc_congr (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl)
        have hie : E'.ini l = (CE η).ini l := bumpIni_other _ _ _ _ hl
        obtain ⟨f, hf, hsn', hH⟩ := hoh.2 l c hc ho (by rw [hrc, hie] at hlt; exact hlt)
        exact ⟨f, hf, fun hz => hsn' (fun hz0 => hz ((ZW.stoAt (allocE_ne hl)).2 hz0)),
          fun o hi => HiddenP_growsAtB (hH o (hiniE l c o hl hi)) (hwE _ _) (Nat.le_refl _) hg hl
          (fun t h1 h2 => absurd h1 h2)⟩
  have hpd' : PubDefPB E' R.1.mem R.1.promises := by
    intro l c f hc hown hf o hi
    by_cases hl : l = lbl
    · rw [hl] at hc
      have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
      rw [h2] at hc; cases hc; exact (hown rfl).elim
    · rw [allocE_ne hl] at hc
      exact HiddenP_growsAtB (hpd l c f hc hown hf o (hiniE l c o hl hi)) (hwE _ _) (Nat.le_refl _) hg hl
        (fun t h1 h2 => absurd h1 h2)
  have hopub' : OwnPubV E' R.1 := by
    intro l c f hc ho hf
    by_cases hl : l = lbl
    · rw [hl] at hf; exact absurd (hf.symm.trans hpf0) (by simp)
    · rw [allocE_ne hl] at hc
      exact ((OwnPubV_allocBufL hopub hpl lbl (K * nWords us) vals) l c f hc ho hf).imp id (Or.imp id fun hw => hw.congrE
        fun a ha hi c1 N1 e1 us1 h1 h2 h3 => by
          have hne : a.label ≠ lbl := fun e => hl (ha.symm.trans e)
          have := hi c1 N1 e1 us1 (by rw [allocE_ne hne]; exact h1) h2 h3
          rwa [show E'.rc a.label = (CE η).rc a.label from
            TEnv.rc_congr (bumpIni_other _ _ _ _ hne) (bumpIni_other _ _ _ _ hne)] at this)
  have hrcl : E'.rc lbl = E'.ini lbl := Nat.min_eq_left (show bumpIni η.ini lbl K lbl ≤ bumpIni η.rini lbl K lbl by
    rw [bumpIni_self, bumpIni_self, hi0']; omega)
  have hpi' : PubInvB E' R.1 := by
    refine PubInv_growB (E := CE η) (E' := E') (hri := fun l => bumpIni_le η.rini lbl K l) (hbs := fun l hb h => by
        by_cases hl : l = lbl
        · subst hl; exact absurd (hbi.1 s.nalloc (Nat.le_refl _)) hb
        · rw [allocE_ne hl]; exact h) hpi hmo.2.2 hg (fun _ h => h) (fun t h1 h2 => absurd h1 h2) rfl rfl
      (fun l c h => allocE_sub (η := E0) hnone0 (hsub0 l c h)) hile0 rfl rfl
      (fun c h => by
        have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
        rw [h2] at h; rw [← Option.some.inj h]; rfl)
      (fun l c h => ?_) (fun l c b S us' h hseg hu' hini => ?_)
      (hpl := fun _ _ hlt => absurd hlt (by rw [hrcl]; exact Nat.lt_irrefl _))
      (hrcg := fun l h => by
        by_cases hl : l = lbl
        · rw [hl, hrcl] at h; exact absurd h (Nat.lt_irrefl _)
        · exact ⟨by rwa [TEnv.rc_congr (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl),
            show E'.ini l = (CE η).ini l from bumpIni_other _ _ _ _ hl] at h,
            Nat.le_of_eq (show E'.ini l = (CE η).ini l from bumpIni_other _ _ _ _ hl)⟩)
      (hfi := fun l c h ho => by
        by_cases hl : l = lbl
        · rw [hl] at h
          have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
          rw [h2] at h; rw [← Option.some.inj h] at ho; exact absurd rfl ho
        · exact Nat.le_of_eq (show E'.ini l = (CE η).ini l from bumpIni_other _ _ _ _ hl))
    · by_cases hl : l = lbl
      · exact Or.inr (by rw [hl]; exact hpf0)
      · rw [allocE_ne hl] at h; exact Or.inl h
    by_cases hl : l = lbl
    · rw [hl] at h
      have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
      rw [h2] at h; cases h
      refine Or.inr ?_
      rcases hseg with ⟨-, rfl, -⟩ | ⟨N1, us1, j1, hT1, -, hj1, -⟩
      · simp [T, accs] at hu'
      · have hT2 : Ty.array (.lit K) e = .array (.lit N1) S := hT1
        simp only [Ty.array.injEq, Idx.lit.injEq] at hT2
        obtain ⟨hKN, rfl⟩ := hT2
        rw [hus] at hu'; obtain rfl := Option.some.inj hu'
        -- every slot has its own value (the chunk j1 of `vals`)
        have hj1' : j1 < K := by omega
        exact ⟨_, hv.2 _ j1 hj1', slice_lenL (by rw [List.length_map]; exact hv.1) hj1'⟩
    · rw [allocE_ne hl] at h
      refine Or.inl ⟨h, fun N1 e1 h1 => ?_⟩
      have := hini N1 e1 h1
      rw [show E'.ini l = η.ini l from bumpIni_other _ _ _ _ hl] at this; exact this
  refine ⟨hmo', hoo', fun t ht => Nat.lt_of_lt_of_le (hpl t ht) hg.1,
      ⟨fun j hj => ?_, PrivCoh_allocBufLB hfr.2.1
        (fun a hu hl => by
          obtain ⟨c, N, e1, us1, hc, ho, hp, hT, hus1, hle, hlt⟩ := hu
          refine ⟨c, N, e1, us1, by rw [allocE_ne hl] at hc; exact hc, ho, hp, hT, hus1, ?_, hlt⟩
          rwa [TEnv.rc_congr (η' := E') (η := CE η) (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl)] at hle)
        hoo' hfresh
        (fun a hu hl => by
          obtain ⟨c, N, e1, us1, hc, -, -, hT, hus1, hle, hlt⟩ := hu
          rw [hl, show E'.sto lbl = some ⟨T, some η.tid⟩ from allocE_eq] at hc; cases hc
          have hT2 : Ty.array (.lit K) e = .array (.lit N) e1 := hT
          simp only [Ty.array.injEq, Idx.lit.injEq] at hT2; obtain ⟨rfl, rfl⟩ := hT2
          refine Classical.byContradiction fun _ => ?_
          have hrc : K ≤ E'.rc lbl := by
            show K ≤ min (bumpIni η.ini lbl K lbl) (bumpIni η.rini lbl K lbl)
            rw [bumpIni_self, bumpIni_self]
            exact Nat.le_min.2 ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
          rw [hl] at hle
          have := Nat.mul_le_mul_right (nWords us1) hrc
          exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans this hle)) (Nat.lt_irrefl _)),
        by first | exact hfr.2.2 | (simp only [CE, TEnv.withSto, allocE, boxE, seeE, pubEnvAtB, TEnv.unsee] at hfr ⊢; exact hfr.2.2) | simpa using hfr.2.2⟩,
      hsn, hoh', hpd', hopub', hpi',
      BoxInv_allocBufL hbi rfl rfl rfl (fun l hl => by rw [allocE_ne hl]; rfl) (fun l hl => bumpIni_other _ _ _ _ hl),
      PromOK_eq hpo rfl rfl⟩
  -- the labels still to allocate (newBufA :12949–12964)
  have hj' : s.nalloc ≤ j := by
    have h1 : R.1.nalloc ≤ j := hj
    rw [hna] at h1; exact Nat.le_of_succ_le h1
  obtain ⟨f1, f2, f4, f5⟩ := hfr.1 j hj'
  have hne : freshLabel g.lbase g.n g.i j ≠ lbl := fun h => by
    have := (freshLabel_inj2 h).2; subst this
    have h1 : R.1.nalloc ≤ s.nalloc := hj
    rw [hna] at h1; exact absurd h1 (by show ¬ s.nalloc + 1 ≤ s.nalloc; omega)
  refine ⟨by rw [allocE_ne hne]; exact f1, fun t m ht hl => ?_, ?_,
    ⟨by show bumpIni η.rini lbl K (freshLabel g.lbase g.n g.i j) = 0; rw [bumpIni_other _ _ _ _ hne]; exact f5.1, f5.2⟩⟩
  · change R.1.mem[t]? = some m at ht
    by_cases hlt : t < s.mem.size
    · rw [hg.2.1 t hlt] at ht; exact f2 t m ht hl
    · have := hg.2.2 t m (by omega) ht; exact absurd (hl.symm.trans this) hne
  · show bumpIni η.ini lbl K (freshLabel g.lbase g.n g.i j) = 0
    rw [bumpIni_other _ _ _ _ hne]; exact f4
end
end TermStep.Flat

-- (Lend) allocBufL twin of TermStep allocBuf_words
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem allocBufL_wordsF {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
    {L : List Acc} (he : accs e = some L) (hn : nWords L = n) :
    ∀ (t : Nat) (m : Msg), s.mem.size ≤ t → (allocBufL lbl (K * n) vals s).1.mem[t]? = some m → m.loc.label = lbl →
      InWords (.array (.lit K) e) m.loc.offset := by
  intro t m ht hm _
  rw [allocBufL_mem, TermMem.fold_get] at hm
  have a1 : ¬ t < s.mem.size := by omega
  simp only [a1, ↓reduceIte] at hm
  by_cases h1 : t < s.mem.size + K * n
  · simp only [h1, ↓reduceIte] at hm
    cases hm
    refine ⟨fun L' hL' => by simp [accs] at hL', fun N e' us' hT hus' => ?_⟩
    simp only [Ty.array.injEq, Idx.lit.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    rw [he] at hus'
    cases hus'
    show 0 + (t - s.mem.size) < _
    rw [hn]
    omega
  · simp only [h1, ↓reduceIte] at hm
    cases hm
end
end TermStep.Flat

-- (Lend) allocBufL twin of TermStep allocBuf_newT
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
theorem allocBufL_newTF {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
    {L : List Acc} (he : accs e = some L) (hn : nWords L = n) :
    NewAtT s.mem.size (allocBufL lbl (K * n) vals s).1.mem lbl (.array (.lit K) e) := by
  refine ⟨?_, allocBufL_wordsF he hn⟩
  refine .inr ⟨K, e, L, rfl, he, fun o ho => ?_⟩
  rw [hn] at ho
  refine ⟨s.mem.size + o, ⟨offs ⟨lbl, 0⟩ o, bufValL vals o, 0⟩, Nat.le_add_right _ _, ?_, by simp [offs]⟩
  rw [allocBufL_mem]
  have h := TermLiveProps.fold_get (fun j => (⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩ : Msg))
    (List.range (K * n)) s.mem o (by simp; exact ho)
  rw [h]
  simp
end
end TermStep.Flat

-- (Lend) hand-written part 1
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
/-- (Lend) A lendable cell type (`fix _ .w64` / `lanes` / `prod` of them) is ground: closed, `mg`, no `∀`,
fixed by every closing substitution and every type substitution, and zeroable. -/
theorem lendCell_groundF : ∀ (τ : Ty), τ.lendCellOK = true →
    tb 0 τ = true ∧ (∀ (ρ : Nat → Nat) (W : Nat → Ty) (c d : Nat), cl ρ W c d τ = τ) ∧ mg τ = true ∧
      noIallV τ = true ∧ zeroableIn [] [] τ = true ∧ ∀ (σs : List Ty) (c d : Nat), substTs σs c d τ = τ := by
  intro τ
  induction τ with
  | fix sg w => intro _; exact ⟨rfl, fun _ _ _ _ => rfl, rfl, rfl, by simp [zeroableIn], fun _ _ _ => rfl⟩
  | lanes sg w => intro _; exact ⟨rfl, fun _ _ _ _ => rfl, rfl, rfl, by simp [zeroableIn], fun _ _ _ => rfl⟩
  | prod a b iha ihb =>
      intro hd
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := iha hd.1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ihb hd.2
      exact ⟨by simp [tb, a1, b1], fun ρ W c d => by simp [cl, a2, b2], by simp [mg, a3, b3],
        by simp [noIallV, a4, b4], by simp [zeroableIn, a5, b5], fun σs c d => by simp [substTs, a6, b6]⟩
  | _ => intro hd; simp [Ty.lendCellOK] at hd

/-- (Lend) The array of `K` lendable cells an alloc creates satisfies `EFoot`'s cell side condition. -/
theorem lendArr_cellF {τ : Ty} (hd : τ.lendCellOK = true) (K : Nat) :
    Clo (.array (.lit K) τ) ∧ mg (.array (.lit K) τ) = true ∧ noIallV (.array (.lit K) τ) = true ∧ True := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lendCell_groundF τ hd
  exact ⟨⟨by simp [tb, h1], fun ρ W c d => by simp [cl, clI, h2]⟩, by simp [mg, h3], by simp [noIallV, h4], trivial⟩

/-- (Lend) `allocBuf_undefT`'s `allocBufL` side: vacuous, the cells are zeroable. -/
theorem allocBufL_undefTF {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
    (hz : zeroableIn [] [] e = true) :
    UndefAtT (allocBufL lbl (K * n) vals s).1.mem lbl (.array (.lit K) e) :=
  fun hT => absurd hT (by simp [zeroableIn, hz])
end
end TermStep.Flat

-- (Lend) hand-written part 2
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
/-- (♭ `takeW_VR`, as `havoc_VRF` ports `havoc_VR`) Take-back words realise a lendable cell type. -/
theorem takeW_VRF {ρ : Nat → Nat} {η : TEnv} : ∀ (r : Ty) (ws : List Word), r.lendCellOK = true → TakeW r ws →
    TermSound.Flat.VRF False ρ η r (shp r) ws := by
  intro r
  induction r with
  | fix sg w => intro ws _ h; obtain ⟨n, hn, rfl⟩ := h; exact ⟨rfl, n, rfl, hn⟩
  | lanes sg w => intro ws _ h; obtain ⟨n, rfl⟩ := h; exact ⟨rfl, n, rfl⟩
  | prod a b iha ihb =>
      intro ws hd h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨w1, w2, rfl, h1, h2⟩ := h
      have e := (takeW_len a w1 hd.1 h1).1
      refine ⟨shp a, shp b, rfl, fun n hn => ?_⟩
      rw [e] at hn; cases hn
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.take_left]; exact iha w1 hd.1 h1
      · rw [List.drop_left]; exact ihb w2 hd.2 h2
  | _ => intro ws hd; simp [Ty.lendCellOK] at hd

/-- (♭ `takeW_ValOf`) Take-back words are a ♭ memory value of their cell type in every environment. -/
theorem takeW_ValOfB {r : Ty} {ws : List Word} (hd : r.lendCellOK = true) (h : TakeW r ws) (E : TEnv) :
    ValOfB E r ws := by
  unfold ValOfB
  exact ⟨takeW_VRF r ws hd h, (takeW_valid r ws hd h).2⟩

/-- (♭) Every cell an alloc writes (zero fill or take-back words) is a ♭ memory value of `τ` in every
environment: `memInv_allocBufLB`'s `hv`, from `TermAllocStep.allocVals_takeW`. -/
theorem allocVals_ValOfB {th : TTh} {a : At} {nm : ExtName} {τ : Ty} {m : Nat} {us : List Acc} {vals : List WeakMem.Val}
    (hV : AllocVals th a nm τ m us vals) :
    vals.length = m * nWords us ∧ ∀ (E : TEnv) j, j < m →
      ValOfB E τ (((vals.map cst).drop (j * nWords us)).take (nWords us)) := by
  have hT := allocVals_takeW hV
  obtain ⟨_, _, _, _, -, -, hd, -, hl, -⟩ := hV
  exact ⟨hl, fun E j hj => takeW_ValOfB hd (hT j hj) E⟩
end
end TermStep.Flat

-- (Lend) hand-written part 3
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
/-- (Lend) The ♭ view after an alloc of `K` cells of `τ` at `L` (K3B's `E'`, KLayer :6773-6776). -/
def allocEnvB (η : TEnv) (L : AllocLabel) (K : Nat) (T : Ty) : TEnv :=
  allocE (CE (η.withStoB η.sto (bumpIni η.ini L K) (Ri := bumpIni η.rini L K))) L T

/-- (Lend) `stOf` of a state's own memory and pairs over `withS` is that state (the MemInv bridge that keeps
`allocBufL`'s fold folded; `TermAllocStep.stOf_withS_self`). -/
theorem stOf_withS_selfF (s : St) (th : TTh) (p : List Ts) (h : s.pairs = p) : stOf s.mem p (withS th s) = s := by
  cases s; subst h; rfl

/-- (Lend) **The memory half of an alloc move (♭)**, the twin of `TermAllocStep.allocRes_core` (and of the memory
part of `tstepM_newBufAB`): the view `allocEnvB` (the fresh array cell, both counts at `m`) extends `η`, is the step's
footprint, and keeps `MemInvB`; the cell values are ♭ memory values in every environment. -/
theorem allocRes_coreB {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {η : TEnv}
    {r : Memory × List Ts × TTh}
    (hE : EnvOKB p η) (hm : MemInvB g (CE η) (stOf mem pairs th))
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ (x : String) (nm : ExtName) (a : At) (e : Expr) (τ : Ty) (m : Nat) (us : List Acc) (vals : List WeakMem.Val),
      th.term = .let_ x (.ext nm a) e ∧ nm.isAlloc = true ∧ th.promises = [] ∧
      r = ((allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem, pairs,
         withS { th with
                 term := e,
                 env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                   [(allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env }
           (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) ∧
      AllocVals th a nm τ m us vals ∧
      ExtB η (η.withStoB (allocEnvB η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)).sto
        (bumpIni η.ini (freshLabel g.lbase g.n g.i th.nalloc) m)
        (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i th.nalloc) m)) ∧
      EFootPB g (CE η) (allocEnvB η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ))
        (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧
      MemInvB g (allocEnvB η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (stOf r.1 r.2.1 r.2.2) ∧
      ∀ (E : TEnv) j, j < m → ValOfB E τ (((vals.map cst).drop (j * nWords us)).take (nWords us)) := by
  obtain ⟨x, nm, a, e, τ, K, us, vals, hterm, hal, hpr, rfl, hV⟩ := hA
  obtain ⟨hlen, hval⟩ := allocVals_ValOfB hV
  have hV' := hV
  obtain ⟨_, _, _, _, -, -, hd, hus, -, -⟩ := hV'
  have hz : zeroableIn [] [] τ = true := (lendCell_groundF τ hd).2.2.2.2.1
  let lbl := freshLabel g.lbase g.n g.i th.nalloc
  let E0 := CE (η.withStoB η.sto (bumpIni η.ini lbl K) (Ri := bumpIni η.rini lbl K))
  let T := Ty.array (.lit K) τ
  have hm0 := hm
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := hm
  obtain ⟨hnone, -, -, -, -⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hnone0 : E0.sto lbl = none := hnone
  obtain ⟨-, -, hna⟩ := allocBufL_grows lbl (K * nWords us) vals (stOf mem pairs th)
  -- the memory half at the lemma's own type, all implicits explicit (an expected type makes the unifier solve
  -- `?s.nalloc =?= th.nalloc` by unfolding `allocBufL`'s fold, which times out in whnf), then moved by rewrites
  have hmR0 := memInv_allocBufLB (g := g) (η := η) (s := stOf mem pairs th) (K := K) (e := τ) (us := us) (vals := vals)
    hm0 hus ⟨hlen, hval⟩
  have hna0 : (stOf mem pairs th).nalloc = th.nalloc := rfl
  rw [hna0] at hmR0
  refine ⟨x, nm, a, e, τ, K, us, vals, hterm, hal, hpr, rfl, hV, ?_, ?_, ?_, hval⟩
  · -- the view extends η (tstepM_newBufAB's `hx`, devNewArr_postB's form)
    exact Ext_withStoB hE.2.1 (fun l c h => allocE_sub (η := E0) hnone0 h) (bumpIni_le _ _ _)
      (Ri := bumpIni η.rini lbl K) (hRi := bumpIni_le _ _ _)
      (hSd := fun l c h h' => if e : l = lbl then e ▸ FreshLP.notDev hfr _
        else by
          have h2 := h
          simp only [allocEnvB, E0, TEnv.withStoB, allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2)
      (hIPd := fun l hl _ => ⟨if e : l = lbl then absurd (e ▸ hl) (FreshLP.notDev hfr _)
        else bumpIni_other _ _ _ l e, rfl⟩)
  · -- the footprint (tstepM_newBufAB's `EFoot_freshB` call, at `allocBufL`)
    exact EFoot_freshB rfl rfl rfl rfl (lt_of_eq_succ hna)
      (fun l => allocE_sto_cases (T := T) (lendArr_cellF hd K)
        (allocBufL_newTF (lbl := lbl) (K := K) (vals := vals) (s := stOf mem pairs th) (e := τ) hus rfl)
        (allocBufL_undefTF (lbl := lbl) (K := K) (n := nWords us) (vals := vals) (s := stOf mem pairs th) hz) l)
      (fun _ => .inl rfl) (fun l => ite_ini_cases _ _ _ l) (hri := bumpIni_le _ _ _)
      (hrw := RiniW_of_ne fun l c h => bumpIni_other _ _ _ _ fun e => by
        subst e; cases h.symm.trans hnone0)
  · first
    | (rw [stOf_withS_selfF _ _ _ rfl]; exact hmR0)
    | exact hmR0
end
end TermStep.Flat

-- (Lend) hand-written part 4
namespace TermStep.Flat
open TermSound.Flat TermMem.Flat TermTear.Flat TermStep.Flat
section
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open TermAllocStep
set_option hygiene false in
/-- (Lend) The `Int[k]` word of a `Dev[d] × Int[k]` / `Lent[…] × Int[k]` argument is the number `ev ρ k`
(the handle is one word, `OpqR_single`; as KLayer's `extArg_pairB`). -/
theorem extArg_opqIntB {bkG : Prop} {ρ : Nat → Nat} {η : TEnv} {o : Opq} {k : Idx} {sh : Shp} {ws : List Word}
    (h : (VRF bkG) ρ η (.prod (.opq o) (.intS k)) sh ws) (hwc : sh.wc ≠ none) : numOf (ws.drop 1) = some (ev ρ k) := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some j =>
    obtain ⟨-, hm0, hm2⟩ := h j hra
    obtain ⟨v, hm, -⟩ := OpqR_single hm0
    rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, ws⟩⟩⟩ <;> rcases j with _ | _ | j <;>
      (try simp [VRF, VRb2] at hm hm2) <;>
      (try simp [numOf, hm2])

/-- (Lend) **Typing inversion at an alloc extern (♭)**: the twin of `TermAllocStep.allocExt_inv`, with
`Typed` + `CkW` for `TypedK` and `FInvB` at ANY continuation `K` (so `FInvRB`'s `.1` serves). -/
theorem allocExt_invB {p : Prog} {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {K : TEnv → List Word → Prop} {th : TTh}
    {x : String} {nm : ExtName} {a : At} {e : Expr} {τ : Ty} {m : Nat} {us : List Acc} {vals : List WeakMem.Val}
    (hT : Typed p cx th.term) (hCk : TermA4.CkW p η.wit cx th.term)
    (hi : FInvB glb gnum gi ρ η th.σs K cx th.env)
    (hterm : th.term = .let_ x (.ext nm a) e) (hal : nm.isAlloc = true) (hV : AllocVals th a nm τ m us vals) :
    ∃ t c₁ c' d kI, cx.use a = .ok (t, c₁) ∧ SubS c₁ t nm.sig.1 ∧ c₁.bind x nm.sig.2 = .ok c' ∧ c'.ret = cx.ret ∧
      (Typed p c' e ∧ TermA4.CkW p η.wit c' e) ∧ nm.sig.2 = .refine (.loc .own (.array kI τ)) (.ini kI) ∧
      ev ρ kI = m ∧ close th.σs τ = τ ∧ (nm = .lnNew d τ kI ∨ nm = .takeBack d τ kI) := by
  rw [hterm] at hCk
  obtain ⟨c', -, hop, he, hck, -⟩ := TermA4.CkW_let hCk
  cases hop with
  | ext hu hok hsub hb =>
    have hret : c'.ret = cx.ret := (bind_ret hb).trans (use_ret hu)
    obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInvB (bkG := False) hu hi
    obtain ⟨d, kI, rt, ws, hev, hnum, hd, -, -, hv⟩ := hV
    rw [hev] at hev1
    have hws : ws = ws1 := (Prod.mk.inj (Option.some.inj hev1)).2
    rw [hws] at hnum
    have hnm : nm = .lnNew d τ kI ∨ nm = .takeBack d τ kI := hv.imp (fun ⟨_, h, _⟩ => h) (fun h => h.1)
    have hvr := VR_subB hi1.1 hsub _ _ hvr1
    have hwc : (shp rt1).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
    have hev2 : ev ρ kI = m := by
      rcases hnm with rfl | rfl <;>
        exact Option.some.inj ((extArg_opqIntB hvr hwc).symm.trans hnum)
    refine ⟨_, _, c', d, kI, hu, hsub, hb, hret, ⟨he, hck⟩, by rcases hnm with rfl | rfl <;> rfl, hev2,
      (lendCell_groundF τ hd).2.2.2.2.2 th.σs 0 0, hnm⟩
  | extPeek _ hpk _ _ _ =>
    have key : ∀ n : ExtName, n.isPeek = true → n.isAlloc = true → False := by
      intro n; cases n <;> simp [ExtName.isPeek, ExtName.isAlloc]
    exact (key nm hpk hal).elim
end
end TermStep.Flat
