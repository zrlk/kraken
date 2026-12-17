import WeakCore.TermStep

/-! # TermAllocStep (Lend): the alloc move `HavocStep.alloc` / `AllocRes` --
the buffer lemmas on `allocBufL`/`TakeW`, the zero fill, and the footprint of an alloc result. -/

namespace TermAllocStep
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-! TermAllocStep part P: the buffer lemmas, stated on
`TermRun.allocBufL` / `TermRun.TakeW` / `Ty.lendCellOK` (`OwnPubV.allocBufL` is named
`OwnPubV_allocBufL`). `bufValL vals j` is the inlined `vals.getD j .undef`. -/

/-- (after `havocW_len`, TermTyped :135) -/
theorem takeW_len : ∀ (r : Ty) (ws : List Word), Ty.lendCellOK r = true → TakeW r ws →
    (shp r).wc = some ws.length ∧ wc r = some ws.length := by
  intro r
  induction r with
  | fix sg w => intro ws _ h; obtain ⟨n, -, rfl⟩ := h; exact ⟨rfl, by simp [wc, accs, nWords]; rfl⟩
  | lanes sg w => intro ws _ h; obtain ⟨n, rfl⟩ := h; exact ⟨rfl, by simp [wc, accs, nWords]; rfl⟩
  | prod a b iha ihb =>
      intro ws hd h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨w1, w2, rfl, h1, h2⟩ := h
      obtain ⟨a1, a2⟩ := iha w1 hd.1 h1
      obtain ⟨b1, b2⟩ := ihb w2 hd.2 h2
      refine ⟨by simp [shp, Shp.wc, a1, b1], ?_⟩
      obtain ⟨ua, hua, ea⟩ := wc_some a2
      obtain ⟨ub, hub, eb⟩ := wc_some b2
      simp [wc, accs, hua, hub, nWords_append, ea, eb]
  | _ => intro ws hd; simp [Ty.lendCellOK] at hd

/-- **Plan statement 1** (after `havoc_VR`, TermTyped :153): take-back words realise a lendable cell type. -/
theorem takeW_VR {ρ : Nat → Nat} {η : TEnv} : ∀ (r : Ty) (ws : List Word), Ty.lendCellOK r = true → TakeW r ws →
    VR ρ η r (shp r) ws := by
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

/-- (after `havoc_valid`, TermTyped :170) -/
theorem takeW_valid : ∀ (r : Ty) (ws : List Word), Ty.lendCellOK r = true → TakeW r ws →
    ShapeC r ws ∧ Valid r ws := by
  intro r
  induction r with
  | fix sg w =>
      intro ws _ h; obtain ⟨n, -, rfl⟩ := h
      exact ⟨fun us hu => by simp [accs] at hu; subst hu; rfl, trivial⟩
  | lanes sg w =>
      intro ws _ h; obtain ⟨n, rfl⟩ := h
      exact ⟨fun us hu => by simp [accs] at hu; subst hu; rfl, trivial⟩
  | prod a b iha ihb =>
      intro ws hd h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨w1, w2, rfl, h1, h2⟩ := h
      have ea := (takeW_len a w1 hd.1 h1).2
      have eb := (takeW_len b w2 hd.2 h2).2
      refine ⟨fun us hu => ?_, fun n hn => ?_⟩
      · obtain ⟨ua, hua, eua⟩ := wc_some ea
        obtain ⟨ub, hub, eub⟩ := wc_some eb
        simp [accs, hua, hub] at hu; subst hu
        simp [nWords_append, eua, eub]
      · rw [ea] at hn; cases hn
        rw [List.take_left, List.drop_left]
        exact ⟨(iha w1 hd.1 h1).2, (ihb w2 hd.2 h2).2⟩
  | _ => intro ws hd; simp [Ty.lendCellOK] at hd

/-- Take-back words are a memory value of their cell type in EVERY environment (`VR` at these types reads no `η`). -/
theorem takeW_ValOf {r : Ty} {ws : List Word} (hd : Ty.lendCellOK r = true) (h : TakeW r ws) (E : TEnv) :
    ValOf E r ws := by
  unfold ValOf
  exact ⟨takeW_VR r ws hd h, (takeW_valid r ws hd h).2⟩


/-- The word `allocBufL` writes at `j`: the `j`-th of the given words. -/
def bufValL (vals : List WeakMem.Val) (j : Nat) : WeakMem.Val := vals.getD j .undef

theorem allocBufL_mem (lbl : AllocLabel) (n : Nat) (vals : List WeakMem.Val) (s : St) :
    (allocBufL lbl n vals s).1.mem =
      (List.range n).foldl (fun m j => m.push ((fun j => (⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩ : Msg)) j)) s.mem :=
  rfl

theorem bufValL_get {vals : List WeakMem.Val} {j : Nat} (h : j < vals.length) :
    vals[j]? = some (bufValL vals j) := by
  unfold bufValL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] <;> rfl

theorem range_map_bufValL {vals : List WeakMem.Val} {n : Nat} (h : vals.length = n) :
    (List.range n).map (fun j => cst (bufValL vals j)) = vals.map cst := by
  apply List.ext_getElem?; intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hi : i < n
  · have h2 : vals[i]? = some (bufValL vals i) := bufValL_get (by omega)
    rw [List.getElem?_range hi, h2] <;> rfl
  · have h1 : (List.range n)[i]? = none := List.getElem?_eq_none (by rw [List.length_range]; omega)
    have h2 : vals[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2] <;> rfl

theorem slice_lenL {α : Type} {L : List α} {K w j : Nat} (hL : L.length = K * w) (hj : j < K) :
    ((L.drop (j * w)).take w).length = w := by
  have := Nat.mul_le_mul_right w (show j + 1 ≤ K by omega); rw [Nat.succ_mul] at this
  simp only [List.length_take, List.length_drop]
  omega

theorem slice_cellL {vals : List WeakMem.Val} {N w t : Nat} (hl : vals.length = N * w) (ht : t < N * w)
    (hw0 : 0 < w) :
    (((vals.map cst).drop (t / w * w)).take w)[t % w]? = some (cst (bufValL vals t)) := by
  have hv : t < vals.length := by omega
  rw [slice_get, if_pos (Nat.mod_lt t hw0), Nat.div_add_mod', List.getElem?_map, bufValL_get hv] <;> rfl

theorem allocBufL_ok {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us)
    (hv : vals.length = N * nWords us ∧ ∀ j, j < N →
      ValOf (allocE η lbl (.array (.lit N) e)) e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (hini : η.ini lbl ≤ N)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label ≠ lbl)
    (hnone : η.sto lbl = none)
    (hm : MemOK η s.mem s.pairs) (ho : OwnOK η s.mem s.vs) :
    MemOK (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.pairs ∧
      OwnOK (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.vs ∧
      (allocBufL lbl (N * nWords us) vals s).2 = cst (.loc ⟨lbl, 0⟩ 0) := by
  generalize hw : nWords us = w at hv ⊢
  let n := N * w
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩
  have hM : (allocBufL lbl n vals s).1.mem = (List.range n).foldl (fun m j => m.push (f j)) s.mem :=
    allocBufL_mem lbl n vals s
  have hP : (allocBufL lbl n vals s).1.pairs = s.pairs := rfl
  have hV : (allocBufL lbl n vals s).1.vs.coh =
      fun b => if b.label = lbl ∧ b.offset < n then s.mem.size + b.offset else s.vs.coh b := rfl
  show MemOK _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs ∧
    OwnOK _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.vs ∧
    (allocBufL lbl n vals s).2 = cst (.loc ⟨lbl, 0⟩ 0)
  have hget : ∀ t : Nat, (allocBufL lbl n vals s).1.mem[t]? =
      if t < s.mem.size then s.mem[t]? else if t < s.mem.size + n then some (f (t - s.mem.size)) else none := by
    intro t; rw [hM]; exact fold_get f n s.mem t
  have hsz : (allocBufL lbl n vals s).1.mem.size = s.mem.size + n := by rw [hM]; exact fold_size f n s.mem
  have hold : ∀ t, t < s.mem.size → (allocBufL lbl n vals s).1.mem[t]? = s.mem[t]? := fun t ht => by
    rw [hget t]; simp [ht]
  have hmono : ∀ {U : Ty} {vs : List Word}, ValOf η U vs → ValOf (allocE η lbl (.array (.lit N) e)) U vs :=
    fun h => ValOf_mono (η₁ := η) (η₂ := allocE η lbl (.array (.lit N) e)) rfl rfl
      (fun _ _ h' => allocE_sub hnone h') (fun _ => Nat.le_refl _) h
  have hMem : MemOK (allocE η lbl (.array (.lit N) e)) (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs := by
    obtain ⟨h1, h2, h3⟩ := hm
    rw [hP]
    refine ⟨fun t m c ht hc => ?_, fun t m0 m1 c hp h0 h1' hc => ?_, fun t hp => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
      rw [hget t] at ht
      by_cases hlt : t < s.mem.size
      · simp only [hlt, ite_true] at ht
        rw [allocE_ne (hfresh t m ht)] at hc
        rcases h1 t m c ht hc with hu | hw'
        · exact Or.inl hu
        · exact Or.inr (WordOK_map hmono hw')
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
      rw [allocE_ne (hfresh t m0 h0)] at hc
      exact PairOK_map hmono (h2 t m0 m1 c hp h0 h1' hc)
    · rw [hsz]; exact Nat.lt_of_lt_of_le (h3 t hp) (Nat.le_add_right _ _)
  refine ⟨hMem, fun l' c' hc' hown' => ?_, rfl⟩
  by_cases hl : l' = lbl
  · subst hl
    rw [allocE_eq] at hc'; cases hc'
    refine ⟨(List.range n).map (fun j => cst (bufValL vals j)), Or.inr ?_, fun o v hov => ?_⟩
    · refine ⟨N, e, us, rfl, hus, hini, by simp [n, hw], fun j hj => ?_⟩
      have hjN : j < N := by have : (allocE η l' (.array (.lit N) e)).ini l' = η.ini l' := rfl; omega
      rw [range_map_bufValL (n := n) hv.1, hw]; exact hv.2 j hjN
    · obtain ⟨o, rfl⟩ : ∃ o' : Nat, o' = o := ⟨o, rfl⟩
      have ho' : o < n := by
        have := (List.getElem?_eq_some_iff.1 hov).1; simpa using this
      rw [List.getElem?_map, List.getElem?_range ho'] at hov
      simp only [Option.map_some, Option.some.injEq] at hov; subst hov
      refine ⟨⟨f o, ?_, by simp [f, offs], rfl, fun _ _ _ => Nat.zero_le _⟩, fun t m ht hm' => ?_⟩
      · rw [hV, hget]; simp [ho']
      · obtain ⟨t, rfl⟩ : ∃ t' : Nat, t' = t := ⟨t, rfl⟩
        rw [hV] at ht; simp [ho'] at ht
        replace ht : s.mem.size + o < (t : Nat) := ht
        rw [hget t] at hm'
        have h0 : ¬ t < s.mem.size := by omega
        simp only [h0, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          simp [f, offs]; intro h; replace h : (t : Nat) - s.mem.size = o := h; omega
        · cases hm'
  · rw [allocE_ne hl] at hc'
    obtain ⟨vals', h1, h4⟩ := ho l' c' hc' hown'
    refine ⟨vals', CellOK_map hmono (Nat.le_refl _) h1, fun o v hov => ?_⟩
    obtain ⟨⟨m, hm0, hma, hmv, hmw⟩, hab⟩ := h4 o v hov
    have hcoh : (allocBufL lbl n vals s).1.vs.coh ⟨l', o⟩ = s.vs.coh ⟨l', o⟩ := by rw [hV]; simp [hl]
    refine ⟨⟨m, ?_, hma, hmv, hmw⟩, fun t m' ht hm' => ?_⟩
    · rw [hcoh, hold _ (lt_of_get hm0)]; exact hm0
    · have ht' : s.vs.coh ⟨l', o⟩ < t := by rw [← hcoh]; exact ht
      rw [hget t] at hm'
      by_cases hlt : t < s.mem.size
      · simp only [hlt, ite_true] at hm'; exact hab t m' ht' hm'
      · simp only [hlt, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          intro e; apply hl
          have := congrArg WeakMem.Address.label e
          simpa [f, offs] using this.symm
        · cases hm'

theorem allocBufL_okP {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us)
    (hv : vals.length = N * nWords us ∧ ∀ j, j < N →
      ValOf (allocE η lbl (.array (.lit N) e)) e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (hini : η.ini lbl ≤ N)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label = lbl → t ∈ s.promises)
    (hnone : η.sto lbl = none) (hpl : PromLt s) (hpp : ∀ t, t ∈ s.promises → t ∉ s.pairs)
    (hm : MemOKP η s.mem s.pairs s.promises) (ho : OwnOKPF η s.mem s.pairs s.vs s.promises)
    (hpf0 : η.pfr lbl = none) :
    MemOKP (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.pairs s.promises ∧
      OwnOKPF (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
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
  show MemOKP _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs s.promises ∧
    OwnOKPF _ (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs (allocBufL lbl n vals s).1.vs s.promises ∧
    (allocBufL lbl n vals s).2 = cst (.loc ⟨lbl, 0⟩ 0)
  have hget : ∀ t : Nat, (allocBufL lbl n vals s).1.mem[t]? =
      if t < s.mem.size then s.mem[t]? else if t < s.mem.size + n then some (f (t - s.mem.size)) else none := by
    intro t; rw [hM]; exact fold_get f n s.mem t
  have hsz : (allocBufL lbl n vals s).1.mem.size = s.mem.size + n := by rw [hM]; exact fold_size f n s.mem
  have hold : ∀ t, t < s.mem.size → (allocBufL lbl n vals s).1.mem[t]? = s.mem[t]? := fun t ht => by
    rw [hget t]; simp [ht]
  have hmono : ∀ {U : Ty} {vs : List Word}, ValOf η U vs → ValOf (allocE η lbl (.array (.lit N) e)) U vs :=
    fun h => ValOf_mono (η₁ := η) (η₂ := allocE η lbl (.array (.lit N) e)) rfl rfl
      (fun _ _ h' => allocE_sub hnone h') (fun _ => Nat.le_refl _) h
  have hMem : MemOKP (allocE η lbl (.array (.lit N) e)) (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs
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
        · exact Or.inr (WordOK_map hmono hw')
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
      exact PairOK_map hmono (h2 t m0 m1 c hp h0 h1' hc)
    · rw [hsz]; exact Nat.lt_of_lt_of_le (h3 t hp) (Nat.le_add_right _ _)
  refine ⟨hMem, fun l' c' hc' hown' => ?_, rfl⟩
  by_cases hl : l' = lbl
  · subst hl
    rw [allocE_eq] at hc'; cases hc'
    have hrc : (allocE η l' (.array (.lit N) e)).rc l' ≤ (allocE η l' (.array (.lit N) e)).ini l' :=
      TEnv.rc_le_ini _ _
    refine ⟨(List.range n).map (fun j => cst (bufValL vals j)), Or.inr ?_, fun o v hov => LatestSF_of_LatestS ?_,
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
    exact OwnCellF_frame (ho l' c' hc' hown') hmono rfl rfl hold
      (fun t m ht hm' => by
        rw [hget t] at hm'
        simp only [Nat.not_lt.2 ht, ite_false] at hm'
        split at hm'
        · simp only [Option.some.injEq] at hm'; subst hm'
          intro e; apply hl; simpa [f, offs] using e.symm
        · cases hm')
      (fun o => by rw [hV]; simp [hl]) (fun _ h => h) (fun _ _ h _ _ => h) (fun _ h => h) hm.2.2

theorem allocBufL_newOK {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us)
    (hv : vals.length = N * nWords us ∧ ∀ j, j < N →
      ValOf (allocE η lbl (.array (.lit N) e)) e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (t : Nat) (m : Msg) (ht : s.mem.size ≤ t)
    (hm : (allocBufL lbl (N * nWords us) vals s).1.mem[t]? = some m) :
    WordOK (allocE η lbl (.array (.lit N) e)) (.array (.lit N) e) m.loc.offset (mw m) := by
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

theorem allocBufL_grows (lbl : AllocLabel) (n : Nat) (vals : List WeakMem.Val) (s : St) :
    GrowsAt s.mem (allocBufL lbl n vals s).1.mem lbl ∧ (allocBufL lbl n vals s).1.promises = s.promises ∧
      (allocBufL lbl n vals s).1.nalloc = s.nalloc + 1 := by
  let f : Nat → Msg := fun j => ⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩
  have hM : (allocBufL lbl n vals s).1.mem = (List.range n).foldl (fun m j => m.push (f j)) s.mem :=
    allocBufL_mem lbl n vals s
  refine ⟨⟨?_, fun t ht => ?_, fun t m ht hm => ?_⟩, rfl, rfl⟩
  · rw [hM, fold_size]; omega
  · rw [hM, fold_get]; simp [ht]
  · rw [hM, fold_get] at hm
    have h0 : ¬ t < s.mem.size := by omega
    simp only [h0, ite_false] at hm
    split at hm
    · simp only [Option.some.injEq] at hm; subst hm; rfl
    · cases hm

theorem PrivCoh_allocBufL {E E' : TEnv} {s : St} {lbl : AllocLabel} {n : Nat} {vals : List WeakMem.Val}
    (h : PrivCoh E s) (hU : ∀ a, PrivU E' a → a.label ≠ lbl → PrivU E a)
    (hO : OwnOKPF E' (allocBufL lbl n vals s).1.mem (allocBufL lbl n vals s).1.pairs (allocBufL lbl n vals s).1.vs
      (allocBufL lbl n vals s).1.promises)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label = lbl → t ∈ s.promises)
    (hz : ∀ a, PrivU E' a → a.label = lbl → False) : PrivCoh E' (allocBufL lbl n vals s).1 := by
  obtain ⟨hg, hpr, -⟩ := allocBufL_grows lbl n vals s
  refine PrivCoh_growsAt h hU hO hg (fun t h1 h2 => absurd (hpr ▸ h1) h2) fun t m ht hm hu hl => ?_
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

theorem allocBufL_vWr_le (lbl : AllocLabel) (n : Nat) (vals : List WeakMem.Val) (s : St) :
    s.vs.vWr ≤ (allocBufL lbl n vals s).1.vs.vWr :=
  show s.vs.vWr ≤ max s.vs.vWr (s.mem.size + n - 1) from Nat.le_max_left _ _

theorem OwnPubV_allocBufL {E : TEnv} {s : St} (h : OwnPubV E s) (hpl : PromLt s) (lbl : AllocLabel) (n : Nat)
    (vals : List WeakMem.Val) : OwnPubV E (allocBufL lbl n vals s).1 := by
  obtain ⟨hg, hpr, -⟩ := allocBufL_grows lbl n vals s
  exact h.mono (allocBufL_vWr_le lbl n vals s) hpl (fun t h1 h2 => absurd (by rw [hpr]; exact h1) h2)
    (fun u hu => .inl (by rw [hpr] at hu; exact hu)) hg.2.1

theorem BoxInv_allocBufL {g : G} {E E' : TEnv} {s : St} {lbl : AllocLabel} {n : Nat} {vals : List WeakMem.Val}
    (h : BoxInv g E s) (hlbl : lbl = freshLabel g.lbase g.n g.i s.nalloc) (hb : E'.box = E.box) (hse : E'.seen = E.seen)
    (hs : ∀ l, l ≠ lbl → E'.sto l = E.sto l) (hi : ∀ l, l ≠ lbl → E'.ini l = E.ini l)
    (hpf : ∀ l, l ≠ lbl → E'.pfr l = E.pfr l := by intro _ _; rfl)
    (hp : E'.prog = E.prog := by first | rfl | assumption | (apply Eq.symm; assumption)) :
    BoxInv g E' (allocBufL lbl n vals s).1 := by
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows lbl n vals s
  have hne : ∀ l B, E.box l = some B → l ≠ lbl := fun l B hl he => by
    rw [he, hlbl, h.1 s.nalloc (Nat.le_refl _)] at hl; cases hl
  exact BoxInv_tr (hp := hp) (hcd := fun x hx _ => have hne : x ≠ lbl := fun e => (by
      have h1 := h.2.1.2.1; have h2 := TermRun.le_freshLabel g.lbase g.n g.i s.nalloc; rw [e, hlbl] at hx; omega)
      ⟨hs x hne, hi x hne, hpf x hne⟩) h hb (fun _ _ _ h => by rw [hse] at h; exact h) (fun l B hl => hs l (hne l B hl))
    (fun l B hl => hi l (hne l B hl))
    (by rw [hna]; omega)
    (fun l B hl o v t hv => by
      rw [hpr]; exact LatestP_growsAt hv hg (hne l B hl) (fun _ h => h) (fun _ h1 h2 => absurd h1 h2))
    (fun l B hl _ o v hv => by
      rw [hpr]; exact LatestS_growsAt hv hg (hne l B hl) (by simp [allocBufL, hne l B hl]))

theorem memInv_allocBufL {g : G} {η : TEnv} {s : St} {K : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    (hm : MemInv g (CE η) s) (hus : accs e = some us)
    (hv : vals.length = K * nWords us ∧ ∀ (E : TEnv) j, j < K →
      ValOf E e (((vals.map cst).drop (j * nWords us)).take (nWords us))) :
    MemInv g (allocE (CE (η.withSto η.sto (bumpIni η.ini (freshLabel g.lbase g.n g.i s.nalloc) K)
        (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i s.nalloc) K)))
        (freshLabel g.lbase g.n g.i s.nalloc) (.array (.lit K) e))
      (allocBufL (freshLabel g.lbase g.n g.i s.nalloc) (K * nWords us) vals s).1 := by
  let lbl := freshLabel g.lbase g.n g.i s.nalloc
  let ini' := bumpIni η.ini lbl K
  let rini' := bumpIni η.rini lbl K
  let E0 := CE (η.withSto η.sto ini' (Ri := rini'))
  let T := Ty.array (.lit K) e
  let E' := allocE E0 lbl T
  let R := allocBufL lbl (K * nWords us) vals s
  show MemInv g E' R.1
  obtain ⟨hmo, hoo, hpl, hfr, hsn, hoh, hpd, hopub, hpi, hbi, hpo⟩ := id hm
  obtain ⟨hnone, hfresh, hi0, -, hpf0⟩ := hfr.1 s.nalloc (Nat.le_refl _)
  have hnone0 : E0.sto lbl = none := hnone
  have hsub0 : ∀ l c, (CE η).sto l = some c → E0.sto l = some c := fun l c h => h
  have hile0 : ∀ l, (CE η).ini l ≤ E0.ini l := bumpIni_le η.ini lbl K
  have hmo0 : MemOKP E0 s.mem s.pairs s.promises :=
    MemOKP_mono hmo rfl rfl hsub0 hile0 (fun t m c h hc => hc) (hri := fun l => bumpIni_le η.rini lbl K l)
  have hmono0 : ∀ {U : Ty} {vs : List Word}, ValOf (CE η) U vs → ValOf E0 U vs :=
    fun h => ValOf_mono (η₁ := CE η) (η₂ := E0) rfl rfl hsub0 hile0 h (hri := fun l => bumpIni_le η.rini lbl K l)
  have hoo0 : OwnOKPF E0 s.mem s.pairs s.vs s.promises := by
    intro l c hc ho
    have hne : l ≠ lbl := fun h => by rw [h] at hc; rw [hnone0] at hc; cases hc
    exact OwnCellF_env (hoo l c hc ho) hmono0 (bumpIni_other _ _ _ _ hne) rfl hmo.2.2 (bumpIni_other _ _ _ _ hne)
  have hi0' : η.ini lbl = 0 := hi0
  have hini : E0.ini lbl ≤ K := by
    show bumpIni η.ini lbl K lbl ≤ K
    rw [bumpIni_self, hi0']
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.le_refl _⟩
  have hvE : vals.length = K * nWords us ∧ ∀ j, j < K →
      ValOf E' e (((vals.map cst).drop (j * nWords us)).take (nWords us)) :=
    ⟨hv.1, fun j hj => hv.2 _ j hj⟩
  have hab := allocBufL_okP (lbl := lbl) (N := K) (e := e) (us := us) (vals := vals)
    (s := s) (η := E0) hus hvE hini hfresh hnone0 hpl hpo.2.1 hmo0 hoo0 hpf0
  obtain ⟨hmo', hoo', -⟩ := hab
  obtain ⟨hg, hpr, hna⟩ := allocBufL_grows lbl (K * nWords us) vals s
  have hwE : ∀ T o w, WordOK (CE η) T o w → WordOK E' T o w := fun T o w h =>
    WordOK_mono (η₁ := CE η) (η₂ := E') rfl rfl (fun l c h' => allocE_sub (η := E0) hnone0 h')
      (bumpIni_le _ _ _) (fun _ _ h' => h') (fun _ h' => h') h (hri := fun l => bumpIni_le η.rini lbl K l)
  have hiniE : ∀ l c o, l ≠ lbl → InitR E' c l o → InitR (CE η) c l o := fun l c o hl hi N1 e1 us1 h1 h2 => by
    have := hi N1 e1 us1 h1 h2
    rw [show E'.ini l = η.ini l from bumpIni_other _ _ _ _ hl] at this; exact this
  have hoh' : OwnHidP E' R.1.mem R.1.vs R.1.promises := by
    refine ⟨?_, ?_⟩
    · intro l c hc ho o hi
      by_cases hl : l = lbl
      · rw [hl] at hc hi
        have hcT : c = ⟨T, some η.tid⟩ := by
          have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
          rw [h2] at hc; exact (Option.some.inj hc).symm
        subst hcT
        rw [hl]
        unfold HiddenP
        intro t m hP hm' hloc hnok
        exfalso
        -- a zero: no placeholder (tstepM_newBufA :12767–12774)
        apply hnok
        by_cases hlt : t < s.mem.size
        · rw [hg.2.1 t hlt] at hm'
          exact (hP (hfresh t m hm' (by rw [hloc]))).elim
        · have hw := allocBufL_newOK (lbl := lbl) (N := K) (e := e) (us := us) (vals := vals)
            (s := s) (η := E0) hus hvE t m (by omega) hm'
          rw [hloc] at hw; exact hw
      · rw [allocE_ne hl] at hc
        have hrc : E'.rc l = (CE η).rc l := TEnv.rc_congr (bumpIni_other _ _ _ _ hl) (bumpIni_other _ _ _ _ hl)
        exact HiddenP_growsAt (hoh.1 l c hc ho o (fun N1 e1 us1 h1 h2 => by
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
          fun o hi => HiddenP_growsAt (hH o (hiniE l c o hl hi)) (hwE _ _) (Nat.le_refl _) hg hl
          (fun t h1 h2 => absurd h1 h2)⟩
  have hpd' : PubDefP E' R.1.mem R.1.promises := by
    intro l c f hc hown hf o hi
    by_cases hl : l = lbl
    · rw [hl] at hc
      have h2 : E'.sto lbl = some ⟨T, some η.tid⟩ := allocE_eq
      rw [h2] at hc; cases hc; exact (hown rfl).elim
    · rw [allocE_ne hl] at hc
      exact HiddenP_growsAt (hpd l c f hc hown hf o (hiniE l c o hl hi)) (hwE _ _) (Nat.le_refl _) hg hl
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
  have hpi' : PubInv E' R.1 := by
    refine PubInv_grow (E := CE η) (E' := E') (hri := fun l => bumpIni_le η.rini lbl K l) (hbs := fun l hb h => by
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
      ⟨fun j hj => ?_, PrivCoh_allocBufL hfr.2.1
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
        by first | exact hfr.2.2 | (simp only [CE, TEnv.withSto, allocE, boxE, seeE, pubEnvAt, TEnv.unsee] at hfr ⊢; exact hfr.2.2) | simpa using hfr.2.2⟩,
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


/-- **Plan statement 2, per-element case**: a fresh buffer of `K` elements, element `j` holding its own take-back
words (chunk `j` of `vals`), keeps `MemInv`, all `K` slots initialised. -/
theorem memInv_allocBufW {g : G} {η : TEnv} {s : St} {K : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    (hm : MemInv g (CE η) s) (hus : accs e = some us) (hd : Ty.lendCellOK e = true)
    (hl : vals.length = K * nWords us)
    (hw : ∀ j, j < K → TakeW e (((vals.map cst).drop (j * nWords us)).take (nWords us))) :
    MemInv g (allocE (CE (η.withSto η.sto (bumpIni η.ini (freshLabel g.lbase g.n g.i s.nalloc) K)
        (Ri := bumpIni η.rini (freshLabel g.lbase g.n g.i s.nalloc) K)))
        (freshLabel g.lbase g.n g.i s.nalloc) (.array (.lit K) e))
      (allocBufL (freshLabel g.lbase g.n g.i s.nalloc) (K * nWords us) vals s).1 :=
  memInv_allocBufL hm hus ⟨hl, fun E j hj => takeW_ValOf hd (hw j hj) E⟩

/-- **Plan statement 3, per-element case**. -/
theorem allocBufW_ok {lbl : AllocLabel} {N : Nat} {e : Ty} {us : List Acc} {vals : List WeakMem.Val}
    {s : St} {η : TEnv} (hus : accs e = some us) (hd : Ty.lendCellOK e = true)
    (hl : vals.length = N * nWords us)
    (hw : ∀ j, j < N → TakeW e (((vals.map cst).drop (j * nWords us)).take (nWords us)))
    (hini : η.ini lbl ≤ N)
    (hfresh : ∀ (t : Nat) (m : Msg), s.mem[t]? = some m → m.loc.label ≠ lbl)
    (hnone : η.sto lbl = none)
    (hm : MemOK η s.mem s.pairs) (ho : OwnOK η s.mem s.vs) :
    MemOK (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.pairs ∧
      OwnOK (allocE η lbl (.array (.lit N) e)) (allocBufL lbl (N * nWords us) vals s).1.mem
        (allocBufL lbl (N * nWords us) vals s).1.vs ∧
      (allocBufL lbl (N * nWords us) vals s).2 = cst (.loc ⟨lbl, 0⟩ 0) :=
  allocBufL_ok hus ⟨hl, fun j hj => takeW_ValOf hd (hw j hj) _⟩ hini hfresh hnone hm ho

/-! ### Zero fill and the cell words of an alloc move (`allocVals_takeW`) -/

/-- A lendable cell's zero words are take-back words (fix .w64 / lanes give `[num 0]`, prod concatenates). -/
theorem zero_takeW : ∀ (τ : Ty) (zs : List WeakMem.Val), Ty.lendCellOK τ = true → zeroWords τ = some zs →
    TakeW τ (zs.map cst) := by
  intro τ
  induction τ with
  | fix sg w =>
      intro zs _ hz
      simp only [zeroWords, Option.some.injEq] at hz; subst hz
      exact ⟨0, Nat.two_pow_pos _, rfl⟩
  | lanes sg w =>
      intro zs _ hz
      simp only [zeroWords, Option.some.injEq] at hz; subst hz
      exact ⟨0, rfl⟩
  | prod a b iha ihb =>
      intro zs hd hz
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      cases ha : zeroWords a with
      | none => simp [zeroWords, ha] at hz
      | some za =>
        cases hb : zeroWords b with
        | none => simp [zeroWords, ha, hb] at hz
        | some zb =>
          simp [zeroWords, ha, hb] at hz
          subst hz
          exact ⟨za.map cst, zb.map cst, List.map_append, iha za hd.1 ha, ihb zb hd.2 hb⟩
  | _ => intro zs hd; simp [Ty.lendCellOK] at hd

/-- Chunk `j` of a replicated block list is the block. -/
theorem slice_replicate {α : Type} (zs : List α) : ∀ (m j : Nat), j < m →
    (((List.replicate m zs).flatten.drop (j * zs.length)).take zs.length) = zs := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      rw [List.replicate_succ, List.flatten_cons]
      cases j with
      | zero => rw [Nat.zero_mul, List.drop_zero, List.take_left]
      | succ j =>
          rw [Nat.succ_mul, Nat.add_comm (j * zs.length), ← List.drop_drop, List.drop_left]
          exact ih j (by omega)

/-- **The cell words of an alloc move are take-back words**: `lnNew`'s zero fill and
`takeBack`'s `TakeW` cells alike. -/
theorem allocVals_takeW {th : TTh} {a : At} {nm : ExtName} {τ : Ty} {m : Nat} {us : List Acc} {vals : List WeakMem.Val}
    (hV : AllocVals th a nm τ m us vals) :
    ∀ j, j < m → TakeW τ (((vals.map cst).drop (j * nWords us)).take (nWords us)) := by
  obtain ⟨d, kI, rt, ws, -, -, hd, hus, -, hv⟩ := hV
  rcases hv with ⟨zs, -, hz, rfl⟩ | ⟨-, hw⟩
  · intro j hj
    have hT := zero_takeW τ zs hd hz
    have hl := (takeW_len τ _ hd hT).2
    rw [wc, hus] at hl
    simp at hl
    have hs := slice_replicate (zs.map cst) m j hj
    rw [List.length_map] at hs
    rw [List.map_flatten, List.map_replicate, hl, hs]
    exact hT
  · exact hw

/-! ### The alloc move's environment, closure and value facts -/

/-- The environment after an alloc move at label `lbl` (`K` initialised cells of type `T`):
`ini`/`rini` bumped at `lbl`, then `lbl ↦ T` (`newBufA`'s `E'`, TermStep :12701-12720). -/
abbrev allocEnv (η : TEnv) (lbl : AllocLabel) (K : Nat) (T : Ty) : TEnv :=
  allocE (CE (η.withSto η.sto (bumpIni η.ini lbl K) (Ri := bumpIni η.rini lbl K))) lbl T

/-- A lendable cell type is closed: `cl` fixes it (fix/lanes leaves, records of them). -/
theorem cl_lendCellOK (ρ : Nat → Nat) (W : Nat → Ty) (c d : Nat) :
    ∀ τ : Ty, τ.lendCellOK = true → cl ρ W c d τ = τ := by
  intro τ
  induction τ with
  | prod a b iha ihb =>
      intro h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at h
      simp only [cl, iha h.1, ihb h.2]
  | _ => intro h; first | rfl | simp [Ty.lendCellOK] at h

/-- Take-back words are numbers. -/
theorem takeW_num : ∀ (τ : Ty) (ws : List Word), TakeW τ ws → ∀ w ∈ ws, ∃ q, w.val = .num q := by
  intro τ
  induction τ with
  | fix sg wd => intro ws h w hw; obtain ⟨n, -, rfl⟩ := h; simp at hw; subst hw; exact ⟨n, rfl⟩
  | lanes sg wd => intro ws h w hw; obtain ⟨n, rfl⟩ := h; simp at hw; subst hw; exact ⟨n, rfl⟩
  | prod a b iha ihb =>
      intro ws h w hw
      obtain ⟨w1, w2, rfl, h1, h2⟩ := h
      rcases List.mem_append.1 hw with hw | hw
      · exact iha w1 h1 w hw
      · exact ihb w2 h2 w hw
  | _ => intro ws h; exact h.elim

/-- **The cell values of an alloc move are numbers.** -/
theorem allocVals_num {th : TTh} {a : At} {nm : ExtName} {τ : Ty} {m : Nat} {us : List Acc} {vals : List WeakMem.Val}
    (hV : AllocVals th a nm τ m us vals) : ∀ v ∈ vals, ∃ q, v = .num q := by
  have hw := allocVals_takeW hV
  obtain ⟨-, -, -, -, -, -, -, -, hl, -⟩ := hV
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  have hpos : 0 < nWords us := by
    rcases Nat.eq_zero_or_pos (nWords us) with h0 | h0
    · rw [h0, Nat.mul_zero] at hl; omega
    · exact h0
  have hj : t / nWords us < m := by
    rw [hl] at ht; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
  have hr : t % nWords us < nWords us := Nat.mod_lt _ hpos
  have he : t / nWords us * nWords us + t % nWords us = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t (nWords us)
  have hmem : cst vals[t] ∈ ((vals.map cst).drop (t / nWords us * nWords us)).take (nWords us) := by
    rw [List.mem_iff_getElem]
    refine ⟨t % nWords us, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, List.length_map]; omega
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_map, he]
  obtain ⟨q, hq⟩ := takeW_num τ _ (hw _ hj) _ hmem
  exact ⟨q, hq⟩

/-- The values an alloc result writes are numbers. -/
theorem allocRes_vals_num {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) :
    ∃ (m : Nat) (us : List Acc) (vals : List WeakMem.Val),
      r.1 = (allocBufL (freshLabel lb n i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem ∧
      ∀ v ∈ vals, ∃ q, v = .num q := by
  obtain ⟨_, _, _, _, _, m, us, vals, -, -, -, rfl, hV⟩ := hA
  exact ⟨m, us, vals, rfl, allocVals_num hV⟩

/-- An alloc result raises the allocation count by one. -/
theorem allocRes_nalloc1 {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.nalloc = th.nalloc + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  rfl

/-! ### Typing inversion and the alloc footprint -/

/-- An `Opq × Int[k]` argument's last word is the number `ev ρ k` (`numOf` of the tail). -/
theorem extArg_opqInt {ρ : Nat → Nat} {η : TEnv} {o : Opq} {k : Idx} {sh : Shp} {ws : List Word}
    (h : VR ρ η (.prod (.opq o) (.intS k)) sh ws) (hwc : sh.wc ≠ none) : numOf (ws.drop 1) = some (ev ρ k) := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some j =>
    obtain ⟨-, hm0, hm2⟩ := h j hra
    obtain ⟨v, hm, -⟩ := OpqR_single hm0
    rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, ws⟩⟩⟩ <;> rcases j with _ | _ | j <;>
      (try simp [VR] at hm hm2) <;>
      (try simp [numOf, hm2])

/-- **Typing inversion at an allocating extern** (by `CkW_let`,
`cases hop with | ext`, the `lnNew`/`takeBack` sigs (CoreTerm :828/:831), `VR` of `.intS kI` against `numOf`). -/
theorem allocExt_inv {p : Prog} {η : TEnv} {cx : Cx} {ρ : Nat → Nat} {th : TTh} {x : String} {nm : ExtName} {a : At}
    {e : Expr} {τ : Ty} {m : Nat} {us : List Acc} {vals : List WeakMem.Val}
    (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hterm : th.term = .let_ x (.ext nm a) e) (hal : nm.isAlloc = true) (hV : AllocVals th a nm τ m us vals) :
    ∃ t c₁ c' d kI, cx.use a = .ok (t, c₁) ∧ SubS c₁ t nm.sig.1 ∧ c₁.bind x nm.sig.2 = .ok c' ∧
      c'.ret = cx.ret ∧ TypedK p η c' e ∧ nm.sig.2 = .refine (.loc .own (.array kI τ)) (.ini kI) ∧
      ev ρ kI = m ∧ close th.σs τ = τ ∧ (nm = .lnNew d τ kI ∨ nm = .takeBack d τ kI) := by
  have hT2 := hT.2
  rw [hterm] at hT2
  obtain ⟨c', -, hop, he, hck, -⟩ := TermA4.CkW_let hT2
  cases hop with
  | ext hu hok hsub hb =>
    have hret : c'.ret = cx.ret := (bind_ret hb).trans (use_ret hu)
    obtain ⟨hi1, rt1, ws1, hev1, hvr1, hl1⟩ := use_FInv hu hi
    obtain ⟨d, kI, rt, ws, hev, hnum, hd, -, -, hv⟩ := hV
    rw [hev] at hev1; cases hev1
    have hnm : nm = .lnNew d τ kI ∨ nm = .takeBack d τ kI := hv.imp (fun ⟨_, h, _⟩ => h) (fun h => h.1)
    have hvr := VR_sub hi1.1 hsub _ _ hvr1
    have hwc : (shp rt1).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
    have hev2 : ev ρ kI = m := by
      rcases hnm with rfl | rfl <;>
        exact Option.some.inj ((extArg_opqInt hvr hwc).symm.trans hnum)
    refine ⟨_, _, c', d, kI, hu, hsub, hb, hret, ⟨he, hck⟩, by rcases hnm with rfl | rfl <;> rfl, hev2,
      close_lendCellOK th.σs hd, hnm⟩
  | extPeek _ hpk _ _ _ =>
    have key : ∀ n : ExtName, n.isPeek = true → n.isAlloc = true → False := by
      intro n; cases n <;> simp [ExtName.isPeek, ExtName.isAlloc]
    exact (key nm hpk hal).elim

/-! (`allocRes_core` helpers) `allocBufL` twins of TermStep's `allocBuf_words`/`allocBuf_newT`/`allocBuf_undefT`
and the ground facts of a lendable cell type (the non-♭ copies of TermAllocFlatG `…F` lemmas, which sit
above this module). -/

/-- A lendable cell type is ground: closed, `mg`, `∀`-free, fixed by `cl` and `substTs`, and zeroable. -/
theorem lendCell_groundC : ∀ (τ : Ty), τ.lendCellOK = true →
    tb 0 τ = true ∧ (∀ (ρ : Nat → Nat) (W : Nat → Ty) (c d : Nat), cl ρ W c d τ = τ) ∧ mg τ = true ∧
      noIallV τ = true ∧ zeroableIn [] [] τ = true ∧ ∀ (σs : List Ty) (c d : Nat), substTs σs c d τ = τ := by
  intro τ
  induction τ with
  | fix sg w => intro _; exact ⟨by first | rfl | simp [tb], fun _ _ _ _ => by first | rfl | simp [cl], by first | rfl | simp [mg], by first | rfl | simp [noIallV], by first | rfl | simp [zeroableIn], fun _ _ _ => by first | rfl | simp [substTs]⟩
  | lanes sg w => intro _; exact ⟨by first | rfl | simp [tb], fun _ _ _ _ => by first | rfl | simp [cl], by first | rfl | simp [mg], by first | rfl | simp [noIallV], by first | rfl | simp [zeroableIn], fun _ _ _ => by first | rfl | simp [substTs]⟩
  | prod a b iha ihb =>
      intro hd
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := iha hd.1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ihb hd.2
      exact ⟨by simp [tb, a1, b1], fun ρ W c d => by simp [cl, a2, b2], by simp [mg, a3, b3],
        by simp [noIallV, a4, b4], by simp [zeroableIn, a5, b5], fun σs c d => by simp [substTs, a6, b6]⟩
  | _ => intro hd; simp [Ty.lendCellOK] at hd

/-- The array of `K` lendable cells an alloc creates satisfies `EFootP`'s new-cell side condition. -/
theorem lendArr_cellC {τ : Ty} (hd : τ.lendCellOK = true) (K : Nat) :
    Clo (.array (.lit K) τ) ∧ mg (.array (.lit K) τ) = true ∧ noIallV (.array (.lit K) τ) = true ∧ True := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := lendCell_groundC τ hd
  exact ⟨⟨by simp [tb, h1], fun ρ W c d => by simp [cl, clI, h2]⟩, by simp [mg, h3], by simp [noIallV, h4], trivial⟩

/-- `allocBuf_words` at `allocBufL`. -/
theorem allocBufL_wordsC {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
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

/-- `allocBuf_newT` at `allocBufL`. -/
theorem allocBufL_newTC {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
    {L : List Acc} (he : accs e = some L) (hn : nWords L = n) :
    NewAtT s.mem.size (allocBufL lbl (K * n) vals s).1.mem lbl (.array (.lit K) e) := by
  refine ⟨?_, allocBufL_wordsC he hn⟩
  refine .inr ⟨K, e, L, rfl, he, fun o ho => ?_⟩
  rw [hn] at ho
  refine ⟨s.mem.size + o, ⟨offs ⟨lbl, 0⟩ o, bufValL vals o, 0⟩, Nat.le_add_right _ _, ?_, by simp [offs]⟩
  rw [allocBufL_mem]
  have h := TermLiveProps.fold_get (fun j => (⟨offs ⟨lbl, 0⟩ j, bufValL vals j, 0⟩ : Msg))
    (List.range (K * n)) s.mem o (by simp; exact ho)
  rw [h]
  simp

/-- `allocBuf_undefT` at `allocBufL`: vacuous, the cells are zeroable. -/
theorem allocBufL_undefTC {lbl : AllocLabel} {K n : Nat} {vals : List WeakMem.Val} {s : St} {e : Ty}
    (hz : zeroableIn [] [] e = true) :
    UndefAtT (allocBufL lbl (K * n) vals s).1.mem lbl (.array (.lit K) e) :=
  fun hT => absurd hT (by simp [zeroableIn, hz])

/-- A state rebuilt from its own memory, pairs and a `withS` thread view is itself (no unfolding of the state). -/
theorem stOf_withS_self (s : St) (th : TTh) (p : List Ts) (h : s.pairs = p) : stOf s.mem p (withS th s) = s := by
  cases s; subst h; rfl

-- headroom for `allocRes_core` (it needs more than the default 200000 heartbeats at the decl).
set_option maxHeartbeats 800000 in
/-- **The alloc move's core facts**, `newBufA`-style. -/
theorem allocRes_core {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {cx : Cx} {ρ : Nat → Nat}
    {η : TEnv} {r : Memory × List Ts × TTh}
    (hp : g.p = p) (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hRP : RetPw th.σs th.stack cx.ret) (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ (x : String) (nm : ExtName) (a : At) (e : Expr) (τ : Ty) (m : Nat) (us : List Acc) (vals : List WeakMem.Val),
      th.term = .let_ x (.ext nm a) e ∧ nm.isAlloc = true ∧
      r = ((allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem, pairs,
           withS { th with
                   term := e,
                   env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                     [(allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env }
             (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) ∧
      AllocVals th a nm τ m us vals ∧
      Ext (CE η) (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) ∧
      Foot g (CE η) (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ))
        (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧
      MemInv g (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) (stOf r.1 r.2.1 r.2.2) ∧
      (∀ j, j < m → ∀ E, ValOf E τ (((vals.map cst).drop (j * nWords us)).take (nWords us))) ∧
      ThInvE p (allocEnv η (freshLabel g.lbase g.n g.i th.nalloc) m (.array (.lit m) τ)) r.2.2 := by
  -- `tstepM_newBufA`'s argument at `allocBufL` (iv = m: every cell holds a number), as the ♭
  -- `allocRes_coreB` + `allocRes_AB` (TermAllocFlatG/E) at the non-♭ layer.
  obtain ⟨x, nm, a, e, τ, K, us, vals, hterm, hal, -, rfl, hV⟩ := hA
  have hw := allocVals_takeW hV
  have hV' := hV
  obtain ⟨_, _, _, _, -, -, hd, hus, hlen, -⟩ := hV'
  have hval : ∀ (E : TEnv) j, j < K → ValOf E τ (((vals.map cst).drop (j * nWords us)).take (nWords us)) :=
    fun E j hj => takeW_ValOf hd (hw j hj) E
  obtain ⟨-, hcl, -, -, hz, hsT⟩ := lendCell_groundC τ hd
  obtain ⟨t, c₁, c', d, kI, hu, hsub, hb, hret, he, hsig2, hK, hcls, hnm⟩ := allocExt_inv hT hi hterm hal hV
  have htv1 := use_TvOK hu htv
  have htv' := (bind_TvOK hb htv1.1 (TermTv.extSig_tb _ _ (TermTv.ok_of_alloc hnm hd)) (TermTv.extSig_mg _ (TermTv.ok_of_alloc hnm hd))).1
  obtain ⟨hi1, -⟩ := use_FInv hu hi
  let lbl := freshLabel g.lbase g.n g.i th.nalloc
  let ini' := bumpIni η.ini lbl K
  let rini' := bumpIni η.rini lbl K
  let E0 := CE (η.withSto η.sto ini' (Ri := rini'))
  let T := Ty.array (.lit K) τ
  let E' := allocE E0 lbl T
  let η' := η.withSto E'.sto ini' (Ri := rini')
  let R := allocBufL lbl (K * nWords us) vals (stOf mem pairs th)
  have hpw : R.2 = cst (.loc ⟨lbl, 0⟩ 0) := rfl
  have hpw' : (allocBufL (freshLabel g.lbase g.n g.i th.nalloc) (K * nWords us) vals (stOf mem pairs th)).2
      = cst (.loc ⟨freshLabel g.lbase g.n g.i th.nalloc, 0⟩ 0) := rfl
  obtain ⟨-, -, -, hfr, -, -, -, -, -, -, -⟩ := id hm
  obtain ⟨hnone, -, hi0, hr0, -⟩ := hfr.1 th.nalloc (Nat.le_refl _)
  have hnone0 : E0.sto lbl = none := hnone
  obtain ⟨-, -, hna⟩ := allocBufL_grows lbl (K * nWords us) vals (stOf mem pairs th)
  -- the view extends η (tstepM_newBufA's `hx`)
  have hx : Ext η η' := Ext_withSto hE.2.1 (fun l c h => allocE_sub (η := E0) hnone0 h) (bumpIni_le _ _ _)
    (Ri := rini') (hRi := bumpIni_le _ _ _)
    (hSd := fun l c h h' => if e : l = lbl then e ▸ FreshLP.notDev hfr _
      else by have h2 := h; simp only [η', E', E0, TEnv.withSto, allocE, CE, e, ↓reduceIte] at h2; rw [h'] at h2; cases h2)
    (hIPd := fun l hl _ => ⟨if e : l = lbl then absurd (e ▸ hl) (FreshLP.notDev hfr _)
      else bumpIni_other _ _ _ l e, rfl⟩)
  -- the footprint (tstepM_newBufA's `EFoot_fresh` call, at `allocBufL`), with the fresh label blank before
  have hF : Foot g (CE η) E' (stOf mem pairs th) (stOf R.1.mem pairs (withS { th with
                   term := e,
                   env := (x, .refine (.loc .own (.array (.lit K) τ)) (.ini (.lit K)), [R.2]) :: th.env } R.1)) :=
    ⟨EFoot_fresh rfl rfl rfl rfl (lt_of_eq_succ hna)
      (fun l => allocE_sto_cases (T := T) (lendArr_cellC hd K)
        (allocBufL_newTC (lbl := lbl) (K := K) (vals := vals) (s := stOf mem pairs th) (e := τ) hus rfl)
        (allocBufL_undefTC (lbl := lbl) (K := K) (n := nWords us) (vals := vals) (s := stOf mem pairs th) hz) l)
      (fun _ => .inl rfl) (fun l => ite_ini_cases _ _ _ l) (hri := bumpIni_le _ _ _)
      (hrw := RiniW_of_ne fun l c h => bumpIni_other _ _ _ _ fun e => by
        subst e; cases h.symm.trans hnone0),
     fun l hl => fresh_blank hm hl⟩
  -- the memory half at the lemma's own type (an ascription made the unifier solve `?s.nalloc =?= th.nalloc`
  -- and time out); then moved to the goal by syntactic rewrites only
  have hmR0 := memInv_allocBufL (g := g) (η := η) (s := stOf mem pairs th) (K := K) (e := τ) (us := us) (vals := vals) hm hus ⟨hlen, hval⟩
  have hna0 : (stOf mem pairs th).nalloc = th.nalloc := rfl
  rw [hna0] at hmR0
  refine ⟨x, nm, a, e, τ, K, us, vals, hterm, hal, rfl, hV, Foot_ext (η := η) (η' := η') hF, hF,
    ?_, fun j hj E => hval E j hj,
    ⟨ρ, η', c', rfl, ⟨hE.1, hx.1, hx.2.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.ext hx⟩, TypedK_wit hx he, htv',
      bind_FInv hb (FInv_ext hE.2.1 hx hi1) ?_ ?_, by rw [hret]; exact hRP, hDy.letW hterm rfl⟩⟩
  · first
    | (rw [stOf_withS_self _ _ _ rfl]; exact hmR0)
    | exact hmR0
  · -- the handle: a locative to the whole new buffer, all `K` slots initialised (tstepM_newBufA's, iv = K)
    rw [hsig2]
    simp only [VR]
    refine ⟨Or.inr ⟨⟨lbl, 0⟩, ⟨T, some η.tid⟩, _, by first | rfl | simp [hpw, hpw', cst, Promises.TVal.mk0],
      (show E'.sto lbl = _ from allocE_eq), ?_, .refl, rfl, ?_⟩, ?_⟩
    · first
      | (simp only [cl, clI_zero, hK, hcl]; exact AtOff.here (Or.inr ⟨K, _, rfl, by simp [hus]⟩))
      | exact AtOff.here (Or.inr ⟨K, _, rfl, by simp [hus]⟩)
    · intro N' e' h; left
      exact ⟨by first | rfl | (simp only [cl, clI_zero, hK, hcl]; first | done | rfl), rfl⟩
    · intro a ha
      have hav : a = ⟨lbl, 0⟩ := by
        simp [hpw, hpw', cst, Promises.TVal.mk0] at ha
        first | exact ha.symm | exact ha | simp_all
      subst hav
      show ev ρ _ ≤ min (bumpIni η.ini lbl K lbl) (bumpIni η.rini lbl K lbl)
      rw [bumpIni_self, bumpIni_self, show η.ini lbl = 0 from hi0, show η.rini lbl = 0 from hr0, hK]
      exact Nat.le_min.2 ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  · -- the layout of the handle (tstepM_newBufA's last bullet; `close σs τ = τ`)
    rw [hsig2]
    refine ⟨fun us' h => by simp [accs] at h; subst h; rfl, ?_, by simp [wc, accs], ?_, ?_⟩
    · (try simp [skel, close, substTs, skelM, rf, hsT]) <;> rfl
    · simp only [Valid]; exact Or.inr ⟨⟨lbl, 0⟩, by first | rfl | simp [hpw, hpw', cst, Promises.TVal.mk0]⟩
    · (try simp [close, substTs, lyt, anyB_zero, idxC, ofMs, modeC, hsT]) <;> rfl

/-- **The alloc footprint**, `tstep_footprintN`'s per-result conclusion. -/
theorem allocRes_footprint {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {cx : Cx} {ρ : Nat → Nat}
    {η : TEnv} {r : Memory × List Ts × TTh}
    (hp : g.p = p) (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hRP : RetPw th.σs th.stack cx.ret) (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ E', Foot g (CE η) E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧ Ext (CE η) E' ∧
      ThInvE p E' r.2.2 ∧ MemInv g E' (stOf r.1 r.2.1 r.2.2) ∧ NewCellSto g ρ η th E' := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, hterm, -, -, -, hx, hF, hm', -, hT'⟩ :=
    allocRes_core hp hT hi hE htv hm hbf hRP hTy hDy hA
  refine ⟨_, hF, hx, hT', hm', NewCellSto_vac fun x' a' T' e' h => ?_⟩
  rw [hterm] at h; cases h

/-- `allocRes_footprint` without `NewCellSto` (`tstep_footprint`'s shape). -/
theorem allocRes_footprint' {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {cx : Cx} {ρ : Nat → Nat}
    {η : TEnv} {r : Memory × List Ts × TTh}
    (hp : g.p = p) (hT : TypedK p η cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env)
    (hE : EnvOK p η) (htv : TvOK cx) (hm : MemInv g (CE η) (stOf mem pairs th)) (hbf : g.boxFence = true)
    (hRP : RetPw th.σs th.stack cx.ret) (hTy : TyOKE g (CE η)) (hDy : DyFr p annNew (progTgts p) η th.σs th.term)
    (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ E', Foot g (CE η) E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧ Ext (CE η) E' ∧
      ThInvE p E' r.2.2 ∧ MemInv g E' (stOf r.1 r.2.1 r.2.2) :=
  let ⟨E', h1, h2, h3, h4, _⟩ := allocRes_footprint hp hT hi hE htv hm hbf hRP hTy hDy hA
  ⟨E', h1, h2, h3, h4⟩

/-- `allocRes_footprint'` from `ThInvE` at a code-value view. -/
theorem allocRes_inv {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {E : TEnv}
    {r : Memory × List Ts × TTh}
    (hTE : ThInvE p E th) (hm : MemInv g E (stOf mem pairs th)) (hbf : g.boxFence = true) (hTy : TyOKE g E)
    (hp : g.p = p) (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∃ E', Foot g E E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2) ∧ Ext E E' ∧
      ThInvE p E' r.2.2 ∧ MemInv g E' (stOf r.1 r.2.1 r.2.2) := by
  obtain ⟨ρ, η, cx, rfl, hE, hT, htv, hi, hRP, hDy⟩ := hTE
  exact allocRes_footprint' hp hT hi hE htv hm hbf hRP hTy hDy hA

/-- **`ThInvM` across an alloc result** (the records are kept: `withS` keeps `tys`). -/
theorem ThInvM_alloc {p : Prog} {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hp : g.p = p) (h : ThInvM p g mem pairs th) (hA : AllocRes g.lbase g.n g.i mem pairs th r) :
    ThInvM p g r.1 r.2.1 r.2.2 := by
  obtain ⟨E, hTE, hm, hbf, hTy, hRc⟩ := h
  obtain ⟨E', hF, -, hT', hm'⟩ := allocRes_inv hTE hm hbf hTy hp hA
  refine ⟨E', hT', hm', hbf, TyOKE_foot hF.1 hTy hRc, RecFresh_mono hRc ?_⟩
  rw [allocRes_nalloc1 hA]; exact Nat.le_succ _

/-- (helper for `allocRes_latest_keep`) Pushing messages none of which is at `b` keeps `b`'s latest value. -/
private theorem latestIs_foldl_push_ne {b : Address} {v : WeakMem.Val} (f : Nat → Msg) :
    ∀ (l : List Nat) (M : Memory), (∀ j ∈ l, (f j).loc ≠ b) → Promises.LatestIs M b v →
      Promises.LatestIs (l.foldl (fun m j => m.push (f j)) M) b v
  | [], _, _, h => h
  | j :: l, M, hne, h => by
      simp only [List.foldl_cons]
      exact latestIs_foldl_push_ne f l _ (fun j' hj' => hne j' (by simp [hj']))
        (Promises.latestIs_push_ne (f j) (hne j (by simp)) h)

/-- **An alloc result keeps every old latest value** (it pushes only at the fresh label). -/
theorem allocRes_latest_keep {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r)
    (hfr : ∀ (t : Nat) (m : Msg), mem[t]? = some m → m.loc.label ≠ freshLabel lb n i th.nalloc) :
    ∀ b v, Promises.LatestIs mem b v → Promises.LatestIs r.1 b v := by
  intro b v hl
  obtain ⟨_, _, _, _, _, m, us, vals, -, -, -, rfl, -⟩ := hA
  have hb : b.label ≠ freshLabel lb n i th.nalloc := by
    obtain ⟨t, m0, hm0, hloc, -⟩ := hl
    rw [← hloc]; exact hfr t m0 hm0
  show Promises.LatestIs (allocBufL (freshLabel lb n i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem b v
  rw [allocBufL_mem]
  exact latestIs_foldl_push_ne _ _ _ (fun j _ he => hb (by subst he; rfl)) hl

end TermAllocStep

#print axioms TermAllocStep.allocBufL_mem
#print axioms TermAllocStep.memInv_allocBufL
#print axioms TermAllocStep.memInv_allocBufW
#print axioms TermAllocStep.allocVals_takeW
#print axioms TermAllocStep.cl_lendCellOK
#print axioms TermAllocStep.allocVals_num
#print axioms TermAllocStep.allocRes_vals_num
#print axioms TermAllocStep.allocExt_inv
#print axioms TermAllocStep.allocRes_core
#print axioms TermAllocStep.allocRes_footprint
#print axioms TermAllocStep.allocRes_footprint'
#print axioms TermAllocStep.allocRes_inv
#print axioms TermAllocStep.ThInvM_alloc
#print axioms TermAllocStep.allocRes_latest_keep
