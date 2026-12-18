import Binman.RSched2

/-! # Group 2: the collector's simple steps (flush, H3 completion, relocation done) -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

namespace RInv

theorem h3c (I : RInv C s) (hcp : s.cp = .h3wait) : RInv C { s with cp := .copy } :=
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with cp := .copy }) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact ⟨(h : TgtOK C s a e).1, fun _ h' => by rcases h' with h' | h' | h' <;> cases h'⟩ :)
    nomark := fun h => by cases h
    cop := fun x b h => by have := (I.cop x b h).1; rw [hcp] at this; cases this
    fin := fun h => by rcases h with h | h <;> cases h
    post := fun _ => I.post (.inr (.inr (.inl hcp))) }

theorem rd (I : RInv C s) (hcp : s.cp = .copy) (hco : ∀ x, s.cop x = none) :
    RInv C { s with cp := .done } :=
  { I with
    ok := (AllRefs.imp (s := s) (Q := RefOK C { s with cp := .done }) I.ok fun r h => by
      cases r with
      | null => trivial
      | ptr a e o => exact ⟨(h : TgtOK C s a e).1, fun _ h' => by rcases h' with h' | h' | h' <;> cases h'⟩ :)
    nomark := fun h => by cases h
    cop := fun x b h => by simp only [hco] at h; cases h
    fin := fun h => by rcases h with h | h <;> cases h
    post := fun _ => I.post (.inr (.inr (.inr (.inl hcp)))) }

theorem fl (I : RInv C s) {c : Nat} (hc : c < C.nc) :
    RInv C { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) } := by
  have hent : ∀ z, Entry C { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) } z ↔ Entry C s z := by
    intro z
    constructor
    · rintro ((hq | hb) | ⟨c', hc', hb⟩)
      · exact .inl hq
      · exact .inr ⟨c, hc, hb⟩
      · by_cases hcc : c' = c
        · subst hcc; simp [upd] at hb
        · exact .inr ⟨c', hc', by simpa [upd, hcc] using hb⟩
    · rintro (hq | ⟨c', hc', hb⟩)
      · exact .inl (.inl hq)
      · by_cases hcc : c' = c
        · subst hcc; exact .inl (.inr hb)
        · exact .inr ⟨c', hc', by simpa [upd, hcc] using hb⟩
  have hR : ∀ y, Rch C { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) } y → Rch C s y :=
    rch_sub (fun _ => rfl) rfl (fun z hz => Rch.ofEntry ((hent z).mp hz))
      (fun r a e o hr he => Rch.ofRoot hr he)
  have hL : ∀ r, LRef C { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) } r → LRef C s r := fun r hr =>
    (lref_sub hR rfl hr).elim .inl id
  exact
  { I with
    ok := AllRefs.imp (s := s) I.ok fun r h => RefOK.mono (s := s) (s' := { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) }) rfl rfl (fun _ h => h) (fun _ _ h => h)
      (fun _ z hz => hz.elim .inl (fun he => .inr ((hent z).mpr he))) rfl (fun _ h => h) h
    win := fun r hr => I.win r (hL r hr)
    black := fun hm z hz => I.black hm z (hR z hz)
    noent := fun hnm z hz => I.noent hnm z ((hent z).mp hz)
    cop := fun x b hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x b hcb
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
        fun r hr => c13 r (hL r hr), fun h => c14 (hR b h)⟩
    r1 := fun h1 => by
      obtain ⟨ha, hb⟩ := I.r1 h1
      refine ⟨ha, fun c' hc' => ?_⟩
      by_cases hcc : c' = c
      · subst hcc; exact .inl (fun x => by simp [upd])
      · rcases hb c' hc' with h | h
        · exact .inl (fun x => by simpa [upd, hcc] using h x)
        · exact .inr h
    r2 := fun h2 => (I.r2 h2).elim .inl (fun ⟨he, hs⟩ => .inr ⟨fun z hz => he z ((hent z).mp hz), hs⟩)
    fin := fun h => ⟨fun z hz => (I.fin h).1 z ((hent z).mp hz), (I.fin h).2⟩
    post := fun h z hz => I.post h z (hR z hz)
    live := fun z hz => I.live z (hR z hz)
    entnm := fun z hz => I.entnm z ((hent z).mp hz)
    oidref := fun r hr => I.oidref r (hL r hr)
    oidinj := fun a b ha hb => I.oidinj a b (hR a ha) (hR b hb) }

end RInv

end Binman
