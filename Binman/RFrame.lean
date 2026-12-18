import Binman.RMut

/-! # Frame lemmas: how reachability, live references and the reference places change -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

/-- The references a context holds inside a load. -/
def PcRef : Pc → Ref → Prop
  | .idle, _ => False
  | .slow _ _ _ sr v, r => r = sr ∨ r = v
  | .heal _ _ _ sr _ w, r => r = sr ∨ r = w

theorem root_pc {s' : St} {t : Nat} {h : Bool} {P : Pc} (hsl : s'.slot = s.slot)
    (hcl : s'.cl = s.cl) (hpc : s'.pc = upd s.pc t (upd (s.pc t) h P)) {r : Ref}
    (hr : Root C s' r) : Root C s r ∨ (t < C.nt ∧ PcRef P r) := by
  rcases hr with ⟨u, k, hu, h'⟩ | ⟨c, k, hc, h'⟩ | ⟨u, k, a, f, j, sr, v, hu, hp, hrr⟩ |
      ⟨u, k, a, f, j, sr, v, w, hu, hp, hrr⟩
  · rw [hsl] at h'; exact .inl (.inl ⟨u, k, hu, h'⟩)
  · rw [hcl] at h'; exact .inl (.inr (.inl ⟨c, k, hc, h'⟩))
  · rw [hpc, upd2_eq] at hp; split at hp
    · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
      exact .inr ⟨hu, by rw [hp]; exact hrr⟩
    · exact .inl (.inr (.inr (.inl ⟨u, k, a, f, j, sr, v, hu, hp, hrr⟩)))
  · rw [hpc, upd2_eq] at hp; split at hp
    · rename_i hh; obtain ⟨rfl, rfl⟩ := hh
      exact .inr ⟨hu, by rw [hp]; exact hrr⟩
    · exact .inl (.inr (.inr (.inr ⟨u, k, a, f, j, sr, v, w, hu, hp, hrr⟩)))

theorem rch_sub {s' : St} (hfw : ∀ a, s'.fwdA a = s.fwdA a) (hfld : s'.fld = s.fld)
    (hent : ∀ x, Entry C s' x → Rch C s x)
    (hroot : ∀ r a e o, Root C s' r → r = .ptr a e o → Rch C s (s.fwdA a)) :
    ∀ y, Rch C s' y → Rch C s y := by
  intro y hy
  refine (rch_mono (s := s) (fun _ => False) ?_ ?_ ?_ y hy).elim id False.elim
  · intro r a e o hr he; rw [hfw]; exact .inl (hroot r a e o hr he)
  · intro x hx; exact .inl (hent x hx)
  · intro x f a e o hx hf
    rw [hfw]; rw [hfld] at hf
    rcases hx with hx | hx
    · exact .inl (RchG.fld x f a e o hx hf)
    · exact hx.elim

theorem lref_sub {s' : St} (hR : ∀ y, Rch C s' y → Rch C s y) (hfld : s'.fld = s.fld)
    {r : Ref} (h : LRef C s' r) : Root C s' r ∨ LRef C s r := by
  rcases h with h | ⟨x, f, hx, hf⟩
  · exact .inl h
  · exact .inr (.inr ⟨x, f, hR x hx, by rw [← hfld]; exact hf⟩)

theorem AllRefs.setPc {s' : St} {Q : Ref → Prop} {t : Nat} {h : Bool} {P : Pc}
    (hA : AllRefs s Q) (hf : s'.fld = s.fld) (hsl : s'.slot = s.slot) (hcl : s'.cl = s.cl)
    (hpc : s'.pc = upd s.pc t (upd (s.pc t) h P)) (hP : ∀ r, PcRef P r → Q r) :
    AllRefs s' Q := by
  refine ⟨fun x f => by rw [hf]; exact hA.1 x f, fun u i => by rw [hsl]; exact hA.2.1 u i,
    fun c k => by rw [hcl]; exact hA.2.2.1 c k, fun u k a f j sr v hp => ?_,
    fun u k a f j sr v w hp => ?_⟩
  · rw [hpc, upd2_eq] at hp; split at hp
    · exact ⟨hP _ (by rw [hp]; simp [PcRef]), hP _ (by rw [hp]; simp [PcRef])⟩
    · exact hA.2.2.2.1 u k a f j sr v hp
  · rw [hpc, upd2_eq] at hp; split at hp
    · exact ⟨hP _ (by rw [hp]; simp [PcRef]), hP _ (by rw [hp]; simp [PcRef])⟩
    · exact hA.2.2.2.2 u k a f j sr v w hp

theorem TgtOK.mono {s' : St} {a e : Nat} (hep : s'.ep = s.ep) (hcp : s'.cp = s.cp)
    (hl : ∀ a, s.live a → s'.live a) (hmv : ∀ a b, s'.rs a = .moved b → s.rs a = .moved b)
    (hsh : isMark s.ep → ∀ a, shaded C s a → shaded C s' a) (hev : s'.ev = s.ev)
    (hpin : ∀ a, s.rs a = .pinned → s'.rs a = .pinned) (h : TgtOK C s a e) : TgtOK C s' a e := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun he => ?_, fun he hc => ?_⟩
  · rw [hep] at he ⊢; obtain ⟨l, m, sh, pn⟩ := h1 he
    refine ⟨hl a l, fun ⟨b, hb⟩ => m ⟨b, hmv a b hb⟩, fun hm => hsh hm a (sh hm),
      fun hm hv => hpin a (pn hm (by rw [hev] at hv; exact hv))⟩
  · rw [hep] at he; rw [hcp] at hc; obtain ⟨l, m⟩ := h2 he hc
    exact ⟨hl a l, fun ⟨b, hb⟩ => m ⟨b, hmv a b hb⟩⟩

theorem RefOK.mono {s' : St} {r : Ref} (hep : s'.ep = s.ep) (hcp : s'.cp = s.cp)
    (hl : ∀ a, s.live a → s'.live a) (hmv : ∀ a b, s'.rs a = .moved b → s.rs a = .moved b)
    (hsh : isMark s.ep → ∀ a, shaded C s a → shaded C s' a) (hev : s'.ev = s.ev)
    (hpin : ∀ a, s.rs a = .pinned → s'.rs a = .pinned) (h : RefOK C s r) : RefOK C s' r := by
  cases r with
  | null => trivial
  | ptr a e o => exact TgtOK.mono hep hcp hl hmv hsh hev hpin h

/-- A forwarded address is never itself forwarded. -/
theorem RInv.fwd_fix (I : RInv C s) (x : Nat) : ¬ s.moved (s.fwdA x) := by
  unfold St.fwdA fwdR
  split
  · rename_i b hb
    have h := I.rsun b (I.mvd x b hb).2.2.1
    rintro ⟨c, hc⟩; rw [h] at hc; cases hc
  · rename_i hn
    rintro ⟨c, hc⟩; exact hn c hc

/-- A relocation-state change that only pins untouched entries of the evacuation set. -/
def PinStep (C : Cfg) (ev : Nat → Prop) (rs rs' : Nat → RS) : Prop :=
  ∀ a, rs' a = rs a ∨ (rs a = .untouched ∧ rs' a = .pinned ∧ ev (C.reg a))

namespace PinStep
variable {ev : Nat → Prop} {rs rs' : Nat → RS}

theorem fwd (h : PinStep C ev rs rs') (a : Nat) : fwdR rs' a = fwdR rs a := by
  rcases h a with h | ⟨h1, h2, _⟩
  · unfold fwdR; rw [h]
  · unfold fwdR; rw [h1, h2]

theorem moved (h : PinStep C ev rs rs') {a b : Nat} (hm : rs' a = .moved b) : rs a = .moved b := by
  rcases h a with h | ⟨_, h2, _⟩
  · rw [← h]; exact hm
  · rw [h2] at hm; cases hm

theorem pinned (h : PinStep C ev rs rs') {a : Nat} (hp : rs a = .pinned) : rs' a = .pinned := by
  rcases h a with h | ⟨h1, _, _⟩
  · rw [h]; exact hp
  · rw [h1] at hp; cases hp

theorem untouched (h : PinStep C ev rs rs') {a : Nat} (hu : rs' a = .untouched) :
    rs a = .untouched := by
  rcases h a with h | ⟨_, h2, _⟩
  · rw [← h]; exact hu
  · rw [h2] at hu; cases hu

theorem ev_of_ne (h : PinStep C ev rs rs') {a : Nat} (hn : ¬ ev (C.reg a)) : rs' a = rs a := by
  rcases h a with h | ⟨_, _, h3⟩
  · exact h
  · exact absurd h3 hn

end PinStep

theorem upd_push (bf : Nat → Nat → Prop) (c y c' z : Nat) :
    upd bf c (upd (bf c) y True) c' z ↔ bf c' z ∨ (c' = c ∧ z = y) := by
  by_cases h1 : c' = c
  · subst h1; by_cases h2 : z = y
    · subst h2; simp [upd]
    · simp [upd, h2]
  · simp [upd, h1]

end Binman

namespace Binman

variable {C : Cfg} {s : St}

theorem root_setPc {t : Nat} {h : Bool} {P : Pc} {r : Ref}
    (hr : Root C { s with pc := upd s.pc t (upd (s.pc t) h P) } r) :
    Root C s r ∨ (t < C.nt ∧ PcRef P r) :=
  root_pc (s := s) (s' := { s with pc := upd s.pc t (upd (s.pc t) h P) }) (t := t) (h := h)
    (P := P) rfl rfl rfl hr

end Binman
