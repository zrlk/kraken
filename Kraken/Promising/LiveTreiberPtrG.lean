/-
**Pointer values for the Treiber fault-freedom proofs** (ISA-neutral): `G`
(null or 8-aligned), `MGood` (a message to an 8-byte location carries a `G`
value), `MsgG`/`InitG` (every message outside the promise set, and every
8-byte initial value), the read and write lemmas, and `promGood_of_runM`
(an outstanding promise of a thread that can fulfil all of them alone is a
future write of its solo run). Shared by `LiveTermTreiber2PF.lean` (A64) and
`LiveTermX64Treiber2PF.lean` (x64).
-/
import Kraken.Promising.LiveTerm
import Kraken.Promising.LiveWfInstr
import Kraken.Promising.LiveWfProm

namespace Kraken.Promising.Live.TreiberPtrG

open Kraken Kraken.Promising Kraken.Promising.Live Kraken.Promising.Live.Term

/-! ## Pointer values -/

/-- A null or 8-aligned pointer. -/
abbrev G (a : BitVec 64) : Prop := a = 0 ∨ EvTree.naturallyAligned 8 a = true

/-- A message to an 8-byte location carries a pointer. -/
def MGood (w : Msg) : Prop := w.loc.bytes = 8 → G (w.val.setWidth 64)

/-- The messages outside the promise set `p` carry pointers. -/
def MsgG (p : List Time) (mem : Memory) : Prop :=
  ∀ ts w, mem.get? ts = some w → ts ∉ p → MGood w

/-- Every 8-byte location's initial value is a pointer. -/
def InitG (mem : Memory) : Prop := ∀ l : Loc, l.bytes = 8 → G ((mem.initVal l).setWidth 64)

theorem al_of_G {a : BitVec 64} (h : G a) (hz : ¬ a = 0) : EvTree.naturallyAligned 8 a = true :=
  h.resolve_left hz

theorem msgG_of_nil {p : List Time} {mem : Memory} (h : MsgG [] mem) : MsgG p mem :=
  fun ts w hg _ => h ts w hg (by simp)

theorem initG_prefix {mem mem' : Memory} (h : InitG mem) (hp : mem.Prefix mem') : InitG mem' := by
  intro l hl
  have : mem'.initVal l = mem.initVal l := by unfold Memory.initVal; rw [hp.1]
  rw [this]; exact h l hl

/-- A read of an 8-byte location at a timestamp outside the promise set
returns a pointer. -/
theorem readG {p : List Time} {mem : Memory} (hM : MsgG p mem) (hI : InitG mem) {l : Loc} (hl : l.bytes = 8)
    {ts : Time} {v : Val} (hr : mem.read? l ts = some v) (hn : ts ∉ p) : G (v.setWidth 64) := by
  rcases mem.read?_eq_some hr with ⟨-, rfl⟩ | ⟨w, hw, hwl, rfl⟩
  · exact hI l hl
  · exact hM ts w hw hn (by rw [hwl]; exact hl)

/-- One `MGood` write keeps `MsgG`. -/
theorem msgG_weff {p p' : List Time} {mem mem' : Memory} {w : Msg} (hM : MsgG p mem)
    (hw : WEff mem mem' p p' w) (hq : MGood w) : MsgG p' mem' := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨ts0, -, hw0, rfl, rfl⟩
  · intro ts w' hg hn
    rcases Memory.get?_append_eq_some _ _ hg with ⟨hle, hg'⟩ | ⟨-, rfl⟩
    · exact hM ts w' hg' fun hp =>
        hn ((List.mem_erase_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hle))).2 (List.mem_append_left _ hp))
    · exact hq
  · intro ts w' hg hn
    by_cases e : ts = ts0
    · subst e; rw [hw0] at hg; cases hg; exact hq
    · exact hM ts w' hg fun hp => hn ((List.mem_erase_of_ne e).2 hp)

/-- One `MGood` write keeps every message `MGood`. -/
theorem msgNil_weff {p p' : List Time} {mem mem' : Memory} {w : Msg} (hM : MsgG [] mem)
    (hw : WEff mem mem' p p' w) (hq : MGood w) : MsgG [] mem' := by
  rcases hw with ⟨rfl, -⟩ | ⟨-, -, -, rfl, -⟩
  · intro ts w' hg _
    rcases Memory.get?_append_eq_some _ _ hg with ⟨-, hg'⟩ | ⟨-, rfl⟩
    · exact hM ts w' hg' (by simp)
    · exact hq
  · exact hM

/-- An initial memory whose 8-byte entries are pointers. -/
theorem initG_of_list {initMem : List (Loc × Val)} (hI : ∀ p ∈ initMem, p.1.bytes = 8 → G (p.2.setWidth 64)) :
    InitG ({ init := initMem, msgs := #[] } : Memory) := by
  intro l hl
  unfold Memory.initVal
  cases hf : initMem.find? (·.1 == l) with
  | none => exact Or.inl (by simp)
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    simpa using hI p hm (he ▸ hl)

/-! ## Promises are future writes -/

/-- **Every outstanding promise of a thread that can fulfil all of them alone
satisfies `Q`**, if every write of the thread's solo steps (from thread and
memory states satisfying `SI`, which those steps keep) does
(`TreiberPp.promGood_of_run` with `SI` on the memory too). -/
theorem promGood_of_runM {I : ISA} [I.NoDev] {A : Arch} {tid : Nat} (SI : Thread I → Memory → Prop) (Q : Msg → Prop)
    (hstep : ∀ {t : Thread I} {mem : Memory} {outs} {o : Outcome I}, SI t mem → stepOne A t tid mem = some outs →
      .ok o ∈ outs → SI o.thread o.mem ∧
        ((o.mem = mem ∧ o.thread.prom = t.prom) ∨ ∃ w, WEff mem o.mem t.prom o.thread.prom w ∧ Q w)) :
    ∀ {n : Nat} {p q : Thread I × Memory}, ThreadNPn A tid n p q → q.1.prom = [] → SI p.1 p.2 →
      ∀ ts ∈ p.1.prom, ∀ w, p.2.get? ts = some w → Q w := by
  intro n p q h
  induction h with
  | refl n p => intro hq _ ts hts; rw [hq] at hts; cases hts
  | step hs _ ih =>
    intro hr hSI ts hts w hw
    obtain ⟨outs, o, hso, ho, rfl⟩ := hs
    obtain ⟨hSI', heff⟩ := hstep hSI hso ho
    have hle := Memory.last_le_of_get?_eq_some _ hw
    have hw' : o.mem.get? ts = some w := by
      rw [(stepOne_dord _ hso ho).2.2.1.get? hle]; exact hw
    rcases heff with ⟨-, hp⟩ | ⟨w', ⟨-, hp⟩ | ⟨ts', -, hw'', -, hp⟩, hQ⟩
    · exact ih hr hSI' ts (by rw [hp]; exact hts) w hw'
    · refine ih hr hSI' ts ?_ w hw'
      rw [hp]
      exact (List.mem_erase_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hle))).2 (List.mem_append_left _ hts)
    · by_cases e : ts = ts'
      · subst e; rw [hw] at hw''; cases hw''; exact hQ
      · exact ih hr hSI' ts (by rw [hp]; exact (List.mem_erase_of_ne e).2 hts) w hw'

end Kraken.Promising.Live.TreiberPtrG
