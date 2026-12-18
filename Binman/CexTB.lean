import Binman.TornRead

/-!
# Counterexample: a torn read with a safe point in its window reads a freed header

Without rule R-TB the torn word is held in a register that is not a root while its thread passes
safe points. This file models that (`StepTR`): a torn load records the cell's value in a register
(`trl`); a successful `validate` (`trv`) applies the barrier to the recorded value with the
thread's mask at that moment. While a window is open no step accesses mutator data (no store can
change the cell, so the protocol word does not change and `validate` succeeds), but checkpoints
and every collector step may run.

Trace (one thread T on one CPU; O = address 1, p = address 2, O.f0 = p). Cycle 1 marks O and p
and chooses p's region for evacuation; H3 begins. T reads O.f0 torn: the register holds p. T's
H3 checkpoint pins only its roots, so p stays unpinned; the collector copies p to address 3 and
installs the forwarding. Cycle 2: T's checkpoint again does not see the register; tracing heals
O.f0 to the new copy; marking ends with p unmarked, and choose frees p's region. T's `validate`
succeeds (no store touched O.f0), the barrier finds the register's colour stale and takes the
slow path, which reads p's header: freed memory.
-/

namespace Binman
namespace CexTB

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

theorem lt1 {P : Nat → Prop} (h : P 0) : ∀ u, u < 1 → P u := by
  intro u hu; have : u = 0 := by omega
  subst this; exact h

/-- A torn read held in a register: the cell, the destination slot, the source reference and the
value read. -/
abbrev Reg := Nat × Nat × Nat × Ref × Ref

/-- The state with torn reads held in registers. -/
structure STR where
  s : St
  rg : Nat → Bool → Option Reg

/-- A successful `validate`: the barrier on the recorded value, with the mask of now. -/
def dlvSt (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr w : Ref) : St :=
  if w.good (s.seen t) = true then { s with slot := upd s.slot t (upd (s.slot t) j w) }
  else { s with pc := upd s.pc t (upd (s.pc t) h (.slow a f j sr w)) }

/-- Torn reads without rule R-TB. -/
inductive StepTR : STR → Lbl → STR → Prop
  | base (S : STR) (l : Lbl) (s' : St) :
      Step C D S.s l s' → (∀ t h, S.rg t h ≠ none → ∀ y, ¬ l.mu y) →
      StepTR S l { S with s := s' }
  | trl (S : STR) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      S.rg t h = none → S.s.ctxOK C t h → ¬ S.s.deep t i → ¬ S.s.deep t j →
      S.s.slot t i = .ptr a e o →
      StepTR S { mu := fun y => y = a }
        ⟨S.s, upd S.rg t (upd (S.rg t) h (some (a, f, j, S.s.slot t i, S.s.fld a f)))⟩
  | trv (S : STR) (t : Nat) (h : Bool) (a f j : Nat) (sr w : Ref) :
      S.rg t h = some (a, f, j, sr, w) → S.s.ctxOK C t h →
      StepTR S {} ⟨dlvSt S.s t h a f j sr w, upd S.rg t (upd (S.rg t) h none)⟩

inductive ReachTR : STR → Prop
  | init : ReachTR ⟨init, fun _ _ => none⟩
  | step {S S' : STR} {l : Lbl} : ReachTR S → StepTR S l S' → ReachTR S'

def s1 : St := alSt C D init 0 0 1
def s2 : St := alSt C D s1 0 1 2
def s3 : St := { s2 with fld := upd s2.fld 1 (upd (s2.fld 1) 0 (s2.slot 0 1)) }
def s4 : St := { s3 with slot := upd s3.slot 0 (upd (s3.slot 0) 1 .null) }
-- cycle 1
def s5 : St := { s4 with ep := s4.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
def s6 : St := ckSt C s5 0 (fun _ => False)
def s7 : St := { s6 with cp := .trace }
def s8 : St := { s7 with q := fun x => s7.q x ∨ s7.buf 0 x, buf := upd s7.buf 0 (fun _ => False) }
def s9 : St := trSt s8 1
def s10 : St := trSt s9 2
def s11 : St := { s10 with rstage := 1, r0 := s10.cnt, rc0 := s10.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s12 : St := { s11 with rbuf := upd s11.rbuf 0 True }
def s13 : St := { s12 with rstage := 2 }
def s14 : St := { s13 with rack := upd s13.rack 0 True }
def s15 : St := { s14 with cp := .ended, rstage := 0 }
def s16 : St := chSt C s15 (fun r => r = 2)
def s17 : St := { s16 with ep := s16.ep + 1, cp := .h3wait, q := fun _ => False,
                           buf := fun _ _ => False }
-- the torn read opens its window (the base state is unchanged)
def w : Reg := (1, 0, 1, s17.slot 0 0, s17.fld 1 0)
def rgW : Nat → Bool → Option Reg := upd (fun _ _ => none) 0 (upd (fun _ => none) false (some w))
def s19 : St := ckSt C s17 0 (fun _ => False)
def s20 : St := { s19 with cp := .copy }
def s21 : St := { s20 with live := upd s20.live 3 True, fld := upd s20.fld 3 (s20.fld 2),
                           oid := upd s20.oid 3 (s20.oid 2), mark := upd s20.mark 3 True,
                           cop := upd s20.cop 2 (some 3) }
def s22 : St := { s21 with rs := upd s21.rs 2 (.moved 3), cop := upd s21.cop 2 none }
def s23 : St := { s22 with cp := .done }
-- cycle 2
def s24 : St := { s23 with ep := s23.ep + 1, cp := .h1wait, mark := fun _ => False,
                           young := fun _ => False, rstage := 0 }
def s25 : St := ckSt C s24 0 (fun _ => False)
def s26 : St := { s25 with cp := .trace }
def s27 : St := { s26 with q := fun x => s26.q x ∨ s26.buf 0 x,
                           buf := upd s26.buf 0 (fun _ => False) }
def s28 : St := trSt s27 1
def s29 : St := trSt s28 3
def s30 : St := { s29 with rstage := 1, r0 := s29.cnt, rc0 := s29.ccnt,
                           rack := fun _ => False, rbuf := fun _ => False }
def s31 : St := { s30 with rbuf := upd s30.rbuf 0 True }
def s32 : St := { s31 with rstage := 2 }
def s33 : St := { s32 with rack := upd s32.rack 0 True }
def s34 : St := { s33 with cp := .ended, rstage := 0 }
def s35 : St := chSt C s34 (fun _ => False)
-- validate succeeds
def s36 : St := dlvSt s35 0 false 1 0 1 (s17.slot 0 0) (s17.fld 1 0)

def mkS (s : St) : STR := ⟨s, fun _ _ => none⟩
def mkW (s : St) : STR := ⟨s, rgW⟩

theorem ite_eq_iff' {α : Sort _} {c : Prop} [Decidable c] {x y z : α} :
    (if c then x else y) = z ↔ (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases h : c <;> simp [h]

theorem good_ite {m : Nat} {c : Prop} [Decidable c] {x y : Ref} :
    Ref.good m (if c then x else y) = if c then Ref.good m x else Ref.good m y := by
  by_cases h : c <;> simp [h]

@[simp] theorem healR_null' {s : St} : s.healR .null = .null := rfl
@[simp] theorem healR_ptr' {s : St} {a e o : Nat} : s.healR (.ptr a e o) = .ptr (s.fwdA a) s.ep o := rfl
@[simp] theorem good_null' {m : Nat} : Ref.good m .null = true := rfl
@[simp] theorem good_ptr' {m a e o : Nat} : Ref.good m (.ptr a e o) = (colOf e == colOf m) := rfl

theorem healR_ite {s : St} {c : Prop} [Decidable c] {x y : Ref} :
    s.healR (if c then x else y) = if c then s.healR x else s.healR y := by
  by_cases h : c <;> simp [h]

macro "cy" : tactic => `(tactic| simp [↓good_ite, ↓healR_ite, ite_eq_iff', St.ctxOK, St.runs, St.avail, St.hsDone, St.fwdA, fwdR,
  upd, init, C, D, alSt, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf, healToQ, trSt,
  chSt, pinSet, pushSet, isMark, colOf, dlvSt, w, rgW, mkS, mkW, s1, s2, s3, s4, s5, s6, s7,
  s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s19, s20, s21, s22, s23])

macro "cz" : tactic => `(tactic| (cy <;> (repeat' (first | (intro _) | split)) <;>
  (try simp_all [upd, ite_eq_iff']) <;> (try omega)))


theorem n0 {l : Lbl} : ∀ (t : Nat) (h : Bool), (fun (_ : Nat) (_ : Bool) => (none : Option Reg)) t h ≠ none →
    ∀ y, ¬ l.mu y :=
  fun _ _ h => absurd rfl h

theorem nomu {l : Lbl} (hl : ∀ y, ¬ l.mu y) : ∀ t h, rgW t h ≠ none → ∀ y, ¬ l.mu y :=
  fun _ _ _ => hl

theorem r1 : ReachTR (mkS s1) := .step .init (.base (mkS init) _ _
  (Step.al init 0 0 1 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega)) n0)
theorem r2 : ReachTR (mkS s2) := .step r1 (.base (mkS s1) _ _
  (Step.al s1 0 1 2 (by cz) (by cz) (by cz) (by intro u; simp [C]; omega)) n0)
theorem r3 : ReachTR (mkS s3) := .step r2 (.base (mkS s2) _ _
  (Step.st s2 0 false 0 0 1 1 0 1 (by cz) (by cz) (by cz) (by cz) (by cz))
  n0)
theorem r4 : ReachTR (mkS s4) := .step r3 (.base (mkS s3) _ _ (Step.nul s3 0 false 1 (by cz) (by cz)) n0)
theorem r5 : ReachTR (mkS s5) := .step r4 (.base (mkS s4) _ _
  (Step.h1 s4 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩ (by cz)) n0)
theorem r6 : ReachTR (mkS s6) := .step r5 (.base (mkS s5) _ _
  (Step.ck s5 0 (fun _ => False) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz)
    (lt1 (by cz))) n0)
theorem r7 : ReachTR (mkS s7) := .step r6 (.base (mkS s6) _ _
  (Step.h1c s6 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩) n0)
theorem r8 : ReachTR (mkS s8) := .step r7 (.base (mkS s7) _ _ (Step.fl s7 0 (by cz)) n0)
theorem r9 : ReachTR (mkS s9) := .step r8 (.base (mkS s8) _ _
  (Step.tr s8 1 (by cz) (by cy; exact ⟨0, ⟨1, 0, by simp⟩, by decide⟩) rfl (by cz)) n0)
theorem r10 : ReachTR (mkS s10) := .step r9 (.base (mkS s9) _ _
  (Step.tr s9 2 (by cz) (by cz) rfl (by cz)) n0)
theorem r11 : ReachTR (mkS s11) := .step r10 (.base (mkS s10) _ _ (Step.rS s10 (by cz) (by cz)) n0)
theorem r12 : ReachTR (mkS s12) := .step r11 (.base (mkS s11) _ _
  (Step.rB5 s11 0 (by cz) (by cz) (by cz) (by cz)) n0)
theorem r13 : ReachTR (mkS s13) := .step r12 (.base (mkS s12) _ _
  (Step.rQ5 s12 (by cz) (by cz) (lt1 (by cz)) (by cz) (lt1 (by cz))) n0)
theorem r14 : ReachTR (mkS s14) := .step r13 (.base (mkS s13) _ _
  (Step.rA5 s13 0 (by cz) (by cz) (by cz) (by cz)) n0)
theorem r15 : ReachTR (mkS s15) := .step r14 (.base (mkS s14) _ _
  (Step.rE5 s14 (by cz) (by cz) (lt1 (by cz)) (lt1 (by cz)) (by cz) (by cz)) n0)
theorem r16 : ReachTR (mkS s16) := .step r15 (.base (mkS s15) _ _
  (Step.ch s15 (fun r => r = 2) (by cz) (by cz) (by intro r hr u; simp [C] at hr ⊢; omega)) n0)
theorem r17 : ReachTR (mkS s17) := .step r16 (.base (mkS s16) _ _
  (Step.h3 s16 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩) n0)
theorem r18 : ReachTR (mkW s17) := .step r17
  (StepTR.trl (mkS s17) 0 false 0 0 1 1 1 1 rfl (by cz) (by cz) (by cz) (by cz))
theorem r19 : ReachTR (mkW s19) := .step r18 (.base (mkW s17) _ _
  (Step.ck s17 0 (fun _ => False) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz) (by cz)
    (lt1 (by cz))) (nomu fun _ h => h))
theorem r20 : ReachTR (mkW s20) := .step r19 (.base (mkW s19) _ _
  (Step.h3c s19 (by cz) ⟨lt1 (by cz), lt1 (by cz)⟩) (nomu fun _ h => h))
theorem r21 : ReachTR (mkW s21) := .step r20 (.base (mkW s20) _ _
  (Step.cpy s20 2 3 (by cz) (by cz) (by cz) (by cz) (by cz) (by cz) (by intro u; simp [C]; omega))
  (nomu fun _ h => h))
theorem rs21 : s21.rs 2 = .untouched := by cz
theorem r22 : ReachTR (mkW s22) := by
  have h := Step.ins (C := C) (D := D) s21 2 3 (by cz)
  rw [if_pos rs21] at h
  exact .step r21 (.base (mkW s21) _ _ h (nomu fun _ h => h))
theorem r23 : ReachTR (mkW s23) := .step r22 (.base (mkW s22) _ _
  (Step.rd s22 (by cz) (by cz) (by cz)) (nomu fun _ h => h))

/-! The state at the end of cycle 1, field by field (cycle 2 starts from these). -/
theorem ep23 : s23.ep = 2 := by cz
theorem cp23 : s23.cp = .done := by cz
theorem live23 (a : Nat) : s23.live a ↔ (a = 1 ∨ a = 2 ∨ a = 3) := by cz
theorem fld23 (x f : Nat) : s23.fld x f = if x = 1 ∧ f = 0 then .ptr 2 1 2 else .null := by cz
theorem oid23 (a : Nat) : s23.oid a = if a = 1 then 1 else if a = 2 ∨ a = 3 then 2 else 0 := by cz
theorem nid23 : s23.nid = 3 := by cz
theorem q23 (x : Nat) : s23.q x ↔ False := by cz
theorem buf23 (c x : Nat) : s23.buf c x ↔ False := by cz
theorem cnt23 (c : Nat) : s23.cnt c = if c = 0 then 1 else 0 := by
  cz; rename_i h1 _; exact absurd (h1 1 0 1 0 (by decide) rfl rfl rfl rfl).1 (by decide)
theorem ccnt23 : s23.ccnt = 1 := by cz
theorem ev23 (r : Nat) : s23.ev r ↔ r = 2 := by cz
theorem rs23 (a : Nat) : s23.rs a = if a = 2 then .moved 3 else .untouched := by cz
theorem cop23 (x : Nat) : s23.cop x = none := by cz
theorem seen23 (t : Nat) : s23.seen t = if t = 0 then 2 else 0 := by cz
theorem parked23 (t : Nat) : s23.parked t ↔ False := by cz
theorem cpu23 (t : Nat) : s23.cpu t = 0 := by cz
theorem slot23 (t i : Nat) : s23.slot t i = if t = 0 ∧ i = 0 then .ptr 1 2 1 else .null := by cz
theorem deep23 (t i : Nat) : s23.deep t i ↔ False := by cz
theorem pc23 (t : Nat) (h : Bool) : s23.pc t h = .idle := by cz
theorem cseen23 (c : Nat) : s23.cseen c = if c = 0 then 2 else 0 := by cz
theorem cl23 (c k : Nat) : s23.cl c k = .null := by cz
theorem sc23 : s23.sc = none := by cz
theorem sr17 : s17.slot 0 0 = .ptr 1 1 1 := by cz
theorem w17 : s17.fld 1 0 = .ptr 2 1 2 := by cz

macro "cy2" : tactic => `(tactic| simp [↓good_ite, ↓healR_ite, ite_eq_iff', St.ctxOK, St.runs,
  St.avail, St.hsDone, St.fwdA, fwdR, upd, C, D, ldSt, slSt, hlSt, ckSt, ackSt, healToBuf,
  healToQ, trSt, chSt, pinSet, pushSet, isMark, colOf, dlvSt, w, rgW, mkS, mkW, ep23, cp23,
  live23, fld23, oid23, nid23, q23, buf23, cnt23, ccnt23, ev23, rs23, cop23, seen23, parked23,
  cpu23, slot23, deep23, pc23, cseen23, cl23, sc23, sr17, w17, s24, s25, s26, s27, s28, s29,
  s30, s31, s32, s33, s34, s35, s36])

macro "cz2" : tactic => `(tactic| (cy2 <;> (repeat' (first | (intro _) | split)) <;>
  (try simp_all [upd, ite_eq_iff']) <;> (try omega)))

theorem r24 : ReachTR (mkW s24) := .step r23 (.base (mkW s23) _ _
  (Step.h1 s23 (by cz2) ⟨lt1 (by cz2), lt1 (by cz2)⟩ (by cz2)) (nomu fun _ h => h))
theorem r25 : ReachTR (mkW s25) := .step r24 (.base (mkW s24) _ _
  (Step.ck s24 0 (fun _ => False) (by cz2) (by cz2) (by cz2) (by cz2) (by cz2) (by cz2) (by cz2)
    (lt1 (by cz2))) (nomu fun _ h => h))
theorem r26 : ReachTR (mkW s26) := .step r25 (.base (mkW s25) _ _
  (Step.h1c s25 (by cz2) ⟨lt1 (by cz2), lt1 (by cz2)⟩) (nomu fun _ h => h))
theorem r27 : ReachTR (mkW s27) := .step r26 (.base (mkW s26) _ _ (Step.fl s26 0 (by cz2))
  (nomu fun _ h => h))
theorem r28 : ReachTR (mkW s28) := .step r27 (.base (mkW s27) _ _
  (Step.tr s27 1 (by cz2) (by cy2; exact ⟨1, ⟨2, ⟨rfl, rfl⟩, by decide⟩, by simp⟩) rfl (by cz2)) (nomu fun _ h => h))
theorem r29 : ReachTR (mkW s29) := .step r28 (.base (mkW s28) _ _
  (Step.tr s28 3 (by cz2) (by cz2) rfl (by cz2)) (nomu fun _ h => h))
theorem r30 : ReachTR (mkW s30) := .step r29 (.base (mkW s29) _ _ (Step.rS s29 (by cz2) (by cz2))
  (nomu fun _ h => h))
theorem r31 : ReachTR (mkW s31) := .step r30 (.base (mkW s30) _ _
  (Step.rB5 s30 0 (by cz2) (by cz2) (by cz2) (by cz2)) (nomu fun _ h => h))
theorem r32 : ReachTR (mkW s32) := .step r31 (.base (mkW s31) _ _
  (Step.rQ5 s31 (by cz2) (by cz2) (lt1 (by cz2)) (by cz2) (lt1 (by cz2))) (nomu fun _ h => h))
theorem r33 : ReachTR (mkW s33) := .step r32 (.base (mkW s32) _ _
  (Step.rA5 s32 0 (by cz2) (by cz2) (by cz2) (by cz2)) (nomu fun _ h => h))
theorem r34 : ReachTR (mkW s34) := .step r33 (.base (mkW s33) _ _
  (Step.rE5 s33 (by cz2) (by cz2) (lt1 (by cz2)) (lt1 (by cz2)) (by cz2) (by cz2)) (nomu fun _ h => h))
theorem r35 : ReachTR (mkW s35) := .step r34 (.base (mkW s34) _ _
  (Step.ch s34 (fun _ => False) (by cz2) (by simp) (by simp)) (nomu fun _ h => h))
theorem r36 : ReachTR (mkS s36) := by
  have h := ReachTR.step r35 (StepTR.trv (mkW s35) 0 false 1 0 1 (s17.slot 0 0) (s17.fld 1 0)
    (by cz2) (by cz2))
  have e : upd rgW 0 (upd (rgW 0) false none) = fun _ _ => none := by
    funext t h; by_cases ht : t = 0 <;> by_cases hh : h = false <;> simp [rgW, upd, ht, hh]
  simp only [mkW] at h; rw [e] at h; exact h

/-- **Counterexample (rule R-TB).** With safe points allowed between a torn load and its
`validate`, and no store to the cell in between (so `validate` succeeds), a reachable state has
the thread's slow path on the torn value about to read the header of address 2, which has been
freed: T5 fails. -/
theorem use_after_free :
    ReachTR (mkS s36) ∧
    Step C D s36 { hd := fun y => y = 2 } (slSt C s36 0 false 1 0 1 (s17.slot 0 0) 2 1 2) ∧
    ¬ s36.live 2 :=
  ⟨r36, Step.sl s36 0 false 1 0 1 (s17.slot 0 0) 2 1 2 (by cz2), by cz2⟩

end

end CexTB
end Binman
