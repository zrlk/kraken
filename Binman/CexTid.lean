import Binman.CexSp

/-!
# Counterexample: descriptor reuse without a fresh thread object (guard of `sp` needed)

Design: F4 and F5 on. Two threads on one CPU, each address its own region, two fields per
object, thread `u`'s object at address `100 + u`. T = thread 0; U = thread 1.

Spawn as written reuses a free descriptor together with its thread object: the `ThreadId` it
returns names the descriptor's existing object, whatever incarnation it belonged to. T spawns
U (first incarnation) and keeps its `ThreadId`. U exits; its object is still live, reached by
T's stale `ThreadId`. T spawns again into the same descriptor and passes the new `ThreadId` to
the child. The stale and the new `ThreadId` are the same reference: the stale one names the
second incarnation. The child parks in `park`; T wakes it through the stale `ThreadId`.

The model's spawn `sp` is disabled at that point: it needs the old thread object freed (`avail`),
which the invariant forbids while a `ThreadId` still reaches it (`sp_needs_free`); the
spawn then hands out a fresh identity (`sp_fresh`).
-/

namespace Binman
namespace CexTid

open Classical
open CexSp (lt2)

noncomputable section

def C : Cfg := { nt := 2, nc := 1, reg := id, nf := 2, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

/-- Spawn as written: the parent's slot `j` receives a `ThreadId` naming the descriptor's
existing thread object (no allocation, the old identity). -/
def spRSt (s : St) (t u c j : Nat) (A : Nat → Prop) (arg : Nat → Nat) : St :=
  spSt { s with slot := upd s.slot t (upd (s.slot t) j
    (.ptr (C.tid u) (s.cseen (s.cpu t)) (s.oid (C.tid u)))) } t u c A arg

/-- The steps of the model, with spawn as written added. -/
inductive StepW : St → Lbl → St → Prop
  | base {s s' : St} {l : Lbl} : Step C D s l s' → StepW s l s'
  | spR (s : St) (t u c j : Nat) (A : Nat → Prop) (arg : Nat → Nat) :
      s.ctxOK C t false → u < C.nt → s.parked u → (s.ex u ∨ s.sv u) → c < C.nc →
      ¬ s.deep t j → (∀ i, A i → ¬ s.deep t (arg i)) →
      StepW s {} (spRSt s t u c j A arg)

inductive ReachW : St → Prop
  | init : ReachW Binman.init
  | step {s s' : St} {l : Lbl} : ReachW s → StepW s l s' → ReachW s'

def s1 : St := exSt init 1
def s2 : St := spSt (alSt C D s1 0 0 101) 0 1 0 (fun _ => False) id
def s3 : St := exSt s2 1
def s4 : St := spRSt s3 0 1 0 1 (fun i => i = 0) (fun _ => 1)
def s5 : St := pkPSt C s4 1
def s6 : St := wkSt C s5 1

macro "cx" : tactic => `(tactic| simp [St.ctxOK, St.runs, St.avail, upd, init, C, D, alSt,
  spSt, exSt, spRSt, pkPSt, wkSt, healToQ, pushSet, pinSet, isMark, colOf, Ref.good, St.fwdA,
  fwdR, St.healR, s1, s2, s3, s4, s5, s6])

macro "cy" : tactic => `(tactic| (cx <;> (repeat' (first | apply And.intro | intro)) <;>
  (first | omega | (simp_all <;> omega) | simp_all)))

theorem r1 : ReachW s1 := .step .init (.base (Step.ex init 1 (by cx) (by cx)))
theorem r2 : ReachW s2 :=
  .step r1 (.base (Step.sp s1 0 1 0 0 (fun _ => False) id (by cx) (by cx) (by cx) (by cx)
    (by cx) (by cx) (by cx) (by cx)))
theorem r3 : ReachW s3 := .step r2 (.base (Step.ex s2 1 (by cx) (by cx)))
theorem r4 : ReachW s4 :=
  .step r3 (.spR s3 0 1 0 1 (fun i => i = 0) (fun _ => 1) (by cx) (by cx) (by cx) (by cx)
    (by cx) (by cx) (by cx))
theorem r5 : ReachW s5 := .step r4 (.base (Step.pkP s4 1 0 0 1 (by cy) (by cx) (by cy) (by cx)))
theorem r6 : ReachW s6 :=
  .step r5 (.base (Step.wk s5 1 0 0 0 1 (by cx) (by cx) (by cx) (by cx) (by cx) (by cx)))

/-- **Counterexample (descriptor reuse).** With spawn reusing a descriptor's thread object, a
reachable state has U exited while T's `ThreadId` still reaches U's object (live); there the
model's spawn is disabled (the object is not free), spawn as written fires, and the new
`ThreadId` equals the stale one. The second incarnation parks in `park` and the stale
`ThreadId` wakes it (`r6` is the wake-up through slot 0 of T, the stale `ThreadId`): the
woken thread is the second incarnation, with its own saved stack. -/
theorem stale_tid :
    ReachW s3 ∧ s3.ex 1 ∧ s3.slot 0 0 = .ptr 101 0 1 ∧ s3.live 101 ∧ ¬ s3.avail C (C.tid 1) ∧
    ReachW s4 ∧ ¬ s4.parked 1 ∧ s4.slot 0 1 = s4.slot 0 0 ∧ s4.slot 1 0 = .ptr 101 0 1 ∧
    ReachW s5 ∧ s5.sv 1 ∧ s5.slot 0 0 = .ptr (C.tid 1) 0 1 ∧
    ReachW s6 ∧ ¬ s6.sv 1 ∧ s6.slot 1 0 = .ptr 101 0 1 :=
  ⟨r3, by cx, by cx, by cx, by cx, r4, by cx, by cx, by cx, r5, by cx, by cx, r6, by cx,
    by cx⟩

end

end CexTid
end Binman
