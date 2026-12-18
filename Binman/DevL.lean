import Binman.DevSThm

/-!
# Device buffers: finalisation of unreachable lent buffers, quarantine, pool shrink

A third device model over the cycle model. It extends the second (`Binman/DevS.lean`: lend
records are not roots; a lend and a take-back are each a load and a store; the premise that no
thread is flipped or parked with a leaf in flight is a guard here) with:

* **tokens are affine**: a thread may drop a token at any time (`tdrop`), so a lent buffer may
  lose its last holder;
* **finalisation** (`drec`): after choose and before the next H1, a buffer that is free or lent,
  unmarked, and stamped before the current cycle is reclaimed. An enforced buffer is unmapped
  and drained, then put on the pool's free list (or returned to the heap when the list is
  full). A lent vouched buffer is quarantined for ever instead (the ghost counter `nq` counts
  them);
* **the mapping**: `lend2` maps the buffer for its device; an enforced take-back unmaps it, a
  vouched one keeps it; a device writes only mapped buffers (`dwr`); a reclaimed buffer is
  unmapped;
* **the pool**: an explicit free list of at most `Y.K` buffers; `dnew` reuses a buffer from it or
  fresh memory; `dshrink` returns a pooled buffer to the heap;
* **sweep completeness** (`Y.swc`): H1 may start only when no buffer is eligible for `drec`.

Device references stay in per-thread places (device slots, tokens, leaves); a thread's places
are marked when the thread is flipped into a marking epoch.
-/

namespace Binman

open Classical

noncomputable section

/-- A buffer's state. -/
inductive BL where
  | free | lent | quar | pool | dead
  deriving DecidableEq

/-- Model parameters. -/
structure DLCfg where
  /-- the buffer belongs to a device in the vouched mode -/
  vouched : Nat → Bool
  /-- the pool's capacity (the shrink threshold) -/
  K : Nat
  /-- sweep completeness: H1 waits until nothing is eligible for reclaim -/
  swc : Bool

/-- The state: the heap part and the device pool. -/
structure LSt where
  h : St
  dlive : Nat → Prop
  bs : Nat → BL
  mapped : Nat → Prop
  stamp : Nat → Nat
  gen : Nat → Nat
  dmark : Nat → Prop
  own : Pos → Option (Nat × Nat)
  lk : Nat → LK
  dat : Nat → Nat → Nat
  pool : List Nat
  nq : Nat

variable (C : Cfg) (D : Design) (Y : DLCfg)

/-- Eligible for reclaim. -/
def Elig (s : LSt) (a : Nat) : Prop :=
  inS s.h.cp ∧ (s.bs a = BL.free ∨ s.bs a = BL.lent) ∧ ¬ s.dmark a ∧ s.stamp a < cyc s.h.ep

/-- Mark bits after a heap step: cleared at H1; every place of a thread flipped into a marking
epoch is marked. -/
def flipL (s : LSt) (h' : St) (a : Nat) : Prop :=
  (s.dmark a ∧ ¬ (h'.ep ≠ s.h.ep ∧ isMark h'.ep)) ∨
  (isMark h'.ep ∧ ∃ p g, h'.seen p.thr ≠ s.h.seen p.thr ∧ h'.seen p.thr = h'.ep ∧
    s.own p = some (a, g))

/-- Reclaim: unmapped, then on the free list, or returned to the heap if the list is full. -/
def relS (s : LSt) (a : Nat) : LSt :=
  if s.pool.length < Y.K then
    { s with bs := upd s.bs a BL.pool
             mapped := upd s.mapped a False
             pool := a :: s.pool }
  else
    { s with bs := upd s.bs a BL.dead
             dlive := upd s.dlive a False
             mapped := upd s.mapped a False }

/-- The transition relation. -/
inductive LStep : LSt → Lbl → LSt → Prop
  | base (s : LSt) (l : Lbl) (h' : St) :
      Step C D s.h l h' →
      (∀ t, (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) → s.lk t = LK.idle) →
      (Y.swc = true → s.h.cp = .done → h'.cp = .h1wait → ∀ a, ¬ Elig s a) →
      LStep s l { s with h := h'
                         dmark := flipL s h' }
  | dnew (s : LSt) (t j a : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → (s.bs a = BL.dead ∨ s.bs a = BL.pool) →
      LStep s {} { s with dlive := upd s.dlive a True
                          bs := upd s.bs a BL.free
                          mapped := upd s.mapped a False
                          stamp := upd s.stamp a (cyc s.h.ep)
                          gen := upd s.gen a (s.gen a + 1)
                          dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                          own := upd s.own (.sl t j) (some (a, s.gen a + 1))
                          dat := upd s.dat a (fun _ => 0)
                          pool := s.pool.erase a }
  | dmv (s : LSt) (t i j : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → i ≠ j →
      LStep s {} { s with own := mvO s.own (.sl t i) (.sl t j) }
  | ddrop (s : LSt) (t i : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle →
      LStep s {} { s with own := upd s.own (.sl t i) none }
  | tdrop (s : LSt) (t n : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle →
      LStep s {} { s with own := upd s.own (.tk t n) none }
  | dacc (s : LSt) (t i f v a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.sl t i) = some (a, g) →
      LStep s {} { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | lend1 (s : LSt) (t i n a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.sl t i) = some (a, g) →
      s.bs a = BL.free →
      LStep s {} { s with own := mvO s.own (.sl t i) (.lf t)
                          lk := upd s.lk t (LK.lend (cyc s.h.ep) (s.stamp a) n) }
  | lend2 (s : LSt) (t c lst n a g : Nat) :
      s.lk t = LK.lend c lst n → s.own (.lf t) = some (a, g) →
      LStep s {} { s with bs := upd s.bs a BL.lent
                          stamp := upd s.stamp a c
                          mapped := upd s.mapped a True
                          own := mvO s.own (.lf t) (.tk t n)
                          lk := upd s.lk t LK.idle }
  | take1 (s : LSt) (t n j a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.tk t n) = some (a, g) →
      LStep s {} { s with own := mvO s.own (.tk t n) (.lf t)
                          lk := upd s.lk t (LK.take (cyc s.h.ep) j) }
  | take2 (s : LSt) (t c j a g : Nat) :
      s.lk t = LK.take c j → s.own (.lf t) = some (a, g) →
      LStep s {} { s with bs := upd s.bs a BL.free
                          stamp := upd s.stamp a c
                          mapped := upd s.mapped a (Y.vouched a = true)
                          dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                          own := mvO s.own (.lf t) (.sl t j)
                          lk := upd s.lk t LK.idle }
  | dwr (s : LSt) (a f v : Nat) :
      s.mapped a →
      LStep s {} { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | drec (s : LSt) (a : Nat) :
      Elig s a →
      LStep s {} (if s.bs a = BL.lent ∧ Y.vouched a = true then
                    { s with bs := upd s.bs a BL.quar
                             nq := s.nq + 1 }
                  else relS Y s a)
  | dshrink (s : LSt) (a : Nat) :
      s.bs a = BL.pool →
      LStep s {} { s with bs := upd s.bs a BL.dead
                          dlive := upd s.dlive a False
                          mapped := upd s.mapped a False
                          pool := s.pool.erase a }

/-- The initial state. -/
def linit : LSt where
  h := init
  dlive := fun _ => False
  bs := fun _ => BL.dead
  mapped := fun _ => False
  stamp := fun _ => 0
  gen := fun _ => 0
  dmark := fun _ => False
  own := fun _ => none
  lk := fun _ => LK.idle
  dat := fun _ _ => 0
  pool := []
  nq := 0

/-- Reachable states. -/
inductive LReach : LSt → Prop
  | init : LReach linit
  | step {s s' : LSt} {l : Lbl} : LReach s → LStep C D Y s l s' → LReach s'

/-- An H1 step of the heap part. -/
def IsH1 (s s' : LSt) : Prop := s.h.cp = .done ∧ s'.h.cp = .h1wait

/-- Runs, counting the H1 steps they contain. -/
inductive LRunC : LSt → LSt → Nat → Prop
  | refl (s : LSt) : LRunC s s 0
  | step {s s' s'' : LSt} {l : Lbl} {n : Nat} : LRunC s s' n → LStep C D Y s' l s'' →
      LRunC s s'' (if IsH1 s' s'' then n + 1 else n)

end

end Binman
