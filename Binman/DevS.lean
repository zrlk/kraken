import Binman.Dev

/-!
# Device buffers whose lend records are not roots: the stamped sweep and the leaf race

A second device model, closer to the runtime than `Binman/Dev.lean`: the kernel's lend records
are not roots and nothing marks them. A lent buffer is protected only by its state word; a
buffer that is free is protected by its mark bit or by its stamp (the cycle of its last
creation, lend or take-back). The sweep reclaims a buffer only if its state is free, it is
unmarked, and its stamp is older than the current cycle.

The heap part is the cycle model, unchanged: every step is a step of it, or leaves it alone.

Device references are linear (a buffer has one holder: a thread's device slot, a thread's
token, or a thread's leaf in flight) and live outside the heap part: they are held only in
per-thread device slots, never in heap objects, closures or handler contexts. A thread's
device slots are marked when the thread is flipped into a marking epoch (they are roots of
the thread, healed with its other slots).

Lend and take-back are each two steps, as in the runtime's leaf routines: a load (of the state
word and of the global cycle) and then a store of the new state word and stamp.

* `lend1`: the thread passes its reference to the leaf (the reference is no longer in any
  slot; the leaf's registers are not a root) and loads the cycle and the state word.
* `lend2`: the store: the state becomes lent, the stamp the cycle loaded, and the thread
  holds a token. `Y.lm` chooses the store: a plain store (`plain`), a compare-and-swap of the
  state word against the value loaded (`casS`), or of the state word and the stamp together
  (`casSS`). A failing compare-and-swap (`lendF`) ends the leaf; the reference is lost.
* `take1`, `take2`: the same for take-back; the reference returned is marked during
  marking.
* `dsw`: the sweep. A reclaimed buffer's state word becomes `dead`.

`Y.leafSP` (the premise H, when false): a thread is flipped (checkpoint, resume, the collector's
scan of a parked thread, spawn) or parked only when no leaf of it is in flight. When true, a
flip may happen with a leaf in flight (an asynchronous stop treated as a safe point).
-/

namespace Binman

open Classical

noncomputable section

/-- A buffer's state word. -/
inductive BS where
  | free | lent | dead
  deriving DecidableEq

/-- The store at the end of a lend. -/
inductive LM where
  | plain | casS | casSS
  deriving DecidableEq

/-- Places that hold a device reference. -/
inductive Pos where
  | sl (t i : Nat)
  | tk (t n : Nat)
  | lf (t : Nat)
  deriving DecidableEq

/-- The thread of a place. -/
def Pos.thr : Pos → Nat
  | .sl t _ => t
  | .tk t _ => t
  | .lf t => t

/-- A leaf in flight: lend (cycle and stamp loaded, token slot) or take-back (cycle loaded,
destination slot). -/
inductive LK where
  | idle
  | lend (c lst n : Nat)
  | take (c j : Nat)
  deriving DecidableEq

/-- Model switches. -/
structure SCfg where
  leafSP : Bool
  lm : LM

/-- The state: the heap part and the device pool. -/
structure SSt where
  h : St
  dlive : Nat → Prop                  -- the buffer's pages are allocated
  bs : Nat → BS                       -- state word
  stamp : Nat → Nat                   -- cycle of the last creation, lend or take-back
  gen : Nat → Nat                     -- ghost: incarnation
  dmark : Nat → Prop                  -- mark bit
  own : Pos → Option (Nat × Nat)      -- holder: (buffer, incarnation)
  lk : Nat → LK                       -- per thread: leaf in flight
  dat : Nat → Nat → Nat               -- cells

variable (C : Cfg) (D : Design) (Y : SCfg)

/-- Mark bits after a heap step to `h'`: cleared at H1; the device slots of a thread flipped
into a marking epoch are marked. -/
def flipM (s : SSt) (h' : St) (a : Nat) : Prop :=
  (s.dmark a ∧ ¬ (h'.ep ≠ s.h.ep ∧ isMark h'.ep)) ∨
  (isMark h'.ep ∧ ∃ t i g, t < C.nt ∧ h'.seen t ≠ s.h.seen t ∧ h'.seen t = h'.ep ∧
    s.own (.sl t i) = some (a, g))

/-- Move the content of place `p` to place `q`. -/
def mvO (o : Pos → Option (Nat × Nat)) (p q : Pos) : Pos → Option (Nat × Nat) :=
  upd (upd o p none) q (o p)

/-- The end-of-lend store succeeds. -/
def lendOK (s : SSt) (a lst : Nat) : Prop :=
  match Y.lm with
  | .plain => True
  | .casS => s.bs a = BS.free
  | .casSS => s.bs a = BS.free ∧ s.stamp a = lst

/-- The transition relation. -/
inductive SStep : SSt → Lbl → SSt → Prop
  | base (s : SSt) (l : Lbl) (h' : St) :
      Step C D s.h l h' →
      (Y.leafSP = false → ∀ t, (h'.seen t ≠ s.h.seen t ∨ h'.parked t ≠ s.h.parked t) →
        s.lk t = LK.idle) →
      SStep s l { s with h := h'
                         dmark := flipM C s h' }
  | dnew (s : SSt) (t j a : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → ¬ s.dlive a →
      SStep s {} { s with dlive := upd s.dlive a True
                          bs := upd s.bs a BS.free
                          stamp := upd s.stamp a (cyc s.h.ep)
                          gen := upd s.gen a (s.gen a + 1)
                          dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                          own := upd s.own (.sl t j) (some (a, s.gen a + 1))
                          dat := upd s.dat a (fun _ => 0) }
  | dmv (s : SSt) (t i j : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → i ≠ j →
      SStep s {} { s with own := mvO s.own (.sl t i) (.sl t j) }
  | ddrop (s : SSt) (t i : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle →
      SStep s {} { s with own := upd s.own (.sl t i) none }
  | dacc (s : SSt) (t i f v a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.sl t i) = some (a, g) →
      SStep s {} { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | lend1 (s : SSt) (t i n a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.sl t i) = some (a, g) →
      s.bs a = BS.free →
      SStep s {} { s with own := mvO s.own (.sl t i) (.lf t)
                          lk := upd s.lk t (LK.lend (cyc s.h.ep) (s.stamp a) n) }
  | lend2 (s : SSt) (t c lst n a g : Nat) :
      s.lk t = .lend c lst n → s.own (.lf t) = some (a, g) → lendOK Y s a lst →
      SStep s {} { s with bs := upd s.bs a BS.lent
                          stamp := upd s.stamp a c
                          own := mvO s.own (.lf t) (.tk t n)
                          lk := upd s.lk t LK.idle }
  | lendF (s : SSt) (t c lst n a g : Nat) :
      s.lk t = .lend c lst n → s.own (.lf t) = some (a, g) → ¬ lendOK Y s a lst →
      SStep s {} { s with own := upd s.own (.lf t) none
                          lk := upd s.lk t LK.idle }
  | take1 (s : SSt) (t n j a g : Nat) :
      s.h.ctxOK C t false → s.lk t = LK.idle → s.own (.tk t n) = some (a, g) →
      SStep s {} { s with own := mvO s.own (.tk t n) (.lf t)
                          lk := upd s.lk t (LK.take (cyc s.h.ep) j) }
  | take2 (s : SSt) (t c j a g : Nat) :
      s.lk t = .take c j → s.own (.lf t) = some (a, g) →
      SStep s {} { s with bs := upd s.bs a BS.free
                          stamp := upd s.stamp a c
                          dmark := if isMark s.h.ep then upd s.dmark a True else s.dmark
                          own := mvO s.own (.lf t) (.sl t j)
                          lk := upd s.lk t LK.idle }
  | dwr (s : SSt) (a f v : Nat) :
      s.bs a = BS.lent →
      SStep s {} { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | dsw (s : SSt) (a : Nat) :
      inS s.h.cp → s.bs a = BS.free → ¬ s.dmark a → s.stamp a < cyc s.h.ep →
      SStep s {} { s with dlive := upd s.dlive a False
                          bs := upd s.bs a BS.dead }

/-- The initial state. -/
def sinit : SSt where
  h := init
  dlive := fun _ => False
  bs := fun _ => BS.dead
  stamp := fun _ => 0
  gen := fun _ => 0
  dmark := fun _ => False
  own := fun _ => none
  lk := fun _ => LK.idle
  dat := fun _ _ => 0

/-- Reachable states. -/
inductive SReach : SSt → Prop
  | init : SReach sinit
  | step {s s' : SSt} {l : Lbl} : SReach s → SStep C D Y s l s' → SReach s'

/-- Runs. -/
inductive SRun : SSt → SSt → Prop
  | refl (s : SSt) : SRun s s
  | step {s s' s'' : SSt} {l : Lbl} : SRun s s' → SStep C D Y s' l s'' → SRun s s''

end

end Binman
