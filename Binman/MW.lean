import Binman.InvStep

/-!
# Several tracing workers, each with its own field-by-field scan

The base model has one field-by-field scan (`St.sc`, `St.sd`, `St.cr`). Real parallel
tracing has several workers, each with a scan in flight. Two interleaved field-by-field scans
have no single-scan counterpart, so there is no simulation into `Step`. Instead the state
`SW` carries a base state `s` with no scan open, a scan state `ws w` per worker, and the
counters; worker `w` sees the **view** `S.view w`: the base state with `w`'s scan put in.

Counters. `St.ccnt` is the ghost total of the collector's pushes. The runtime has one counter
per worker (`wc w`, bumped by that worker's heals) and the collector's own counter `cb`
(bumped by its root heals: `frC`, `scP`, `wk`). The final round reads `cb` and every `wc w`
(`rSW` records them in `cb0` and `wr0`) and ends only when none of them moved (`rE5W`). As
in the base model, where `rS` reads every per-CPU counter in one step and `Ragged` justifies a
ragged runtime read, `rSW` reads every worker counter in one step; the runtime side is that
each worker counter is read once and summed into the total.

Each worker step is the base scan step on the worker's view; its effect on the scan state is
stored back into `ws w`, and its effect on the rest into `s`.

A worker claims an object before it opens a scan of it (`wM`): no two workers scan the same
object. At runtime the claim is a compare-and-swap on a per-object claim bit.

The W-system fixes `D.fs = true` (workers scan field by field; with `fs = false` several
atomic `tr` steps are an interleaving of base steps already) and `D.f5 = true` (the base `rE0`
is never enabled, so it needs no worker version).
-/

namespace Binman

open Classical

noncomputable section

/-- A worker's scan state: the object under scan, its scanned fields, the read in flight. -/
structure WScan where
  sc : Option Nat
  sd : Nat → Prop
  cr : Option (Nat × Ref)

/-- An idle worker. -/
def WScan.idle : WScan := ⟨none, fun _ => False, none⟩

/-- Put a scan state into a base state. -/
def St.setW (s : St) (k : WScan) : St := { s with sc := k.sc, sd := k.sd, cr := k.cr }

/-- The scan state of a base state. -/
def St.getW (s : St) : WScan := ⟨s.sc, s.sd, s.cr⟩

@[simp] theorem St.setW_getW (s : St) : s.setW s.getW = s := rfl

/-- The state with several tracing workers. -/
structure SW where
  s : St
  ws : Nat → WScan
  /-- the collector's own push counter, and its value read at the round's start -/
  cb : Nat
  cb0 : Nat
  /-- the per-worker push counters, and their values read at the round's start -/
  wc : Nat → Nat
  wr0 : Nat → Nat

/-- What worker `w` sees: the base state with its own scan. -/
def SW.view (S : SW) (w : Nat) : St := S.s.setW (S.ws w)

/-- The sum `f 0 + … + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- A base step that is neither a scan step nor a round start or end: it keeps the scan state,
does not start the final round, and in the trace phase neither ends marking nor dequeues.
(Only `rS` moves `rstage` from 0 to 1 and writes `rc0`; only `rE5`/`rE0` leave `trace`; in
`trace` only the scan steps and `tr` dequeue.) -/
structure Plain (s s' : St) : Prop where
  sc : s'.sc = s.sc
  sd : s'.sd = s.sd
  cr : s'.cr = s.cr
  nrs : ¬ (s.rstage = 0 ∧ s'.rstage = 1)
  rc0 : s'.rc0 = s.rc0
  tr : s.cp = .trace → s'.cp = .trace ∧ ∀ x, s.q x → s'.q x

/-- The base scan end (`trE`) on a state. -/
def wESt (s : St) (x : Nat) : St :=
  { s with mark := upd s.mark x True, q := upd s.q x False, sc := none }

variable (C : Cfg) (D : Design) (nw : Nat)

/-- The steps of the system with `nw` tracing workers. -/
inductive StepMW : SW → Lbl → SW → Prop
  /-- every other base step, from the base state -/
  | base (S : SW) (l : Lbl) (s' : St) (cb' : Nat) :
      Step C D S.s l s' → Plain S.s s' → s'.ccnt + S.cb = S.s.ccnt + cb' →
      StepMW S l { S with s := s', cb := cb' }
  /-- worker `w` claims the queued object `x`; if it is marked, it only dequeues it -/
  | wM (S : SW) (w x : Nat) :
      w < nw → D.fs = true → S.s.cp = .trace → S.s.q x → (S.ws w).sc = none →
      (∀ w', w' < nw → (S.ws w').sc ≠ some x) →
      StepMW S { co := fun y => y = x }
        (if S.s.mark x then { S with s := { S.s with q := upd S.s.q x False } }
         else { S with ws := upd S.ws w ({ S.view w with sc := some x, sd := fun _ => False } : St).getW })
  /-- worker `w` reads field `f` of its object -/
  | wR (S : SW) (w x f : Nat) :
      w < nw → D.fs = true → (S.ws w).sc = some x → f < C.nf → ¬ (S.ws w).sd f →
      (S.ws w).cr = none →
      StepMW S { co := fun y => y = x }
        { S with ws := upd S.ws w ({ S.view w with cr := some (f, S.s.fld x f) } : St).getW }
  /-- worker `w` heals the field it read (the base `scC` on its view); a push bumps `wc w` -/
  | wC (S : SW) (w x f : Nat) (v : Ref) :
      w < nw → D.fs = true → (S.ws w).sc = some x → (S.ws w).cr = some (f, v) →
      StepMW S { co := fun y => y = x, hd := fun y => ∃ e o, v = .ptr y e o ∧ v.good S.s.ep = false }
        { S with s := (scC (S.view w) x f v).setW S.s.getW
                 ws := upd S.ws w (scC (S.view w) x f v).getW
                 wc := if v.good S.s.ep = false ∧ S.s.fld x f = v then upd S.wc w (S.wc w + 1)
                       else S.wc }
  /-- worker `w` ends its scan: mark and dequeue -/
  | wE (S : SW) (w x : Nat) :
      w < nw → D.fs = true → (S.ws w).sc = some x → (∀ f, f < C.nf → (S.ws w).sd f) →
      (S.ws w).cr = none →
      StepMW S { co := fun y => y = x }
        { S with s := { S.s with mark := upd S.s.mark x True, q := upd S.s.q x False }
                 ws := upd S.ws w (wESt (S.view w) x).getW }
  /-- the final round's start reads the collector's counter and every worker counter -/
  | rSW (S : SW) :
      S.s.cp = .trace → S.s.rstage = 0 →
      StepMW S {} { S with s := { S.s with rstage := 1, r0 := S.s.cnt, rc0 := S.s.ccnt,
                                           rack := fun _ => False, rbuf := fun _ => False }
                           cb0 := S.cb, wr0 := S.wc }
  /-- the final round's end (F5): no counter moved, and every worker is idle -/
  | rE5W (S : SW) :
      D.f5 = true → S.s.rstage = 2 → (∀ t, t < C.nt → S.s.rack t) →
      (∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) → S.cb = S.cb0 → (∀ w, w < nw → S.wc w = S.wr0 w) →
      (∀ w, w < nw → (S.ws w).sc = none) →
      StepMW S {} { S with s := { S.s with cp := .ended, rstage := 0 } }

/-- The initial state. -/
def initMW : SW := ⟨Binman.init, fun _ => WScan.idle, 0, 0, fun _ => 0, fun _ => 0⟩

/-- Reachable states of the system with `nw` workers. -/
inductive ReachMW : SW → Prop
  | init : ReachMW initMW
  | step {S S' : SW} {l : Lbl} : ReachMW S → StepMW C D nw S l S' → ReachMW S'

end

end Binman
