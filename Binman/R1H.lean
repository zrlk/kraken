import Binman.DPStep

/-!
# Separate handler slots

In the base model a handler context shares its thread's slots. Here the slots are split by a
predicate `HS`: a handler context (`h = true`) uses only slots in `HS`, the thread only slots
outside it. A handler's roots are then the closures, the handler slots and the handlers' loads in
flight (`HRchS`). The rule of `Binman/R1.lean` is restated with these roots: at choose, no object
of the evacuation set is handler-reachable in the chosen state. `StepS` is the base system with
the slot partition on the mutator steps and this guard on choose; it only removes behaviours, so
every invariant of `Reach` holds on `ReachS` (`ReachS.base`). The thread's own steps that write
slots wholesale (checkpoint, park, wake, spawn, exit) heal or empty them, and spawn fills only
thread slots of the child.
-/

namespace Binman

open Classical

noncomputable section

variable (C : Cfg) (D : Design) (HS : Nat → Prop)

/-- Slot `i` belongs to the context `h`: handler slots to the handler, the others to the thread. -/
def Own (h : Bool) (i : Nat) : Prop := (h = true ↔ HS i)

/-- Objects reachable from the handlers' roots: the closures, the handler slots and the handlers'
loads in flight. -/
abbrev HRchS (s : St) : Nat → Prop :=
  RchG C (fun t i => if HS i then s.slot t i else .null) s.cl
    (fun t h => if h = true then s.pc t true else .idle) (fun _ => False) (fun _ _ => False) s.fld
    s.rs

/-- The base steps with separate handler slots and the guard on choose. -/
inductive StepS : St → Lbl → St → Prop
  | ld (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o →
      Own HS h i → Own HS h j →
      StepS s { mu := fun y => y = a } (ldSt s t h a f j (s.slot t i))
  | sl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
      s.pc t h = .slow a f j sr (.ptr x e o) →
      StepS s { hd := fun y => y = x } (slSt C s t h a f j sr x e o)
  | hl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr v w : Ref) :
      s.pc t h = .heal a f j sr v w →
      StepS s { mu := fun y => y = a } (hlSt s t h a f j v w)
  | st (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o → f < C.nf →
      Own HS h i → Own HS h j →
      StepS s { mu := fun y => y = a } { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) }
  | mv (s : St) (t : Nat) (h : Bool) (i j : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j →
      Own HS h i → Own HS h j →
      StepS s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.slot t i)) }
  | nul (s : St) (t : Nat) (h : Bool) (j : Nat) :
      s.ctxOK C t h → ¬ s.deep t j →
      Own HS h j →
      StepS s {} { s with slot := upd s.slot t (upd (s.slot t) j .null) }
  | al (s : St) (t j b : Nat) :
      s.ctxOK C t false → ¬ s.deep t j → s.avail C b → (∀ u, C.tid u ≠ b) →
      ¬ HS j →
      StepS s {} (alSt C D s t j b)
  -- a handler reads a closure of its CPU (a root, no barrier)
  | rc (s : St) (t k j : Nat) :
      s.ctxOK C t true → ¬ s.deep t j →
      HS j →
      StepS s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.cl (s.cpu t) k)) }
  -- kernel `rebind`: the stored closure and the returned one get the root treatment
  | rb (s : St) (t k i j : Nat) :
      s.ctxOK C t false → ¬ s.deep t i → ¬ s.deep t j →
      ¬ HS i → ¬ HS j →
      StepS s { hd := addrs (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) }
         (let c := s.cpu t
          let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
          { s1 with
            cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
            slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) })
  -- return across the frontier: the thread heals the frame itself
  | frT (s : St) (t i : Nat) :
      s.ctxOK C t false → s.deep t i →
      StepS s { hd := addrs (fun r => r = s.slot t i) }
         (let s1 := healToBuf C s (fun r => r = s.slot t i) (s.cpu t)
          { s1 with
            slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
            deep := upd s.deep t (upd (s.deep t) i False) })
  -- the collector finishes a frontier
  | frC (s : St) (t i : Nat) :
      t < C.nt → s.deep t i →
      StepS s { hd := addrs (fun r => r = s.slot t i) }
         (let s1 := healToQ C s (fun r => r = s.slot t i)
          { s1 with
            slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
            deep := upd s.deep t (upd (s.deep t) i False) })
  -- scheduling
  | ck (s : St) (t : Nat) (Dp : Nat → Prop) :
      t < C.nt → ¬ s.parked t → s.cpu t < C.nc → s.pc t false = .idle → s.pc t true = .idle →
      s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      (∀ u, u < C.nt → s.cpu u = s.cpu t → s.pc u false = .idle ∧ s.pc u true = .idle) →
      StepS s { hd := addrs (fun r => (∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
         (s.cseen (s.cpu t) < s.ep ∧ ∃ k, s.cl (s.cpu t) k = r)) } (ckSt C s t Dp)
  | cAck (s : St) (c : Nat) :
      c < C.nc → (∀ u, u < C.nt → ¬ s.parked u → s.cpu u ≠ c) →
      StepS s { hd := addrs (fun r => s.cseen c < s.ep ∧ ∃ k, s.cl c k = r) } (ackSt C s c)
  | pk (s : St) (t : Nat) :
      s.ctxOK C t false →
      StepS s {} { s with parked := upd s.parked t True }
  | res (s : St) (t c : Nat) (Dp : Nat → Prop) :
      t < C.nt → s.parked t → ¬ s.sv t → ¬ s.ex t → c < C.nc →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      (s.seen t < s.ep → ∀ i, ¬ s.deep t i) →
      StepS s { hd := addrs (fun r => (s.seen t < s.ep ∧ ∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
         (s.cseen c < s.ep ∧ ∃ k, s.cl c k = r)) }
         (let s1 := { s with parked := upd s.parked t False, cpu := upd s.cpu t c }
          if s.seen t < s.ep then ckSt C s1 t Dp else ackSt C s1 c)
  -- spawn: thread `t` creates a thread in a free descriptor `u` (exited, or parked in `park`
  -- and collected) on CPU `c`.
  -- The kernel copies argument words `A i ← slot t (arg i)` raw, without the barrier; the child
  -- takes its CPU's mask. The child's entry reloads its arguments through the barrier: a copied
  -- word that may carry a stale colour (the parent's mask is not the current one) starts
  -- beyond the frontier (deep) and is healed before use. A word copied from a flipped parent
  -- carries the current colour, and the reload is a no-op.
  -- The descriptor is reused only after its old thread object has been freed (`avail`): spawn
  -- allocates the new thread object (a fresh identity) into the parent's slot `j` (the
  -- `ThreadId` returned to the parent; passing it as an argument gives the child its own
  -- reference). A `ThreadId` therefore names one incarnation.
  | sp (s : St) (t u c j : Nat) (A : Nat → Prop) (arg : Nat → Nat) :
      s.ctxOK C t false → u < C.nt → s.parked u → (s.ex u ∨ s.sv u) → c < C.nc → ¬ s.deep t j →
      s.avail C (C.tid u) → (∀ i, A i → ¬ s.deep t (arg i)) →
      ¬ HS j → (∀ i, A i → ¬ HS (arg i) ∧ ¬ HS i) →
      StepS s {} (spSt (alSt C D s t j (C.tid u)) t u c A arg)
  -- exit: the thread closes its frontier (no slot deep) and releases its stack; the
  -- descriptor is parked with empty slots. Its object is freed by a later choose once no
  -- `ThreadId` reaches it.
  | ex (s : St) (t : Nat) :
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) →
      StepS s {} (exSt s t)
  -- threads as collected objects. `pkP`: the thread parks in `park`; its stack (every slot) is
  -- saved into the fields of its own object, which it names by its thread reference, and its
  -- slots are emptied: a thread parked in `park` is not a root, its stack is reached only
  -- through its object. `wk`: a running thread wakes it through a `ThreadId` it holds; the
  -- kernel restores the stack from the object and heals it (wake-up shades what the stack
  -- names, the thread's own object included); the thread is then resumed by `res`.
  | pkP (s : St) (t k e o : Nat) :
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) → (∀ i, C.nf ≤ i → s.slot t i = .null) →
      s.slot t k = .ptr (C.tid t) e o →
      StepS s { mu := fun y => y = C.tid t } (pkPSt C s t)
  | wk (s : St) (t w k e o : Nat) :
      t < C.nt → s.parked t → s.sv t → s.runs C w → ¬ s.deep w k →
      s.slot w k = .ptr (C.tid t) e o →
      StepS s { mu := fun y => y = C.tid t,
                hd := addrs (fun r => ∃ i, s.fld (C.tid t) i = r) } (wkSt C s t)
  | mg (s : St) (t c : Nat) :
      s.ctxOK C t false → c < C.nc → s.seen t = s.cseen c →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      StepS s {} { s with cpu := upd s.cpu t c }
  -- the collector: marking
  | scP (s : St) (t : Nat) :
      t < C.nt → s.parked t → s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      StepS s { hd := addrs (fun r => ∃ i, s.slot t i = r) }
         (let s1 := healToQ C s (fun r => ∃ i, s.slot t i = r)
          { s1 with
            slot := upd s.slot t (fun i => s.healR (s.slot t i))
            seen := upd s.seen t s.ep })
  | h1 (s : St) :
      s.cp = .done → s.hsDone C → (∀ x, s.cop x = none) →
      StepS s {} { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                          young := fun _ => False, rstage := 0 }
  | h1c (s : St) :
      s.cp = .h1wait → s.hsDone C →
      StepS s {} { s with cp := .trace }
  | fl (s : St) (c : Nat) :
      c < C.nc →
      StepS s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) }
  | tr (s : St) (x : Nat) :
      s.cp = .trace → s.q x → D.fs = false → s.sc = none →
      StepS s { co := fun y => y = x, hd := fun y => ¬ s.mark x ∧ ∃ f a e o,
                  s.fld x f = .ptr a e o ∧ (s.fld x f).good s.ep = false ∧ y = a }
         (trSt s x)
  -- the scan one field at a time (`fs`): start (the object stays queued until its end);
  -- per field a read, then the heal compare-and-swap; end (mark and dequeue)
  | trM (s : St) (x : Nat) :
      D.fs = true → s.cp = .trace → s.q x → s.sc = none →
      StepS s { co := fun y => y = x }
         (if s.mark x then { s with q := upd s.q x False }
          else { s with sc := some x, sd := fun _ => False })
  | trR (s : St) (x f : Nat) :
      D.fs = true → s.sc = some x → f < C.nf → ¬ s.sd f → s.cr = none →
      StepS s { co := fun y => y = x } { s with cr := some (f, s.fld x f) }
  | trC (s : St) (x f : Nat) (v : Ref) :
      D.fs = true → s.sc = some x → s.cr = some (f, v) →
      StepS s { co := fun y => y = x, hd := fun y => ∃ e o, v = .ptr y e o ∧ v.good s.ep = false }
         (scC s x f v)
  | trE (s : St) (x : Nat) :
      D.fs = true → s.sc = some x → (∀ f, f < C.nf → s.sd f) → s.cr = none →
      StepS s { co := fun y => y = x }
         { s with mark := upd s.mark x True, q := upd s.q x False, sc := none }
  -- the final round of H2
  | rS (s : St) :
      s.cp = .trace → s.rstage = 0 →
      StepS s {} { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                          rack := fun _ => False, rbuf := fun _ => False }
  | rX (s : St) :
      StepS s {} { s with rstage := 0 }
  -- F5: observe, then the wave
  | rB5 (s : St) (c : Nat) :
      D.f5 = true → s.rstage = 1 → c < C.nc → (∀ x, ¬ s.buf c x) →
      StepS s {} { s with rbuf := upd s.rbuf c True }
  | rQ5 (s : St) :
      D.f5 = true → s.rstage = 1 → (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      StepS s {} { s with rstage := 2 }
  | rA5 (s : St) (t : Nat) :
      D.f5 = true → s.rstage = 2 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      StepS s {} { s with rack := upd s.rack t True }
  | rE5 (s : St) :
      D.f5 = true → s.rstage = 2 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      StepS s {} { s with cp := .ended, rstage := 0 }
  -- as written: the wave (acks flush), then observe
  | rA0 (s : St) (t : Nat) :
      D.f5 = false → s.rstage = 1 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      StepS s {} { s with rack := upd s.rack t True }
  | rB0 (s : St) (c : Nat) :
      D.f5 = false → s.rstage = 1 → c < C.nc →
      StepS s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False),
                          rbuf := upd s.rbuf c True }
  | rQ0 (s : St) :
      D.f5 = false → s.rstage = 1 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      StepS s {} { s with rstage := 2 }
  | rE0 (s : St) :
      D.f5 = false → s.rstage = 2 →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      StepS s {} { s with cp := .ended, rstage := 0 }
  -- choose, H3, relocation
  | ch (s : St) (E : Nat → Prop) :
      s.cp = .ended → (∀ r, E r → ¬ s.young r) → (∀ r, E r → ∀ u, C.reg (C.tid u) ≠ r) →
      (∀ a, E (C.reg a) → ¬ HRchS C HS (chSt C s E) a) →
      StepS s {} (chSt C s E)
  | h3 (s : St) :
      s.cp = .chosen → s.hsDone C →
      StepS s {} { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                          buf := fun _ _ => False }
  | h3c (s : St) :
      s.cp = .h3wait → s.hsDone C →
      StepS s {} { s with cp := .copy }
  | cpy (s : St) (x b : Nat) :
      s.cp = .copy → s.ev (C.reg x) → s.mark x → s.rs x = .untouched →
      s.cop x = none → s.avail C b → (∀ u, C.tid u ≠ b) →
      StepS s { co := fun y => y = x }
         { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
                  oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
                  cop := upd s.cop x (some b) }
  | ins (s : St) (x b : Nat) :
      s.cop x = some b →
      StepS s { hd := fun y => y = x }
         (if s.rs x = .untouched then
            { s with rs := upd s.rs x (.moved b), cop := upd s.cop x none }
          else { s with live := upd s.live b False, cop := upd s.cop x none })
  | rd (s : St) :
      s.cp = .copy →
      (∀ x, s.ev (C.reg x) → s.mark x → s.rs x ≠ .untouched) →
      (∀ x, s.cop x = none) →
      StepS s {} { s with cp := .done }

inductive ReachS : St → Prop
  | init : ReachS init
  | step {s s' : St} {l : Lbl} : ReachS s → StepS C D HS s l s' → ReachS s'

variable {C D HS}

theorem StepS.base_step {s s' : St} {l : Lbl} (h : StepS C D HS s l s') : Step C D s l s' := by
  cases h with
  | ld t h i f j a e o g0 g1 g2 g3 _ _ => exact Step.ld _ t h i f j a e o g0 g1 g2 g3
  | sl t h a f j sr x e o g0 => exact Step.sl _ t h a f j sr x e o g0
  | hl t h a f j sr v w g0 => exact Step.hl _ t h a f j sr v w g0
  | st t h i f j a e o g0 g1 g2 g3 g4 _ _ => exact Step.st _ t h i f j a e o g0 g1 g2 g3 g4
  | mv t h i j g0 g1 g2 _ _ => exact Step.mv _ t h i j g0 g1 g2
  | nul t h j g0 g1 _ => exact Step.nul _ t h j g0 g1
  | al t j b g0 g1 g2 g3 _ => exact Step.al _ t j b g0 g1 g2 g3
  | rc t k j g0 g1 _ => exact Step.rc _ t k j g0 g1
  | rb t k i j g0 g1 g2 _ _ => exact Step.rb _ t k i j g0 g1 g2
  | frT t i g0 g1 => exact Step.frT _ t i g0 g1
  | frC t i g0 g1 => exact Step.frC _ t i g0 g1
  | ck t Dp g0 g1 g2 g3 g4 g5 g6 g7 => exact Step.ck _ t Dp g0 g1 g2 g3 g4 g5 g6 g7
  | cAck c g0 g1 => exact Step.cAck _ c g0 g1
  | pk t g0 => exact Step.pk _ t g0
  | res t c Dp g0 g1 g2 g3 g4 g5 g6 => exact Step.res _ t c Dp g0 g1 g2 g3 g4 g5 g6
  | sp t u c j A arg g0 g1 g2 g3 g4 g5 g6 g7 _ _ => exact Step.sp _ t u c j A arg g0 g1 g2 g3 g4 g5 g6 g7
  | ex t g0 g1 => exact Step.ex _ t g0 g1
  | pkP t k e o g0 g1 g2 g3 => exact Step.pkP _ t k e o g0 g1 g2 g3
  | wk t w k e o g0 g1 g2 g3 g4 g5 => exact Step.wk _ t w k e o g0 g1 g2 g3 g4 g5
  | mg t c g0 g1 g2 g3 => exact Step.mg _ t c g0 g1 g2 g3
  | scP t g0 g1 g2 g3 => exact Step.scP _ t g0 g1 g2 g3
  | h1 g0 g1 g2 => exact Step.h1 _ g0 g1 g2
  | h1c g0 g1 => exact Step.h1c _ g0 g1
  | fl c g0 => exact Step.fl _ c g0
  | tr x g0 g1 g2 g3 => exact Step.tr _ x g0 g1 g2 g3
  | trM x g0 g1 g2 g3 => exact Step.trM _ x g0 g1 g2 g3
  | trR x f g0 g1 g2 g3 g4 => exact Step.trR _ x f g0 g1 g2 g3 g4
  | trC x f v g0 g1 g2 => exact Step.trC _ x f v g0 g1 g2
  | trE x g0 g1 g2 g3 => exact Step.trE _ x g0 g1 g2 g3
  | rS g0 g1 => exact Step.rS _ g0 g1
  | rX => exact Step.rX _
  | rB5 c g0 g1 g2 g3 => exact Step.rB5 _ c g0 g1 g2 g3
  | rQ5 g0 g1 g2 g3 g4 => exact Step.rQ5 _ g0 g1 g2 g3 g4
  | rA5 t g0 g1 g2 g3 => exact Step.rA5 _ t g0 g1 g2 g3
  | rE5 g0 g1 g2 g3 g4 g5 => exact Step.rE5 _ g0 g1 g2 g3 g4 g5
  | rA0 t g0 g1 g2 g3 => exact Step.rA0 _ t g0 g1 g2 g3
  | rB0 c g0 g1 g2 => exact Step.rB0 _ c g0 g1 g2
  | rQ0 g0 g1 g2 g3 g4 g5 => exact Step.rQ0 _ g0 g1 g2 g3 g4 g5
  | rE0 g0 g1 g2 g3 g4 => exact Step.rE0 _ g0 g1 g2 g3 g4
  | ch E g0 g1 g2 _ => exact Step.ch _ E g0 g1 g2
  | h3 g0 g1 => exact Step.h3 _ g0 g1
  | h3c g0 g1 => exact Step.h3c _ g0 g1
  | cpy x b g0 g1 g2 g3 g4 g5 g6 => exact Step.cpy _ x b g0 g1 g2 g3 g4 g5 g6
  | ins x b g0 => exact Step.ins _ x b g0
  | rd g0 g1 g2 => exact Step.rd _ g0 g1 g2

/-- The system with separate handler slots is a restriction of the base system. -/
theorem ReachS.base {s : St} (h : ReachS C D HS s) : Reach C D s := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih hst.base_step

end

end Binman
