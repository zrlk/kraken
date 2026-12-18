import Binman.TornRead

/-!
# Torn reads held in a register: rule R-TB suffices

`Binman/TornRead.lean` puts the value of a torn load into a slot or a load in flight, which the
invariant counts as a root. A runtime holds it in a register that is not a root until
`validate`. This file models that runtime (`StepRG`) and proves it safe under rule R-TB.

**The system.** The state is the base state and a map of open torn reads, at most one per thread
(`rg t`), held in registers that no other step sees: no checkpoint, the final round's wave and
the collector read them. The torn load (`rl`) records the cell's value and the barrier's verdict
for the thread's mask, and changes nothing else. `validate` succeeding (`rv`) applies the barrier
to the recorded value with the mask of that moment (`dlvR`); failing (`rx`) discards it, and
after a fast-path verdict the destination is dead (GUARDS, R-TB compiler site: in no stack map
until rewritten), modelled as null (`failR`). Which of the two `validate` does is left open, so
everything below holds whatever `validate` observes: in particular whether or not a heal of the
cell changes the protocol word. `validate` itself has no access: it re-reads the region's
protocol word, which lives in the region, and the small-object heap's regions are reused in
place with page tables that never change.

**Rule R-TB is the guard on every base step** (`StepRTB C D (Free rg) (OffWin rg)`): `Step` with
these conjuncts added, per constructor, for each thread `t` with an open window:

* no step of either context of `t` (`ld sl hl st mv nul al rc rb frT pk sp ex pkP mg rA5 rA0`
  by `t`, and `wk` woken by `t`): the thread is between its loads and the re-read, and no
  handler context of `t` runs inside the window (GUARDS, R-TB);
* no `ck u` with `cpu u = cpu t`, and no `res u c` or `mg u c` with `c = cpu t` (`OffWin`): no
  switch, resume or migration onto the window's CPU.

`StepRTB` adds only these two kinds of conjunct (`StepRTB.toStep`, `Step.toW_triv`). Every other
exclusion that the commutation needs is derived, not assumed, from `RegOK` (the window's context
runs and its destination is not beyond the frontier): `cAck` of the window's CPU, `scP` of `t`, a
`wk` of `t` and a spawn into `t` are disabled (each needs `t` parked), and `frC t j` is disabled
for the window's destination `j` (not deep). Compared with `NoSP` of the slot model, the guard
allows parking and migration away from the window's CPU, and excludes the handler context of `t`.

**Theorem (`ReachRG.img`).** The image of every reachable register state (`SRG.img`: each open
register's value put where the base load puts it, a slot or a slow path in flight) is reachable
in the base model with the abandon step (`ReachAB`). The lemmas: `comm` (L1, a base step under
R-TB commutes with the image), `fill_rv` (L2, a successful `validate` delivers what the image
holds), `fill_rx_slow` and `fill_rx_fast` (L3, a failed `validate` is the abandon step or the base
`nul` on the image), and `fill_rl` (the torn load is the base load on the image).

So the base invariant holds of the image (`InvRG.ofReach`), and T1-T5 hold for the register system
(`T1RG` ... `T5RG`); every pointer held in an open register names a live object (`TRG`), and when
marking can end no open window holds a slow-path verdict (`T4RG_fast`). T2RG-T4RG speak of the
image: there the real destination slot of an open fast-path window, a model artifact (in the
runtime the destination is the register), is replaced by the register's value.
-/

namespace Binman

open Classical

noncomputable section

/-- An open torn read of thread `t` (`rg t`): the context, the cell, the destination, the source
reference, the value read, and the barrier's verdict on it at the load (`true`: fast path). -/
structure RW where
  h : Bool
  a : Nat
  f : Nat
  j : Nat
  sr : Ref
  w : Ref
  b : Bool

/-- The register system's state: the base state and the open torn reads. -/
structure SRG where
  s : St
  rg : Nat → Option RW

/-- The slots of the image: an open fast-path read's value in its destination. -/
def fS (rg : Nat → Option RW) (sl : Nat → Nat → Ref) : Nat → Nat → Ref := fun u =>
  match rg u with
  | some r => if r.b then upd (sl u) r.j r.w else sl u
  | none => sl u

/-- The contexts of the image: an open slow-path read as a slow path in flight. -/
def fP (rg : Nat → Option RW) (pc : Nat → Bool → Pc) : Nat → Bool → Pc := fun u =>
  match rg u with
  | some r => if r.b then pc u else upd (pc u) r.h (.slow r.a r.f r.j r.sr r.w)
  | none => pc u

/-- The image of a base state under the open torn reads. -/
def fillM (rg : Nat → Option RW) (s : St) : St := { s with slot := fS rg s.slot, pc := fP rg s.pc }

/-- The image of a register state. -/
def SRG.img (S : SRG) : St := fillM S.rg S.s

variable (C : Cfg) (D : Design)

/-- Rule R-TB: thread `t` has no open window (a step of either of its contexts). -/
def Free (rg : Nat → Option RW) (t : Nat) : Prop := rg t = none

/-- Rule R-TB: CPU `c` is not the CPU of an open window (no checkpoint, resume or migration onto
it). -/
def OffWin (rg : Nat → Option RW) (s : St) (c : Nat) : Prop := ∀ v r, rg v = some r → c ≠ s.cpu v

/-- The base steps allowed while windows are open (rule R-TB): `Step` with the window conjuncts
`fr t` (thread `t` may step) and `ow s c` (a thread may be checkpointed, resumed or moved onto
CPU `c`) added, per constructor (see the module doc). The register system instantiates them
with `Free rg` and `OffWin rg`. -/
inductive StepRTB (fr : Nat → Prop) (ow : St → Nat → Prop) : St → Lbl → St → Prop
  -- mutator contexts
  | ld (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      fr t →
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o →
      StepRTB fr ow s { mu := fun y => y = a } (ldSt s t h a f j (s.slot t i))
  | sl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
      fr t →
      s.pc t h = .slow a f j sr (.ptr x e o) →
      StepRTB fr ow s { hd := fun y => y = x } (slSt C s t h a f j sr x e o)
  | hl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr v w : Ref) :
      fr t →
      s.pc t h = .heal a f j sr v w →
      StepRTB fr ow s { mu := fun y => y = a } (hlSt s t h a f j v w)
  | st (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      fr t →
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o → f < C.nf →
      StepRTB fr ow s { mu := fun y => y = a } { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) }
  | mv (s : St) (t : Nat) (h : Bool) (i j : Nat) :
      fr t →
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j →
      StepRTB fr ow s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.slot t i)) }
  | nul (s : St) (t : Nat) (h : Bool) (j : Nat) :
      fr t →
      s.ctxOK C t h → ¬ s.deep t j →
      StepRTB fr ow s {} { s with slot := upd s.slot t (upd (s.slot t) j .null) }
  | al (s : St) (t j b : Nat) :
      fr t →
      s.ctxOK C t false → ¬ s.deep t j → s.avail C b → (∀ u, C.tid u ≠ b) →
      StepRTB fr ow s {} (alSt C D s t j b)
  -- a handler reads a closure of its CPU (a root, no barrier)
  | rc (s : St) (t k j : Nat) :
      fr t →
      s.ctxOK C t true → ¬ s.deep t j →
      StepRTB fr ow s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.cl (s.cpu t) k)) }
  -- kernel `rebind`: the stored closure and the returned one get the root treatment
  | rb (s : St) (t k i j : Nat) :
      fr t →
      s.ctxOK C t false → ¬ s.deep t i → ¬ s.deep t j →
      StepRTB fr ow s { hd := addrs (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) }
                  (let c := s.cpu t
                   let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
                   { s1 with
                     cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
                     slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) })
  -- return across the frontier: the thread heals the frame itself
  | frT (s : St) (t i : Nat) :
      fr t →
      s.ctxOK C t false → s.deep t i →
      StepRTB fr ow s { hd := addrs (fun r => r = s.slot t i) }
                  (let s1 := healToBuf C s (fun r => r = s.slot t i) (s.cpu t)
                   { s1 with
                     slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
                     deep := upd s.deep t (upd (s.deep t) i False) })
  -- the collector finishes a frontier
  | frC (s : St) (t i : Nat) :
      t < C.nt → s.deep t i →
      StepRTB fr ow s { hd := addrs (fun r => r = s.slot t i) }
                  (let s1 := healToQ C s (fun r => r = s.slot t i)
                   { s1 with
                     slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
                     deep := upd s.deep t (upd (s.deep t) i False) })
  -- scheduling
  | ck (s : St) (t : Nat) (Dp : Nat → Prop) :
      fr t →
      ow s (s.cpu t) →
      t < C.nt → ¬ s.parked t → s.cpu t < C.nc → s.pc t false = .idle → s.pc t true = .idle →
      s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      (∀ u, u < C.nt → s.cpu u = s.cpu t → s.pc u false = .idle ∧ s.pc u true = .idle) →
      StepRTB fr ow s { hd := addrs (fun r => (∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
                  (s.cseen (s.cpu t) < s.ep ∧ ∃ k, s.cl (s.cpu t) k = r)) } (ckSt C s t Dp)
  | cAck (s : St) (c : Nat) :
      c < C.nc → (∀ u, u < C.nt → ¬ s.parked u → s.cpu u ≠ c) →
      StepRTB fr ow s { hd := addrs (fun r => s.cseen c < s.ep ∧ ∃ k, s.cl c k = r) } (ackSt C s c)
  | pk (s : St) (t : Nat) :
      fr t →
      s.ctxOK C t false →
      StepRTB fr ow s {} { s with parked := upd s.parked t True }
  | res (s : St) (t c : Nat) (Dp : Nat → Prop) :
      ow s c →
      t < C.nt → s.parked t → ¬ s.sv t → ¬ s.ex t → c < C.nc →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      (s.seen t < s.ep → ∀ i, ¬ s.deep t i) →
      StepRTB fr ow s { hd := addrs (fun r => (s.seen t < s.ep ∧ ∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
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
      fr t →
      s.ctxOK C t false → u < C.nt → s.parked u → (s.ex u ∨ s.sv u) → c < C.nc → ¬ s.deep t j →
      s.avail C (C.tid u) → (∀ i, A i → ¬ s.deep t (arg i)) →
      StepRTB fr ow s {} (spSt (alSt C D s t j (C.tid u)) t u c A arg)
  -- exit: the thread closes its frontier (no slot deep) and releases its stack; the
  -- descriptor is parked with empty slots. Its object is freed by a later choose once no
  -- `ThreadId` reaches it.
  | ex (s : St) (t : Nat) :
      fr t →
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) →
      StepRTB fr ow s {} (exSt s t)
  -- threads as collected objects. `pkP`: the thread parks in `park`; its stack (every slot) is
  -- saved into the fields of its own object, which it names by its thread reference, and its
  -- slots are emptied: a thread parked in `park` is not a root, its stack is reached only
  -- through its object. `wk`: a running thread wakes it through a `ThreadId` it holds; the
  -- kernel restores the stack from the object and heals it (wake-up shades what the stack
  -- names, the thread's own object included); the thread is then resumed by `res`.
  | pkP (s : St) (t k e o : Nat) :
      fr t →
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) → (∀ i, C.nf ≤ i → s.slot t i = .null) →
      s.slot t k = .ptr (C.tid t) e o →
      StepRTB fr ow s { mu := fun y => y = C.tid t } (pkPSt C s t)
  | wk (s : St) (t w k e o : Nat) :
      fr w →
      t < C.nt → s.parked t → s.sv t → s.runs C w → ¬ s.deep w k →
      s.slot w k = .ptr (C.tid t) e o →
      StepRTB fr ow s { mu := fun y => y = C.tid t,
                         hd := addrs (fun r => ∃ i, s.fld (C.tid t) i = r) } (wkSt C s t)
  | mg (s : St) (t c : Nat) :
      fr t →
      ow s c →
      s.ctxOK C t false → c < C.nc → s.seen t = s.cseen c →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      StepRTB fr ow s {} { s with cpu := upd s.cpu t c }
  -- the collector: marking
  | scP (s : St) (t : Nat) :
      t < C.nt → s.parked t → s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      StepRTB fr ow s { hd := addrs (fun r => ∃ i, s.slot t i = r) }
                  (let s1 := healToQ C s (fun r => ∃ i, s.slot t i = r)
                   { s1 with
                     slot := upd s.slot t (fun i => s.healR (s.slot t i))
                     seen := upd s.seen t s.ep })
  | h1 (s : St) :
      s.cp = .done → s.hsDone C → (∀ x, s.cop x = none) →
      StepRTB fr ow s {} { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                                   young := fun _ => False, rstage := 0 }
  | h1c (s : St) :
      s.cp = .h1wait → s.hsDone C →
      StepRTB fr ow s {} { s with cp := .trace }
  | fl (s : St) (c : Nat) :
      c < C.nc →
      StepRTB fr ow s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) }
  | tr (s : St) (x : Nat) :
      s.cp = .trace → s.q x → D.fs = false → s.sc = none →
      StepRTB fr ow s { co := fun y => y = x, hd := fun y => ¬ s.mark x ∧ ∃ f a e o,
                           s.fld x f = .ptr a e o ∧ (s.fld x f).good s.ep = false ∧ y = a }
                  (trSt s x)
  -- the scan one field at a time (`fs`): start (the object stays queued until its end);
  -- per field a read, then the heal compare-and-swap; end (mark and dequeue)
  | trM (s : St) (x : Nat) :
      D.fs = true → s.cp = .trace → s.q x → s.sc = none →
      StepRTB fr ow s { co := fun y => y = x }
                  (if s.mark x then { s with q := upd s.q x False }
                   else { s with sc := some x, sd := fun _ => False })
  | trR (s : St) (x f : Nat) :
      D.fs = true → s.sc = some x → f < C.nf → ¬ s.sd f → s.cr = none →
      StepRTB fr ow s { co := fun y => y = x } { s with cr := some (f, s.fld x f) }
  | trC (s : St) (x f : Nat) (v : Ref) :
      D.fs = true → s.sc = some x → s.cr = some (f, v) →
      StepRTB fr ow s { co := fun y => y = x, hd := fun y => ∃ e o, v = .ptr y e o ∧ v.good s.ep = false }
                  (scC s x f v)
  | trE (s : St) (x : Nat) :
      D.fs = true → s.sc = some x → (∀ f, f < C.nf → s.sd f) → s.cr = none →
      StepRTB fr ow s { co := fun y => y = x }
                  { s with mark := upd s.mark x True, q := upd s.q x False, sc := none }
  -- the final round of H2
  | rS (s : St) :
      s.cp = .trace → s.rstage = 0 →
      StepRTB fr ow s {} { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                                   rack := fun _ => False, rbuf := fun _ => False }
  | rX (s : St) :
      StepRTB fr ow s {} { s with rstage := 0 }
  -- F5: observe, then the wave
  | rB5 (s : St) (c : Nat) :
      D.f5 = true → s.rstage = 1 → c < C.nc → (∀ x, ¬ s.buf c x) →
      StepRTB fr ow s {} { s with rbuf := upd s.rbuf c True }
  | rQ5 (s : St) :
      D.f5 = true → s.rstage = 1 → (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      StepRTB fr ow s {} { s with rstage := 2 }
  | rA5 (s : St) (t : Nat) :
      fr t →
      D.f5 = true → s.rstage = 2 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      StepRTB fr ow s {} { s with rack := upd s.rack t True }
  | rE5 (s : St) :
      D.f5 = true → s.rstage = 2 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      StepRTB fr ow s {} { s with cp := .ended, rstage := 0 }
  -- as written: the wave (acks flush), then observe
  | rA0 (s : St) (t : Nat) :
      fr t →
      D.f5 = false → s.rstage = 1 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      StepRTB fr ow s {} { s with rack := upd s.rack t True }
  | rB0 (s : St) (c : Nat) :
      D.f5 = false → s.rstage = 1 → c < C.nc →
      StepRTB fr ow s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False),
                                   rbuf := upd s.rbuf c True }
  | rQ0 (s : St) :
      D.f5 = false → s.rstage = 1 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      StepRTB fr ow s {} { s with rstage := 2 }
  | rE0 (s : St) :
      D.f5 = false → s.rstage = 2 →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      StepRTB fr ow s {} { s with cp := .ended, rstage := 0 }
  -- choose, H3, relocation
  | ch (s : St) (E : Nat → Prop) :
      s.cp = .ended → (∀ r, E r → ¬ s.young r) → (∀ r, E r → ∀ u, C.reg (C.tid u) ≠ r) →
      StepRTB fr ow s {} (chSt C s E)
  | h3 (s : St) :
      s.cp = .chosen → s.hsDone C →
      StepRTB fr ow s {} { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                                   buf := fun _ _ => False }
  | h3c (s : St) :
      s.cp = .h3wait → s.hsDone C →
      StepRTB fr ow s {} { s with cp := .copy }
  | cpy (s : St) (x b : Nat) :
      s.cp = .copy → s.ev (C.reg x) → s.mark x → s.rs x = .untouched →
      s.cop x = none → s.avail C b → (∀ u, C.tid u ≠ b) →
      StepRTB fr ow s { co := fun y => y = x }
                  { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
                           oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
                           cop := upd s.cop x (some b) }
  | ins (s : St) (x b : Nat) :
      s.cop x = some b →
      StepRTB fr ow s { hd := fun y => y = x }
                  (if s.rs x = .untouched then
                     { s with rs := upd s.rs x (.moved b), cop := upd s.cop x none }
                   else { s with live := upd s.live b False, cop := upd s.cop x none })
  | rd (s : St) :
      s.cp = .copy →
      (∀ x, s.ev (C.reg x) → s.mark x → s.rs x ≠ .untouched) →
      (∀ x, s.cop x = none) →
      StepRTB fr ow s {} { s with cp := .done }

variable {C D}

/-- `StepRTB` adds only the window conjuncts `fr` and `ow` to `Step`. -/
theorem StepRTB.toStep {fr : Nat → Prop} {ow : St → Nat → Prop} {s s' : St} {l : Lbl}
    (h : StepRTB C D fr ow s l s') : Step C D s l s' := by
  cases h with
  | ld => apply Step.ld <;> assumption
  | sl => apply Step.sl <;> assumption
  | hl => apply Step.hl <;> assumption
  | st t h i f j a e o _ h1 h2 h3 h4 h5 => exact Step.st _ t h i f j a e o h1 h2 h3 h4 h5
  | mv => apply Step.mv <;> assumption
  | nul => apply Step.nul <;> assumption
  | al => apply Step.al <;> assumption
  | rc => apply Step.rc <;> assumption
  | rb => apply Step.rb <;> assumption
  | frT => apply Step.frT <;> assumption
  | frC => apply Step.frC <;> assumption
  | ck => apply Step.ck <;> assumption
  | cAck => apply Step.cAck <;> assumption
  | pk => apply Step.pk <;> assumption
  | res => apply Step.res <;> assumption
  | sp => apply Step.sp <;> assumption
  | ex => apply Step.ex <;> assumption
  | pkP => apply Step.pkP <;> assumption
  | wk => apply Step.wk <;> assumption
  | mg => apply Step.mg <;> assumption
  | scP => apply Step.scP <;> assumption
  | h1 => apply Step.h1 <;> assumption
  | h1c => apply Step.h1c <;> assumption
  | fl => apply Step.fl <;> assumption
  | tr => apply Step.tr <;> assumption
  | trM => apply Step.trM <;> assumption
  | trR => apply Step.trR <;> assumption
  | trC => apply Step.trC <;> assumption
  | trE => apply Step.trE <;> assumption
  | rS => apply Step.rS <;> assumption
  | rX => apply Step.rX <;> assumption
  | rB5 => apply Step.rB5 <;> assumption
  | rQ5 => apply Step.rQ5 <;> assumption
  | rA5 => apply Step.rA5 <;> assumption
  | rE5 => apply Step.rE5 <;> assumption
  | rA0 => apply Step.rA0 <;> assumption
  | rB0 => apply Step.rB0 <;> assumption
  | rQ0 => apply Step.rQ0 <;> assumption
  | rE0 => apply Step.rE0 <;> assumption
  | ch => apply Step.ch <;> assumption
  | h3 => apply Step.h3 <;> assumption
  | h3c => apply Step.h3c <;> assumption
  | cpy => apply Step.cpy <;> assumption
  | ins => apply Step.ins <;> assumption
  | rd => apply Step.rd <;> assumption

/-- With the window conjuncts trivial, `StepRTB` is `Step`: no other conjunct was added. -/
theorem Step.toW_triv {s s' : St} {l : Lbl} (h : Step C D s l s') :
    StepRTB C D (fun _ => True) (fun _ _ => True) s l s' := by
  cases h with
  | ld => apply StepRTB.ld <;> first | assumption | trivial
  | sl => apply StepRTB.sl <;> first | assumption | trivial
  | hl => apply StepRTB.hl <;> first | assumption | trivial
  | st t h i f j a e o h1 h2 h3 h4 h5 =>
    exact StepRTB.st _ t h i f j a e o trivial h1 h2 h3 h4 h5
  | mv => apply StepRTB.mv <;> first | assumption | trivial
  | nul => apply StepRTB.nul <;> first | assumption | trivial
  | al => apply StepRTB.al <;> first | assumption | trivial
  | rc => apply StepRTB.rc <;> first | assumption | trivial
  | rb => apply StepRTB.rb <;> first | assumption | trivial
  | frT => apply StepRTB.frT <;> first | assumption | trivial
  | frC => apply StepRTB.frC <;> first | assumption | trivial
  | ck => apply StepRTB.ck <;> first | assumption | trivial
  | cAck => apply StepRTB.cAck <;> first | assumption | trivial
  | pk => apply StepRTB.pk <;> first | assumption | trivial
  | res => apply StepRTB.res <;> first | assumption | trivial
  | sp => apply StepRTB.sp <;> first | assumption | trivial
  | ex => apply StepRTB.ex <;> first | assumption | trivial
  | pkP => apply StepRTB.pkP <;> first | assumption | trivial
  | wk => apply StepRTB.wk <;> first | assumption | trivial
  | mg => apply StepRTB.mg <;> first | assumption | trivial
  | scP => apply StepRTB.scP <;> first | assumption | trivial
  | h1 => apply StepRTB.h1 <;> first | assumption | trivial
  | h1c => apply StepRTB.h1c <;> first | assumption | trivial
  | fl => apply StepRTB.fl <;> first | assumption | trivial
  | tr => apply StepRTB.tr <;> first | assumption | trivial
  | trM => apply StepRTB.trM <;> first | assumption | trivial
  | trR => apply StepRTB.trR <;> first | assumption | trivial
  | trC => apply StepRTB.trC <;> first | assumption | trivial
  | trE => apply StepRTB.trE <;> first | assumption | trivial
  | rS => apply StepRTB.rS <;> first | assumption | trivial
  | rX => apply StepRTB.rX <;> first | assumption | trivial
  | rB5 => apply StepRTB.rB5 <;> first | assumption | trivial
  | rQ5 => apply StepRTB.rQ5 <;> first | assumption | trivial
  | rA5 => apply StepRTB.rA5 <;> first | assumption | trivial
  | rE5 => apply StepRTB.rE5 <;> first | assumption | trivial
  | rA0 => apply StepRTB.rA0 <;> first | assumption | trivial
  | rB0 => apply StepRTB.rB0 <;> first | assumption | trivial
  | rQ0 => apply StepRTB.rQ0 <;> first | assumption | trivial
  | rE0 => apply StepRTB.rE0 <;> first | assumption | trivial
  | ch => apply StepRTB.ch <;> first | assumption | trivial
  | h3 => apply StepRTB.h3 <;> first | assumption | trivial
  | h3c => apply StepRTB.h3c <;> first | assumption | trivial
  | cpy => apply StepRTB.cpy <;> first | assumption | trivial
  | ins => apply StepRTB.ins <;> first | assumption | trivial
  | rd => apply StepRTB.rd <;> first | assumption | trivial

/-- With no window open, every base step satisfies R-TB. -/
theorem Step.toW_free {s s' : St} {l : Lbl} (h : Step C D s l s') :
    StepRTB C D (Free fun _ => none) (OffWin fun _ => none) s l s' := by
  cases h with
  | ld => apply StepRTB.ld <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | sl => apply StepRTB.sl <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | hl => apply StepRTB.hl <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | st t h i f j a e o h1 h2 h3 h4 h5 =>
    exact StepRTB.st _ t h i f j a e o rfl h1 h2 h3 h4 h5
  | mv => apply StepRTB.mv <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | nul => apply StepRTB.nul <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | al => apply StepRTB.al <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rc => apply StepRTB.rc <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rb => apply StepRTB.rb <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | frT => apply StepRTB.frT <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | frC => apply StepRTB.frC <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | ck => apply StepRTB.ck <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | cAck => apply StepRTB.cAck <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | pk => apply StepRTB.pk <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | res => apply StepRTB.res <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | sp => apply StepRTB.sp <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | ex => apply StepRTB.ex <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | pkP => apply StepRTB.pkP <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | wk => apply StepRTB.wk <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | mg => apply StepRTB.mg <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | scP => apply StepRTB.scP <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | h1 => apply StepRTB.h1 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | h1c => apply StepRTB.h1c <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | fl => apply StepRTB.fl <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | tr => apply StepRTB.tr <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | trM => apply StepRTB.trM <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | trR => apply StepRTB.trR <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | trC => apply StepRTB.trC <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | trE => apply StepRTB.trE <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rS => apply StepRTB.rS <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rX => apply StepRTB.rX <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rB5 => apply StepRTB.rB5 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rQ5 => apply StepRTB.rQ5 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rA5 => apply StepRTB.rA5 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rE5 => apply StepRTB.rE5 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rA0 => apply StepRTB.rA0 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rB0 => apply StepRTB.rB0 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rQ0 => apply StepRTB.rQ0 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rE0 => apply StepRTB.rE0 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | ch => apply StepRTB.ch <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | h3 => apply StepRTB.h3 <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | h3c => apply StepRTB.h3c <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | cpy => apply StepRTB.cpy <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | ins => apply StepRTB.ins <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)
  | rd => apply StepRTB.rd <;> first | assumption | rfl | trivial | (intro _ _ h; nomatch h)

/-! ## The image -/

theorem St.ext' {x y : St}
    (h_ep : x.ep = y.ep)
    (h_cp : x.cp = y.cp)
    (h_live : x.live = y.live)
    (h_fld : x.fld = y.fld)
    (h_oid : x.oid = y.oid)
    (h_nid : x.nid = y.nid)
    (h_young : x.young = y.young)
    (h_mark : x.mark = y.mark)
    (h_q : x.q = y.q)
    (h_buf : x.buf = y.buf)
    (h_cnt : x.cnt = y.cnt)
    (h_ccnt : x.ccnt = y.ccnt)
    (h_ev : x.ev = y.ev)
    (h_rs : x.rs = y.rs)
    (h_cop : x.cop = y.cop)
    (h_seen : x.seen = y.seen)
    (h_parked : x.parked = y.parked)
    (h_cpu : x.cpu = y.cpu)
    (h_slot : x.slot = y.slot)
    (h_deep : x.deep = y.deep)
    (h_pc : x.pc = y.pc)
    (h_cseen : x.cseen = y.cseen)
    (h_cl : x.cl = y.cl)
    (h_rstage : x.rstage = y.rstage)
    (h_r0 : x.r0 = y.r0)
    (h_rc0 : x.rc0 = y.rc0)
    (h_rack : x.rack = y.rack)
    (h_rbuf : x.rbuf = y.rbuf)
    (h_sc : x.sc = y.sc)
    (h_sd : x.sd = y.sd)
    (h_cr : x.cr = y.cr)
    (h_sv : x.sv = y.sv)
    (h_ex : x.ex = y.ex) : x = y := by
  cases x; cases y; simp_all


section fill

variable {rg : Nat → Option RW} {u : Nat}

theorem fS_none {sl : Nat → Nat → Ref} (h : rg u = none) : fS rg sl u = sl u := by
  simp [fS, h]

theorem fP_none {pc : Nat → Bool → Pc} (h : rg u = none) : fP rg pc u = pc u := by
  simp [fP, h]

theorem fS_upd {sl : Nat → Nat → Ref} (h : rg u = none) (X : Nat → Ref) :
    fS rg (upd sl u X) = upd (fS rg sl) u X := by
  funext v; by_cases hv : v = u
  · subst hv; simp [fS, h]
  · simp only [fS, upd, hv, ite_false]

theorem fP_upd {pc : Nat → Bool → Pc} (h : rg u = none) (X : Bool → Pc) :
    fP rg (upd pc u X) = upd (fP rg pc) u X := by
  funext v; by_cases hv : v = u
  · subst hv; simp [fP, h]
  · simp only [fP, upd, hv, ite_false]

/-- A write to slot `i` of a thread whose open window's destination is not `i`. -/
theorem fS_upd2 {sl : Nat → Nat → Ref} {r : RW} (h : rg u = some r) {i : Nat} (hi : i ≠ r.j)
    (v : Ref) : fS rg (upd sl u (upd (sl u) i v)) = upd (fS rg sl) u (upd (fS rg sl u) i v) := by
  funext x y; by_cases hx : x = u
  · subst hx; simp only [fS, h, upd_same]; split
    · by_cases hy : y = i
      · subst hy; simp [upd, hi]
      · by_cases hy' : y = r.j <;> simp [upd, hy, hy'] <;> intro e <;> exact absurd e.symm hi
    · rfl
  · simp only [fS, upd, hx, ite_false]

@[simp] theorem fillM_slot (s : St) : (fillM rg s).slot = fS rg s.slot := rfl
@[simp] theorem fillM_pc (s : St) : (fillM rg s).pc = fP rg s.pc := rfl
@[simp] theorem fillM_ep (s : St) : (fillM rg s).ep = s.ep := rfl
@[simp] theorem fillM_cp (s : St) : (fillM rg s).cp = s.cp := rfl
@[simp] theorem fillM_live (s : St) : (fillM rg s).live = s.live := rfl
@[simp] theorem fillM_fld (s : St) : (fillM rg s).fld = s.fld := rfl
@[simp] theorem fillM_oid (s : St) : (fillM rg s).oid = s.oid := rfl
@[simp] theorem fillM_nid (s : St) : (fillM rg s).nid = s.nid := rfl
@[simp] theorem fillM_young (s : St) : (fillM rg s).young = s.young := rfl
@[simp] theorem fillM_mark (s : St) : (fillM rg s).mark = s.mark := rfl
@[simp] theorem fillM_q (s : St) : (fillM rg s).q = s.q := rfl
@[simp] theorem fillM_buf (s : St) : (fillM rg s).buf = s.buf := rfl
@[simp] theorem fillM_cnt (s : St) : (fillM rg s).cnt = s.cnt := rfl
@[simp] theorem fillM_ccnt (s : St) : (fillM rg s).ccnt = s.ccnt := rfl
@[simp] theorem fillM_ev (s : St) : (fillM rg s).ev = s.ev := rfl
@[simp] theorem fillM_rs (s : St) : (fillM rg s).rs = s.rs := rfl
@[simp] theorem fillM_cop (s : St) : (fillM rg s).cop = s.cop := rfl
@[simp] theorem fillM_seen (s : St) : (fillM rg s).seen = s.seen := rfl
@[simp] theorem fillM_parked (s : St) : (fillM rg s).parked = s.parked := rfl
@[simp] theorem fillM_cpu (s : St) : (fillM rg s).cpu = s.cpu := rfl
@[simp] theorem fillM_deep (s : St) : (fillM rg s).deep = s.deep := rfl
@[simp] theorem fillM_cseen (s : St) : (fillM rg s).cseen = s.cseen := rfl
@[simp] theorem fillM_cl (s : St) : (fillM rg s).cl = s.cl := rfl
@[simp] theorem fillM_rstage (s : St) : (fillM rg s).rstage = s.rstage := rfl
@[simp] theorem fillM_r0 (s : St) : (fillM rg s).r0 = s.r0 := rfl
@[simp] theorem fillM_rc0 (s : St) : (fillM rg s).rc0 = s.rc0 := rfl
@[simp] theorem fillM_rack (s : St) : (fillM rg s).rack = s.rack := rfl
@[simp] theorem fillM_rbuf (s : St) : (fillM rg s).rbuf = s.rbuf := rfl
@[simp] theorem fillM_sc (s : St) : (fillM rg s).sc = s.sc := rfl
@[simp] theorem fillM_sd (s : St) : (fillM rg s).sd = s.sd := rfl
@[simp] theorem fillM_cr (s : St) : (fillM rg s).cr = s.cr := rfl
@[simp] theorem fillM_sv (s : St) : (fillM rg s).sv = s.sv := rfl
@[simp] theorem fillM_ex (s : St) : (fillM rg s).ex = s.ex := rfl

@[simp] theorem fillM_fwdA (s : St) : (fillM rg s).fwdA = s.fwdA := rfl
@[simp] theorem fillM_healR (s : St) : (fillM rg s).healR = s.healR := rfl
@[simp] theorem fillM_pushSet (s : St) : pushSet (fillM rg s) = pushSet s := rfl
@[simp] theorem fillM_pinSet (s : St) : pinSet C (fillM rg s) = pinSet C s := rfl

theorem fillM_ctx {s : St} {h : Bool} (hu : rg u = none) :
    (fillM rg s).ctxOK C u h ↔ s.ctxOK C u h := by
  simp only [St.ctxOK, St.runs, fillM_pc, fP_none hu]; exact Iff.rfl

end fill

/-- The facts on each open window that the image needs: its context could take the load, its
destination is not beyond the frontier, and its verdict is the barrier's for the thread's
mask. -/
def RegOK (C : Cfg) (rg : Nat → Option RW) (s : St) : Prop :=
  ∀ t r, rg t = some r → s.ctxOK C t r.h ∧ ¬ s.deep t r.j ∧ r.b = r.w.good (s.seen t)

/-! ## L1: a base step under R-TB commutes with the image -/

theorem step_cast {s s1 s2 : St} {l l' : Lbl} (h : Step C D s l s1) (hl : l = l') (hs : s1 = s2) :
    Step C D s l' s2 := hl ▸ hs ▸ h

theorem fS_ne {rg : Nat → Option RW} {sl : Nat → Nat → Ref} {t : Nat} {r : RW}
    (h : rg t = some r) {i : Nat} (hi : i ≠ r.j) : fS rg sl t i = sl t i := by
  simp only [fS, h]; split
  · simp [upd, hi]
  · rfl

theorem RegOK.free {rg : Nat → Option RW} {s : St} (R : RegOK C rg s) {t : Nat}
    (hp : s.parked t) : rg t = none := by
  cases e : rg t with
  | none => rfl
  | some r => exact absurd hp (R t r e).1.1.2.1

theorem idle_img {rg : Nat → Option RW} {s : St} {c : Nat} (ow : OffWin rg s c)
    (H : ∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) :
    ∀ u, u < C.nt → (fillM rg s).cpu u = c →
      (fillM rg s).pc u false = .idle ∧ (fillM rg s).pc u true = .idle := by
  intro u hu hc
  cases e : rg u with
  | none => simp only [fillM_pc, fP_none e]; exact H u hu hc
  | some r => exact absurd hc.symm (ow u r e)

theorem fillM_ack {rg : Nat → Option RW} (s : St) (c : Nat) :
    ackSt C (fillM rg s) c = fillM rg (ackSt C s c) := by
  unfold ackSt
  split <;> split <;> first | rfl | (exfalso; simp_all)

theorem fillM_htb {rg : Nat → Option RW} (s : St) (R : Ref → Prop) (c : Nat) :
    healToBuf C (fillM rg s) R c = fillM rg (healToBuf C s R c) := rfl

theorem fillM_ck {rg : Nat → Option RW} {s : St} {u : Nat} (hu : rg u = none) (Dp : Nat → Prop) :
    ckSt C (fillM rg s) u Dp = fillM rg (ckSt C s u Dp) := by
  simp only [ckSt, fillM_ack, fillM_slot, fS_none hu, fillM_cpu, fillM_seen, fillM_ep, fillM_deep,
    fillM_htb]
  simp only [fillM, fS_upd hu]; rfl

macro "feq" : tactic => `(tactic| (
  (try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt, healToBuf, healToQ, trSt, scC, chSt, exSt,
    spSt, wkSt, pkPSt])
  first
  | rfl
  | (((repeat' split) <;> (first | rfl | (exfalso; simp_all))); done)
  | apply St.ext' <;>
  first
  | rfl
  | (simp_all [fS_upd, fS_none, fP_upd, fP_none]; done)
  | ((repeat' split) <;> simp_all [fS_upd, fS_none, fP_upd, fP_none])))

theorem comm {rg : Nat → Option RW} {s s' : St} {l : Lbl}
    (hst : StepRTB C D (Free rg) (OffWin rg) s l s') (R : RegOK C rg s) :
    Step C D (fillM rg s) l (fillM rg s') := by
  cases hst with
  | ld u h i f j a e o hu hc hi hj hs =>
    have hu : rg u = none := hu
    exact step_cast (Step.ld _ u h i f j a e o ((fillM_ctx hu).2 hc) hi hj
      (by simp [fS_none hu, hs])) rfl (by simp only [fillM_slot, fS_none hu]; feq)
  | sl u h a f j sr x e o hu hp =>
    have hu : rg u = none := hu
    exact step_cast (Step.sl _ u h a f j sr x e o (by simp [fP_none hu, hp])) rfl (by feq)
  | hl u h a f j sr v w hu hp =>
    have hu : rg u = none := hu
    exact step_cast (Step.hl _ u h a f j sr v w (by simp [fP_none hu, hp])) rfl (by feq)
  | st u h i f j a e o hu hc hi hj hs hf =>
    have hu : rg u = none := hu
    exact step_cast (Step.st _ u h i f j a e o ((fillM_ctx hu).2 hc) hi hj
      (by simp [fS_none hu, hs]) hf) rfl (by feq)
  | mv u h i j hu hc hi hj =>
    have hu : rg u = none := hu
    exact step_cast (Step.mv _ u h i j ((fillM_ctx hu).2 hc) hi hj) rfl (by feq)
  | nul u h j hu hc hj =>
    have hu : rg u = none := hu
    exact step_cast (Step.nul _ u h j ((fillM_ctx hu).2 hc) hj) rfl (by feq)
  | al u j b hu hc hj hb ht =>
    have hu : rg u = none := hu
    exact step_cast (Step.al _ u j b ((fillM_ctx hu).2 hc) hj hb ht) rfl (by feq)
  | rc u k j hu hc hj =>
    have hu : rg u = none := hu
    exact step_cast (Step.rc _ u k j ((fillM_ctx hu).2 hc) hj) rfl (by feq)
  | rb u k i j hu hc hi hj =>
    have hu : rg u = none := hu
    exact step_cast (Step.rb _ u k i j ((fillM_ctx hu).2 hc) hi hj)
      (by simp [fS_none hu]) (by feq)
  | frT u i hu hc hi =>
    have hu : rg u = none := hu
    exact step_cast (Step.frT _ u i ((fillM_ctx hu).2 hc) hi) (by simp [fS_none hu]) (by feq)
  | frC u i ht hd =>
    cases e : rg u with
    | none =>
      exact step_cast (Step.frC _ u i ht hd) (by simp [fS_none e]) (by feq)
    | some r =>
      have hi : i ≠ r.j := fun h => (R u r e).2.1 (h ▸ hd)
      have h2 := fS_upd2 (sl := s.slot) e hi
      have h3 : fS rg s.slot u i = s.slot u i := fS_ne e hi
      exact step_cast (Step.frC _ u i ht hd) (by simp [h3]) (by feq)
  | ck u Dp hu ow ht hp hc hp0 hp1 hse hd hidle =>
    have hu : rg u = none := hu
    exact step_cast (Step.ck _ u Dp ht hp hc (by simp [fP_none hu, hp0]) (by simp [fP_none hu, hp1])
      hse hd (idle_img ow hidle)) (by simp [fS_none hu]) (fillM_ck hu Dp)
  | cAck c hc hall => exact step_cast (Step.cAck _ c hc hall) rfl (fillM_ack s c)
  | pk u hu hc =>
    have hu : rg u = none := hu
    exact step_cast (Step.pk _ u ((fillM_ctx hu).2 hc)) rfl (by feq)
  | res u c Dp ow ht hp hsv hex hc hidle hd =>
    have hu : rg u = none := R.free hp
    refine step_cast (Step.res _ u c Dp ht hp hsv hex hc (idle_img ow hidle) hd)
      (by simp [fS_none hu]) ?_
    dsimp only
    split <;> split <;>
      first
      | exact fillM_ck (s := { s with parked := upd s.parked u False, cpu := upd s.cpu u c }) hu Dp
      | exact fillM_ack (s := { s with parked := upd s.parked u False, cpu := upd s.cpu u c }) c
      | (exfalso; simp_all)
  | sp u v c j A arg hu hc hv hpv hev hcn hj hav hA =>
    have hu : rg u = none := hu
    have hv' : rg v = none := R.free hpv
    exact step_cast (Step.sp _ u v c j A arg ((fillM_ctx hu).2 hc) hv hpv hev hcn hj hav hA) rfl
      (by feq)
  | ex u hu hc hd =>
    have hu : rg u = none := hu
    exact step_cast (Step.ex _ u ((fillM_ctx hu).2 hc) hd) rfl (by feq)
  | pkP u k e o hu hc hd hnf hs =>
    have hu : rg u = none := hu
    exact step_cast (Step.pkP _ u k e o ((fillM_ctx hu).2 hc) hd
      (fun i hi => by simp [fS_none hu, hnf i hi]) (by simp [fS_none hu, hs])) rfl (by feq)
  | wk v w k e o hw ht hp hsv hr hd hs =>
    have hw : rg w = none := hw
    have hv : rg v = none := R.free hp
    exact step_cast (Step.wk _ v w k e o ht hp hsv hr hd (by simp [fS_none hw, hs])) rfl (by feq)
  | mg u c hu ow hc hcn hse hidle =>
    have hu : rg u = none := hu
    exact step_cast (Step.mg _ u c ((fillM_ctx hu).2 hc) hcn hse (idle_img ow hidle)) rfl (by feq)
  | scP u ht hp hse hd =>
    have hu : rg u = none := R.free hp
    exact step_cast (Step.scP _ u ht hp hse hd) (by simp [fS_none hu]) (by feq)
  | rA5 u hu g0 g1 g2 g3 =>
    have hu : rg u = none := hu
    exact step_cast (Step.rA5 _ u g0 g1 g2 (by simpa [fP_none hu] using g3)) rfl (by feq)
  | rA0 u hu g0 g1 g2 g3 =>
    have hu : rg u = none := hu
    exact step_cast (Step.rA0 _ u g0 g1 g2 (by simpa [fP_none hu] using g3)) rfl (by feq)
  | h1 g0 g1 g2 =>
    exact step_cast (Step.h1 _ g0 g1 g2) rfl (by feq)
  | h1c g0 g1 =>
    exact step_cast (Step.h1c _ g0 g1) rfl (by feq)
  | fl c g0 =>
    exact step_cast (Step.fl _ c g0) rfl (by feq)
  | tr x g0 g1 g2 g3 =>
    exact step_cast (Step.tr _ x g0 g1 g2 g3) rfl (by feq)
  | trM x g0 g1 g2 g3 =>
    exact step_cast (Step.trM _ x g0 g1 g2 g3) rfl (by feq)
  | trR x f g0 g1 g2 g3 g4 =>
    exact step_cast (Step.trR _ x f g0 g1 g2 g3 g4) rfl (by feq)
  | trC x f v g0 g1 g2 =>
    exact step_cast (Step.trC _ x f v g0 g1 g2) rfl (by feq)
  | trE x g0 g1 g2 g3 =>
    exact step_cast (Step.trE _ x g0 g1 g2 g3) rfl (by feq)
  | rS g0 g1 =>
    exact step_cast (Step.rS _ g0 g1) rfl (by feq)
  | rX =>
    exact step_cast (Step.rX _) rfl (by feq)
  | rB5 c g0 g1 g2 g3 =>
    exact step_cast (Step.rB5 _ c g0 g1 g2 g3) rfl (by feq)
  | rQ5 g0 g1 g2 g3 g4 =>
    exact step_cast (Step.rQ5 _ g0 g1 g2 g3 g4) rfl (by feq)
  | rE5 g0 g1 g2 g3 g4 g5 =>
    exact step_cast (Step.rE5 _ g0 g1 g2 g3 g4 g5) rfl (by feq)
  | rB0 c g0 g1 g2 =>
    exact step_cast (Step.rB0 _ c g0 g1 g2) rfl (by feq)
  | rQ0 g0 g1 g2 g3 g4 g5 =>
    exact step_cast (Step.rQ0 _ g0 g1 g2 g3 g4 g5) rfl (by feq)
  | rE0 g0 g1 g2 g3 g4 =>
    exact step_cast (Step.rE0 _ g0 g1 g2 g3 g4) rfl (by feq)
  | ch E g0 g1 g2 =>
    exact step_cast (Step.ch _ E g0 g1 g2) rfl (by feq)
  | h3 g0 g1 =>
    exact step_cast (Step.h3 _ g0 g1) rfl (by feq)
  | h3c g0 g1 =>
    exact step_cast (Step.h3c _ g0 g1) rfl (by feq)
  | cpy x b g0 g1 g2 g3 g4 g5 g6 =>
    exact step_cast (Step.cpy _ x b g0 g1 g2 g3 g4 g5 g6) rfl (by feq)
  | ins x b g0 =>
    exact step_cast (Step.ins _ x b g0) rfl (by feq)
  | rd g0 g1 g2 =>
    exact step_cast (Step.rd _ g0 g1 g2) rfl (by feq)

/-! ## RegOK is preserved by base steps under R-TB -/

theorem RegOK.step {rg : Nat → Option RW} {s s' : St} {l : Lbl}
    (hst : StepRTB C D (Free rg) (OffWin rg) s l s') (R : RegOK C rg s) : RegOK C rg s' := by
  intro t r e
  have H := R t r e
  have hne : ∀ u, rg u = none → u ≠ t := fun u hu h => by subst h; simp_all
  have hne' : ∀ u, rg u = none → t ≠ u := fun u hu h => by subst h; simp_all
  have hpk : ∀ u, s.parked u → t ≠ u := fun u hu h => by subst h; exact H.1.1.2.1 hu
  have hpk' : ∀ u, s.parked u → u ≠ t := fun u hu h => hpk u hu h.symm
  have how : ∀ c, OffWin rg s c → s.cpu t ≠ c := fun c ow h => ow t r e h.symm
  simp only [St.ctxOK, St.runs] at H ⊢
  cases hst <;> (try have := how _ ‹OffWin rg s _›) <;> (try simp only [Free, OffWin] at *) <;>
    (try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt, healToBuf, healToQ, trSt, scC, chSt,
      exSt, spSt, wkSt, pkPSt]) <;>
    (repeat' split) <;>
    first
    | (simp_all [upd]; done)
    | (simp_all [upd] <;> (repeat' split) <;> simp_all [upd])

/-! ## The register system -/

/-- A successful `validate`: the barrier on the recorded value, with the mask of now. -/
def dlvR (s : St) (t : Nat) (r : RW) : St :=
  if r.w.good (s.seen t) = true then { s with slot := upd s.slot t (upd (s.slot t) r.j r.w) }
  else { s with pc := upd s.pc t (upd (s.pc t) r.h (.slow r.a r.f r.j r.sr r.w)) }

/-- A failed `validate`: the value is discarded. After a fast-path verdict the destination is
dead (GUARDS, compiler site: in no stack map until rewritten), modelled as null. -/
def failR (s : St) (t : Nat) (r : RW) : St :=
  if r.b then { s with slot := upd s.slot t (upd (s.slot t) r.j .null) } else s

variable (C D) in
/-- The register system. -/
inductive StepRG : SRG → Lbl → SRG → Prop
  /-- a base step, under rule R-TB -/
  | base (S : SRG) (l : Lbl) (s' : St) :
      StepRTB C D (Free S.rg) (OffWin S.rg) S.s l s' → StepRG S l ⟨s', S.rg⟩
  /-- the torn load of field `f` of the object of slot `i`: the cell's value goes into a
  register; the base state is unchanged -/
  | rl (S : SRG) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      S.rg t = none → S.s.ctxOK C t h → ¬ S.s.deep t i → ¬ S.s.deep t j →
      S.s.slot t i = .ptr a e o →
      StepRG S { mu := fun y => y = a }
        ⟨S.s, upd S.rg t (some ⟨h, a, f, j, S.s.slot t i, S.s.fld a f,
          (S.s.fld a f).good (S.s.seen t)⟩)⟩
  /-- `validate` succeeds -/
  | rv (S : SRG) (t : Nat) (r : RW) :
      S.rg t = some r → StepRG S {} ⟨dlvR S.s t r, upd S.rg t none⟩
  /-- `validate` fails -/
  | rx (S : SRG) (t : Nat) (r : RW) :
      S.rg t = some r → StepRG S {} ⟨failR S.s t r, upd S.rg t none⟩

variable (C D) in
/-- Reachable states of the register system. -/
inductive ReachRG : SRG → Prop
  | init : ReachRG ⟨init, fun _ => none⟩
  | step {S S' : SRG} {l : Lbl} : ReachRG S → StepRG C D S l S' → ReachRG S'

variable (C D) in
/-- Reachable states of the base model with the abandon step (a slow path in flight becomes
idle before its push). -/
inductive ReachAB : St → Prop
  | init : ReachAB init
  | step {s s' : St} {l : Lbl} : ReachAB s → Step C D s l s' → ReachAB s'
  | ab {s : St} (t : Nat) (h : Bool) (a f j : Nat) (sr v : Ref) :
      ReachAB s → s.pc t h = .slow a f j sr v → ReachAB (abSt s t h)

/-- Every state of the base model with the abandon step satisfies the base invariant. -/
theorem InvAB.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : ReachAB C D s) :
    Inv C s ∧ ScanInv C s ∧ TInv C s := by
  induction h with
  | init => exact ⟨Inv.ofInit, ScanInv.ofInit, fun _ h => h⟩
  | step _ hs ih =>
    obtain ⟨I, Sc, T⟩ := ih
    exact ⟨Inv.step hf4 hf5 I Sc T hs, ScanInv.step I.ep I.r Sc hs, TInv.step T hs⟩
  | ab t h a f j sr v _ _ ih =>
    obtain ⟨I, Sc, T⟩ := ih
    exact ⟨⟨I.ep.ab, I.r.ab⟩, Sc.ab, T⟩

/-! ## L2, L3: validate -/

section upd_rg

variable {rg : Nat → Option RW} {t : Nat}

theorem fS_updrg (o : Option RW) (sl : Nat → Nat → Ref) :
    fS (upd rg t o) sl = upd (fS rg sl) t (fS (fun _ => o) sl t) := by
  funext u; by_cases hu : u = t
  · subst hu; simp [fS]
  · simp [fS, upd, hu]

theorem fP_updrg (o : Option RW) (pc : Nat → Bool → Pc) :
    fP (upd rg t o) pc = upd (fP rg pc) t (fP (fun _ => o) pc t) := by
  funext u; by_cases hu : u = t
  · subst hu; simp [fP]
  · simp [fP, upd, hu]

theorem fS_some {r : RW} (h : rg t = some r) (sl : Nat → Nat → Ref) :
    fS rg sl t = if r.b then upd (sl t) r.j r.w else sl t := by simp [fS, h]

theorem fP_some {r : RW} (h : rg t = some r) (pc : Nat → Bool → Pc) :
    fP rg pc t = if r.b then pc t else upd (pc t) r.h (.slow r.a r.f r.j r.sr r.w) := by
  simp [fP, h]

end upd_rg

theorem fillM_empty (s : St) : fillM (fun _ => none) s = s := by
  apply St.ext' <;> first | rfl | (funext u; simp [fS, fP])

/-- L2: a successful `validate` delivers what the image holds already. -/
theorem fill_rv {rg : Nat → Option RW} {s : St} {t : Nat} {r : RW} (h : rg t = some r)
    (hb : r.b = r.w.good (s.seen t)) : fillM (upd rg t none) (dlvR s t r) = fillM rg s := by
  unfold dlvR; split <;> rename_i hg <;> apply St.ext' <;> (try rfl) <;>
    simp [fS_updrg, fP_updrg, fS_none, fP_none, upd] <;> funext u <;> by_cases hu : u = t <;>
    simp_all [fS, fP, upd]

/-- L3, slow verdict: a failed `validate` is the abandon step on the image. -/
theorem fill_rx_slow {rg : Nat → Option RW} {s : St} {t : Nat} {r : RW} (h : rg t = some r)
    (hb : r.b = false) (hp : s.pc t r.h = .idle) :
    fillM (upd rg t none) (failR s t r) = abSt (fillM rg s) t r.h := by
  simp only [failR, hb, Bool.false_eq_true, ite_false, abSt]
  apply St.ext' <;> (try rfl) <;> funext u k <;> by_cases hu : u = t <;> (try subst hu) <;>
    first | rfl | (simp_all [fS, fP, upd]; done) |
      (simp_all [fS, fP, upd] <;> (repeat' split) <;> simp_all)

/-- L3, fast verdict: a failed `validate` is the base step `nul` on the image. -/
theorem fill_rx_fast {rg : Nat → Option RW} {s : St} {t : Nat} {r : RW} (h : rg t = some r)
    (hb : r.b = true) : fillM (upd rg t none) (failR s t r) =
      { fillM rg s with slot := upd (fillM rg s).slot t (upd ((fillM rg s).slot t) r.j .null) } := by
  simp only [failR, hb, ite_true]
  apply St.ext' <;> (try rfl) <;> funext u k <;> by_cases hu : u = t <;> (try subst hu) <;>
    first | rfl | (simp_all [fS, fP, upd]; done) |
      (simp_all [fS, fP, upd] <;> (repeat' split) <;> simp_all)

/-- The torn load: the image is the base load on the image. -/
theorem fill_rl {rg : Nat → Option RW} {s : St} {t : Nat} (h0 : rg t = none) (h : Bool)
    (i f j a : Nat) :
    fillM (upd rg t (some ⟨h, a, f, j, s.slot t i, s.fld a f, (s.fld a f).good (s.seen t)⟩)) s =
      ldSt (fillM rg s) t h a f j ((fillM rg s).slot t i) := by
  unfold ldSt; dsimp only
  split <;> rename_i hg <;> apply St.ext' <;> (try rfl) <;>
    simp [fS_updrg, fP_updrg] <;> funext u <;> by_cases hu : u = t <;>
    simp_all [fS, fP, upd]

theorem RegOK.empty (s : St) : RegOK C (fun _ => none) s := fun _ _ h => nomatch h

/-! ## The image of every reachable register state is reachable -/

/-- **`ReachRG.img`**: the image of a reachable register state is reachable in the base model
with the abandon step, and its open windows satisfy `RegOK`. -/
theorem ReachRG.img {S : SRG} (hR : ReachRG C D S) : ReachAB C D S.img ∧ RegOK C S.rg S.s := by
  induction hR with
  | init => exact ⟨by simp only [SRG.img, fillM_empty]; exact .init, RegOK.empty _⟩
  | step _ hst ih =>
    obtain ⟨hA, R⟩ := ih
    unfold SRG.img at hA ⊢
    cases hst with
    | base l s' hs => exact ⟨.step hA (comm hs R), R.step hs⟩
    | rl t h i f j a e o h0 hc hi hj hs =>
      refine ⟨?_, ?_⟩
      · rw [fill_rl h0]
        exact .step hA (Step.ld _ t h i f j a e o ((fillM_ctx h0).2 hc) hi hj
          (by simp [fS_none h0, hs]))
      · intro u r e
        by_cases hu : u = t
        · subst hu; simp [upd] at e; subst e; exact ⟨hc, hj, rfl⟩
        · simp only [upd, hu, ite_false] at e; exact R u r e
    | rv t r e =>
      obtain ⟨hc, hj, hb⟩ := R t r e
      refine ⟨?_, ?_⟩
      · rw [fill_rv e hb]; exact hA
      · intro u r' e'
        by_cases hu : u = t
        · subst hu; simp [upd] at e'
        · simp only [upd, hu, ite_false] at e'
          obtain ⟨hc', hj', hb'⟩ := R u r' e'
          exact ⟨by unfold dlvR; split <;> simpa [St.ctxOK, St.runs, upd, hu] using hc',
            by unfold dlvR; split <;> exact hj', by unfold dlvR; split <;> exact hb'⟩
    | rx t r e =>
      obtain ⟨hc, hj, hb⟩ := R t r e
      refine ⟨?_, ?_⟩
      · cases hrb : r.b with
        | false =>
          rw [fill_rx_slow e hrb hc.2.1]
          exact .ab t r.h r.a r.f r.j r.sr r.w hA (by simp [fP_some e, hrb])
        | true =>
          rw [fill_rx_fast e hrb]
          exact .step hA (Step.nul _ t r.h r.j
            (by simpa [St.ctxOK, St.runs, fP_some e, hrb] using hc) hj)
      · intro u r' e'
        by_cases hu : u = t
        · subst hu; simp [upd] at e'
        · simp only [upd, hu, ite_false] at e'
          obtain ⟨hc', hj', hb'⟩ := R u r' e'
          unfold failR; split
          · exact ⟨by simpa [St.ctxOK, St.runs, upd, hu] using hc', hj', hb'⟩
          · exact ⟨hc', hj', hb'⟩

/-! ## The safety theorems over the register system -/

/-- The base invariant holds of the image of every reachable register state. -/
theorem InvRG.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S) :
    Inv C S.img ∧ ScanInv C S.img ∧ TInv C S.img :=
  InvAB.ofReach hf4 hf5 hR.img.1

/-- The base step on the images behind a step of the register system, unless it is a
`validate` (no access). -/
theorem StepRG.img {S S' : SRG} {l : Lbl} (R : RegOK C S.rg S.s) (h : StepRG C D S l S') :
    Step C D S.img l S'.img ∨ l = {} := by
  cases h with
  | base l s' hs => exact .inl (comm hs R)
  | rl t h i f j a e o h0 hc hi hj hs =>
    left; unfold SRG.img; dsimp only; rw [fill_rl h0]
    exact Step.ld _ t h i f j a e o ((fillM_ctx h0).2 hc) hi hj (by simp [fS_none h0, hs])
  | rv => exact .inr rfl
  | rx => exact .inr rfl

/-- **T1** for the register system: every object a step accesses is live, not moved, and pinned
if it is in the evacuation set during relocation. -/
theorem T1RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SRG} {l : Lbl} (hR : ReachRG C D S)
    (hst : StepRG C D S l S') {a : Nat} (ha : l.mu a) :
    S.s.live a ∧ ¬ S.s.moved a ∧
      ((S.s.cp = .copy ∨ S.s.cp = .done) → S.s.ev (C.reg a) → S.s.rs a = .pinned) := by
  obtain ⟨I, _, T⟩ := InvRG.ofReach hf4 hf5 hR
  rcases hst.img hR.img.2 with hs | rfl
  · exact T1_inv I T hs ha
  · exact ha.elim

/-- **T2** for the register system, over the image: the roots are the base roots with the real
destination of an open fast-path window (a model artifact: in the runtime the destination is
the register) replaced by the register's value, plus each open slow-path window. -/
theorem T2RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S) :
    (∀ x, Rch C S.img x → S.s.live x) ∧
    (postMark S.img → ∀ x, Rch C S.img x → S.s.mark x ∨ S.s.young (C.reg x)) ∧
    ((S.s.cp = .ended ∨ S.s.cp = .chosen) → ∀ x, Rch C S.img x → S.s.mark x) :=
  T2_inv (InvRG.ofReach hf4 hf5 hR).1

/-- **T3** for the register system, over the image (see `T2RG`). -/
theorem T3RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : S.s.runs C t) (hi : ¬ S.s.deep t i) (hj : ¬ S.s.deep t j)
    (h1 : S.img.slot t i = .ptr a1 e1 o1) (h2 : S.img.slot t j = .ptr a2 e2 o2) :
    S.s.oid a1 = o1 ∧ S.s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) :=
  T3_inv (InvRG.ofReach hf4 hf5 hR).1 hr hi hj h1 h2

/-- **T4** for the register system, over the image (see `T2RG`). -/
theorem T4RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcc : S.s.ccnt = S.s.rc0) :
    (∀ x, Rch C S.img x → S.s.mark x) ∧ noSlow S.img ∧ entMarked C S.img :=
  T4_inv (InvRG.ofReach hf4 hf5 hR).1 h2 hra hc hcc

/-- When marking can end, no open window holds a slow-path verdict. -/
theorem T4RG_fast (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    (h2 : S.s.rstage = 2) (hra : ∀ t, t < C.nt → S.s.rack t)
    (hc : ∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) (hcc : S.s.ccnt = S.s.rc0)
    {t : Nat} {r : RW} (e : S.rg t = some r) : r.b = true := by
  have hn := (T4RG hf4 hf5 hR h2 hra hc hcc).2.1
  cases hb : r.b with
  | true => rfl
  | false => exact absurd (by simp [SRG.img, fP_some e, hb]) (hn t r.h r.a r.f r.j r.sr r.w)

/-- **T5** for the register system: every object a step accesses, copies or heals is live. -/
theorem T5RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SRG} {l : Lbl} (hR : ReachRG C D S)
    (hst : StepRG C D S l S') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : S.s.live a := by
  obtain ⟨I, Sc, T⟩ := InvRG.ofReach hf4 hf5 hR
  rcases hst.img hR.img.2 with hs | rfl
  · exact T5_inv I Sc T hs ha
  · rcases ha with h | h | h <;> exact h.elim

/-- **TRG** (rule R-TB suffices): every pointer held in an open register names a live object
(after forwarding), whatever `validate` will observe. -/
theorem TRG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    {t : Nat} {r : RW} (e : S.rg t = some r) {x ex ox : Nat} (hw : r.w = .ptr x ex ox) :
    S.s.live (S.s.fwdA x) := by
  have hnt : t < C.nt := (hR.img.2 t r e).1.1.1
  have hroot : Root C S.img r.w := by
    cases hb : r.b with
    | true => exact .inl ⟨t, r.j, hnt, by simp [SRG.img, fS_some e, hb]⟩
    | false =>
      exact .inr (.inr (.inl ⟨t, r.h, r.a, r.f, r.j, r.sr, r.w, hnt,
        by simp [SRG.img, fP_some e, hb], .inr rfl⟩))
  exact (T2RG hf4 hf5 hR).1 _ (Rch.ofRoot hroot hw)

/-- Every state of the base model is a state of the register system (no window open). -/
theorem Reach.toRG {s : St} (h : Reach C D s) : ReachRG C D ⟨s, fun _ => none⟩ := by
  induction h with
  | init => exact .init
  | step _ hst ih => exact .step ih (.base _ _ _ hst.toW_free)

end

end Binman
