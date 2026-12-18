import Binman.DPStep
import Binman.PinSrc

/-!
# Variant (d+): racing copies, no claim bit; copy at resume; the pin bound

Relocation. In the copy phase (`cp = copy`, after the H3 handshake):

* **Copiers.** A thread in the slow path of a load that returned `x`, or a worker (the collector,
  or the kernel on behalf of a resuming thread), may copy an untouched, marked object `x` of the
  evacuation set into a fresh buffer `b` of its own. Several copiers may copy the same object at
  once; nothing is claimed. The copy reads the fields of `x` (`pend.sn`).
* **Install.** A compare-and-swap on the header of `x`: untouched to moved-to-`b`. If the header
  is no longer untouched (another copier installed first, or a handler pinned), the copy is
  discarded. The collector uses the same two steps (the base `cpy`/`ins` are not steps of (d+)).
* **No pins after `cp = copy` except by handlers.** Every base step taken in the copy phase pins
  only through the slow path of a handler (handlers cannot allocate, so cannot copy). A thread's
  load, a resume, a rebind, a frontier heal, a scan of a parked thread or a wake-up must find
  every object it would pin already moved: the actor (or a worker for it) copies first. This is
  the guard `noPin`; `copy_enabled` shows that a copier can always do that, given a free buffer.

`ReachP.sim` proves that every reachable state of (d+) is (after dropping the pending copies) a
reachable state of the base model, so T1 to T6 carry over (`T1p` to `T6p`). The key fact is
`frozen`: no step writes an untouched object of the evacuation set in the copy phase, so every
racer's copy equals the object, and a store between two copies cannot happen.
-/

namespace Binman

open Classical

noncomputable section

/-- Copier identities: a thread, or a worker. -/
abbrev Cid := Sum Nat Nat

/-- A copy in flight: the object, the copier's buffer, the fields read. -/
structure Pend where
  x : Nat
  b : Nat
  sn : Nat → Ref

/-- A state of (d+): a base state and the copies in flight. -/
structure SP where
  s : St
  pd : Cid → Option Pend

variable (C : Cfg) (D : Design)

/-- `b` is the buffer of a copy in flight. -/
def SP.rsv (S : SP) (b : Nat) : Prop := ∃ k p, S.pd k = some p ∧ p.b = b

/-- A fresh buffer: free memory outside the evacuation set, no thread object, not another
copier's buffer. -/
def SP.fresh (S : SP) (b : Nat) : Prop := S.s.avail C b ∧ (∀ u, C.tid u ≠ b) ∧ ¬ S.rsv b

/-- A successful install: the copy becomes the object (the collector's copy and install of the
base model, in one step). -/
def insP (s : St) (x b : Nat) (sn : Nat → Ref) : St :=
  { s with live := upd s.live b True, fld := upd s.fld b sn, oid := upd s.oid b (s.oid x),
           mark := upd s.mark b True, rs := upd s.rs x (.moved b) }

/-- The guard on base steps in the copy phase: the only step that may pin is the slow path of a
handler (which cannot allocate, so cannot copy). -/
def noPin (s s' : St) : Prop :=
  s.cp = .copy → ∀ a, s.rs a = .untouched → s'.rs a = .pinned →
    ∃ t a' f j sr e o, s.pc t true = .slow a' f j sr (.ptr a e o) ∧
      s' = slSt C s t true a' f j sr a e o

/-- The steps of (d+). -/
inductive StepP : SP → Lbl → SP → Prop
  /-- a base step other than the collector's `cpy`/`ins` (they are the only ones that change
  `cop`); it does not hand out a copier's buffer, does not move a thread that is copying, ends
  the copy phase only when no worker is copying, and pins in the copy phase only by a
  handler's load -/
  | base {S : SP} {l : Lbl} {s' : St} :
      Step C D S.s l s' → s'.cop = S.s.cop →
      (∀ k p, S.pd k = some p → ¬ s'.live p.b) →
      (∀ t p, S.pd (.inl t) = some p → s'.pc t false = S.s.pc t false) →
      (S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, S.pd (.inr w) = none) →
      noPin C S.s s' →
      StepP S l ⟨s', S.pd⟩
  /-- a thread copies the object its load returned -/
  | tcp (S : SP) (t a f j : Nat) (sr : Ref) (x e o b : Nat) :
      S.s.pc t false = .slow a f j sr (.ptr x e o) → S.pd (.inl t) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.fresh C b →
      StepP S { mu := fun y => y = x, hd := fun y => y = x }
        ⟨S.s, upd S.pd (.inl t) (some ⟨x, b, S.s.fld x⟩)⟩
  /-- a worker copies -/
  | wcp (S : SP) (w x b : Nat) :
      S.pd (.inr w) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.fresh C b →
      StepP S { co := fun y => y = x, hd := fun y => y = x }
        ⟨S.s, upd S.pd (.inr w) (some ⟨x, b, S.s.fld x⟩)⟩
  /-- the install compare-and-swap: wins if the header is untouched, else the copy is
  discarded -/
  | ins (S : SP) (k : Cid) (p : Pend) :
      S.pd k = some p →
      StepP S { hd := fun y => y = p.x }
        (if S.s.rs p.x = .untouched then ⟨insP S.s p.x p.b p.sn, upd S.pd k none⟩
         else ⟨S.s, upd S.pd k none⟩)

/-- Reachable states of (d+). -/
inductive ReachP : SP → Prop
  | init : ReachP ⟨init, fun _ => none⟩
  | step {S S' : SP} {l : Lbl} : ReachP S → StepP C D S l S' → ReachP S'

/-- The invariant of the copies in flight. -/
structure JP (S : SP) : Prop where
  cop0 : ∀ x, S.s.cop x = none
  bfree : ∀ k p, S.pd k = some p → ¬ S.s.live p.b ∧ ¬ S.s.ev (C.reg p.b) ∧ ∀ u, C.tid u ≠ p.b
  buniq : ∀ k p k' p', S.pd k = some p → S.pd k' = some p' → p'.b = p.b → k' = k
  xlive : ∀ k p, S.pd k = some p → S.s.live p.x
  xun : ∀ k p, S.pd k = some p → S.s.rs p.x = .untouched →
    S.s.cp = .copy ∧ S.s.ev (C.reg p.x) ∧ S.s.mark p.x ∧ p.sn = S.s.fld p.x
  phase : ∀ k p, S.pd k = some p → S.s.cp ≠ .ended ∧ S.s.cp ≠ .chosen ∧ S.s.cp ≠ .h3wait
  thr : ∀ t p, S.pd (.inl t) = some p →
    (∃ a f j sr e o, S.s.pc t false = .slow a f j sr (.ptr p.x e o)) ∧
    (S.s.rstage = 2 → ¬ S.s.rack t)
  wrk : ∀ w p, S.pd (.inr w) = some p → S.s.cp = .copy

end

end Binman
