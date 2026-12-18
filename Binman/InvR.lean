import Binman.Reach
import Binman.InvEp

/-! # Invariant group 2: references, marking, the round, liveness, identity

Designs with fixes F4 and F5 (and F6, built in), variant (a).
-/

namespace Binman

open Classical

variable {C : Cfg}

/-- The ghost epoch of a reference is at most `k`. -/
def EpLe (k : Nat) : Ref → Prop
  | .null => True
  | .ptr _ e _ => e ≤ k

/-- The ghost epoch of a reference is at least `k`. -/
def EpGe (k : Nat) : Ref → Prop
  | .null => True
  | .ptr _ e _ => k ≤ e

/-- An address is the old copy of a moved object. -/
def St.moved (s : St) (a : Nat) : Prop := ∃ b, s.rs a = .moved b

/-- Marked, queued, or buffered. -/
def shaded (C : Cfg) (s : St) (a : Nat) : Prop := s.mark a ∨ Entry C s a

/-- The lowest epoch a reference in a live place may carry: two back in a marking epoch (the
other mark colour), one back in a relocation epoch. -/
def lowW (e : Nat) : Nat := if isMark e then e - 2 else e - 1

/-- The window: no live reference can carry the good colour of an older epoch. -/
def Win (s : St) (r : Ref) : Prop := EpLe s.ep r ∧ EpGe (lowW s.ep) r

/-- What is known about the target `a` of a reference of epoch `e`, wherever it is. -/
def TgtOK (C : Cfg) (s : St) (a e : Nat) : Prop :=
  (e = s.ep → s.live a ∧ ¬ s.moved a ∧ (isMark s.ep → shaded C s a) ∧
      (¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .pinned)) ∧
  (e + 1 = s.ep → (s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .h3wait) → s.live a ∧ ¬ s.moved a)

def RefOK (C : Cfg) (s : St) : Ref → Prop
  | .null => True
  | .ptr a e _ => TgtOK C s a e

/-- `P` holds of every reference anywhere in the state (garbage included). -/
def AllRefs (s : St) (P : Ref → Prop) : Prop :=
  (∀ x f, P (s.fld x f)) ∧ (∀ t i, P (s.slot t i)) ∧ (∀ c k, P (s.cl c k)) ∧
  (∀ t h a f j sr v, s.pc t h = .slow a f j sr v → P sr ∧ P v) ∧
  (∀ t h a f j sr v w, s.pc t h = .heal a f j sr v w → P sr ∧ P w)

/-- The round saw a push since its start. -/
def dirty (C : Cfg) (s : St) : Prop := (∃ c, c < C.nc ∧ s.cnt c ≠ s.r0 c) ∨ s.ccnt ≠ s.rc0

/-- No context is between a load and its push. -/
def noSlow (s : St) : Prop := ∀ t h a f j sr v, s.pc t h ≠ .slow a f j sr v

/-- Every grey entry is marked. -/
def entMarked (C : Cfg) (s : St) : Prop := ∀ x, Entry C s x → s.mark x

/-- Marking has ended (until H1 of the next cycle). -/
def postMark (s : St) : Prop :=
  s.cp = .ended ∨ s.cp = .chosen ∨ s.cp = .h3wait ∨ s.cp = .copy ∨ s.cp = .done

/-- Invariant group 2. -/
structure RInv (C : Cfg) (s : St) : Prop where
  /-- no reference carries a future epoch -/
  le : AllRefs s (EpLe s.ep)
  /-- facts about the targets of current and previous-epoch references, anywhere -/
  ok : AllRefs s (RefOK C s)
  /-- the window, in live places -/
  win : ∀ r, LRef C s r → Win s r
  /-- a context holds references at least as new as its mask (its CPU's, for closures) -/
  fslot : ∀ t i, ¬ s.deep t i → EpGe (s.seen t) (s.slot t i)
  fcl : ∀ c k, EpGe (s.cseen c) (s.cl c k)
  fslow : ∀ t h a f j sr v, s.pc t h = .slow a f j sr v → EpGe (s.seen t) sr
  fheal : ∀ t h a f j sr v w, s.pc t h = .heal a f j sr v w →
    EpGe (s.seen t) sr ∧ EpGe (s.seen t) w
  /-- a load in flight remembers the slot reference it read the object through -/
  psrc : (∀ t h a f j sr v, s.pc t h = .slow a f j sr v → ∃ e o, sr = .ptr a e o) ∧
    (∀ t h a f j sr v w, s.pc t h = .heal a f j sr v w → ∃ e o, sr = .ptr a e o)
  /-- black objects hold only current references -/
  black : isMark s.ep → ∀ x, Rch C s x → s.mark x → ∀ f, EpGe s.ep (s.fld x f)
  /-- nothing is black before H1 completes (fix F4) -/
  nomark : s.cp = .h1wait → ∀ x, ¬ s.mark x
  /-- forwarding entries -/
  rsun : ∀ a, ¬ s.ev (C.reg a) → s.rs a = .untouched
  mvd : ∀ a b, s.rs a = .moved b → s.live a ∧ s.live b ∧ ¬ s.ev (C.reg b) ∧ s.oid b = s.oid a
  /-- collector copies not yet installed -/
  cop : ∀ x b, s.cop x = some b → s.cp = .copy ∧ s.ev (C.reg x) ∧ s.live x ∧ s.live b ∧
    ¬ s.ev (C.reg b) ∧ s.oid b = s.oid x ∧ s.mark b ∧ b ≠ x ∧
    (s.rs x = .untouched → s.fld b = s.fld x) ∧ (∀ y, s.cop y = some b → y = x) ∧
    (∀ y c, s.cop y = some c → c ≠ x) ∧
    AllRefs s (fun r => ∀ e o, r = .ptr b e o → e ≠ s.ep) ∧
    (∀ r, LRef C s r → ∀ e o, r ≠ .ptr b e o) ∧ ¬ Rch C s b
  /-- a copy target is no forwarding destination yet -/
  copmv : ∀ x b, s.cop x = some b → ∀ a, s.rs a ≠ .moved b
  /-- a marked address holds an object, except discarded copies (outside the evacuation set,
  after marking) -/
  markL : ∀ a, s.mark a → s.live a ∨ (¬ isMark s.ep ∧ ¬ s.ev (C.reg a))
  /-- nothing is grey outside marking (the queue and buffers are discarded at H3, fix F6) -/
  noent : ¬ isMark s.ep → ∀ x, ¬ Entry C s x
  /-- the final round (fix F5) -/
  r1 : s.rstage = 1 → (∀ t, ¬ s.rack t) ∧
    (∀ c, s.rbuf c → (∀ x, ¬ s.buf c x) ∨ s.cnt c ≠ s.r0 c)
  rmono : s.rstage ≠ 0 → (∀ c, s.r0 c ≤ s.cnt c) ∧ s.rc0 ≤ s.ccnt
  r2 : s.rstage = 2 → dirty C s ∨
    (entMarked C s ∧ ∀ t h a f j sr v, s.pc t h = .slow a f j sr v → ¬ s.rack t)
  /-- after marking -/
  fin : (s.cp = .ended ∨ s.cp = .chosen) → entMarked C s ∧ noSlow s
  post : postMark s → ∀ x, Rch C s x → s.mark x ∨ s.young (C.reg x)
  /-- liveness -/
  live : ∀ x, Rch C s x → s.live x
  entnm : ∀ x, Entry C s x → ¬ s.moved x
  /-- identity -/
  oidlt : ∀ a, s.live a → s.oid a < s.nid
  oidref : ∀ r, LRef C s r → ∀ a e o, r = .ptr a e o → s.oid (s.fwdA a) = o
  oidinj : ∀ a b, Rch C s a → Rch C s b → s.oid a = s.oid b → a = b

/-- The whole invariant. -/
structure Inv (C : Cfg) (s : St) : Prop where
  ep : EpInv C s
  r : RInv C s

end Binman
