import Binman.Model

/-!
# Lendable device buffers, reclaimed by reachability

A second transition system whose heap part is the cycle model of `Binman/Model.lean`, unchanged.
Every step of it is either a step of the cycle model (under four frame conditions, below), or a
step built from one (creation is an allocation, lend and take-back are a kernel rebind), or a
step that leaves the heap part alone (a device write, a thread's access to buffer data, the
device-pool sweep). So every reachable heap part is reachable in the cycle model, and T1 to T6
carry over (`Binman/DevThm.lean`).

A device buffer is named by its record: an object of the heap part at an address of `X.dev`,
alone in its region (buffers are page-aligned), with no reference fields; its cells (`dat`) are
integers and live in device pages outside the heap part. The record is never moved: no
evacuation set contains its region.

* `dnew`: creation of a lendable buffer. An allocation of the record (coloured and marked as any
  allocation) and of its pages; the pages are zeroed; the record's
  last-activity stamp is the current cycle.
* `lend`: the thread exchanges its reference for an empty entry of the kernel's lend table and
  keeps a scalar token naming the entry. The lend table is a set of closure entries of the
  thread's CPU (`X.lt`): roots of the cycle model, healed when the CPU acknowledges a
  flip, and given the root treatment by the exchange itself.
* `take`: the thread presents a token for an entry of its CPU and gets the reference back.
  Enforced take-back: after it no device can write the buffer.
* `dwr`: a device writes a lent buffer, at any time.
* `dacc`: a thread reads or writes a cell of a buffer it holds a reference to.
* `dsw`: the device-pool sweep frees the pages of a record, after choose and before the next
  H1 (while the mark bits of the last marking are valid), only if the record is unmarked, not lent,
  and its last activity is older than the current cycle. `X.stamp = false` drops
  the last condition (`Binman/DevCex.lean` shows what goes wrong).

Frame conditions on the steps of the cycle model (obligations): they never make a device
address live (the ordinary allocator and the copier never hand out device addresses), never put
a device region in the evacuation set, never change a lend-table entry except by healing it in
place (only lend and take-back write the table), and never write a field of a record (device
cells hold integers only).
-/

namespace Binman

open Classical

noncomputable section

/-- Where the device buffers are. -/
structure DCfg (C : Cfg) where
  /-- addresses of device-buffer records -/
  dev : Nat → Prop
  /-- closure indices forming the kernel's lend table -/
  lt : Nat → Prop
  /-- a device buffer is alone in its region -/
  alone : ∀ a b, dev a → C.reg a = C.reg b → a = b
  /-- the sweep checks the last-activity stamp -/
  stamp : Bool

/-- The cycle an epoch belongs to: a marking epoch and the relocation epoch after it. -/
def cyc (e : Nat) : Nat := (e + 1) / 2

/-- After choose and before the next H1: the mark bits are those of the last marking. -/
def inS (cp : CP) : Prop := cp = .chosen ∨ cp = .h3wait ∨ cp = .copy ∨ cp = .done

/-- The state: the heap part and the device pool. -/
structure DSt where
  h : St
  dlive : Nat → Prop                  -- the record's pages are allocated
  lent : Nat → Option (Nat × Nat)     -- lent, at lend-table entry (CPU, index)
  last : Nat → Nat                    -- last cycle the record was created, lent or taken back
  dat : Nat → Nat → Nat               -- buffer cells
  tok : Nat → Nat → Option (Nat × Nat)  -- scalar token slots of each thread

variable (C : Cfg) (D : Design) (X : DCfg C)

/-- Frame conditions on a step of the cycle model. -/
structure Frame (h h' : St) : Prop where
  live : ∀ a, X.dev a → h'.live a → h.live a
  ev : ∀ a, X.dev a → ¬ h'.ev (C.reg a)
  cl : ∀ c k, X.lt k → h'.cl c k = h.cl c k ∨ h'.cl c k = h.healR (h.cl c k)
  fld : ∀ a, X.dev a → h'.fld a = h.fld a

/-- The kernel rebind with `j = i`: an exchange of slot `i` with closure entry `k` of the
thread's CPU, both given the root treatment. -/
def rbH (s : St) (t k i : Nat) : St :=
  let c := s.cpu t
  let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
  { s1 with
    cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
    slot := upd s.slot t (upd (s.slot t) i (s.healR (s.cl c k))) }

/-- The transition relation. -/
inductive DStep : DSt → Lbl → DSt → Prop
  | base (s : DSt) (l : Lbl) (h' : St) :
      Step C D s.h l h' → Frame C X s.h h' → DStep s l { s with h := h' }
  | dnew (s : DSt) (t j b : Nat) :
      s.h.ctxOK C t false → ¬ s.h.deep t j → s.h.avail C b → X.dev b → ¬ s.dlive b →
      (∀ u, C.tid u ≠ b) →
      DStep s {} { s with h := alSt C D s.h t j b, dlive := upd s.dlive b True,
                          lent := upd s.lent b none, last := upd s.last b (cyc s.h.ep),
                          dat := upd s.dat b (fun _ => 0) }
  | lend (s : DSt) (t k i n a e o : Nat) :
      s.h.ctxOK C t false → ¬ s.h.deep t i → X.lt k → s.h.slot t i = .ptr a e o → X.dev a →
      s.h.cl (s.h.cpu t) k = .null → s.lent a = none →
      DStep s { hd := addrs (fun r => r = s.h.slot t i ∨ r = s.h.cl (s.h.cpu t) k) }
        { s with h := rbH C s.h t k i, lent := upd s.lent a (some (s.h.cpu t, k)),
                 last := upd s.last a (cyc s.h.ep),
                 tok := upd s.tok t (upd (s.tok t) n (some (s.h.cpu t, k))) }
  | take (s : DSt) (t k i n a e o : Nat) :
      s.h.ctxOK C t false → ¬ s.h.deep t i → X.lt k → s.h.slot t i = .null →
      s.tok t n = some (s.h.cpu t, k) → s.h.cl (s.h.cpu t) k = .ptr a e o →
      DStep s { hd := addrs (fun r => r = s.h.slot t i ∨ r = s.h.cl (s.h.cpu t) k) }
        { s with h := rbH C s.h t k i, lent := upd s.lent a none,
                 last := upd s.last a (cyc s.h.ep),
                 tok := upd s.tok t (upd (s.tok t) n none) }
  | dwr (s : DSt) (a f v : Nat) :
      s.lent a ≠ none →
      DStep s {} { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | dacc (s : DSt) (t : Nat) (h : Bool) (i f v a e o : Nat) :
      s.h.ctxOK C t h → ¬ s.h.deep t i → s.h.slot t i = .ptr a e o → X.dev a →
      DStep s { mu := fun y => y = a } { s with dat := upd s.dat a (upd (s.dat a) f v) }
  | dsw (s : DSt) (a : Nat) :
      inS s.h.cp → X.dev a → s.dlive a → ¬ s.h.mark a → s.lent a = none →
      (X.stamp = true → s.last a < cyc s.h.ep) →
      DStep s {} { s with dlive := upd s.dlive a False }

/-- The initial state: the cycle model's, and an empty pool. -/
def dinit : DSt where
  h := init
  dlive := fun _ => False
  lent := fun _ => none
  last := fun _ => 0
  dat := fun _ _ => 0
  tok := fun _ _ => none

/-- Reachable states. -/
inductive DReach : DSt → Prop
  | init : DReach dinit
  | step {s s' : DSt} {l : Lbl} : DReach s → DStep C D X s l s' → DReach s'

/-- A buffer named by a token some thread holds (through the lend-table entry it names). -/
def TokRch (s : DSt) (a : Nat) : Prop :=
  ∃ t n c k e o, t < C.nt ∧ s.tok t n = some (c, k) ∧ c < C.nc ∧ s.h.cl c k = .ptr a e o

end

end Binman
