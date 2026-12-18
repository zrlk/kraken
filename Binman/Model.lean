import Binman.Basic

/-!
# The binman cycle as a transition system

Abstract level: one object per address, unboundedly many fields per object, a fixed map from
addresses to regions (the unit of release). Threads and CPUs are finite (`Cfg.nt`, `Cfg.nc`).
Each thread has root slots (registers and frames); a slot may be *deep* (beyond the stack
frontier, not yet healed in the current phase). A handler is a second context of the thread
it interrupts (it reads that thread's mask); it cannot allocate.

`Design` selects the rules under test:
* `f4`: objects allocated before H1 is complete are logged grey (fix F4). `false` = as written.
* `f5`: the final H2 round observes emptiness before the safe-point wave (fix F5).
  `false` = as written (wave, then emptiness).
* `vd`: variant (d) (a thread may copy). Not used yet.
* `fs`: the collector scans an object one field at a time, concurrently with the mutators
  (`trM`, `trR`, `trC`, `trE`). `false` = the whole object in one step (`tr`).

Forwarding lives in the old object's header: every forwarding lookup and every pin is a read or a
compare-and-swap of the old copy, so an evacuated region is not released early; it is freed
at the next choose, after the next mark has healed every reference to it. Step labels record
these header accesses.

Always on (fix F6): the queue and every mark buffer are discarded at H3. Their entries are
all marked by then, and no push can happen after H3 starts; without it, entries pushed after
marking ended (root heals) would be traced in the next cycle at an address that may have
moved and been released.
-/

namespace Binman

open Classical

noncomputable section

/-- Fixed configuration: number of threads, number of CPUs, region of each address. -/
structure Cfg where
  nt : Nat
  nc : Nat
  reg : Nat → Nat
  /-- every object has fields `0 … nf - 1`; the others are always null -/
  nf : Nat
  /-- the address of the object of thread descriptor `u` (its slot in the thread space) -/
  tid : Nat → Nat

/-- Design switches; see the module doc. -/
structure Design where
  f4 : Bool
  f5 : Bool
  vd : Bool := false
  fs : Bool := false

/-- Step labels: the objects whose data a mutator (`mu`) or the collector (`co`) reads or writes,
and the objects whose header is read or compare-and-swapped (`hd`: forwarding lookups, pins,
the install of a copy). -/
structure Lbl where
  mu : Nat → Prop := fun _ => False
  co : Nat → Prop := fun _ => False
  hd : Nat → Prop := fun _ => False

/-- The global state. -/
structure St where
  ep : Nat                    -- mask epoch (global phase)
  cp : CP                     -- collector progress in this epoch
  live : Nat → Prop           -- address holds an object (memory not reclaimed)
  fld : Nat → Nat → Ref       -- fields
  oid : Nat → Nat             -- ghost: identity of the object at an address
  nid : Nat                   -- ghost: next fresh identity
  young : Nat → Prop          -- region allocated into during this cycle (wholly live)
  mark : Nat → Prop            -- mark bits
  q : Nat → Prop              -- collector queue
  buf : Nat → Nat → Prop      -- per-CPU mark buffer
  cnt : Nat → Nat             -- per-CPU push counter
  ccnt : Nat                  -- the collector's push counter
  ev : Nat → Prop             -- region in the evacuation set (current or last)
  rs : Nat → RS               -- relocation state (the forwarding entry)
  cop : Nat → Option Nat      -- collector copy of `x` made, not yet installed
  seen : Nat → Nat            -- thread's mask epoch
  parked : Nat → Prop
  cpu : Nat → Nat             -- the CPU a thread is on
  slot : Nat → Nat → Ref      -- thread root slots
  deep : Nat → Nat → Prop     -- slot beyond the frontier
  pc : Nat → Bool → Pc        -- per thread: thread context (`false`), handler (`true`)
  cseen : Nat → Nat           -- CPU's acknowledged epoch
  cl : Nat → Nat → Ref        -- CPU line-slot closures (handler roots)
  rstage : Nat                -- final-round stage (0 = no round)
  r0 : Nat → Nat              -- counters read at the round's start
  rc0 : Nat
  rack : Nat → Prop           -- thread passed a safe point in the round's wave
  rbuf : Nat → Prop           -- CPU's buffer observed (F5) / acknowledged (as written)
  sc : Option Nat             -- the object under a field-by-field scan
  sd : Nat → Prop             -- its fields already scanned
  cr : Option (Nat × Ref)     -- the collector's field read awaiting its heal (field, value)
  sv : Nat → Prop             -- parked in `park`: the thread's stack is saved in its object
  ex : Nat → Prop             -- the descriptor's thread has exited

/-- Forwarding through a relocation-state map. -/
def fwdR (rs : Nat → RS) (a : Nat) : Nat :=
  match rs a with
  | .moved b => b
  | _ => a

variable (C : Cfg) (D : Design)

namespace St

/-- Forwarding: the address an address denotes now. -/
def fwdA (s : St) (a : Nat) : Nat := fwdR s.rs a

/-- Heal a reference to the current good colour, forwarding it. -/
def healR (s : St) : Ref → Ref
  | .null => .null
  | .ptr a _ o => .ptr (s.fwdA a) s.ep o

/-- A thread can execute mutator code. A thread whose mask is older than its CPU's
must first be flipped (it is flipped before dispatch). -/
def runs (s : St) (t : Nat) : Prop :=
  t < C.nt ∧ ¬ s.parked t ∧ s.cpu t < C.nc ∧ s.seen t = s.cseen (s.cpu t)

/-- A context may start a new operation. A thread context cannot run under its own handler. -/
def ctxOK (s : St) (t : Nat) (h : Bool) : Prop :=
  s.runs C t ∧ s.pc t h = .idle ∧ (h = false → s.pc t true = .idle)

/-- An address available for allocation or as a copy destination. -/
def avail (s : St) (b : Nat) : Prop :=
  ¬ s.live b ∧ ¬ s.ev (C.reg b)

/-- Handshake complete for the current epoch. -/
def hsDone (s : St) : Prop :=
  (∀ t, t < C.nt → ¬ s.parked t → s.seen t = s.ep) ∧ (∀ c, c < C.nc → s.cseen c = s.ep)

end St

/-- The addresses of the references in `R` (each heal reads the header of each: the forwarding
lookup, or the pin compare-and-swap). -/
def addrs (R : Ref → Prop) : Nat → Prop := fun a => ∃ e o, R (.ptr a e o)

/-- Objects pinned by healing the root references `R` (relocation epochs only). -/
def pinSet (s : St) (R : Ref → Prop) (a : Nat) : Prop :=
  ¬ isMark s.ep ∧ s.ev (C.reg a) ∧ s.rs a = .untouched ∧ ∃ e o, R (.ptr a e o)

/-- Addresses pushed by healing the root references `R` (marking epochs only). -/
def pushSet (s : St) (R : Ref → Prop) (x : Nat) : Prop :=
  isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ x = s.fwdA a

/-- Root heal of `R`: pins (relocation) and pushes to CPU `c` (marking). Only a reference
that is not good (hence not null) is pushed, and only such a push counts: a root treatment
that finds every reference good or null leaves the buffer and the counter alone. -/
def healToBuf (s : St) (R : Ref → Prop) (c : Nat) : St :=
  { s with
    rs := fun a => if pinSet C s R a then .pinned else s.rs a
    buf := if isMark s.ep then
             upd s.buf c (fun x => s.buf c x ∨ pushSet s (fun r => R r ∧ r.good s.ep = false) x)
           else s.buf
    cnt := if isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false then
             upd s.cnt c (s.cnt c + 1) else s.cnt }

/-- Root heal of `R` by the collector: pins and pushes to the queue (the same rule). -/
def healToQ (s : St) (R : Ref → Prop) : St :=
  { s with
    rs := fun a => if pinSet C s R a then .pinned else s.rs a
    q := fun x => s.q x ∨ pushSet s (fun r => R r ∧ r.good s.ep = false) x
    ccnt := if isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false then
              s.ccnt + 1 else s.ccnt }

/-- CPU acknowledgement: heal its closures, adopt the epoch. -/
def ackSt (s : St) (c : Nat) : St :=
  if s.cseen c < s.ep then
    let s1 := healToBuf C s (fun r => ∃ k, s.cl c k = r) c
    { s1 with
      cseen := upd s.cseen c s.ep
      cl := upd s.cl c (fun k => s.healR (s.cl c k)) }
  else s

/-- Checkpoint of thread `t` (its CPU acknowledges first, interrupts off): slots outside `Dp`
are healed, slots in `Dp` stay unhealed beyond the frontier. -/
def ckSt (s : St) (t : Nat) (Dp : Nat → Prop) : St :=
  let s1 := ackSt C s (s.cpu t)
  let s2 := healToBuf C s1 (fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) (s.cpu t)
  { s2 with
    slot := upd s.slot t (fun i => if Dp i then s.slot t i else s.healR (s.slot t i))
    deep := upd s.deep t Dp
    seen := upd s.seen t s.ep }

/-- The load: read the field, test the colour against the context's (= its thread's) mask. -/
def ldSt (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) : St :=
  let v := s.fld a f
  if v.good (s.seen t) = true then { s with slot := upd s.slot t (upd (s.slot t) j v) }
  else { s with pc := upd s.pc t (upd (s.pc t) h (.slow a f j sr v)) }

/-- The slow path, variant (a). It reads the GLOBAL phase, never the mask. Marking: push the
forwarded address. Relocation: pin an untouched object of the evacuation set. -/
def slSt (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) : St :=
  let c := s.cpu t
  let w := Ref.ptr (s.fwdA x) s.ep o
  { s with
    rs := if ¬ isMark s.ep ∧ s.ev (C.reg x) ∧ s.rs x = .untouched then upd s.rs x .pinned
          else s.rs
    buf := if isMark s.ep then upd s.buf c (upd (s.buf c) (s.fwdA x) True) else s.buf
    cnt := if isMark s.ep then upd s.cnt c (s.cnt c + 1) else s.cnt
    pc := upd s.pc t (upd (s.pc t) h (.heal a f j sr (.ptr x e o) w)) }

/-- Heal compare-and-swap (replaces only the value read) and delivery. -/
def hlSt (s : St) (t : Nat) (h : Bool) (a f j : Nat) (v w : Ref) : St :=
  { s with
    fld := if s.fld a f = v then upd s.fld a (upd (s.fld a) f w) else s.fld
    slot := upd s.slot t (upd (s.slot t) j w)
    pc := upd s.pc t (upd (s.pc t) h .idle) }

/-- Allocation by thread `t` at address `b`: coloured with the CPU's epoch (equal to the
thread's, since it runs). Marking: before H1 is complete and with F4, logged grey;
otherwise black (fresh objects are live and never traced). -/
def exSt (s : St) (t : Nat) : St :=
  { s with
    parked := upd s.parked t True
    ex := upd s.ex t True
    sv := upd s.sv t False
    slot := upd s.slot t (fun _ => .null) }

def alSt (s : St) (t j b : Nat) : St :=
  let c := s.cpu t
  let grey : Prop := isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait
  { s with
    live := upd s.live b True
    fld := upd s.fld b (fun _ => .null)
    oid := upd s.oid b s.nid
    nid := s.nid + 1
    young := upd s.young (C.reg b) True
    slot := upd s.slot t (upd (s.slot t) j (.ptr b (s.cseen c) s.nid))
    mark := if isMark s.ep ∧ ¬ grey then upd s.mark b True else s.mark
    buf := if grey then upd s.buf c (upd (s.buf c) b True) else s.buf
    cnt := if grey then upd s.cnt c (s.cnt c + 1) else s.cnt }

/-- Trace one queued object: if unmarked, mark it, push and heal its fields that are not good. -/
def trSt (s : St) (x : Nat) : St :=
  let bad : Nat → Prop := fun f => (s.fld x f).good s.ep = false
  if s.mark x then { s with q := upd s.q x False }
  else
    { s with
      q := fun y => (y ≠ x ∧ s.q y) ∨ pushSet s (fun r => ∃ f, bad f ∧ s.fld x f = r) y
      mark := upd s.mark x True
      fld := upd s.fld x (fun f => if bad f then s.healR (s.fld x f) else s.fld x f)
      ccnt := if ∃ f, bad f then s.ccnt + 1 else s.ccnt }

/-- Park in `park` (see the step `pkP`). -/
def pkPSt (s : St) (t : Nat) : St :=
  { s with
    parked := upd s.parked t True
    sv := upd s.sv t True
    fld := upd s.fld (C.tid t) (s.slot t)
    slot := upd s.slot t (fun _ => .null) }

/-- Wake a thread parked in `park` (see the step `wk`). -/
def wkSt (s : St) (t : Nat) : St :=
  let s1 := healToQ C s (fun r => ∃ i, s.fld (C.tid t) i = r)
  { s1 with
    slot := upd s.slot t (fun i => s.healR (s.fld (C.tid t) i))
    seen := upd s.seen t s.ep
    deep := upd s.deep t (fun _ => False)
    sv := upd s.sv t False }

/-- Spawn (see the step `sp`). -/
def spSt (s : St) (t u c : Nat) (A : Nat → Prop) (arg : Nat → Nat) : St :=
  { s with
    parked := upd s.parked u False
    cpu := upd s.cpu u c
    seen := upd s.seen u (s.cseen c)
    slot := upd s.slot u (fun i => if A i then s.slot t (arg i) else .null)
    deep := upd s.deep u (fun i => A i ∧ s.seen t ≠ s.ep)
    sv := upd s.sv u False
    ex := upd s.ex u False }

/-- The heal of field `f` of the object `x` under scan, whose value `v` was read before: if `v`
is not good, compare-and-swap the healed value for `v` and, if that succeeds, push the forwarded
target. If it fails, a mutator has stored or healed the field in between (a current value whose
target is shaded already) and nothing is pushed. -/
def scC (s : St) (x f : Nat) (v : Ref) : St :=
  if v.good s.ep = false ∧ s.fld x f = v then
    { s with
      fld := upd s.fld x (upd (s.fld x) f (s.healR (s.fld x f)))
      q := fun y => s.q y ∨ pushSet s (fun r => r = s.fld x f) y
      ccnt := s.ccnt + 1
      sd := upd s.sd f True
      cr := none }
  else { s with sd := upd s.sd f True, cr := none }

/-- Choose: free every region (not young) with no mark bit set, including the regions
released in the last relocation (their forwarding entries go too); select the evacuation set. -/
def chSt (s : St) (E : Nat → Prop) : St :=
  let fr : Nat → Prop := fun r => ¬ s.young r ∧ ∀ a, C.reg a = r → ¬ s.mark a
  { s with
    live := fun a => s.live a ∧ ¬ fr (C.reg a)
    rs := fun _ => .untouched
    ev := E
    cp := .chosen }

/-- The transition relation. -/
inductive Step : St → Lbl → St → Prop
  -- mutator contexts
  | ld (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o →
      Step s { mu := fun y => y = a } (ldSt s t h a f j (s.slot t i))
  | sl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
      s.pc t h = .slow a f j sr (.ptr x e o) →
      Step s { hd := fun y => y = x } (slSt C s t h a f j sr x e o)
  | hl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr v w : Ref) :
      s.pc t h = .heal a f j sr v w →
      Step s { mu := fun y => y = a } (hlSt s t h a f j v w)
  | st (s : St) (t : Nat) (h : Bool) (i f j a e o : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j → s.slot t i = .ptr a e o → f < C.nf →
      Step s { mu := fun y => y = a } { s with fld := upd s.fld a (upd (s.fld a) f (s.slot t j)) }
  | mv (s : St) (t : Nat) (h : Bool) (i j : Nat) :
      s.ctxOK C t h → ¬ s.deep t i → ¬ s.deep t j →
      Step s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.slot t i)) }
  | nul (s : St) (t : Nat) (h : Bool) (j : Nat) :
      s.ctxOK C t h → ¬ s.deep t j →
      Step s {} { s with slot := upd s.slot t (upd (s.slot t) j .null) }
  | al (s : St) (t j b : Nat) :
      s.ctxOK C t false → ¬ s.deep t j → s.avail C b → (∀ u, C.tid u ≠ b) →
      Step s {} (alSt C D s t j b)
  -- a handler reads a closure of its CPU (a root, no barrier)
  | rc (s : St) (t k j : Nat) :
      s.ctxOK C t true → ¬ s.deep t j →
      Step s {} { s with slot := upd s.slot t (upd (s.slot t) j (s.cl (s.cpu t) k)) }
  -- kernel `rebind`: the stored closure and the returned one get the root treatment
  | rb (s : St) (t k i j : Nat) :
      s.ctxOK C t false → ¬ s.deep t i → ¬ s.deep t j →
      Step s { hd := addrs (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) }
        (let c := s.cpu t
         let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
         { s1 with
           cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
           slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) })
  -- return across the frontier: the thread heals the frame itself
  | frT (s : St) (t i : Nat) :
      s.ctxOK C t false → s.deep t i →
      Step s { hd := addrs (fun r => r = s.slot t i) }
        (let s1 := healToBuf C s (fun r => r = s.slot t i) (s.cpu t)
         { s1 with
           slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
           deep := upd s.deep t (upd (s.deep t) i False) })
  -- the collector finishes a frontier
  | frC (s : St) (t i : Nat) :
      t < C.nt → s.deep t i →
      Step s { hd := addrs (fun r => r = s.slot t i) }
        (let s1 := healToQ C s (fun r => r = s.slot t i)
         { s1 with
           slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
           deep := upd s.deep t (upd (s.deep t) i False) })
  -- scheduling
  | ck (s : St) (t : Nat) (Dp : Nat → Prop) :
      t < C.nt → ¬ s.parked t → s.cpu t < C.nc → s.pc t false = .idle → s.pc t true = .idle →
      s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      (∀ u, u < C.nt → s.cpu u = s.cpu t → s.pc u false = .idle ∧ s.pc u true = .idle) →
      Step s { hd := addrs (fun r => (∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
        (s.cseen (s.cpu t) < s.ep ∧ ∃ k, s.cl (s.cpu t) k = r)) } (ckSt C s t Dp)
  | cAck (s : St) (c : Nat) :
      c < C.nc → (∀ u, u < C.nt → ¬ s.parked u → s.cpu u ≠ c) →
      Step s { hd := addrs (fun r => s.cseen c < s.ep ∧ ∃ k, s.cl c k = r) } (ackSt C s c)
  | pk (s : St) (t : Nat) :
      s.ctxOK C t false →
      Step s {} { s with parked := upd s.parked t True }
  | res (s : St) (t c : Nat) (Dp : Nat → Prop) :
      t < C.nt → s.parked t → ¬ s.sv t → ¬ s.ex t → c < C.nc →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      (s.seen t < s.ep → ∀ i, ¬ s.deep t i) →
      Step s { hd := addrs (fun r => (s.seen t < s.ep ∧ ∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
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
      Step s {} (spSt (alSt C D s t j (C.tid u)) t u c A arg)
  -- exit: the thread closes its frontier (no slot deep) and releases its stack; the
  -- descriptor is parked with empty slots. Its object is freed by a later choose once no
  -- `ThreadId` reaches it.
  | ex (s : St) (t : Nat) :
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) →
      Step s {} (exSt s t)
  -- threads as collected objects. `pkP`: the thread parks in `park`; its stack (every slot) is
  -- saved into the fields of its own object, which it names by its thread reference, and its
  -- slots are emptied: a thread parked in `park` is not a root, its stack is reached only
  -- through its object. `wk`: a running thread wakes it through a `ThreadId` it holds; the
  -- kernel restores the stack from the object and heals it (wake-up shades what the stack
  -- names, the thread's own object included); the thread is then resumed by `res`.
  | pkP (s : St) (t k e o : Nat) :
      s.ctxOK C t false → (∀ i, ¬ s.deep t i) → (∀ i, C.nf ≤ i → s.slot t i = .null) →
      s.slot t k = .ptr (C.tid t) e o →
      Step s { mu := fun y => y = C.tid t } (pkPSt C s t)
  | wk (s : St) (t w k e o : Nat) :
      t < C.nt → s.parked t → s.sv t → s.runs C w → ¬ s.deep w k →
      s.slot w k = .ptr (C.tid t) e o →
      Step s { mu := fun y => y = C.tid t,
               hd := addrs (fun r => ∃ i, s.fld (C.tid t) i = r) } (wkSt C s t)
  | mg (s : St) (t c : Nat) :
      s.ctxOK C t false → c < C.nc → s.seen t = s.cseen c →
      (∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) →
      Step s {} { s with cpu := upd s.cpu t c }
  -- the collector: marking
  | scP (s : St) (t : Nat) :
      t < C.nt → s.parked t → s.seen t < s.ep → (∀ i, ¬ s.deep t i) →
      Step s { hd := addrs (fun r => ∃ i, s.slot t i = r) }
        (let s1 := healToQ C s (fun r => ∃ i, s.slot t i = r)
         { s1 with
           slot := upd s.slot t (fun i => s.healR (s.slot t i))
           seen := upd s.seen t s.ep })
  | h1 (s : St) :
      s.cp = .done → s.hsDone C → (∀ x, s.cop x = none) →
      Step s {} { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                         young := fun _ => False, rstage := 0 }
  | h1c (s : St) :
      s.cp = .h1wait → s.hsDone C →
      Step s {} { s with cp := .trace }
  | fl (s : St) (c : Nat) :
      c < C.nc →
      Step s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False) }
  | tr (s : St) (x : Nat) :
      s.cp = .trace → s.q x → D.fs = false → s.sc = none →
      Step s { co := fun y => y = x, hd := fun y => ¬ s.mark x ∧ ∃ f a e o,
                 s.fld x f = .ptr a e o ∧ (s.fld x f).good s.ep = false ∧ y = a }
        (trSt s x)
  -- the scan one field at a time (`fs`): start (the object stays queued until its end);
  -- per field a read, then the heal compare-and-swap; end (mark and dequeue)
  | trM (s : St) (x : Nat) :
      D.fs = true → s.cp = .trace → s.q x → s.sc = none →
      Step s { co := fun y => y = x }
        (if s.mark x then { s with q := upd s.q x False }
         else { s with sc := some x, sd := fun _ => False })
  | trR (s : St) (x f : Nat) :
      D.fs = true → s.sc = some x → f < C.nf → ¬ s.sd f → s.cr = none →
      Step s { co := fun y => y = x } { s with cr := some (f, s.fld x f) }
  | trC (s : St) (x f : Nat) (v : Ref) :
      D.fs = true → s.sc = some x → s.cr = some (f, v) →
      Step s { co := fun y => y = x, hd := fun y => ∃ e o, v = .ptr y e o ∧ v.good s.ep = false }
        (scC s x f v)
  | trE (s : St) (x : Nat) :
      D.fs = true → s.sc = some x → (∀ f, f < C.nf → s.sd f) → s.cr = none →
      Step s { co := fun y => y = x }
        { s with mark := upd s.mark x True, q := upd s.q x False, sc := none }
  -- the final round of H2
  | rS (s : St) :
      s.cp = .trace → s.rstage = 0 →
      Step s {} { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                         rack := fun _ => False, rbuf := fun _ => False }
  | rX (s : St) :
      Step s {} { s with rstage := 0 }
  -- F5: observe, then the wave
  | rB5 (s : St) (c : Nat) :
      D.f5 = true → s.rstage = 1 → c < C.nc → (∀ x, ¬ s.buf c x) →
      Step s {} { s with rbuf := upd s.rbuf c True }
  | rQ5 (s : St) :
      D.f5 = true → s.rstage = 1 → (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      Step s {} { s with rstage := 2 }
  | rA5 (s : St) (t : Nat) :
      D.f5 = true → s.rstage = 2 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      Step s {} { s with rack := upd s.rack t True }
  | rE5 (s : St) :
      D.f5 = true → s.rstage = 2 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      Step s {} { s with cp := .ended, rstage := 0 }
  -- as written: the wave (acks flush), then observe
  | rA0 (s : St) (t : Nat) :
      D.f5 = false → s.rstage = 1 → t < C.nt →
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle)) →
      Step s {} { s with rack := upd s.rack t True }
  | rB0 (s : St) (c : Nat) :
      D.f5 = false → s.rstage = 1 → c < C.nc →
      Step s {} { s with q := fun x => s.q x ∨ s.buf c x, buf := upd s.buf c (fun _ => False),
                         rbuf := upd s.rbuf c True }
  | rQ0 (s : St) :
      D.f5 = false → s.rstage = 1 → (∀ t, t < C.nt → s.rack t) →
      (∀ c, c < C.nc → s.rbuf c) → (∀ x, ¬ s.q x) →
      (∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) →
      Step s {} { s with rstage := 2 }
  | rE0 (s : St) :
      D.f5 = false → s.rstage = 2 →
      (∀ c, c < C.nc → s.cnt c = s.r0 c) → s.ccnt = s.rc0 → s.sc = none →
      Step s {} { s with cp := .ended, rstage := 0 }
  -- choose, H3, relocation
  | ch (s : St) (E : Nat → Prop) :
      s.cp = .ended → (∀ r, E r → ¬ s.young r) → (∀ r, E r → ∀ u, C.reg (C.tid u) ≠ r) →
      Step s {} (chSt C s E)
  | h3 (s : St) :
      s.cp = .chosen → s.hsDone C →
      Step s {} { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                         buf := fun _ _ => False }
  | h3c (s : St) :
      s.cp = .h3wait → s.hsDone C →
      Step s {} { s with cp := .copy }
  | cpy (s : St) (x b : Nat) :
      s.cp = .copy → s.ev (C.reg x) → s.mark x → s.rs x = .untouched →
      s.cop x = none → s.avail C b → (∀ u, C.tid u ≠ b) →
      Step s { co := fun y => y = x }
        { s with live := upd s.live b True, fld := upd s.fld b (s.fld x),
                 oid := upd s.oid b (s.oid x), mark := upd s.mark b True,
                 cop := upd s.cop x (some b) }
  | ins (s : St) (x b : Nat) :
      s.cop x = some b →
      Step s { hd := fun y => y = x }
        (if s.rs x = .untouched then
           { s with rs := upd s.rs x (.moved b), cop := upd s.cop x none }
         else { s with live := upd s.live b False, cop := upd s.cop x none })
  | rd (s : St) :
      s.cp = .copy →
      (∀ x, s.ev (C.reg x) → s.mark x → s.rs x ≠ .untouched) →
      (∀ x, s.cop x = none) →
      Step s {} { s with cp := .done }

/-- The initial state: empty heap, every thread on CPU 0 with null roots, epoch 0. -/
def init : St where
  ep := 0
  cp := .done
  live := fun _ => False
  fld := fun _ _ => .null
  oid := fun _ => 0
  nid := 1
  young := fun _ => False
  mark := fun _ => False
  q := fun _ => False
  buf := fun _ _ => False
  cnt := fun _ => 0
  ccnt := 0
  ev := fun _ => False
  rs := fun _ => .untouched
  cop := fun _ => none
  seen := fun _ => 0
  parked := fun _ => False
  cpu := fun _ => 0
  slot := fun _ _ => .null
  deep := fun _ _ => False
  pc := fun _ _ => .idle
  cseen := fun _ => 0
  cl := fun _ _ => .null
  rstage := 0
  r0 := fun _ => 0
  rc0 := 0
  rack := fun _ => False
  rbuf := fun _ => False
  sc := none
  sd := fun _ => False
  cr := none
  sv := fun _ => False
  ex := fun _ => False

/-- Reachable states. -/
inductive Reach : St → Prop
  | init : Reach init
  | step {s s' : St} {l : Lbl} : Reach s → Step C D s l s' → Reach s'

/-- Objects reachable from the roots (thread slots, deep or not, of all threads; closures;
values held inside a load and the object it reads; the queued and buffered
(grey) objects), through fields, each reference denoting its forwarded address. -/
inductive RchG (sl : Nat → Nat → Ref) (cl' : Nat → Nat → Ref) (pc' : Nat → Bool → Pc)
    (q' : Nat → Prop) (bf : Nat → Nat → Prop) (fl : Nat → Nat → Ref) (rs' : Nat → RS) :
    Nat → Prop
  | slot (t i a e o : Nat) : t < C.nt → sl t i = .ptr a e o → RchG sl cl' pc' q' bf fl rs' (fwdR rs' a)
  | cl (c k a e o : Nat) : c < C.nc → cl' c k = .ptr a e o →
      RchG sl cl' pc' q' bf fl rs' (fwdR rs' a)
  | pslow (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
      t < C.nt → pc' t h = .slow a f j sr (.ptr x e o) → RchG sl cl' pc' q' bf fl rs' (fwdR rs' x)
  | pheal (t : Nat) (h : Bool) (a f j : Nat) (sr v : Ref) (x e o : Nat) :
      t < C.nt → pc' t h = .heal a f j sr v (.ptr x e o) →
      RchG sl cl' pc' q' bf fl rs' (fwdR rs' x)
  | src1 (t : Nat) (h : Bool) (a f j : Nat) (v : Ref) (x e o : Nat) :
      t < C.nt → pc' t h = .slow a f j (.ptr x e o) v → RchG sl cl' pc' q' bf fl rs' (fwdR rs' x)
  | src2 (t : Nat) (h : Bool) (a f j : Nat) (v w : Ref) (x e o : Nat) :
      t < C.nt → pc' t h = .heal a f j (.ptr x e o) v w →
      RchG sl cl' pc' q' bf fl rs' (fwdR rs' x)
  | que (x : Nat) : q' x → RchG sl cl' pc' q' bf fl rs' x
  | bufd (c x : Nat) : c < C.nc → bf c x → RchG sl cl' pc' q' bf fl rs' x
  | fld (x f a e o : Nat) : RchG sl cl' pc' q' bf fl rs' x → fl x f = .ptr a e o →
      RchG sl cl' pc' q' bf fl rs' (fwdR rs' a)

/-- Reachability in a state (it depends only on the roots, the grey objects, the fields and the
forwarding entries). -/
abbrev Rch (s : St) : Nat → Prop := RchG C s.slot s.cl s.pc s.q s.buf s.fld s.rs

end

end Binman
