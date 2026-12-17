/-
# TermRun — the term layer run on the promise machine

`CoreTerm` terms, executed by delegating every memory access to `Promises`'
own rules (`stepLoad`, `stepStore`, `stepRmw`, `stepFence`, the pair rules).
Nothing about ordering is decided here; this file only says which machine
access each term construct is.

Decisions, each with its reason:
  1. **Runtime types, for shape only.**  Syntax carries no widths or tiers, so
     each variable is bound to (type, words), the type computed as the checker
     would, type parameters substituted per frame, index terms ignored (they
     never change a shape).  Not a name→type table (sibling branches reuse
     names); not an elaborated IR (T3 would have to relate two languages).
  2. **`new` writes an `undef` message per cell first**, raises the thread's
     coherence past them, then runs the initialising stores.  `stepLoad` has no
     undef case; fresh memory holding "whatever was there" is this message.
  3. **Allocation labels are thread-local** (`freshLabel`): another thread's
     allocations cannot change the label a certifying run gets.  This is what
     makes a promise of a store of a *fresh* pointer possible at all.
  4. **Dependencies.**  The address word is always a dependency (obligation 7);
     a pointer data word goes in by register, so its view flows; every other
     data word, and every RMW operand, is a constant.  Moves keep words' views.
  5. **No control dependencies**: branch collapse is allowed (§1.2).
  6. **A multi-word access is one step**, its units in order; promises recover
     the reorderings.
  7. **Promises are unrestricted except across the `ExtNeedsNoProm` calls, certification is a `Prop`** (`Step`).  The
     explorer under-approximates both, so what it finds is real.
  8. **Boxed sums** are §3.5's born-frozen block: an injection allocates
     `[tag, payload…]`, fills it, `dmb ishst`, and yields the reference; a
     case chases it with address-dependent loads (`injM`/`projM`).
  9. **No step** for arrays, closures, unsubstituted type variables.

Build: LEAN_PATH=build lean TermRun.lean
-/
import WeakCore.Promises
import WeakCore.CoreTerm
import Std.Data.HashSet

namespace TermRun
open CoreLang CoreTerm
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- A runtime word: a value together with its view and read timestamp. -/
abbrev Word := Promises.TVal

/-- A constant word (no view, no dependency). -/
def cst (v : Val) : Word := Promises.TVal.mk0 v

/-- A frame environment: variable, its (shape) type, and its words. -/
abbrev Env := List (String × Ty × List Word)

/-! ## §1 Layout -/

/-- One single-copy-atomic access: one word, or a 16-byte granule. -/
inductive Acc | one | two
  deriving DecidableEq, Repr

def Acc.size : Acc → Nat | .one => 1 | .two => 2

/-- The sequence of accesses that loads or stores a value of type `t`.
A coupled existential package (§3.8) is one access; a wide sum is one
granule.  `none`: no runtime layout (arrays, an unsubstituted variable). -/
def accs : Ty → Option (List Acc)
  | .unit | .void | .tok _ _ | .tok2 _ _ _ _ | .tokE _ _ _ | .share _ | .cap _ _ => some []
  | .int | .intS _ | .fix _ _ | .lanes _ _ => some [.one]
  | .prod a b => do pure ((← accs a) ++ (← accs b))
  | .refine t _ | .iall t | .mu t => accs t
  | .iex t =>
      if t.countI 0 ≥ 2 then
        match (Ty.iex t).rawWords with
        | some 0 => some [] | some 1 => some [.one] | some 2 => some [.two]
        | _ => accs t
      else accs t
  | .tex κ t =>
      if t.countT 0 ≥ 2 then
        match (Ty.tex κ t).rawWords with
        | some 0 => some [] | some 1 => some [.one] | some 2 => some [.two]
        | _ => accs t
      else accs t
  | s@(.sum _ _) => if s.tier = .wide then some [.two] else some [.one]
  | .array _ _ | .tvar _ => none
  | .word _ P => if P.ghost then some [] else some [.one]   -- a ghost word is erased
  | .word2 _ _ => some [.two]                                -- one granule (§3.5 tier 2)
  | .epair _ _ => some [.two]                                -- an epoch pair: the same granule
  | _ => some [.one]

/-- The flattened arms of a sum, as `CoreLang.info` sees them. -/
def armsOf : Ty → List Ty
  | .sum a b => armsOf a ++ armsOf b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => armsOf t
  | .void => []
  | t => [t]

/-- Is the head (under wrappers) a sum? -/
def sumHead : Ty → Bool
  | .sum _ _ => true
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => sumHead t
  | _ => false

inductive ArmK | ptr | opt | nil | wide
  deriving DecidableEq, Repr

def armK (t : Ty) : ArmK :=
  let a := (info Ty.top t).arms
  if a = Arms.ptrArm then .ptr
  else if a = Arms.optArm then .opt
  else if a.wide = 0 ∧ a.ptrs = 0 then .nil
  else .wide

#eval accs (.prod .int (.ptr .pub .int))
#eval armsOf (.sum .unit (.sum .int .int))

def isPtrish (t : Ty) : Bool := armK t == .ptr || armK t == .opt

/-- Encode arm `j` (of the flattened arms `as`) with payload words `p`. -/
def encodeArm (tr : Tier) (as : List Ty) (j : Nat) (p : List Word) :
    Option (List Word) :=
  match tr with
  | .niche => do
      let arm ← as[j]?
      let slot := ((as.take j).filter isPtrish).length
      match armK arm, p with
      | .ptr, [w] | .opt, [w] =>
          match w.val with
          | .loc a _ => some [{ w with val := .loc a slot }]
          | .null => if armK arm == .opt then some [cst (.num j)] else none
          | _ => none
      | .nil, [] => some [cst (.num j)]
      | _, _ => none
  | .wide =>
      match p with
      | [] => some [cst (.num j), cst (.num 0)]
      | [w] => some [cst (.num j), w]
      | _ => none
  | .boxed => none

/-- Recover the arm index and payload words. -/
def decodeArm (tr : Tier) (as : List Ty) (ws : List Word) :
    Option (Nat × List Word) :=
  match tr, ws with
  | .niche, [w] =>
      match w.val with
      | .loc a g => do
          let (j, _) ← ((enumFrom as 0).filter (fun p => isPtrish p.2))[g]?
          pure (j, [{ w with val := .loc a 0 }])
      | .num j => do
          let arm ← as[j]?
          match armK arm with
          | .nil => pure (j, [])
          | .opt => pure (j, [cst .null])
          | _ => none
      | _ => none
  | .wide, [t, w] =>
      match t.val with
      | .num j => do
          let arm ← as[j]?
          if arm.rawWords = some 0 then pure (j, []) else pure (j, [w])
      | _ => none
  | _, _ => none

/-- View a value of type `t` as (arm, payload); a non-sum is arm 0. -/
def asArm (t : Ty) (ws : List Word) : Option (Nat × List Word) :=
  if sumHead t then decodeArm t.tier (armsOf t) ws else some (0, ws)

/-- Build a value of type `t` from arm `j` and payload `p`. -/
def ofArm (t : Ty) (j : Nat) (p : List Word) : Option (List Word) :=
  if sumHead t then encodeArm t.tier (armsOf t) j p
  else if j == 0 then some p else none

section
private def tOpt : Ty := .sum (.ptr .pub .int) .unit
#eval (tOpt.tier, (ofArm tOpt 1 []).map (·.map (·.val)))
#eval ((ofArm tOpt 1 []).bind (asArm tOpt)).map (fun p => (p.1, p.2.map (·.val)))
private def tW : Ty := .sum .int .unit
#eval (tW.tier, (ofArm tW 0 [cst (.num 7)]).map (·.map (·.val)))
end

/-! ## §2 Memory accesses

Every access goes through the promise machine's own rules on a scratch
register file: register 0 is the address word (so the address is always a
dependency, obligation 7), registers 1 and 2 are data. -/

/-- The part of a thread the machine rules touch, plus bookkeeping. -/
structure St where
  mem      : Memory
  pairs    : List Ts
  vs       : VState
  promises : List Ts
  nalloc   : Nat
  /-- how many loads have returned `undef` -/
  undefs   : Nat
  deriving Inhabited

def regsOf (r0 r1 r2 : Word) : WeakMem.Reg → Word :=
  fun r => if r = 0 then r0 else if r = 1 then r1 else if r = 2 then r2 else cst (.num 0)

def mth (s : St) (r0 r1 r2 : Word) : Promises.Thread :=
  { prog := [], regs := regsOf r0 r1 r2, vs := s.vs, promises := s.promises }

def offs (a : Address) (k : Nat) : Address := { a with offset := a.offset + k }

def countUndef (ws : List Word) : Nat := (ws.filter (·.val == .undef)).length

/-- Load the units `us`, starting `k` words past `a`. -/
def loadUnits (arch : Arch) (pw : Word) (a : Address) (acq : Bool) :
    List Acc → Nat → St → List (St × List Word)
  | [], _, s => [(s, [])]
  | .one :: us, k, s =>
      (Promises.stepLoad arch s.mem s.pairs (mth s pw pw pw) 1 (offs a k) [0] acq).flatMap
        fun th =>
          let w := th.regs 1
          (loadUnits arch pw a acq us (k + 1)
              { s with vs := th.vs, undefs := s.undefs + countUndef [w] }).map
            fun (s', ws) => (s', w :: ws)
  | .two :: us, k, s =>
      (Promises.stepLoadPair arch s.mem s.pairs (mth s pw pw pw) 1 2 (offs a k) [0] acq).flatMap
        fun th =>
          let w0 := th.regs 1
          let w1 := th.regs 2
          (loadUnits arch pw a acq us (k + 2)
              { s with vs := th.vs, undefs := s.undefs + countUndef [w0, w1] }).map
            fun (s', ws) => (s', w0 :: w1 :: ws)

/-- A data word as a store operand: a pointer through its register (its view
and read timestamp flow into the store), anything else as a constant. -/
def dataE (r : WeakMem.Reg) (w : Word) : WeakMem.Expr :=
  match w.val with
  | .loc _ _ => .reg r
  | v => .const v

/-- The language's fetch-ops are the machine's. -/
def _root_.CoreTerm.FetchOp.kind : FetchOp → WeakMem.RmwKind
  | .add => .add | .or => .or | .and => .and | .xor => .xor
  | .addW w => .addW w.bits

/-- A fetch's result tag on a plain cell: an unsigned 32/64-bit
cell's type, else `Int`. -/
def fetchCellRt (t : Ty) : Ty :=
  match cellOf t with
  | some (_, .fix false w) => .fix false w
  | _ => .int

/-- What a fetch-op's result is tagged at runtime: the epoch package for an
epoch counter (the region is `0`, as every runtime word's is), else `fetchCellRt`. -/
def fetchRtTy (t : Ty) : Ty :=
  match wordOf t with
  | some (r, P) => if P.epoch then fetchEpochTy r P else .int
  | none => fetchCellRt t

/-- A fetch on a cell that is neither a protocol word nor an
unsigned integer is tagged `Int`, through a reference or a locative. -/
theorem fetchRtTy_cell_int {μ : Mode} {ru : Ty} (hw : ∀ r P, ru ≠ .word r P)
    (hf : ∀ sg w, ru ≠ .fix sg w) : fetchRtTy (.ptr μ ru) = .int ∧ fetchRtTy (.loc μ ru) = .int := by
  cases ru <;> first
    | exact (hw _ _ rfl).elim
    | exact (hf _ _ rfl).elim
    | exact ⟨rfl, rfl⟩

/-- Store the words `ws` by units `us`, starting `k` words past `a`. -/
def storeUnits (k : Promises.Knobs) (arch : Arch) (pw : Word) (a : Address) (rel : Bool) :
    List Acc → List Word → Nat → St → List St
  | [], _, _, s => [s]
  | .one :: us, w :: ws, i, s =>
      (Promises.stepStore k arch s.mem (mth s pw w w) (offs a i) (dataE 1 w) [0] rel).flatMap
        fun (mem', th) =>
          storeUnits k arch pw a rel us ws (i + 1)
            { s with mem := mem', vs := th.vs, promises := th.promises }
  | .two :: us, w0 :: w1 :: ws, i, s =>
      let (mem', pairs', th) :=
        Promises.stepStorePair s.mem s.pairs (mth s pw w0 w1) (offs a i)
          (dataE 1 w0) (dataE 2 w1) [0] rel
      storeUnits k arch pw a rel us ws (i + 2)
        { s with mem := mem', pairs := pairs', vs := th.vs, promises := th.promises }
  | _, _, _, _ => []

def nWords (us : List Acc) : Nat := (us.map Acc.size).sum

/-- The pairing of a thread index `i` and its per-thread allocation counter `k`: `2^i * (2k+1)`, never `0`. -/
def lblPair (i k : Nat) : Nat := 2 ^ i * (2 * k + 1)

theorem lblPair_succ (i k : Nat) : lblPair (i + 1) k = 2 * lblPair i k := by
  unfold lblPair; rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]

theorem lblPair_pos (i k : Nat) : 0 < lblPair i k :=
  Nat.mul_pos (Nat.two_pow_pos i) (by omega)

theorem lblPair_zero (k : Nat) : lblPair 0 k = 2 * k + 1 := by simp [lblPair]

/-- **Injectivity** of the pairing. -/
theorem lblPair_inj : ∀ {i j k k' : Nat}, lblPair i k = lblPair j k' → i = j ∧ k = k'
  | 0, 0, k, k', h => by rw [lblPair_zero, lblPair_zero] at h; exact ⟨rfl, by omega⟩
  | i + 1, 0, k, k', h => by rw [lblPair_succ, lblPair_zero] at h; omega
  | 0, j + 1, k, k', h => by rw [lblPair_succ, lblPair_zero] at h; omega
  | i + 1, j + 1, k, k', h => by
    rw [lblPair_succ, lblPair_succ] at h
    have := lblPair_inj (i := i) (j := j) (k := k) (k' := k') (by omega)
    exact ⟨by rw [this.1], this.2⟩

theorem lblPair_lt_lblPair {i k k' : Nat} (h : k < k') : lblPair i k < lblPair i k' :=
  Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos i)

theorem lt_lblPair (i k : Nat) : k < lblPair i k :=
  Nat.lt_of_lt_of_le (by omega : k < 2 * k + 1)
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i))

/-- The thread index of a pairing value (`2`-adic valuation), by fuel: `lblOwn v v`. -/
def lblOwnF : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, v => if v % 2 = 0 ∧ 0 < v then lblOwnF f (v / 2) + 1 else 0

/-- The owner (thread index) of a pairing value. -/
def lblOwn (v : Nat) : Nat := lblOwnF v v

theorem lblOwnF_lblPair : ∀ (i k f : Nat), lblPair i k ≤ f → lblOwnF f (lblPair i k) = i
  | 0, k, f + 1, _ => by simp [lblOwnF, lblPair_zero]
  | 0, k, 0, h => by have := lblPair_pos 0 k; omega
  | i + 1, k, 0, h => by have := lblPair_pos (i + 1) k; omega
  | i + 1, k, f + 1, h => by
    have hp := lblPair_pos i k
    rw [lblPair_succ] at h ⊢
    have h2 : 2 * lblPair i k / 2 = lblPair i k := by omega
    simp only [lblOwnF, h2]
    rw [if_pos (show _ ∧ _ from ⟨by omega, by omega⟩)]; exact congrArg (· + 1) (lblOwnF_lblPair i k f (by omega))

/-- **The owner of a label**: the index paired in. -/
theorem lblOwn_lblPair (i k : Nat) : lblOwn (lblPair i k) = i := lblOwnF_lblPair i k _ (Nat.le_refl _)

/-! The label, with today's signature (the stripe width `n` is ignored). [`n` is the retired constant 1: no bound on threads or labels] -/

/-- Thread `i`'s `k`-th label above `base`: `base + (2^i·(2k+1) − 1)`, whatever the other threads do. -/
def freshLabel (base _n i k : Nat) : AllocLabel := base + (2 ^ i * (2 * k + 1) - 1)

/-- The definition through the pairing (the inlined body is `lblPair` unfolded). -/
theorem freshLabel_eq (base n i k : Nat) : freshLabel base n i k = base + (lblPair i k - 1) := rfl

theorem freshLabel_inj2 {base n n' i i' k k' : Nat} (h : freshLabel base n i k = freshLabel base n' i' k') :
    i = i' ∧ k = k' := by
  have h0 : base + (lblPair i k - 1) = base + (lblPair i' k' - 1) := h
  have := lblPair_pos i k; have := lblPair_pos i' k'
  exact lblPair_inj (by omega)

/-- Today's statement (`TermRun.freshLabel_inj`), its `< n` premises now unused. -/
theorem freshLabel_inj {base n i i' k k' : Nat} (_hi : i < n) (_hi' : i' < n)
    (h : freshLabel base n i k = freshLabel base n i' k') : i = i' ∧ k = k' := freshLabel_inj2 h

theorem freshLabel_n (base n n' i k : Nat) : freshLabel base n i k = freshLabel base n' i k := rfl

theorem le_freshLabel (base n i k : Nat) : base + k ≤ freshLabel base n i k := by
  have h : base + k ≤ base + (lblPair i k - 1) := by have := lt_lblPair i k; omega
  exact h

theorem freshLabel_lt {base n i k k' : Nat} (h : k < k') : freshLabel base n i k < freshLabel base n i k' := by
  have h1 : base + (lblPair i k - 1) < base + (lblPair i k' - 1) := by
    have := lblPair_lt_lblPair (i := i) h; have := lblPair_pos i k; omega
  exact h1

/-- The owner of a label above `base`. -/
def lblOwner (base : Nat) (l : AllocLabel) : Nat := lblOwn (l - base + 1)

theorem lblOwner_fresh (base n i k : Nat) : lblOwner base (freshLabel base n i k) = i := by
  have := lblPair_pos i k
  show lblOwn (base + (lblPair i k - 1) - base + 1) = i
  rw [show base + (lblPair i k - 1) - base + 1 = lblPair i k by omega]; exact lblOwn_lblPair i k

/-- The setup thread's next label: `spawnS`'s new `lbase` candidate `cs.lbase + 2 * th.nalloc`. -/
theorem freshLabel_zero_next (b n na : Nat) : freshLabel b n 0 na = b + 2 * na := by
  have h : b + (lblPair 0 na - 1) = b + 2 * na := by rw [lblPair_zero]; omega
  exact h

/-- **Kids above every used label**: a setup-thread label (index `k < na`) is below `b + 2·na`, every label of a kid
started at base `b + 2·na` is at or above it, so they differ. -/
theorem spawnS_disjoint {b n L na k q j : Nat} (hk : k < na) :
    freshLabel b n 0 k ≠ freshLabel (b + 2 * na) L q j := by
  have h1 : (freshLabel b n 0 k : Nat) < freshLabel b n 0 na := freshLabel_lt hk
  have h3 : (freshLabel b n 0 na : Nat) = b + 2 * na := freshLabel_zero_next b n na
  have h2 : b + 2 * na + j ≤ (freshLabel (b + 2 * na) L q j : Nat) := le_freshLabel (b + 2 * na) L q j
  intro e
  apply Nat.lt_irrefl (freshLabel b n 0 k : Nat)
  calc (freshLabel b n 0 k : Nat) < freshLabel b n 0 na := h1
    _ = b + 2 * na := h3
    _ ≤ b + 2 * na + j := Nat.le_add_right _ _
    _ ≤ freshLabel (b + 2 * na) L q j := h2
    _ = freshLabel b n 0 k := e.symm

/-- No stripe-free pairing keeps today's `spawnS` base `b + n·na` valid at `n = 1`: that would need every setup [`n` is the retired constant 1: no bound on threads or labels]
label below `b + na`, i.e. thread `0` dense; here thread `0`'s label `1` at base `0` is `2`, not below `0 + 1·2`. -/
theorem spawnS_old_base_fails : (freshLabel 0 1 0 1 : Nat) = 2 ∧ ¬ (freshLabel 0 1 0 1 : Nat) < 0 + 1 * 2 := by
  exact ⟨by decide, by decide⟩

/-- **Onto**: every positive number is a pairing value (`v = 2^i·(2k+1)`), by strong induction (halve while even). -/
theorem lblPair_onto : ∀ v, 0 < v → ∃ i k, lblPair i k = v
  | v, hv => by
    rcases Nat.mod_two_eq_zero_or_one v with he | he
    · have h2 : v / 2 < v := by omega
      obtain ⟨i, k, e⟩ := lblPair_onto (v / 2) (by omega)
      exact ⟨i + 1, k, by rw [lblPair_succ, e]; omega⟩
    · exact ⟨0, v / 2, by rw [lblPair_zero]; omega⟩

/-- Every label at or above `base` is some thread's label (as a `Nat` equation). -/
theorem freshLabel_onto {base l : Nat} (h : base ≤ l) : ∃ i k, base + (lblPair i k - 1) = l := by
  obtain ⟨i, k, e⟩ := lblPair_onto (l - base + 1) (by omega)
  exact ⟨i, k, by omega⟩

/-- **Kid-label transfer (the `TermKidLabel.kidLabel_of` replacement)**: a property of the setup thread's labels from `na`
on and of every other index's labels holds at every kid label (kid base `b + 2·na`). -/
theorem kidLabel_of2 {P : AllocLabel → Prop} {b n na : Nat}
    (h0 : ∀ k, na ≤ k → P (freshLabel b n 0 k)) (hU : ∀ r s, 0 < r → P (freshLabel b n r s)) (L q j : Nat) :
    P (freshLabel (b + 2 * na) L q j) := by
  have hq := lt_lblPair q j
  obtain ⟨i, k, e⟩ := freshLabel_onto (base := b) (l := b + 2 * na + (lblPair q j - 1)) (by omega)
  show P (b + 2 * na + (lblPair q j - 1))
  rw [← e]
  cases i with
  | zero =>
    have h1 : na ≤ k := by rw [lblPair_zero] at e; omega
    exact h0 k h1
  | succ r => exact hU (r + 1) k (Nat.succ_pos r)

/-- `new`: one `undef` message per cell first (fresh memory holds whatever was
there), coherence raised past them so the initialising stores come after, then
the initialising stores themselves, plain.  As in `allocBuf`, `vWr` is raised
to the last message in memory (`base + n - 1`, the pushed memory's size minus
one), even for a zero-word cell that pushes nothing: runtime obligation R11, the
allocator's header store orders the allocation after the thread's earlier
writes. -/
def alloc (k : Promises.Knobs) (arch : Arch) (lbl : AllocLabel) (us : List Acc)
    (ws : List Word) (s : St) : List (St × Word) :=
  let a : Address := ⟨lbl, 0⟩
  let n := nWords us
  let base := s.mem.size
  let mem := (List.range n).foldl (fun m j => m.push ⟨offs a j, .undef, 0⟩) s.mem
  let vs := s.vs
  let vs := { vs with
    coh := fun b => if b.label = lbl ∧ b.offset < n then base + b.offset else vs.coh b
    vWr := max vs.vWr (base + n - 1) }
  let pw := cst (.loc a 0)
  (storeUnits k arch pw a false us ws 0
      { s with mem := mem, vs := vs, nalloc := s.nalloc + 1 }).map (·, pw)

/-- The flattened arm that is a sum's zero word (CoreLang's `zeroArmP`):
the first payload-free arm (niche), arm 0 (wide). -/
def zeroIdx : Tier → List Ty → Option Nat
  | .niche, as => as.findIdx? (·.payloadFree)
  | .wide, _ :: _ => some 0
  | _, _ => none

theorem armsOf_sizeOf : ∀ (t x : Ty), x ∈ armsOf t → sizeOf x ≤ sizeOf t
  | .sum a b, x, h => by
      simp only [armsOf, List.mem_append] at h
      rcases h with h | h
      · have := armsOf_sizeOf a x h; simp; omega
      · have := armsOf_sizeOf b x h; simp; omega
  | .refine t _, x, h => by have := armsOf_sizeOf t x (by simpa [armsOf] using h); simp; omega
  | .iall t, x, h => by have := armsOf_sizeOf t x (by simpa [armsOf] using h); simp; omega
  | .iex t, x, h => by have := armsOf_sizeOf t x (by simpa [armsOf] using h); simp; omega
  | .mu t, x, h => by have := armsOf_sizeOf t x (by simpa [armsOf] using h); simp; omega
  | .tex _ t, x, h => by have := armsOf_sizeOf t x (by simpa [armsOf] using h); simp; omega
  | .void, x, h => by simp [armsOf] at h
  | .prod _ _, x, h | .unit, x, h | .int, x, h | .intS _, x, h | .fix _ _, x, h | .lanes _ _, x, h | .code _ _ _, x, h
  | .array _ _, x, h | .ptr _ _, x, h | .ptrOpt _ _, x, h | .loc _ _, x, h | .word _ _, x, h
  | .tok _ _, x, h | .word2 _ _, x, h | .tok2 _ _ _ _, x, h | .share _, x, h | .cap _ _, x, h
  | .epair _ _, x, h | .tokE _ _ _, x, h | .tid, x, h | .opq _, x, h
  | .tvar _, x, h => by
      simp [armsOf] at h; subst h; exact Nat.le_refl _

theorem armsOf_getElem_lt {a b arm : Ty} {j : Nat} (h : (armsOf (.sum a b))[j]? = some arm) :
    sizeOf arm < sizeOf (Ty.sum a b) := by
  have hm := List.mem_of_getElem? h
  simp only [armsOf, List.mem_append] at hm
  rcases hm with hm | hm
  · have := armsOf_sizeOf _ _ hm; simp; omega
  · have := armsOf_sizeOf _ _ hm; simp; omega

/-- The zero of a Zeroable type, word by word, as values (`zero`, `newBuf`): `0`
or `null` in every leaf.  A sum's is its zero arm (`zeroIdx`) with that arm's
zero payload, **encoded** (`encodeArm`): for a niche sum, the number `j` of the
first payload-free arm.  So a zero-filled (pre-zeroed, §3.6) page holds this
zero only when every niche sum in the type has `j = 0`; e.g. the zero of
`Ptr pub Int + Unit` is the number 1, and the number 0 does not decode.  `none`
off `Zeroable`. -/
def zeroWords : Ty → Option (List Val)
  | .unit => some []
  | .int | .intS _ => some [.num 0]
  | .fix _ _ | .lanes _ _ => some [.num 0]
  | .ptrOpt _ _ => some [.null]
  | .loc _ (.array _ _) => some [.null]
  | .prod a b => do pure ((← zeroWords a) ++ (← zeroWords b))
  | .refine t _ | .iall t | .iex t | .mu t => zeroWords t
  | .sum a b =>
      match hz : zeroIdx (Ty.sum a b).tier (armsOf (.sum a b)) with
      | none => none
      | some j =>
          match ha : (armsOf (.sum a b))[j]? with
          | none => none
          | some arm => do
              let p ← zeroWords arm
              let ws ← encodeArm (Ty.sum a b).tier (armsOf (.sum a b)) j (p.map cst)
              pure (ws.map (·.val))
  | _ => none
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h := armsOf_getElem_lt (by assumption); simp at h; omega)

/-- `newBuf`: `n` cells, each with one first message — the zero of its type if
`zero` gives one (below every view; a pre-zeroed page only where that zero is
all-zero words, see `zeroWords`), else `undef` — and
coherence raised past them.  `vWr` is raised to the last message in memory
(`base + n - 1`, the pushed memory's size minus one), so a later `dmb st`
(e.g. `publish`'s) orders the pushed messages before anything that hands the
buffer out: zeroed pages are synchronised before hand-out.  With `n = 0`
nothing is pushed but `vWr` is still raised: runtime obligation R11, the
allocator's header store orders every allocation after the thread's earlier
writes, so a pointer to a cell cannot be promised before the cell exists.
No initialising stores: slots are written by `bufInit`. -/
def allocBuf (lbl : AllocLabel) (n : Nat) (zero : Option (List Val)) (s : St) : St × Word :=
  let a : Address := ⟨lbl, 0⟩
  let base := s.mem.size
  let val (j : Nat) : Val :=
    match zero with
    | some (z :: zs) => (z :: zs).getD (j % (z :: zs).length) .undef
    | _ => .undef
  let mem := (List.range n).foldl (fun m j => m.push ⟨offs a j, val j, 0⟩) s.mem
  let vs := s.vs
  let vs := { vs with
    coh := fun b => if b.label = lbl ∧ b.offset < n then base + b.offset else vs.coh b
    vWr := max vs.vWr (base + n - 1) }
  ({ s with mem := mem, vs := vs, nalloc := s.nalloc + 1 }, cst (.loc a 0))

/-- (Lend) `allocBuf` with per-cell values: cell `j` holds `vals.getD j .undef` (`allocBufL`, with
its `bufValL` inlined so that no further root is needed). -/
def allocBufL (lbl : AllocLabel) (n : Nat) (vals : List Val) (s : St) : St × Word :=
  let a : Address := ⟨lbl, 0⟩
  let base := s.mem.size
  let mem := (List.range n).foldl (fun m j => m.push ⟨offs a j, vals.getD j .undef, 0⟩) s.mem
  let vs := s.vs
  let vs := { vs with
    coh := fun b => if b.label = lbl ∧ b.offset < n then base + b.offset else vs.coh b
    vWr := max vs.vWr (base + n - 1) }
  ({ s with mem := mem, vs := vs, nalloc := s.nalloc + 1 }, cst (.loc a 0))

theorem allocBufL_promises (lbl : AllocLabel) (n : Nat) (vals : List Val) (s : St) :
    (allocBufL lbl n vals s).1.promises = s.promises := rfl
theorem allocBufL_nalloc (lbl : AllocLabel) (n : Nat) (vals : List Val) (s : St) :
    (allocBufL lbl n vals s).1.nalloc = s.nalloc + 1 := rfl
theorem allocBufL_undefs (lbl : AllocLabel) (n : Nat) (vals : List Val) (s : St) :
    (allocBufL lbl n vals s).1.undefs = s.undefs := rfl

/-- The element type of a buffer's runtime type. -/
def bufElem : Ty → Option (Mode × Ty)
  | .refine (.loc μ (.array _ u)) _ => some (μ, u)
  | .loc μ (.array _ u) => some (μ, u)
  | _ => none

def numOf (ws : List Word) : Option Nat :=
  match ws with
  | [w] => match w.val with | .num n => some n | _ => none
  | _ => none

/-! ## §3 Threads -/

structure Frame where
  x    : String
  body : Expr
  env  : Env
  σs   : List Ty
  /-- The type the caller expects back: the callee's declared return type at
  the call's type arguments.  `ret` rebinds the value at it, as `enter` does
  for the argument, so the caller never sees the callee's runtime rendition
  (which `sub` may have weakened: `Ptr` for `Ptr?`, a dropped refinement). -/
  ty   : Ty

structure TTh where
  term     : Expr
  env      : Env
  σs       : List Ty := []
  stack    : List Frame := []
  vs       : VState := WeakMem.VState.init
  promises : List Ts := []
  nalloc   : Nat := 0
  undefs   : Nat := 0
  /-- (E2) the thread's own `ThreadId` box, once allocated: by `spawn` for a child, lazily by `current()` otherwise -/
  tidLbl   : Option AllocLabel := none
  /-- the park permit: `some v` = set by `unpark`, carrying the unparkers' release view `v` (joined); consumed by
  `park`, which acquires `v`. `none` = no permit. -/
  permit   : Option Ts := none
  tys      : List (AllocLabel × Ty × Bool) := []      -- (label, the closed static type at `new`, exact)

/-- What a step needs to know about its surroundings. -/
structure G where
  p     : Prog
  k     : Promises.Knobs
  arch  : Arch
  n     : Nat
  i     : Nat
  lbase : Nat
  /-- the boxed injection's `dmb ishst`; off only to show it is needed -/
  boxFence : Bool := true
  /-- (iniop) **Proof-only ghost**: the labels at which a step's footprint keeps the counts
  (`TermStep.IniFixZ`, a conjunct of `TermStep.EFoot`).  Never read by the machine (`TermZf`);
  `gOf` sets it to `fun _ => False`. -/
  zf : AllocLabel → Prop := fun _ => False
  /-- (EFoot tags, PfrTag) **Proof-only ghost**: the labels at which a step may change the frontier
  of an existing cell (`TermStep.PfrG`, the last conjunct of `TermStep.EFoot`).  Never read by the
  machine (`TermPf`); `gOf` sets it to `fun _ => True`. -/
  pf : AllocLabel → Prop := fun _ => True
  tys : AllocLabel → Option (Ty × Bool) := fun _ => none

def ol {α : Type} (o : Option α) : List α := o.toList

def lookupE (env : Env) (x : String) : Option (Ty × List Word) :=
  (env.find? (·.1 == x)).map (·.2)

def evalAt (env : Env) : At → Option (Ty × List Word)
  | .var x => lookupE env x
  | .lit n => some (.intS (.lit n), [cst (.num n)])
  | .unit  => some (.unit, [])

def close (σs : List Ty) (τ : Ty) : Ty := substTs σs 0 0 τ

/-- (Lend) A lendable cell type has no type variable: substitution leaves it alone. -/
theorem substTs_lendCellOK (σs : List Ty) (c d : Nat) : ∀ (τ : Ty), τ.lendCellOK = true → substTs σs c d τ = τ := by
  intro τ
  induction τ with
  | fix sg w => intro _; simp [substTs]
  | lanes sg w => intro _; simp [substTs]
  | prod a b iha ihb =>
      intro h
      simp only [Ty.lendCellOK, Bool.and_eq_true] at h
      simp only [substTs, iha h.1, ihb h.2]
  | _ => intro h; simp [Ty.lendCellOK] at h

/-- (Lend) `close` leaves a lendable cell type alone (`HavocStep.alloc` binds `τ` unclosed). -/
theorem close_lendCellOK (σs : List Ty) {τ : Ty} (h : τ.lendCellOK = true) : close σs τ = τ :=
  substTs_lendCellOK σs 0 0 τ h

def addrOf (w : Word) : Option Address :=
  match w.val with
  | .loc a _ => some a
  | _ => none

def toWFence : Fence → WeakMem.Fence
  | .ld => .ld | .st => .st | .full => .sy

def fenceS (s : St) (f : WeakMem.Fence) : St :=
  let w := cst (.num 0)
  { s with vs := (Promises.stepFence (mth s w w w) f).vs }

def addW (a b : Word) : Word :=
  match a.val, b.val with
  | .num n, .num m => cst (.num (n + m))
  | _, _ => cst .undef

def subW (a b : Word) : Word :=
  match a.val, b.val with
  | .num n, .num m => cst (.num (n - m))
  | _, _ => cst .undef

/-! ### Fixed-width integers

A `fix sg w` value is its `w`-bit two's-complement pattern, a `Nat` below
`2^w`; signedness matters only to `fval`.  Every result goes through `fmask`, so
it is a pattern again.  Lanes are little-endian: lane `j` of `x` is bits
`[w·j, w·j + w)`. -/

def pw2 (w : Wd) : Nat := 2 ^ w.bits
def fmask (w : Wd) (x : Nat) : Nat := x % pw2 w
theorem pw2_pos (w : Wd) : 0 < pw2 w := Nat.two_pow_pos _
theorem fmask_lt (w : Wd) (x : Nat) : fmask w x < pw2 w := Nat.mod_lt _ (pw2_pos w)

/-- The value of the `w`-bit pattern `x`, signed or not. -/
def fval (sg : Bool) (w : Wd) (x : Nat) : Int :=
  let m := fmask w x
  if sg && 2 * m ≥ pw2 w then (m : Int) - pw2 w else m
/-- The `w`-bit pattern of `z`, wrapping. -/
def fenc (w : Wd) (z : Int) : Nat := fmask w (z % (pw2 w : Int)).toNat
/-- What `cvt` reads a source word as: a `fix` by its value, anything else as its bits. -/
def srcVal : Ty → Nat → Int
  | .fix sg w, x => fval sg w x
  | _, x => x
def cvtN (t : Ty) (w : Wd) (x : Nat) : Nat := fenc w (srcVal t x)

def fopRaw (sg : Bool) (w : Wd) : FOp → Nat → Nat → Nat
  | .add, x, y => x + y
  | .sub, x, y => fenc w ((x : Int) - y)
  | .mul, x, y => x * y
  | .div, x, y => fenc w (Int.tdiv (fval sg w x) (fval sg w y))
  | .rem, x, y => fenc w (Int.tmod (fval sg w x) (fval sg w y))
  | .and, x, y => x &&& y
  | .or,  x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< (y % w.bits)
  | .shr, x, y => if sg then fenc w (fval sg w x >>> (y % w.bits)) else fmask w x >>> (y % w.bits)
def fopN (sg : Bool) (w : Wd) (o : FOp) (x y : Nat) : Nat := fmask w (fopRaw sg w o x y)

def fcmpN (sg : Bool) (w : Wd) (o : FCmp) (x y : Nat) : Nat :=
  let a := fval sg w x
  let b := fval sg w y
  let r : Bool := match o with
    | .eq => a == b | .ne => a != b | .lt => decide (a < b) | .le => decide (a ≤ b)
  if r then 1 else 0

def fop1N (sg : Bool) (w : Wd) : FOp1 → Nat → Nat
  | .not, x => fmask w (pw2 w - 1 - fmask w x)
  | .neg, x => fenc w (-(fval sg w x))

/-- Lane `j` of the word `x`. -/
def laneN (w : Wd) (x j : Nat) : Nat := fmask w (x / 2 ^ (w.bits * j))
/-- `x` with lane `j` replaced by `v`. -/
def setLaneN (w : Wd) (x j v : Nat) : Nat :=
  let sh := 2 ^ (w.bits * j)
  let x := x % 2 ^ 64
  x - laneN w x j * sh + fmask w v * sh

#guard fopN true .w8 .add 127 1 == 128                -- wraps to the pattern of -128
#guard fval true .w8 128 == -128
#guard fopN true .w8 .div (fenc .w8 (-7)) 2 == fenc .w8 (-3)
#guard fopN true .w8 .rem (fenc .w8 (-7)) 2 == fenc .w8 (-1)
#guard fopN false .w8 .div 7 0 == 0 && fopN false .w8 .rem 7 0 == 7
#guard fopN true .w8 .shr (fenc .w8 (-8)) 1 == fenc .w8 (-4)
#guard fopN false .w8 .shr 248 1 == 124
#guard fcmpN true .w8 .lt 255 0 == 1 && fcmpN false .w8 .lt 255 0 == 0
#guard cvtN (.fix true .w8) .w32 255 == 2 ^ 32 - 1     -- sign-extends
#guard cvtN (.fix false .w8) .w32 255 == 255           -- zero-extends
#guard cvtN .int .w8 300 == 44                         -- truncates
#guard fop1N true .w16 .neg 1 == 2 ^ 16 - 1 && fop1N false .w8 .not 0 == 255
#guard laneN .w8 0x0807060504030201 2 == 3
#guard setLaneN .w8 0x0807060504030201 2 0xff == 0x0807060504ff0201
#guard setLaneN .w16 0 3 0xabcd == 0xabcd000000000000

/-! ### 64-bit word primitives (swisstable) -/

def W64 : Nat := 2 ^ 64

/-- Byte `i` of `x`. -/
def byteAt (x i : Nat) : Nat := (x / 2 ^ (8 * i)) % 256

/-- Top bit of each of the 8 bytes of `x`, as an 8-bit mask. -/
def msb8 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (byteAt x i / 128) * 2 ^ i) 0

/-- Bit `i` set iff byte `i` of `x` equals `b`. -/
def eq8 (x b : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (if byteAt x i == b % 256 then 2 ^ i else 0)) 0

def ctz64 (x : Nat) : Nat :=
  let x := x % W64
  ((List.range 64).find? fun i => (x >>> i) % 2 == 1).getD 64

def popcnt64 (x : Nat) : Nat :=
  let x := x % W64
  (List.range 64).foldl (fun acc i => acc + (x >>> i) % 2) 0

def bitN (o : BitOp) (a b : Nat) : Nat :=
  let a := a % W64
  let b := b % W64
  match o with
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => (a <<< (b % 64)) % W64
  | .shr => a >>> (b % 64)
  | .wadd => (a + b) % W64
  | .wsub => (a + W64 - b) % W64
  | .wmul => (a * b) % W64
  | .mulhi => a * b / W64
  | .msb16 => msb8 a + 256 * msb8 b

def bit1N (o : BitOp1) (a : Nat) : Nat :=
  let a := a % W64
  match o with
  | .not => W64 - 1 - a
  | .ctz => ctz64 a
  | .popcnt => popcnt64 a

/-- `pcmpeqb` + `pmovmskb` on the 16 bytes `lo:hi`. -/
def vmatchN (lo hi b : Nat) : Nat := eq8 (lo % W64) b + 256 * eq8 (hi % W64) b

/-- Type and word offset of the component at field path `p`. -/
def compOff : Ty → List Nat → Option (Ty × Nat)
  | t, [] => some (t, 0)
  | .prod a _, 0 :: p => compOff a p
  | .prod a b, 1 :: p => do
      let us ← accs a
      let (c, o) ← compOff b p
      pure (c, nWords us + o)
  | _, _ => none

def isBoxed (t : Ty) : Bool := sumHead t && t.tier == .boxed

/-- Build a value of type `t` from arm `j` and payload `p`.  Niche and wide
tiers are pure (`ofArm`).  The boxed tier is a born-frozen
block: allocate `[tag, payload…]`, fill it with plain stores, `dmb ishst`, and
the value is the one-word reference — §8's publication pattern, so a reader who
gets the reference by any route sees the filled block. -/
def injM (g : G) (s : St) (t : Ty) (j : Nat) (p : List Word) : List (St × List Word) :=
  if isBoxed t then
    match (armsOf t)[j]?.bind accs with
    | some us =>
        let lbl := freshLabel g.lbase g.n g.i s.nalloc
        (alloc g.k g.arch lbl (.one :: us) (cst (.num j) :: p) s).map fun (s', pw) =>
          (if g.boxFence then fenceS s' .st else s', [pw])
    | none => []
  else ol ((ofArm t j p).map (s, ·))

/-- View a value of type `t` as (arm, payload).  For the boxed tier: load the
tag, then the arm's payload, both through the reference (address-dependent,
so no reader barrier — §3.5 property 3). -/
def projM (g : G) (s : St) (t : Ty) (ws : List Word) : List (St × Nat × List Word) :=
  if isBoxed t then
    match ws with
    | [pw] =>
        match addrOf pw with
        | some b =>
            (loadUnits g.arch pw b false [.one] 0 s).flatMap fun (s1, tw) =>
              match tw with
              | [tag] =>
                  match tag.val with
                  | .num j =>
                      match (armsOf t)[j]?.bind accs with
                      | some us => (loadUnits g.arch pw b false us 1 s1).map fun (s2, p) => (s2, j, p)
                      | none => []
                  | _ => []
              | _ => []
        | none => []
    | _ => []
  else ol ((asArm t ws).map fun (j, p) => (s, j, p))

/-- One operation: every outcome, as (state, runtime type, words).  `call` is
not here: it needs the frame stack. -/
def evalOp (g : G) (env : Env) (σs : List Ty) (s : St) : Op → List (St × Ty × List Word)
  | .atom a => ol ((evalAt env a).map fun (t, ws) => (s, t, ws))
  | .pair a b => ol do
      let (t, ws) ← evalAt env a
      let (u, us) ← evalAt env b
      pure (s, .prod t u, ws ++ us)
  | .inl τ a =>
      match evalAt env a with
      | some (t, ws) =>
          let S := Ty.sum t (close σs τ)
          (projM g s t ws).flatMap fun (s1, j, p) =>
            (injM g s1 S j p).map fun (s2, q) => (s2, S, q)
      | none => []
  | .inr τ a =>
      match evalAt env a with
      | some (t, ws) =>
          let τ' := close σs τ
          let S := Ty.sum τ' t
          (projM g s t ws).flatMap fun (s1, j, p) =>
            (injM g s1 S ((armsOf τ').length + j) p).map fun (s2, q) => (s2, S, q)
      | none => []
  | .add a b => ol do
      let (_, ws) ← evalAt env a
      let (_, us) ← evalAt env b
      match ws, us with
      | [x], [y] => pure (s, .int, [addW x y])
      | _, _ => none
  | .sub a b => ol do
      let (_, ws) ← evalAt env a
      let (_, us) ← evalAt env b
      match ws, us with
      | [x], [y] => pure (s, .int, [subW x y])
      | _, _ => none
  | .new a _ =>
      match evalAt env a with
      | none => []
      | some (t, ws) =>
          match accs t with
          | none => []
          | some us =>
              let lbl := freshLabel g.lbase g.n g.i s.nalloc
              (alloc g.k g.arch lbl us ws s).map fun (s', pw) => (s', .ptr .own t, [pw])
  | .isTy a τ => ol do
      let (_, ws) ← evalAt env a
      let pw ← ws.getLast?
      let τ' := close σs τ
      match pw.val with
      | .loc l _ => match g.tys l.label with
          | some (t, true) => if t == τ' then pure (s, .ptrOpt .pub τ', [pw])
                              else pure (s, .ptrOpt .pub τ', [cst .null])
          | _ => pure (s, .ptrOpt .pub τ', [cst .null])
      | _ => pure (s, .ptrOpt .pub τ', [cst .null])
  | .null μ τ => [(s, .ptrOpt μ (close σs τ), [cst .null])]
  -- (Dev) device memory: creation may fail (`null`); else a fresh label, zero-filled, then the release fence of
  -- `publish` (published at creation).
  | .devNew _ none τ =>
      match accs τ, zeroWords τ with
      | some us, some zs =>
          let lbl := freshLabel g.lbase g.n g.i s.nalloc
          (s, .ptrOpt .dev τ, [cst .null]) ::
            (alloc g.k g.arch lbl us (zs.map cst) s).map fun (s', pw) => (fenceS s' .st, .ptrOpt .dev τ, [pw])
      | _, _ => []
  -- (Dev, arrays R4) with a length: creation may fail (`null`); else a fresh label holding `k` zero-filled cells
  -- (`allocBuf`, as `newBuf`), then the release fence of `publish` (published at creation, as one cell).
  | .devNew _ (some len) τ =>
      match evalAt env len with
      | some (_, ws) =>
          match numOf ws, accs τ, zeroWords τ with
          | some k, some us, some zs =>
              let lbl := freshLabel g.lbase g.n g.i s.nalloc
              [(s, .ptrOpt .dev (.array (.lit k) τ), [cst .null]),
               (fenceS (allocBuf lbl (k * nWords us) (some zs) s).1 .st, .ptrOpt .dev (.array (.lit k) τ),
                [(allocBuf lbl (k * nWords us) (some zs) s).2])]
          | _, _, _ => []
      | none => []
  | .fold a τ => ol ((evalAt env a).map fun (_, ws) => (s, close σs τ, ws))
  | .publish a => ol do
      let (t, ws) ← evalAt env a
      match t with
      | .ptr _ u => pure (fenceS s .st, .ptr .pub u, ws)
      | .refine (.loc _ (.array n u)) ψ => pure (fenceS s .st, .refine (.loc .pub (.array n u)) ψ, ws)
      | _ => none
  -- `publish` with a region-mode result (D1): the same release fence.  Region
  -- ids are ghost at runtime (`lit 0`, as `region` binds them).
  | .intoRgn _ a => ol do
      let (t, ws) ← evalAt env a
      match t with
      | .ptr _ u => pure (fenceS s .st, .ptr (.rgn (.lit 0)) u, ws)
      | .refine (.loc _ (.array n u)) ψ => pure (fenceS s .st, .refine (.loc (.rgn (.lit 0)) (.array n u)) ψ, ws)
      | _ => none
  | .fld i a => ol do
      let (t, ws) ← evalAt env a
      let pw ← match ws with | [w] => some w | _ => none
      let (μ, u) ← cellOf t
      let (c1, c2) ← match unfold1 u with | .prod c1 c2 => some (c1, c2) | _ => none
      let off ← if i == 0 then some 0 else nWords <$> accs c1
      match pw.val with
      | .loc b g => pure (s, .loc μ (if i == 0 then c1 else c2),
                          [{ pw with val := .loc (offs b off) g }])
      | _ => none
  | .load acq a =>
      match evalAt env a with
      | some (t, [pw]) =>
          match cellOf t, addrOf pw with
          | some (_, u), some b =>
              let rt := if (wordOf t).isSome then Ty.int else u
              match accs u with
              | some us => (loadUnits g.arch pw b acq us 0 s).map fun (s', ws) => (s', rt, ws)
              | none => []
          | _, _ => []
      | _ => []
  | .store rel a v _ =>
      match evalAt env a, evalAt env v with
      | some (t, [pw]), some (_, ws) =>
          match cellOf t, addrOf pw with
          | some (_, u), some b =>
              match accs u with
              | some us => (storeUnits g.k g.arch pw b rel us ws 0 s).map (·, .unit, [])
              | none => []
          | _, _ => []
      | _, _ => []
  | .fence f => [(fenceS s (toWFence f), .unit, [])]
  | .mkWord _ P v _ =>
      if P.ghost then [(s, .prod (.word (.lit 0) P) (.tok (.lit 0) none), [])]  -- no runtime word
      else ol ((evalAt env v).map fun (_, ws) => (s, .word (.lit 0) P, ws))
  -- A pair: two words, moved as one granule (`Acc.two`: `stepLoadPair`,
  -- `stepStorePair`).  Reading one yields the plain `Int × Int`.
  | .mkWord2 _ P v0 v1 _ => ol do
      let (_, w0) ← evalAt env v0
      let (_, w1) ← evalAt env v1
      pure (s, .word2 (.lit 0) P, w0 ++ w1)
  | .ldp acq a _ _ =>
      match evalAt env a with
      | some (t, [pw]) =>
          if pairRef t then
            match addrOf pw with
            | some b =>
                (loadUnits g.arch pw b acq [.two] 0 s).map fun (s', ws) => (s', .prod .int .int, ws)
            | none => []
          else []
      | _ => []
  | .stp rel a v0 v1 _ =>
      match evalAt env a, evalAt env v0, evalAt env v1 with
      | some (t, [pw]), some (_, w0), some (_, w1) =>
          match word2Of t, addrOf pw with
          | some _, some b => (storeUnits g.k g.arch pw b rel [.two] (w0 ++ w1) 0 s).map (·, .unit, [])
          | _, _ => []
      | _, _, _ => []
  -- An epoch pair: laid out and moved exactly as a protocol pair is.
  | .mkEPair _ P v0 v1 => ol do
      let (_, w0) ← evalAt env v0
      let (_, w1) ← evalAt env v1
      pure (s, .epair (.lit 0) P, w0 ++ w1)
  -- A ticket lock: two words, dispenser then owner, both at `v`.
  | .mkTicket _ N P v _ =>
      ol ((evalAt env v).map fun (_, ws) => (s, .prod (.word (.lit 0) N) (.word (.lit 0) P), ws ++ ws))
  -- Acquisition by observation is a typing step: no instruction, a zero-width token.
  | .claim _ _ => [(s, .unit, [])]
  -- A fetch-op: one RMW (`Promises.stepRmw`) whose write is the value read
  -- combined with the operand, and whose result is the value read.  The
  -- operand goes in as `cas`'s new value does (`dataE`, register 1, which is
  -- also `dst`; the rule reads it before the load overwrites it).
  | .fetch o acq rel a v =>
      match evalAt env a, evalAt env v with
      | some (t, [pw]), some (_, [nw]) =>
          match addrOf pw with
          | some b =>
              (Promises.stepRmw g.k g.arch s.mem s.pairs (mth s pw nw nw) 1 b o.kind (dataE 1 nw)
                  [0] acq rel).map fun (mem', th') =>
                let rd := th'.regs 1
                ({ s with mem := mem', vs := th'.vs, promises := th'.promises,
                          undefs := s.undefs + countUndef [rd] }, fetchRtTy t, [rd])
          | none => []
      | _, _ => []
  | .pack a _ τ => ol ((evalAt env a).map fun (_, ws) => (s, close σs τ, ws))
  -- The witness is erased: the package is laid out as its guarded body is.
  | .packT a _ τ => ol ((evalAt env a).map fun (_, ws) => (s, close σs τ, ws))
  | .validate y => ol ((lookupE env y).map fun (t, ws) => (s, t, ws))
  | .call .. => []
  -- a spawn is a configuration step (`TermSpawnStep.StepX.spawn`), not a thread step.
  | .tcall .. => []
  -- (E1) an extern is a configuration step (`TermExtStep.Ext`), not a thread step.
  | .ext .. => []
  -- Capabilities are zero-width: lending and taking back are no-ops at runtime.
  | .borrow c _ => [(s, .cap c (.lit 0), [])]
  | .freeze _ => [(s, .cap .frz (.lit 0), [])]
  -- Fixed-width integers: pure.
  | .cvt sg w a => ol do
      let (t, ws) ← evalAt env a
      let x ← numOf ws
      pure (s, .fix sg w, [cst (.num (cvtN t w x))])
  | .toInt a => ol do
      let x ← numOf (← evalAt env a).2
      pure (s, .int, [cst (.num x)])
  | .asLanes sg w a => ol do
      let x ← numOf (← evalAt env a).2
      pure (s, .lanes sg w, [cst (.num (x % W64))])
  | .fop o a b => ol do
      let (t, ws) ← evalAt env a
      let (sg, w) ← fixOf t
      let x ← numOf ws
      let y ← numOf (← evalAt env b).2
      pure (s, .fix sg w, [cst (.num (fopN sg w o x y))])
  | .fcmp o a b => ol do
      let (t, ws) ← evalAt env a
      let (sg, w) ← fixOf t
      let x ← numOf ws
      let y ← numOf (← evalAt env b).2
      pure (s, .int, [cst (.num (fcmpN sg w o x y))])
  | .fop1 o a => ol do
      let (t, ws) ← evalAt env a
      let (sg, w) ← fixOf t
      let x ← numOf ws
      pure (s, .fix sg w, [cst (.num (fop1N sg w o x))])
  | .lane a j => ol do
      let (t, ws) ← evalAt env a
      let (sg, w) ← lanesOf t
      let x ← numOf ws
      let jj ← numOf (← evalAt env j).2
      pure (s, .fix sg w, [cst (.num (laneN w x (jj % w.lanes)))])
  | .setLane a j v => ol do
      let (t, ws) ← evalAt env a
      let (sg, w) ← lanesOf t
      let x ← numOf ws
      let jj ← numOf (← evalAt env j).2
      let y ← numOf (← evalAt env v).2
      pure (s, .lanes sg w, [cst (.num (setLaneN w x (jj % w.lanes) y))])
  -- Lanes of an own buffer.  In the model a lane store is the owner's word
  -- read-modify-write; compiled, it is one sub-word store.  They agree because
  -- nobody else can see the word (T3c's obligation).
  | .ldl b i =>
      match evalAt env b, evalAt env i with
      | some (t, [pw]), some (_, iws) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match lanesOf u with
              | some (sg, w) =>
                  (loadUnits g.arch pw (offs a (j / w.lanes)) false [.one] 0 s).filterMap fun (s1, old) =>
                    (numOf old).map fun x => (s1, .fix sg w, [cst (.num (laneN w x (j % w.lanes)))])
              | none => []
          | _, _, _ => []
      | _, _ => []
  | .ldlw b wi jl =>
      match evalAt env b, evalAt env wi, evalAt env jl with
      | some (t, [pw]), some (_, iws), some (_, jws) =>
          match bufElem t, numOf iws, numOf jws, addrOf pw with
          | some (_, u), some i, some j, some a =>
              match lanesOf u with
              | some (sg, w) =>
                  (loadUnits g.arch pw (offs a i) false [.one] 0 s).filterMap fun (s1, old) =>
                    (numOf old).map fun x => (s1, .fix sg w, [cst (.num (laneN w x (j % w.lanes)))])
              | none => []
          | _, _, _, _ => []
      | _, _, _ => []
  | .stlw b wi jl v =>
      match evalAt env b, evalAt env wi, evalAt env jl, evalAt env v with
      | some (t, [pw]), some (_, iws), some (_, jws), some (_, vs) =>
          match bufElem t, numOf iws, numOf jws, numOf vs, addrOf pw with
          | some (_, u), some i, some j, some y, some a =>
              match lanesOf u with
              | some (_, w) =>
                  (loadUnits g.arch pw (offs a i) false [.one] 0 s).flatMap fun (s1, old) =>
                    match numOf old with
                    | some x =>
                        (storeUnits g.k g.arch pw (offs a i) false [.one]
                            [cst (.num (setLaneN w x (j % w.lanes) y))] 0 s1).map fun s2 => (s2, .unit, [])
                    | none => []
              | none => []
          | _, _, _, _, _ => []
      | _, _, _, _ => []
  | .stl b i v =>
      match evalAt env b, evalAt env i, evalAt env v with
      | some (t, [pw]), some (_, iws), some (_, vs) =>
          match bufElem t, numOf iws, numOf vs, addrOf pw with
          | some (_, u), some j, some y, some a =>
              match lanesOf u with
              | some (_, w) =>
                  let a' := offs a (j / w.lanes)
                  (loadUnits g.arch pw a' false [.one] 0 s).flatMap fun (s1, old) =>
                    match numOf old with
                    | some x =>
                        (storeUnits g.k g.arch pw a' false [.one]
                            [cst (.num (setLaneN w x (j % w.lanes) y))] 0 s1).map fun s2 => (s2, .unit, [])
                    | none => []
              | none => []
          | _, _, _, _ => []
      | _, _, _ => []
  | .endBorrow _ => [(s, .unit, [])]
  -- `xchg`: a plain load then a plain store.  The checker allows it only on a
  -- cell this thread holds exclusively, so nothing can come between them.
  | .xchg a v =>
      match evalAt env a, evalAt env v with
      | some (t, [pw]), some (_, ws) =>
          match cellOf t, addrOf pw with
          | some (_, u), some b =>
              match accs u with
              | some us =>
                  (loadUnits g.arch pw b false us 0 s).flatMap fun (s1, old) =>
                    (storeUnits g.k g.arch pw b false us ws 0 s1).map fun s2 => (s2, u, old)
              | none => []
          | _, _ => []
      | _, _ => []
  -- A code value is the constant reference to the block's position in the program: label `i`, offset 0, tag 0
  -- (as a `ThreadId` refers to its box; the label is below `p.length`, where no cell is ever allocated).
  | .fnptr f =>
      match g.p.findIdx? (·.name == f), g.p.find? (·.name == f) with
      | some i, some d => [(s, .code d.argTy d.retTy (match d.kind with | .restricted f s ro _ => .restricted f s ro | _ => .plain),
          [cst (.loc ⟨i, 0⟩ 0)])]
      | _, _ => []
  | .callc .. => []
  | .rem a n => ol do
      let (_, ws) ← evalAt env a
      let (_, ns) ← evalAt env n
      let x ← numOf ws
      let m ← numOf ns
      if m == 0 then none else pure (s, .int, [cst (.num (x % m))])
  | .nameI a => ol ((evalAt env a).map fun (t, ws) => (s, t, ws))
  -- By-value slot access on an own buffer: the thread holds it exclusively, so
  -- `xchgAt` is a plain load then a plain store, like `xchg`.
  | .xchgAt b i v =>
      match evalAt env b, evalAt env i, evalAt env v with
      | some (t, [pw]), some (_, iws), some (_, xs) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match accs u with
              | some us =>
                  let a' := offs a (j * nWords us)
                  (loadUnits g.arch pw a' false us 0 s).flatMap fun (s1, old) =>
                    (storeUnits g.k g.arch pw a' false us xs 0 s1).map fun s2 => (s2, u, old)
              | none => []
          | _, _, _ => []
      | _, _, _ => []
  | .loadAt b i =>
      match evalAt env b, evalAt env i with
      | some (t, [pw]), some (_, iws) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match accs u with
              | some us =>
                  (loadUnits g.arch pw (offs a (j * nWords us)) false us 0 s).map fun (s1, old) =>
                    (s1, u, old)
              | none => []
          | _, _, _ => []
      | _, _ => []
  -- Pure 64-bit word primitives.
  | .bits o a b => ol do
      let x ← numOf (← evalAt env a).2
      let y ← numOf (← evalAt env b).2
      pure (s, .int, [cst (.num (bitN o x y))])
  | .bit1 o a => ol do
      let x ← numOf (← evalAt env a).2
      pure (s, .int, [cst (.num (bit1N o x))])
  | .vmatch lo hi b => ol do
      let x ← numOf (← evalAt env lo).2
      let y ← numOf (← evalAt env hi).2
      let z ← numOf (← evalAt env b).2
      pure (s, .int, [cst (.num (vmatchN x y z))])
  | .band a m => ol do
      let x ← numOf (← evalAt env a).2
      let y ← numOf (← evalAt env m).2
      pure (s, .int, [cst (.num ((x % W64) &&& y))])
  | .zero τ => ol do
      let τ' := close σs τ
      let z ← zeroWords τ'
      pure (s, τ', z.map cst)
  -- Field-path slot access: as `loadAt`/`xchgAt`, on the component's words only.
  | .xchgAtF b i p v =>
      match evalAt env b, evalAt env i, evalAt env v with
      | some (t, [pw]), some (_, iws), some (_, xs) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match accs u, compOff u p with
              | some us, some (c, o) =>
                  match accs c with
                  | some cs =>
                      let a' := offs a (j * nWords us + o)
                      (loadUnits g.arch pw a' false cs 0 s).flatMap fun (s1, old) =>
                        (storeUnits g.k g.arch pw a' false cs xs 0 s1).map fun s2 => (s2, c, old)
                  | none => []
              | _, _ => []
          | _, _, _ => []
      | _, _, _ => []
  | .loadAtF b i p =>
      match evalAt env b, evalAt env i with
      | some (t, [pw]), some (_, iws) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match accs u, compOff u p with
              | some us, some (c, o) =>
                  match accs c with
                  | some cs =>
                      (loadUnits g.arch pw (offs a (j * nWords us + o)) false cs 0 s).map
                        fun (s1, old) => (s1, c, old)
                  | none => []
              | _, _ => []
          | _, _, _ => []
      | _, _ => []
  -- §3.7 buffers.  A Zeroable element type is born initialised (zero messages);
  -- anything else is born `undef`, and only `bufInit` writes it.
  | .newBuf n τ => ol do
      let (_, ws) ← evalAt env n
      let k ← numOf ws
      let τ' := close σs τ
      let us ← accs τ'
      let w := nWords us
      let z := if zeroableIn [] [] τ' then zeroWords τ' else none
      let lbl := freshLabel g.lbase g.n g.i s.nalloc
      let (s', pw) := allocBuf lbl (k * w) z s
      let ini := if z.isSome then k else 0
      pure (s', .refine (.loc .own (.array (.lit k) τ')) (.ini (.lit ini)), [pw])
  | .idx b i => ol do
      let (t, ws) ← evalAt env b
      let pw ← match ws with | [w] => some w | _ => none
      let (_, iws) ← evalAt env i
      let j ← numOf iws
      let (μ, u) ← bufElem t
      let w ← nWords <$> accs u
      match pw.val with
      | .loc a gg => pure (s, .loc μ u, [{ pw with val := .loc (offs a (j * w)) gg }])
      | _ => none
  | .bufInit b i x =>
      match evalAt env b, evalAt env i, evalAt env x with
      | some (t, [pw]), some (_, iws), some (_, xs) =>
          match bufElem t, numOf iws, addrOf pw with
          | some (_, u), some j, some a =>
              match accs u, t with
              | some us, .refine (.loc μ (.array n _)) _ =>
                  (storeUnits g.k g.arch pw (offs a (j * nWords us)) false us xs 0 s).map
                    fun s' => (s', .refine (.loc μ (.array n u)) (.ini (.lit (j + 1))), [pw])
              | _, _ => []
          | _, _, _ => []
      | _, _, _ => []

def stOf (mem : Memory) (pairs : List Ts) (th : TTh) : St :=
  ⟨mem, pairs, th.vs, th.promises, th.nalloc, th.undefs⟩

def withS (th : TTh) (s : St) : TTh :=
  { th with vs := s.vs, promises := s.promises, nalloc := s.nalloc, undefs := s.undefs }

/-- Enter code block `f` (a call pushes the continuation first). -/
def enter (g : G) (th : TTh) (f : String) (ts : List Ty) (a : At) : Option TTh := do
  let d ← g.p.find? (·.name == f)
  let (_, ws) ← evalAt th.env a
  let σs' := (ts.map (close th.σs)).reverse
  pure { th with term := d.body, env := [(d.arg, close σs' d.argTy, ws)], σs := σs' }

/-- The frame a call to `f` at `ts` pushes, returning into `x` and then `e`. -/
def callFrame (g : G) (th : TTh) (f : String) (ts : List Ty) (x : String) (e : Expr) :
    Option Frame := do
  let d ← g.p.find? (·.name == f)
  pure ⟨x, e, th.env, th.σs, close (ts.map (close th.σs)).reverse d.retTy⟩

/-- The return type a code value's own runtime signature promises: a closure
call returns into the caller at the caller's rendition of the signature, not
the block's (24e).  The block may return a type that mentions its
environment's concrete type, which the caller knows only as the package's
variable — as `enter` rebinds an argument at the callee's rendition (F2). -/
def retOf : Ty → Ty → Ty
  | .code _ r _, _ => r
  | _, t => t

def isDone (th : TTh) : Bool :=
  match th.term, th.stack with
  | .ret _, [] => true
  | _, _ => false

/-- One step of one thread: every outcome. -/
def tstep (g : G) (mem : Memory) (pairs : List Ts) (th : TTh) :
    List (Memory × List Ts × TTh) :=
  let s := stOf mem pairs th
  let same (th' : TTh) : List (Memory × List Ts × TTh) := [(mem, pairs, th')]
  let bind (x : String) (t : Ty) (ws : List Word) (e : Expr) : TTh :=
    { th with term := e, env := (x, t, ws) :: th.env }
  match th.term with
  | .let_ x (.call f _ a ts) e =>
      ol (((callFrame g th f ts x e).bind fun fr =>
          enter g { th with stack := fr :: th.stack } f ts a).map
        fun th' => (mem, pairs, th'))
  | .let_ x (.callc f a) e =>
      match evalAt th.env f with
      | some (tf, [w]) =>
          match w.val with
          | .loc ca _ =>
              match g.p[ca.label]? with
              | some d =>
                  ol (((callFrame g th d.name [] x e).bind fun fr =>
                      enter g { th with stack := { fr with ty := retOf tf fr.ty } :: th.stack } d.name [] a).map
                    fun th' => (mem, pairs, th'))
              | none => []
          | _ => []
      | _ => []
  | .let_ x (.new a T) e =>
      (evalOp g th.env th.σs s (.new a T)).map fun (s', t, ws) =>
        let th' := withS (bind x t ws e) s'
        (s'.mem, s'.pairs, match T, ws.map (·.val) with
          | some T, [WeakMem.Val.loc l _] =>
              let u := close th.σs T
              { th' with tys := th.tys ++ [(l.label, u, u.wf 0 0 && (progTgts g.p).contains u)] }
          | _, _ => th')
  | .let_ x op e =>
      (evalOp g th.env th.σs s op).map fun (s', t, ws) =>
        (s'.mem, s'.pairs, withS (bind x t ws e) s')
  | .split a x y e =>
      match evalAt th.env a with
      | some (.prod u w, ws) =>
          match accs u with
          | some us =>
              let n := nWords us
              same { th with term := e, env := (y, w, ws.drop n) :: (x, u, ws.take n) :: th.env }
          | none => []
      | _ => []
  | .unpack a _ x e =>
      match evalAt th.env a with
      | some (.iex b, ws) => same (bind x b ws e)
      | _ => []
  -- The witness was erased; the variable is opaque in `e`, so any placeholder
  -- lays out the same.  `unit` stands in, in the value's type and the frame's.
  | .unpackT a _ x e =>
      match evalAt th.env a with
      | some (.tex _ b, ws) =>
          same { th with term := e, env := (x, Ty.substT 0 .unit b, ws) :: th.env, σs := .unit :: th.σs }
      | _ => []
  -- D1: opening a region publishes its cell (the release fence of `publish`);
  -- the token then gates the writes.
  | .region a _ pn tn e =>
      let s' := fenceS s .st
      let fenced (th' : TTh) : List (Memory × List Ts × TTh) := [(s'.mem, s'.pairs, withS th' s')]
      match evalAt th.env a with
      | some (.ptr _ u, ws) =>
          fenced { th with term := e,
                           env := (tn, .tok (.lit 0) none, []) :: (pn, .ptr (.rgn (.lit 0)) u, ws) :: th.env }
      | some (.refine (.loc _ u) ψ, ws) =>
          fenced { th with term := e,
                           env := (tn, .tok (.lit 0) none, []) ::
                                  (pn, .refine (.loc (.rgn (.lit 0)) u) ψ, ws) :: th.env }
      | _ => []
  | .openPub a _ pn cn e =>
      match evalAt th.env a with
      | some (.ptr _ u, ws) =>
          same { th with term := e,
                         env := (cn, .cap .pub (.lit 0), []) :: (pn, .ptr (.rgn (.lit 0)) u, ws) :: th.env }
      | _ => []
  | .case a x e₁ y e₂ =>
      match evalAt th.env a with
      | some (t@(.sum u w), ws) =>
          (projM g s t ws).flatMap fun (s1, j, p) =>
            let n := (armsOf u).length
            let (ty, j', x', e') := if j < n then (u, j, x, e₁) else (w, j - n, y, e₂)
            (injM g s1 ty j' p).map fun (s2, q) =>
              (s2.mem, s2.pairs, withS (bind x' ty q e') s2)
      | _ => []
  | .ifnull a e₁ y e₂ =>
      match evalAt th.env a with
      | some (.ptrOpt μ u, [w]) =>
          match w.val with
          | .null => same { th with term := e₁ }
          | .loc _ _ =>
              match μ, u with
              | .dev, .array n τ => same (bind y (.refine (.loc .dev (.array n τ)) (.ini n)) [w] e₂)
              | _, _ => same (bind y (.ptr μ u) [w] e₂)
          | _ => []
      | _ => []
  | .parity a _ ev od =>
      match evalAt th.env a with
      | some (_, [w]) =>
          match w.val with
          | .num n => same { th with term := if n % 2 == 0 then ev else od }
          | _ => []
      | _ => []
  | .iflt a b x lt ge =>
      -- (iflt) `x` := `a`'s word (re-typed at a fresh index statically); `lt` iff `a < b`.
      match evalAt th.env a, evalAt th.env b with
      | some (t, [w]), some (_, [y]) =>
          match w.val, y.val with
          | .num n, .num m => same { th with term := if n < m then lt else ge, env := (x, t, [w]) :: th.env }
          | _, _ => []
      | _, _ => []
  | .ifeq a b yes no =>
      match evalAt th.env a, evalAt th.env b with
      | some (_, [x]), some (_, [y]) =>
          match x.val, y.val with
          | .num n, .num m => same { th with term := if n == m then yes else no }
          | .loc a _, .loc b _ => same { th with term := if a.label == b.label then yes else no }
          | _, _ => []
      | _, _ => []
  -- The new value goes in as a store's does (`dataE`, register 1): a pointer
  -- is a register operand, so its view is a data dependency of the write and
  -- is published with it, exactly as `storeUnits` publishes a stored pointer's.
  -- Register 1 is also `dst`; the RMW reads its new value before the load
  -- overwrites it (`Promises.stepRmw`).
  | .cas acq rel w e v t ok fail =>
      match evalAt th.env w, evalAt th.env e, evalAt th.env v with
      | some (_, [pw]), some (_, [ew]), some (_, [nw]) =>
          match addrOf pw with
          | some b =>
              (Promises.stepRmw g.k g.arch mem pairs (mth s pw nw nw) 1 b (.cas ew.val) (dataE 1 nw)
                  [0] acq rel).map fun (mem', th') =>
                let rd := th'.regs 1
                let s' := { s with mem := mem', vs := th'.vs, promises := th'.promises,
                                   undefs := s.undefs + countUndef [rd] }
                let next := if rd.val == ew.val then bind t .unit [] ok else { th with term := fail }
                (mem', pairs, withS next s')
          | none => []
      | _, _, _ => []
  -- `casp`: `Promises.stepRmwPair` (CASP / `cmpxchg16b`); both halves must
  -- compare equal, and a failure writes nothing.  The new pair goes in as
  -- `cas`'s new value does (`dataE`, registers 1 and 2, which are also the
  -- destinations; the rule reads them before the load overwrites them).
  | .casp acq rel w e0 e1 v0 v1 t ok fail =>
      match evalAt th.env w, evalAt th.env e0, evalAt th.env e1, evalAt th.env v0, evalAt th.env v1 with
      | some (_, [pw]), some (_, [x0]), some (_, [x1]), some (_, [n0]), some (_, [n1]) =>
          match addrOf pw with
          | some b =>
              (Promises.stepRmwPair g.arch mem pairs (mth s pw n0 n1) 1 2 b x0.val x1.val
                  (dataE 1 n0) (dataE 2 n1) [0] acq rel).map fun (mem', pairs', th') =>
                let r0 := th'.regs 1
                let r1 := th'.regs 2
                let s' := { s with mem := mem', vs := th'.vs, promises := th'.promises,
                                   undefs := s.undefs + countUndef [r0, r1] }
                let next := if r0.val == x0.val && r1.val == x1.val then bind t .unit [] ok
                            else { th with term := fail }
                (mem', pairs', withS next s')
          | none => []
      | _, _, _, _, _ => []
  | .ret a =>
      match th.stack, evalAt th.env a with
      | f :: rest, some (_, ws) =>
          same { th with term := f.body, env := (f.x, f.ty, ws) :: f.env, σs := f.σs, stack := rest }
      | _, _ => []
  | .tail f _ a ts => ol ((enter g th f ts a).map fun th' => (mem, pairs, th'))

/-! ## §4 The machine

A configuration is shared memory plus threads.  A thread step is `tstep`.  A
promise step appends an arbitrary message `⟨a, v, w⟩` with `w` below its own
timestamp (Promises' `promiseViews`) and records it as outstanding.  After
every step the stepping thread must be *certified*: alone, it can reach a
state with no outstanding promises (Promises §2.4, thread-local because other
threads only raise views). -/

/-- A step at `let x = new a T in e`: an ordinary `let` step, but for the thread's allocation records. -/
theorem tstep_new_mem {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {x : String} {a : At}
    {T : Option Ty} {e : Expr} {r : Memory × List Ts × TTh} (ht : th.term = .let_ x (.new a T) e)
    (hr : r ∈ tstep g mem pairs th) :
    ∃ s' t ws, (s', t, ws) ∈ evalOp g th.env th.σs (stOf mem pairs th) (.new a T) ∧
      ∃ tys, r = (s'.mem, s'.pairs, { withS { th with term := e, env := (x, t, ws) :: th.env } s' with tys := tys }) := by
  simp only [tstep, ht, List.mem_map] at hr
  obtain ⟨⟨s', t, ws⟩, hin, rfl⟩ := hr
  refine ⟨s', t, ws, hin, ?_⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- An event of the machine: one output byte, or the exit code; the register accesses and the
device's moves (`Event.observable` picks the behaviour). -/
inductive Event
  | out (b : Nat) | exit (n : Nat)
  | mmioR (reg : Nat) (w : Wd) (mo : Mo) (v : Nat)
  | mmioW (reg : Nat) (w : Wd) (mo : Mo) (v : Nat)
  | devWrite (reg : Nat) (w : Wd) (v : Nat)   -- model-internal: the device updated a register
  | irq (line : Nat)                           -- model-internal: the device raised a line
  | devOut (w : Wd) (v : Nat)                  -- observable: a word the device DMA-read at a handoff
  deriving DecidableEq, Repr
def Event.observable : Event → Bool
  | .devWrite .. | .irq _ => false
  | _ => true
/-- The behaviour Kraken refines: CPU events and the device's DMA-read words. -/
def obsTrace (tr : List Event) : List Event := tr.filter Event.observable

/-- (E1) The exit event's code: `v % 256`, as `exit_group`'s status `v & 0xff`.
The future `exitAt` (`main`'s `ret`) must use this same function. -/
def exitCode (v : Nat) : Nat := v % 256

/-- The `Nat` of a `Val.num` word (0 otherwise). `TermRun.numOf : List Word → Option Nat` already exists [F TermRun.lean:395]. -/
def wordNum (w : Word) : Nat := match w.val with | .num n => n | _ => 0
/-- The device's last write to register `r` (reset value 0). -/
def lastDevWrite (tr : List Event) (r : Nat) : Nat :=
  (tr.reverse.findSome? fun e => match e with | .devWrite r' _ v => if r' = r then some v else none | _ => none).getD 0
/-- The number of CPU writes to register `r` so far: the device sees how many it has missed. -/
def mmioWCount (tr : List Event) (r : Nat) : Nat :=
  (tr.filter fun e => match e with | .mmioW r' .. => r' == r | _ => false).length
/-- The CPU's last write to register `r` (reset value 0). -/
def lastMmioW (tr : List Event) (r : Nat) : Nat :=
  (tr.reverse.findSome? fun e => match e with | .mmioW r' _ _ v => if r' = r then some v else none | _ => none).getD 0

/-- (WIN share) The second result word's number (a shared read's value). -/
def secondNum : List Word → Nat
  | [_, v] => wordNum v
  | _ => 0
/-- (WIN) The fourth result word's number (a read's value). -/
def fourthNum : List Word → Nat
  | [_, _, _, v] => wordNum v
  | _ => 0
/-- (WIN) The total choice of a run-time split point: `o` if in range and `2^k`-aligned, else `0`. -/
def splitPt (A o k : Nat) : Nat := if o ≤ A ∧ o % 2 ^ k = 0 then o else 0
/-- (WIN) A window read's check: in range and aligned to its width. -/
def winOk (w : Wd) (A o : Nat) : Bool := o + Wd.bits w / 8 ≤ A && o % (Wd.bits w / 8) == 0
/-- (WIN) The read's success flag word. -/
def winFlag (w : Wd) (A o : Nat) : Nat := if winOk w A o then 1 else 0
/-- (WIN) A checked window read: if it passes, the device's last write at `b + o`; else 0 (no access). -/
def winRd (tr : List Event) (w : Wd) (b A o : Nat) : Nat :=
  if winOk w A o then lastDevWrite tr (b + o) % 2 ^ Wd.bits w else 0

/-- The result words an extern may bind (replaces `ExtName.res`): determined for every arm but `devChoice`, which admits
every `w`-bit value. Results are fresh constants (view 0, `ExtArmZ.ext_shape`), width-reduced to the handle's width. -/
def _root_.CoreTerm.ExtName.Admits : ExtName → Nat → List Word → List Event → List Word → Prop
  | .current, i, _, _, rs => rs = [cst (.num i)]
  | .mmioR w _ _, _, [r], tr, rs => rs = [cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]
  | .mmioW _ _ _, _, [r, _], _, rs => rs = [cst (.num (wordNum r))]
  | .regAt _ _ _ st _ k, _, [b], _, rs => rs = [cst (.num (wordNum b + k * st)), cst (.num (wordNum b))]
  | .mmioRD _ w _ _, _, [_, r], tr, rs =>
      rs = [cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]
  | .mmioWD _ _ _ _, _, [_, r, _], _, rs => rs = [cst (.num (wordNum r))]
  | .regAtD _ _ _ _ st _ k, _, [b], _, rs => rs = [cst (.num (wordNum b + k * st)), cst (.num (wordNum b))]
  | .winSplit .., _, [b, o], _, rs => rs = [cst (.num (wordNum b)), cst (.num (wordNum b + wordNum o))]
  | .winReg .., _, [b], _, rs => rs = [cst (.num (wordNum b))]
  | .winSplitD _ _ _ _ _ k, _, [b, A, o], _, rs => rs = [cst (.num (wordNum b)),
      cst (.num (splitPt (wordNum A) (wordNum o) k)), cst (.num (wordNum b + splitPt (wordNum A) (wordNum o) k)),
      cst (.num (wordNum A - splitPt (wordNum A) (wordNum o) k))]
  | .winReadAtD _ _ _ _ _ w _ _, _, [b, A, o], tr, rs => rs = [cst (.num (wordNum b)), cst (.num (wordNum A)),
      cst (.num (winFlag w (wordNum A) (wordNum o))), cst (.num (winRd tr w (wordNum b) (wordNum A) (wordNum o)))]
  | .winShare .., _, [b, A], _, rs => rs = [cst (.num (wordNum b)), cst (.num (wordNum A))]
  | .winReadS _ _ _ _ _ w _ _, _, [b, A, o], tr, rs =>
      rs = [cst (.num (winFlag w (wordNum A) (wordNum o))), cst (.num (winRd tr w (wordNum b) (wordNum A) (wordNum o)))]
  | .regShare .., _, [r], _, rs => rs = [cst (.num (wordNum r))]
  | .mmioRS _ w _ _, _, [r], tr, rs => rs = [cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]
  | .mmioWS _ _ _ _, _, [r, _], _, rs => rs = [cst (.num (wordNum r))]
  | .devRecv w, _, [r], tr, rs => rs = [cst (.num (wordNum r)), cst (.num (mmioWCount tr (wordNum r) % 2 ^ Wd.bits .w64)),
      cst (.num (lastMmioW tr (wordNum r) % 2 ^ Wd.bits w))]
  | .busWord, _, [b], _, rs => rs = [cst (.num (wordNum b)), cst (.num (wordNum b % 2 ^ Wd.bits .w64))]
  | .devChoice w, _, _, _, rs => ∃ v, v < 2 ^ Wd.bits w ∧ rs = [cst (.num v)]
  | .devMap .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]
  | .devMapR .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]   -- (devMapR) as `devMap`
  | .counter, _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]   -- (counter) any 64-bit value
  -- (Lend) `lend`: the token word 0 and a bus word the run chooses. `lnNew`/`takeBack` return an own
  -- buffer, so they have NO extern step (the catch-all would bind `[]` at an own type): `HavocStep.alloc` is their move.
  | .lend .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num 0), cst (.num v)]
  | .lnNew .., _, _, _, _ | .takeBack .., _, _, _, _ => False
  | .lnTry .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]   -- (Lend) as `devMapR`
  | .lendTry .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]   -- (lendTry) as `lnTry`
  | .devMapO .., _, _, _, rs => ∃ v, v < 2 ^ Wd.bits .w64 ∧ rs = [cst (.num v)]   -- (devMapO) as `devMapR`
  | _, _, _, _, rs => rs = []

/-- The same as an exact list, for the computable `extSteps` (certificates) and the explorer; `mem_resultsL : rs ∈
n.resultsL i ws tr ↔ n.Admits i ws tr rs`. `devChoice w`'s `2 ^ bits w` list is never enumerated by certificates (`devChoice` ∈
`ExtNeedsNoProm`, so `extSteps` returns `[]` there). (arrays, P2) `devMap`'s `2 ^ 64` list is never enumerated when
certifying either, although `devMap` is not in `ExtNeedsNoProm`: the certifying paths (`certB`, `soloWrites`, `soloOpen`) take
extern moves through `extStepsX`, which offers only map's failure result `0`, and the explorer through `extRs`. Both lists
exist for `mem_resultsL` only. -/
def _root_.CoreTerm.ExtName.resultsL : ExtName → Nat → List Word → List Event → List (List Word)
  | .current, i, _, _ => [[cst (.num i)]]
  | .mmioR w _ _, _, [r], tr => [[cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]]
  | .mmioW _ _ _, _, [r, _], _ => [[cst (.num (wordNum r))]]
  | .regAt _ _ _ st _ k, _, [b], _ => [[cst (.num (wordNum b + k * st)), cst (.num (wordNum b))]]
  | .mmioRD _ w _ _, _, [_, r], tr =>
      [[cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]]
  | .mmioWD _ _ _ _, _, [_, r, _], _ => [[cst (.num (wordNum r))]]
  | .regAtD _ _ _ _ st _ k, _, [b], _ => [[cst (.num (wordNum b + k * st)), cst (.num (wordNum b))]]
  | .winSplit .., _, [b, o], _ => [[cst (.num (wordNum b)), cst (.num (wordNum b + wordNum o))]]
  | .winReg .., _, [b], _ => [[cst (.num (wordNum b))]]
  | .winSplitD _ _ _ _ _ k, _, [b, A, o], _ => [[cst (.num (wordNum b)),
      cst (.num (splitPt (wordNum A) (wordNum o) k)), cst (.num (wordNum b + splitPt (wordNum A) (wordNum o) k)),
      cst (.num (wordNum A - splitPt (wordNum A) (wordNum o) k))]]
  | .winReadAtD _ _ _ _ _ w _ _, _, [b, A, o], tr => [[cst (.num (wordNum b)), cst (.num (wordNum A)),
      cst (.num (winFlag w (wordNum A) (wordNum o))), cst (.num (winRd tr w (wordNum b) (wordNum A) (wordNum o)))]]
  | .winShare .., _, [b, A], _ => [[cst (.num (wordNum b)), cst (.num (wordNum A))]]
  | .winReadS _ _ _ _ _ w _ _, _, [b, A, o], tr =>
      [[cst (.num (winFlag w (wordNum A) (wordNum o))), cst (.num (winRd tr w (wordNum b) (wordNum A) (wordNum o)))]]
  | .regShare .., _, [r], _ => [[cst (.num (wordNum r))]]
  | .mmioRS _ w _ _, _, [r], tr => [[cst (.num (wordNum r)), cst (.num (lastDevWrite tr (wordNum r) % 2 ^ Wd.bits w))]]
  | .mmioWS _ _ _ _, _, [r, _], _ => [[cst (.num (wordNum r))]]
  | .devRecv w, _, [r], tr => [[cst (.num (wordNum r)), cst (.num (mmioWCount tr (wordNum r) % 2 ^ Wd.bits .w64)),
      cst (.num (lastMmioW tr (wordNum r) % 2 ^ Wd.bits w))]]
  | .busWord, _, [b], _ => [[cst (.num (wordNum b)), cst (.num (wordNum b % 2 ^ Wd.bits .w64))]]
  | .devChoice w, _, _, _ => (List.range (2 ^ Wd.bits w)).map fun v => [cst (.num v)]
  | .devMap .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]
  | .devMapR .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]
  | .counter, _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]
  | .lend .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num 0), cst (.num v)]
  | .lnNew .., _, _, _ | .takeBack .., _, _, _ => []
  | .lnTry .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]
  | .lendTry .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]   -- (lendTry) as `lnTry`
  | .devMapO .., _, _, _ => (List.range (2 ^ Wd.bits .w64)).map fun v => [cst (.num v)]   -- (devMapO) as `devMapR`
  | _, _, _, _ => [[]]

theorem mem_resultsL (n : ExtName) (i : Nat) (ws : List Word) (tr : List Event) (rs : List Word) :
    rs ∈ n.resultsL i ws tr ↔ n.Admits i ws tr rs := by
  cases n <;> rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
    simp [CoreTerm.ExtName.resultsL, CoreTerm.ExtName.Admits, eq_comm]

/-- The results of every extern but `current` are numeric constants. -/
theorem resultsL_num {n : ExtName} {i : Nat} {ws : List Word} {tr : List Event} {rs : List Word}
    (hn : n ≠ .current) (h : rs ∈ n.resultsL i ws tr) : ∀ w ∈ rs, ∃ m, w = cst (.num m) := by
  intro w hw
  cases n <;> rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
    simp [CoreTerm.ExtName.resultsL] at h hn <;> (try subst h) <;> (try obtain ⟨v, -, rfl⟩ := h) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false] at hw) <;>
    (try rcases hw with rfl | rfl | rfl | rfl) <;> (try subst hw) <;> exact ⟨_, rfl⟩

/-- The events an extern step appends, from its argument and result words. -/
def _root_.CoreTerm.ExtName.events : ExtName → List Word → List Word → List Event
  | .emit, [w], _ => match w.val with | .num b => [.out b] | _ => []            -- verbatim as today (Ext_iff_old)
  | .exitEv, [w], _ => match w.val with | .num v => [.exit (exitCode v)] | _ => []
  | .mmioR w _ mo, [r], [_, v] => [.mmioR (wordNum r) w mo (wordNum v)]
  | .mmioW w _ mo, [r, v], _ => [.mmioW (wordNum r) w mo (wordNum v)]
  | .mmioRD _ w _ mo, [_, r], [_, v] => [.mmioR (wordNum r) w mo (wordNum v)]
  | .mmioWD _ w _ mo, [_, r, v], _ => [.mmioW (wordNum r) w mo (wordNum v)]
  | .winReadAtD _ _ _ _ _ w racc mo, [b, A, o], rs =>
      if winOk w (wordNum A) (wordNum o) then [.mmioR (wordNum b + wordNum o) w mo (fourthNum rs)] else []
  | .winReadS _ _ _ _ _ w racc mo, [b, A, o], rs =>
      if winOk w (wordNum A) (wordNum o) then [.mmioR (wordNum b + wordNum o) w mo (secondNum rs)] else []
  | .mmioRS _ w _ mo, [r], [_, v] => [.mmioR (wordNum r) w mo (wordNum v)]
  | .mmioWS _ w _ mo, [r, v], _ => [.mmioW (wordNum r) w mo (wordNum v)]
  | .devWrite w, [r, v], _ => [.devWrite (wordNum r) w (wordNum v)]
  | .devWriteE w, [r, v], _ => [.devWrite (wordNum r) w (wordNum v)]
  | .devIrq, [l], _ => [.irq (wordNum l)]
  | .devOut w, [v], _ => [.devOut w (wordNum v)]
  | _, _, _ => []

structure Cfg where
  mem   : Memory
  pairs : List Ts := []
  ths   : Array TTh
  /-- labels allocated before the run -/
  lbase : Nat := 0
  /-- (Dev) the start's reserved device labels `devLo .. devLo+nDev-1` (below `lbase`; memory-free) -/
  devLo : Nat := 0
  nDev : Nat := 0
  /-- see `G.boxFence` -/
  boxFence : Bool := true
  /-- (E1) the observable events so far, oldest first (`TermExtStep.Ext` appends) -/
  trace : List Event := []

/-- The retired label stripe width (`G.n`): the constant `1`, no bound on threads or labels.  `freshLabel` ignores
it, and there is no thread maximum; the field `G.n` is kept only for its many uses. -/
def Cfg.n (_c : Cfg) : Nat := 1

theorem Cfg.n_pos (c : Cfg) : 0 < c.n := Nat.one_pos

def tysOf (c : Cfg) (l : AllocLabel) : Option (Ty × Bool) :=
  c.ths.toList.findSome? fun th => (th.tys.find? (·.1 == l)).map (·.2)

/-- (Dev) `l` is one of the configuration's reserved device labels `devLo .. devLo+nDev-1`. -/
def Cfg.InDev (c : Cfg) (l : Nat) : Prop := c.devLo ≤ l ∧ l < c.devLo + c.nDev

/-- (Dev) With `nDev = 0` there are no device labels. -/
theorem Cfg.not_inDev_of_nDev {c : Cfg} (h : c.nDev = 0) (l : Nat) : ¬ c.InDev l := by
  unfold Cfg.InDev; rw [h, Nat.add_zero]; exact fun ⟨h1, h2⟩ => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1 h2)

def gOf (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : G :=
  ⟨p, k, arch, c.n, i, c.lbase, c.boxFence, fun _ => False, fun _ => True, tysOf c⟩

def threadSteps (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | none => []
  | some th =>
      (tstep (gOf p k arch c i) c.mem c.pairs th).map fun (mem, pairs, th') =>
        { c with mem := mem, pairs := pairs, ths := c.ths.set! i th' }

def promise (c : Cfg) (i : Nat) (a : Address) (v : Val) (w : Ts) : Cfg :=
  match c.ths[i]? with
  | none => c
  | some th =>
      { c with mem := c.mem.push ⟨a, v, w⟩
               ths := c.ths.set! i { th with promises := th.promises ++ [c.mem.size] } }

/-- (E2) `current()`: the thread's box (a constant reference), allocated on first use; the allocation is
machine-invisible but for `nalloc` (no view, no fence; the cell is ghost). -/
def curCfg (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr) : Cfg :=
  match th.tidLbl with
  | some l => { c with ths := c.ths.set! i { th with term := e, env := (x, .tid, [cst (.loc ⟨l, 0⟩ 0)]) :: th.env } }
  | none =>
    let l := freshLabel c.lbase c.n i th.nalloc
    { c with ths := c.ths.set! i { th with
        nalloc := th.nalloc + 1, tidLbl := some l, term := e,
        env := (x, .tid, [cst (.loc ⟨l, 0⟩ 0)]) :: th.env } }

/-- The thread a `ThreadId` word names: the word is its box `cst (.loc ⟨l, 0⟩ 0)` and `l` is that thread's `tidLbl`.
(Named `thrOfTid`, not `tidOf`: `CoreTerm.tidOf : Ty → Bool` exists [F CoreTerm.lean:1250] and an overload would make `simp`
ambiguous.) -/
def thrOfTid (c : Cfg) (w : Word) : Option Nat :=
  match w.val with
  | .loc ⟨l, 0⟩ 0 => (List.range c.ths.size).find? fun j => (c.ths[j]?.bind (·.tidLbl)) == some l
  | _ => none
/-- What an `unpark` publishes: the caller's release view (`Promises.mstoreView … true` with no dependency). -/
def relView (vs : VState) : Ts := max vs.vRelSt (max vs.vRd vs.vWr)
/-- Thread `j` gets a permit carrying `v`, joined with any permit it holds (no such thread: unchanged). -/
def setPermit (c : Cfg) (j : Nat) (v : Ts) : Cfg :=
  match c.ths[j]? with
  | some th => { c with ths := c.ths.set! j { th with permit := some (max (th.permit.getD 0) v) } }
  | none => c
/-- `park`/`unpark` are NOT in it: today they are prelude `ret ()` thread steps legal with outstanding
promises, and a promise premise would remove those executions from `StepsE` (a weakening of the safety roots). -/
def _root_.CoreTerm.ExtName.isChoice : ExtName → Bool | .devChoice _ => true | _ => false
def ExtNeedsNoProm (n : ExtName) (th : TTh) : Prop :=
  n = .exitEv ∨ (n = .current ∧ th.tidLbl = none) ∨ n.isChoice = true ∨ n = .emit      -- decidable, as today
-- `devChoice` adds a promise premise only on its own new arm (no old run is lost by this arm):
-- a device thread chooses with no promise outstanding, so certificates (`extSteps`) never expand the `2 ^ w` result list.
-- Note: this is a restriction on the hostile device model — no device promise spans a `devChoice` — i.e. the
-- device cannot make a store visible early whose value depends on a choice not yet made; certification already imposes it
-- (a promise must be dischargeable alone, and `extSteps` stops at a choice), so no further behaviour is lost.
-- `emit` is a promise premise too: an `emit` is taken only with no promise of its thread
-- outstanding, in a run (`Ext`, `extSuccs`) and in a certificate (`extSteps` is `[]` at an `emit`: no certificate passes
-- one). This REMOVES old executions — a store promised before a later `emit` of the same thread (`LBE` below) — so the
-- ∀-finals stay true. Device `devOut`/`mmioW` are NOT in it.
/-- `park` is a THREAD move only with a permit; every other extern always is. Used by `ExtBy` and the explorer (`extSuccs`), NOT
by `Ext`, `extSteps` or `Solo` (certificates pass `park` regardless): as a safety step a permit-less `park` return is always available (a spurious wake), so `StepsE` covers every
execution and `machineE_run_stepsE` stays exact. -/
def ExtEnabled (n : ExtName) (th : TTh) : Prop := n ≠ .park ∨ th.permit.isSome = true
/-- `park` clears the permit; if it held `some v` it acquires `v` as an acquire load acquires its message view
(`vRd` and `vPreBase` joined; no location, so `coh` unchanged) (the view is capped at the memory size; on runs from a start `c0` with `ViewInv c0` whose permits are bounded (`PermV c0`), e.g. `startW`, the cap never applies: `TermPermit.permit_le_size`). -/
def parkVs (n : Nat) (th : TTh) : VState :=
  match th.permit with
  | some v => { th.vs with vRd := max th.vs.vRd (min v n), vPreBase := max th.vs.vPreBase (min v n) }
  | none => th.vs
/-- The configuration after thread `i` (`th`, at `let x = ext n a in e`, argument words `ws`) takes the extern step with
result words `rs`: `current` is `curCfg` (unchanged); otherwise `x := rs`, the events of `(ws, rs)` are appended, and
`park` clears the caller's permit, acquiring its view (`parkVs`). ONLY thread `i` changes (its view and permit may change
by `park`); the frame lemmas `extSteps_frame`/`_thread`/`_self`/`_shape` generalise to allow that; `unpark`'s effect on
the other thread is `wake`, applied by `Ext`/`ExtBy` but not by certificates. -/
def extCfg (c : Cfg) (i : Nat) (th : TTh) (x : String) (n : ExtName) (e : Expr) (ws rs : List Word) : Cfg :=
  match n with
  | .current => curCfg c i th x e
  | _ => { c with ths := c.ths.set! i { th with term := e, env := (x, n.sig.2, rs) :: th.env,
                                                vs := if n = .park then parkVs c.mem.size th else th.vs,
                                                permit := if n = .park then none else th.permit },
                  trace := c.trace ++ n.events ws rs }
/-- `unpark t` by thread `i` with release view `v`: the thread `t` names gets a permit carrying `v`, or view 0 if it
is `i` itself (program order already orders its own accesses). -/
def wake (c : Cfg) (i : Nat) (v : Ts) (n : ExtName) (ws : List Word) : Cfg :=
  match n, ws with
  | .unpark, [t] => match thrOfTid c t with | some j => setPermit c j (if j = i then 0 else v) | none => c
  | _, _ => c

/-- `ExtNeedsNoProm` is decidable (see its comment above: `exitEv`, a boxless `current()` (C: a `current()`
whose thread already has its box only reads it, so a certificate may take it; the first `current()` allocates
and stays uncertified); a device choice; an `emit`). -/
instance (n : ExtName) (th : TTh) : Decidable (ExtNeedsNoProm n th) := by unfold ExtNeedsNoProm; infer_instance

instance (n : ExtName) (th : TTh) : Decidable (ExtEnabled n th) := by unfold ExtEnabled; infer_instance

/-- The uncertified extern move of thread `i`, as a certificate may take it: none for the calls of
`ExtNeedsNoProm`; otherwise `extCfg`, once per result list of `resultsL`. -/
def extSteps (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext n a) e =>
        if ExtNeedsNoProm n th then [] else
        match evalAt th.env a with | some (_, ws) => (n.resultsL i ws c.trace).map (extCfg c i th x n e ws ·) | none => []
    | _ => []
  | none => []

/-! ### (Dev) Havoc reads of device memory

A CPU read of a `.dev` cell may return any value of the cell's type.  The read changes no memory, no
promise and no view (an acquire read of device memory orders nothing).  `cas`/`fetch` on a
32/64-bit `.dev` cell: a havoc read, then a plain store (`Promises.stepStore`: append or fulfil), with no
adjacency to the read.  These moves are in addition to the exact arms of `tstep`; they only add runs.
A program creates device memory with `devNew` (published at creation); a device-mode reference, created or
given in a start state, is read as a havoc read. -/

/-- (Dev) The results of `devNew`: creation fails (`null`, nothing changes), or a fresh label is allocated with zero
cells and the release fence of `publish` follows; (arrays R4) with a length `k`, creation fails (`null` at
`Ptr? dev (Array k τ)`) or a fresh label holding `k` zero-filled cells (`allocBuf`) and the same fence. -/
theorem evalOp_devNew {g : G} {env : Env} {σs : List Ty} {s : St} {hd : At} {l : Option At} {τ : Ty}
    {r : St × Ty × List Word} (h : r ∈ evalOp g env σs s (.devNew hd l τ)) :
    r = (s, .ptrOpt .dev τ, [cst .null]) ∨
      (∃ us zs s' pw, l = none ∧ accs τ = some us ∧ zeroWords τ = some zs ∧
        (s', pw) ∈ alloc g.k g.arch (freshLabel g.lbase g.n g.i s.nalloc) us (zs.map cst) s ∧
        r = (fenceS s' .st, .ptrOpt .dev τ, [pw])) ∨
      ∃ k us zs, (∃ len t ws, l = some len ∧ evalAt env len = some (t, ws) ∧ numOf ws = some k) ∧
        accs τ = some us ∧ zeroWords τ = some zs ∧
        (r = (s, .ptrOpt .dev (.array (.lit k) τ), [cst .null]) ∨
          r = (fenceS (allocBuf (freshLabel g.lbase g.n g.i s.nalloc) (k * nWords us) (some zs) s).1 .st,
            .ptrOpt .dev (.array (.lit k) τ),
            [(allocBuf (freshLabel g.lbase g.n g.i s.nalloc) (k * nWords us) (some zs) s).2])) := by
  cases l with
  | some len =>
    simp only [evalOp] at h
    rcases hev : evalAt env len with _ | ⟨t, ws⟩ <;> simp only [hev, List.not_mem_nil] at h
    rcases hk : numOf ws with _ | k <;> rcases hu : accs τ with _ | us <;>
      rcases hz : zeroWords τ with _ | zs <;> simp only [hk, hu, hz, List.not_mem_nil] at h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    exact .inr (.inr ⟨k, us, zs, ⟨len, t, ws, rfl, hev, hk⟩, rfl, rfl, h⟩)
  | none =>
    simp only [evalOp] at h
    split at h
    · rename_i us zs hu hz
      simp only [List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨⟨s', pw⟩, hx, rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨us, zs, s', pw, rfl, hu, hz, hx, rfl⟩)
    · simp at h

/-- (Dev) The words a havoc read of a cell of type `u` may return: one `⟨.num n, 0, 0⟩` per fixed-width
leaf, `n` in the leaf's range. -/
def HavocW : Ty → List Word → Prop
  | .fix _ w, ws => ∃ n, n < pw2 w ∧ ws = [⟨.num n, 0, 0⟩]
  | .prod a b, ws => ∃ ws1 ws2, ws = ws1 ++ ws2 ∧ HavocW a ws1 ∧ HavocW b ws2
  | _, _ => False

/-- (Lend) The words a take-back may leave in a cell of type `u`: `HavocW`'s fix/prod arms plus a lanes arm
(one number word, unbounded, as `VR`'s lanes arm). -/
def TakeW : Ty → List Word → Prop
  | .fix _ w, ws => ∃ n, n < pw2 w ∧ ws = [⟨.num n, 0, 0⟩]
  | .lanes _ _, ws => ∃ n, ws = [⟨.num n, 0, 0⟩]
  | .prod a b, ws => ∃ ws1 ws2, ws = ws1 ++ ws2 ∧ TakeW a ws1 ∧ TakeW b ws2
  | _, _ => False

/-- (Dev) Thread `i` takes a havoc move from `c` to the second configuration. -/
inductive HavocStep (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : Cfg → Prop
  /-- `let x = load a in e` at a `.dev` cell: `x` is bound to havoc words. -/
  | load {th : TTh} {x : String} {acq : Bool} {a : At} {e : Expr} {t u : Ty} {pw : Word} {b : Address}
      {ws : List Word} :
      c.ths[i]? = some th → th.term = .let_ x (.load acq a) e →
      evalAt th.env a = some (t, [pw]) → addrOf pw = some b → cellOf t = some (.dev, u) →
      u.devMemCellOK = true → HavocW u ws →
      HavocStep k arch c i { c with ths := c.ths.set! i { th with term := e, env := (x, u, ws) :: th.env } }
  /-- `cas` at a `.dev` cell, the havoc value equal to the expected one: store the new value. -/
  | casEq {th : TTh} {acq rel : Bool} {w ea v : At} {tv : String} {ok fail : Expr} {t te tn : Ty} {sg : Bool}
      {wd : Wd} {pw ew nw : Word} {b : Address} {n : Nat} {mem' : Memory} {th' : Promises.Thread}:
      c.ths[i]? = some th → th.term = .cas acq rel w ea v tv ok fail →
      evalAt th.env w = some (t, [pw]) → evalAt th.env ea = some (te, [ew]) → evalAt th.env v = some (tn, [nw]) →
      addrOf pw = some b → cellOf t = some (.dev, .fix sg wd) → wd.wide32 = true → n < pw2 wd →
      ew.val = .num n →
      (mem', th') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b (dataE 1 nw) [0] rel →
      HavocStep k arch c i
        { c with mem := mem',
                 ths := c.ths.set! i { th with term := ok, env := (tv, .unit, []) :: th.env, vs := th'.vs, promises := th'.promises } }
  /-- `cas` at a `.dev` cell, the havoc value different from the expected one: fail, nothing stored. -/
  | casNe {th : TTh} {acq rel : Bool} {w ea v : At} {tv : String} {ok fail : Expr} {t te tn : Ty} {sg : Bool}
      {wd : Wd} {pw ew nw : Word} {b : Address} {n : Nat} :
      c.ths[i]? = some th → th.term = .cas acq rel w ea v tv ok fail →
      evalAt th.env w = some (t, [pw]) → evalAt th.env ea = some (te, [ew]) → evalAt th.env v = some (tn, [nw]) →
      addrOf pw = some b → cellOf t = some (.dev, .fix sg wd) → wd.wide32 = true → n < pw2 wd →
      ew.val ≠ .num n →
      HavocStep k arch c i { c with ths := c.ths.set! i { th with term := fail } }
  /-- `let x = fetch o a v in e` at a `.dev` cell: havoc read `n`, store `o n v`, `x` is bound to `n`. -/
  | fetch {th : TTh} {x : String} {o : FetchOp} {acq rel : Bool} {a v : At} {e : Expr} {t tn : Ty} {sg : Bool}
      {wd : Wd} {pw nw : Word} {b : Address} {n : Nat} {mem' : Memory} {th' : Promises.Thread}:
      c.ths[i]? = some th → th.term = .let_ x (.fetch o acq rel a v) e →
      evalAt th.env a = some (t, [pw]) → evalAt th.env v = some (tn, [nw]) →
      addrOf pw = some b → cellOf t = some (.dev, .fix sg wd) → wd.wide32 = true → n < pw2 wd →
      (mem', th') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b
          (.const (o.kind.apply (.num n) nw.val)) [0] rel →
      HavocStep k arch c i
        { c with mem := mem',
                 ths := c.ths.set! i { th with term := e, env := (x, fetchRtTy t, [⟨.num n, 0, 0⟩]) :: th.env, vs := th'.vs, promises := th'.promises } }
  /-- (Lend) `let x = ext n a in e` at `lnNew d τ k` (zero cells) or `takeBack d τ k` (each cell `TakeW τ`: new
  memory; the lent buffer is unreachable), with NO promise outstanding: the argument's last word is the length `m`
  (`Int[k]`); a fresh `own` buffer of `m` cells of `τ` at the thread's next label (`allocBufL`, `nalloc + 1`), `x` bound to
  its location. -/
  | alloc {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {d kI : Idx} {τ : Ty} {m : Nat} {rt : Ty}
      {ws : List Word} {us : List Acc} {vals : List Val} :
      c.ths[i]? = some th → th.term = .let_ x (.ext n a) e → th.promises = [] →
      evalAt th.env a = some (rt, ws) → numOf (ws.drop 1) = some m → τ.lendCellOK = true → accs τ = some us →
      vals.length = m * nWords us →
      ((∃ zs, n = .lnNew d τ kI ∧ zeroWords τ = some zs ∧ vals = (List.replicate m zs).flatten) ∨
       (n = .takeBack d τ kI ∧
          ∀ j, j < m → TakeW τ (((vals.map cst).drop (j * nWords us)).take (nWords us)))) →
      HavocStep k arch c i
        { c with mem := (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1.mem,
                 ths := c.ths.set! i (withS { th with
                   term := e, env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                     [(allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).2]) :: th.env }
                   (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1) }

/-- (Lend) A term at an allocating extern (proofs only). -/
def AllocT (e : Expr) : Prop := ∃ x n a e', e = .let_ x (.ext n a) e' ∧ n.isAlloc = true

/-- (Lend) The value premises of `HavocStep.alloc` (from its `evalAt` on): the argument's
last word is the length `m`, `τ` is lendable with accesses `us`, `vals` fills `m` cells, and is the zero fill (`lnNew`)
or `m` cells each `TakeW τ` (`takeBack`).  The last conjunct of `AllocMove` (and of `AllocRes`). -/
abbrev AllocVals (th : TTh) (a : At) (n : ExtName) (τ : Ty) (m : Nat) (us : List Acc) (vals : List Val) : Prop :=
  ∃ (d kI : Idx) (rt : Ty) (ws : List Word), evalAt th.env a = some (rt, ws) ∧ numOf (ws.drop 1) = some m ∧
    τ.lendCellOK = true ∧ accs τ = some us ∧ vals.length = m * nWords us ∧
    ((∃ zs, n = .lnNew d τ kI ∧ zeroWords τ = some zs ∧ vals = (List.replicate m zs).flatten) ∨
     (n = .takeBack d τ kI ∧ ∀ j, j < m → TakeW τ (((vals.map cst).drop (j * nWords us)).take (nWords us))))

/-- (Lend) The shape of an alloc move (proofs only). -/
def AllocMove (c : Cfg) (i : Nat) (c' : Cfg) : Prop :=
  ∃ (th : TTh) (x : String) (n : ExtName) (a : At) (e : Expr) (τ : Ty) (m : Nat) (us : List Acc) (vals : List Val),
    c.ths[i]? = some th ∧ th.term = .let_ x (.ext n a) e ∧ n.isAlloc = true ∧ th.promises = [] ∧
    c' = { c with mem := (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1.mem,
                  ths := c.ths.set! i (withS { th with
                    term := e, env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                      [(allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).2]) :: th.env }
                    (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1) } ∧
    AllocVals th a n τ m us vals

theorem AllocMove.allocT {c c' : Cfg} {i : Nat} (h : AllocMove c i c') : ∃ th, c.ths[i]? = some th ∧ AllocT th.term := by
  obtain ⟨th, x, n, a, e, -, -, -, -, hth, hterm, hn, -, -, -⟩ := h
  exact ⟨th, hth, x, n, a, e, hterm, hn⟩

/-- (Dev) The frame of a havoc move: only thread `i`'s term, environment, view and promises change, and memory;
either nothing is stored (`load`, `casNe`), or a `stepStore` of `mth` stores (`casEq`, `fetch`). -/
theorem HavocStep.frame {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c') :
    AllocMove c i c' ∨
    (∃ th e env vs ps m, c.ths[i]? = some th ∧
       c' = { c with mem := m, ths := c.ths.set! i { th with term := e, env := env, vs := vs, promises := ps } } ∧
       ((m = c.mem ∧ vs = th.vs ∧ ps = th.promises) ∨
        ∃ pw nw b ex rel th'', (m, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
          vs = th''.vs ∧ ps = th''.promises)) := by
  cases h with
  | load hth => exact .inr ⟨_, _, _, _, _, _, hth, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | casEq hth _ _ _ _ _ _ _ _ _ hs => exact .inr ⟨_, _, _, _, _, _, hth, rfl, .inr ⟨_, _, _, _, _, _, hs, rfl, rfl⟩⟩
  | casNe hth => exact .inr ⟨_, _, _, _, _, _, hth, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | fetch hth _ _ _ _ _ _ _ hs => exact .inr ⟨_, _, _, _, _, _, hth, rfl, .inr ⟨_, _, _, _, _, _, hs, rfl, rfl⟩⟩
  | alloc hth hterm hp hev hnum hok hacc hlen hv =>
      refine .inl ⟨_, _, _, _, _, _, _, _, _, hth, hterm, ?_, hp, rfl, _, _, _, _, hev, hnum, hok, hacc, hlen, hv⟩
      rcases hv with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- (Lend) the base `HavocStep.frame`, for a thread not at an allocating extern. -/
theorem HavocStep.frame_noAlloc {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c')
    (hna : ∀ th, c.ths[i]? = some th → ¬ AllocT th.term) :
    ∃ th e env vs ps m, c.ths[i]? = some th ∧
      c' = { c with mem := m, ths := c.ths.set! i { th with term := e, env := env, vs := vs, promises := ps } } ∧
      ((m = c.mem ∧ vs = th.vs ∧ ps = th.promises) ∨
       ∃ pw nw b ex rel th'', (m, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
         vs = th''.vs ∧ ps = th''.promises) :=
  h.frame.resolve_left fun hA => let ⟨th, hth, hT⟩ := hA.allocT; hna th hth hT

/-- (Dev) A havoc move seen from thread `i`'s machine state: the pairs, the thread count and every other thread are
unchanged; thread `i`'s memory, view and promises are unchanged (`load`, `casNe`) or are those of a `stepStore` of
`mth` (`casEq`, `fetch`). -/
theorem HavocStep.st_of_frame {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat}
    (hf : ∃ th e env vs ps m, c.ths[i]? = some th ∧
          c' = { c with mem := m, ths := c.ths.set! i { th with term := e, env := env, vs := vs, promises := ps } } ∧
          ((m = c.mem ∧ vs = th.vs ∧ ps = th.promises) ∨
           ∃ pw nw b ex rel th'', (m, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
             vs = th''.vs ∧ ps = th''.promises)) :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ c'.pairs = c.pairs ∧ c'.ths.size = c.ths.size ∧
      (∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) ∧ th'.nalloc = th.nalloc ∧ th'.undefs = th.undefs ∧
      ((c'.mem = c.mem ∧ th'.vs = th.vs ∧ th'.promises = th.promises) ∨
       ∃ pw nw b ex rel th'', (c'.mem, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
         th'.vs = th''.vs ∧ th'.promises = th''.promises) := by
  obtain ⟨th, e, env, vs, ps, m, hth, rfl, hm⟩ := hf
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  refine ⟨th, { th with term := e, env := env, vs := vs, promises := ps }, hth, by simp [Array.set!, hi], rfl,
    by simp, fun j hj => by simp [Array.set!, Ne.symm hj], rfl, rfl, ?_⟩
  rcases hm with ⟨h1, h2, h3⟩ | ⟨pw, nw, b, ex, rel, th'', hs, h2, h3⟩
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr ⟨pw, nw, b, ex, rel, th'', hs, h2, h3⟩

/-- (Lend) A havoc move is an alloc move or the base `HavocStep.st` shape. -/
theorem HavocStep.st {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c') :
    AllocMove c i c' ∨
    (∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ c'.pairs = c.pairs ∧ c'.ths.size = c.ths.size ∧
       (∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) ∧ th'.nalloc = th.nalloc ∧ th'.undefs = th.undefs ∧
       ((c'.mem = c.mem ∧ th'.vs = th.vs ∧ th'.promises = th.promises) ∨
        ∃ pw nw b ex rel th'', (c'.mem, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
          th'.vs = th''.vs ∧ th'.promises = th''.promises)) :=
  h.frame.imp id HavocStep.st_of_frame

/-- (Lend) the base `HavocStep.st`, for a thread not at an allocating extern. -/
theorem HavocStep.st_noAlloc {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c')
    (hna : ∀ th, c.ths[i]? = some th → ¬ AllocT th.term) :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ c'.pairs = c.pairs ∧ c'.ths.size = c.ths.size ∧
      (∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) ∧ th'.nalloc = th.nalloc ∧ th'.undefs = th.undefs ∧
      ((c'.mem = c.mem ∧ th'.vs = th.vs ∧ th'.promises = th.promises) ∨
       ∃ pw nw b ex rel th'', (c'.mem, th'') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel ∧
         th'.vs = th''.vs ∧ th'.promises = th''.promises) :=
  HavocStep.st_of_frame (h.frame_noAlloc hna)

/-- (Dev) The terms a havoc move starts from: a `load`, a `fetch` or a `cas`. -/
def HavocT : Expr → Prop
  | .let_ _ (.load ..) _ => True
  | .let_ _ (.fetch ..) _ => True
  | .cas .. => True
  | _ => False

/-- (Dev) A havoc move starts from a `HavocT` term. -/
theorem HavocStep.havocT {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} {th : TTh}
    (h : HavocStep k arch c i c') (hth : c.ths[i]? = some th) : HavocT th.term ∨ (AllocT th.term ∧ th.promises = []) := by
  cases h with
  | load hth' ht | casEq hth' ht | casNe hth' ht | fetch hth' ht =>
      rw [hth] at hth'; cases hth'; rw [ht]; exact .inl trivial
  | alloc hth' ht hp _ _ _ _ _ hv =>
      rw [hth] at hth'; cases hth'
      refine .inr ⟨⟨_, _, _, _, ht, ?_⟩, hp⟩
      rcases hv with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- (Lend) An alloc move starts at a mapping extern, so restricted code (`restrictedCoreOK`) never takes one. -/
theorem HavocStep.alloc_isMapping {th : TTh} (hA : AllocT th.term) :
    ∃ x n a e, th.term = .let_ x (.ext n a) e ∧ n.isMapping = true := by
  obtain ⟨x, n, a, e, ht, hn⟩ := hA
  exact ⟨x, n, a, e, ht, CoreTerm.ExtName.isMapping_of_isAlloc hn⟩

/-- (Lend) The thread-level frame of an alloc move: the pairs, the thread count and every other thread are
unchanged; thread `i` allocates one label (`nalloc + 1`), keeps `undefs`, and has (and keeps) no promise. -/
theorem AllocMove.st {c c' : Cfg} {i : Nat} (h : AllocMove c i c') :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ c'.pairs = c.pairs ∧ c'.ths.size = c.ths.size ∧
      (∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) ∧ th'.nalloc = th.nalloc + 1 ∧ th'.undefs = th.undefs ∧
      th.promises = [] ∧ th'.promises = [] ∧ AllocT th.term := by
  obtain ⟨th, x, n, a, e, τ, m, us, vals, hth, hterm, hn, hp, rfl, -⟩ := h
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  exact ⟨th, withS { th with term := e,
                             env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                               [(allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).2]) :: th.env }
      (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1,
    hth, by simp [Array.set!, hi], rfl, by simp, fun j hj => by simp [Array.set!, Ne.symm hj], rfl, rfl, hp, hp,
    x, n, a, e, hterm, hn⟩

/-- (Lend) An alloc move's memory and thread `i`'s view are those of an `allocBufL` from thread `i`'s
state, which has (and keeps) no promise. -/
theorem AllocMove.buf {c c' : Cfg} {i : Nat} (h : AllocMove c i c') :
    ∃ th th' lbl n vals, c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ th.promises = [] ∧
      c'.mem = (allocBufL lbl n vals (stOf c.mem c.pairs th)).1.mem ∧
      th'.vs = (allocBufL lbl n vals (stOf c.mem c.pairs th)).1.vs ∧ th'.promises = [] := by
  obtain ⟨th, x, n, a, e, τ, m, us, vals, hth, -, -, hp, rfl, -⟩ := h
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  exact ⟨th, withS { th with term := e,
                             env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                               [(allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).2]) :: th.env }
      (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1,
    freshLabel c.lbase c.n i th.nalloc, m * nWords us, vals, hth, by simp [Array.set!, hi], hp, rfl, rfl, hp⟩

/-- (Lend) The part of `HavocStep.st` that an alloc move shares: the base first seven fields and `undefs`;
`nalloc` is kept, or (alloc) grows by one with no promise before or after. -/
theorem HavocStep.stF {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c') :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧ c'.pairs = c.pairs ∧ c'.ths.size = c.ths.size ∧
      (∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) ∧ th'.undefs = th.undefs ∧
      (th'.nalloc = th.nalloc ∨ (th'.nalloc = th.nalloc + 1 ∧ th.promises = [] ∧ th'.promises = [])) := by
  rcases h.st with hA | ⟨th, th', h1, h2, h3, h4, h5, h6, h7, -⟩
  · obtain ⟨th, th', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hA.st
    exact ⟨th, th', h1, h2, h3, h4, h5, h7, .inr ⟨h6, h8, h9⟩⟩
  · exact ⟨th, th', h1, h2, h3, h4, h5, h7, .inl h6⟩

/-- (Lend) A havoc move changes only the memory and the threads. -/
theorem HavocStep.cfg {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : HavocStep k arch c i c') :
    ∃ m ts, c' = { c with mem := m, ths := ts } := by
  rcases h.frame with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, rfl, -⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- (Lend) The result triple of an alloc move at a generic `(lbase, n, i)`: `TCtxX.hr`'s alloc
side, in the shape of a `tstep` result (`r.1` memory, `r.2.1` pairs, `r.2.2` thread), with `HavocStep.alloc`'s value
premises as the LAST conjunct (`AllocVals`; the alloc footprint needs them).  `AllocMove.res` relates it to
`AllocMove` at `(c.lbase, c.n, i)`, which is `gOf p k arch c i`'s `(lbase, n, i)` by `rfl`. -/
def AllocRes (lb n i : Nat) (mem : Memory) (pairs : List Ts) (th : TTh) (r : Memory × List Ts × TTh) : Prop :=
  ∃ (x : String) (nm : ExtName) (a : At) (e : Expr) (τ : Ty) (m : Nat) (us : List Acc) (vals : List Val),
    th.term = .let_ x (.ext nm a) e ∧ nm.isAlloc = true ∧ th.promises = [] ∧
    r = ((allocBufL (freshLabel lb n i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1.mem, pairs,
         withS { th with term := e,
                         env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
                           [(allocBufL (freshLabel lb n i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).2]) :: th.env }
           (allocBufL (freshLabel lb n i th.nalloc) (m * nWords us) vals (stOf mem pairs th)).1) ∧
    AllocVals th a nm τ m us vals

theorem AllocMove.res {c c' : Cfg} {i : Nat} (h : AllocMove c i c') :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧
      AllocRes c.lbase c.n i c.mem c.pairs th (c'.mem, c'.pairs, th') := by
  obtain ⟨th, x, n, a, e, τ, m, us, vals, hth, hterm, hn, hp, rfl, hV⟩ := h
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  exact ⟨th, _, hth, by simp [Array.set!, hi], x, n, a, e, τ, m, us, vals, hterm, hn, hp, rfl, hV⟩

/-- Steps of thread `i` alone, promises included. -/
inductive Solo (p : Prog) (k : Promises.Knobs) (arch : Arch) (i : Nat) : Cfg → Cfg → Prop
  | refl (c) : Solo p k arch i c c
  | thread {c c' c''} : c' ∈ threadSteps p k arch c i → Solo p k arch i c' c'' →
      Solo p k arch i c c''
  | prom {c c''} (a v w) : w < c.mem.size → Solo p k arch i (promise c i a v w) c'' →
      Solo p k arch i c c''
  | ext {c c' c''} : c' ∈ extSteps c i → Solo p k arch i c' c'' → Solo p k arch i c c''
  /-- (Dev) a havoc move (`HavocStep`). -/
  | havoc {c c' c''} : HavocStep k arch c i c' → Solo p k arch i c' c'' → Solo p k arch i c c''

/-- Elimination form of `extSteps`. -/
theorem extSteps_elim {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th x n a e rt ws rs, c.ths[i]? = some th ∧ th.term = .let_ x (.ext n a) e ∧ ¬ ExtNeedsNoProm n th ∧
      evalAt th.env a = some (rt, ws) ∧ rs ∈ n.resultsL i ws c.trace ∧ c' = extCfg c i th x n e ws rs := by
  unfold extSteps at h
  cases hth : c.ths[i]? with
  | none => rw [hth] at h; simp at h
  | some th =>
    rw [hth] at h
    simp only at h
    split at h
    · rename_i x n a e hterm
      by_cases hn : ExtNeedsNoProm n th
      · simp [hn] at h
      · simp only [hn, ↓reduceIte] at h
        cases hev : evalAt th.env a with
        | none => rw [hev] at h; simp at h
        | some r =>
          obtain ⟨rt, ws⟩ := r
          rw [hev] at h
          simp only [List.mem_map] at h
          obtain ⟨rs, hrs, rfl⟩ := h
          exact ⟨th, x, n, a, e, rt, ws, rs, rfl, hterm, hn, hev, hrs, rfl⟩
    · simp at h

/-- Introduction form of `extSteps`. -/
theorem extSteps_intro {c : Cfg} {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty}
    {ws rs : List Word} (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e)
    (hn : ¬ ExtNeedsNoProm n th) (hev : evalAt th.env a = some (rt, ws)) (hrs : rs ∈ n.resultsL i ws c.trace) :
    extCfg c i th x n e ws rs ∈ extSteps c i := by
  unfold extSteps
  simp only [hth, hterm, hn, ↓reduceIte, hev, List.mem_map]
  exact ⟨rs, hrs, rfl⟩

/-- An uncertified extern move only rewrites thread `i`'s term, extends its environment by one
binding, may change its view and clear its permit (`park`), and extends the trace. -/
theorem extSteps_frame {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th e v evs w b, c.ths[i]? = some th ∧
      c' = { c with ths := c.ths.set! i { th with term := e, env := v :: th.env, vs := w, permit := b },
                    trace := c.trace ++ evs } := by
  obtain ⟨th, x, n, a, e, rt, ws, rs, hth, -, hn, -, -, rfl⟩ := extSteps_elim h
  cases n with
  | current =>
    cases htl : th.tidLbl with
    | none => exact absurd (Or.inr (Or.inl ⟨rfl, htl⟩)) hn
    | some l => exact ⟨th, e, (x, .tid, [cst (.loc ⟨l, 0⟩ 0)]), [], th.vs, th.permit, hth, by simp [extCfg, curCfg, htl]⟩
  | _ => exact ⟨th, e, _, _, _, _, hth, rfl⟩

/-- (C; M1) The shape of an uncertified extern move: an extern other than `current`, binding numeric
constants of its result type, appending events and (D4, `park`) acquiring and clearing the permit; or (C) a `current()` of
a thread that has its box `l`, binding the constant reference to it (no event, nothing else changes). -/
theorem extSteps_shape {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th, c.ths[i]? = some th ∧
      ((∃ x n a e evs rs, th.term = .let_ x (.ext n a) e ∧ n ≠ .current ∧ (∀ w ∈ rs, ∃ m, w = cst (.num m)) ∧
        c' = { c with ths := c.ths.set! i { th with term := e, env := (x, n.sig.2, rs) :: th.env,
                                                    vs := if n = .park then parkVs c.mem.size th else th.vs,
                                                    permit := if n = .park then none else th.permit },
                      trace := c.trace ++ evs }) ∨
       (∃ x a e l, th.term = .let_ x (.ext .current a) e ∧ th.tidLbl = some l ∧
        c' = { c with ths := c.ths.set! i { th with term := e, env := (x, .tid, [cst (.loc ⟨l, 0⟩ 0)]) :: th.env } })) := by
  obtain ⟨th, x, n, a, e, rt, ws, rs, hth, hterm, hn, -, hrs, rfl⟩ := extSteps_elim h
  by_cases hc : n = .current
  · subst hc
    cases htl : th.tidLbl with
    | none => exact absurd (Or.inr (Or.inl ⟨rfl, htl⟩)) hn
    | some l => exact ⟨th, hth, .inr ⟨x, a, e, l, hterm, htl, by simp [extCfg, curCfg, htl]⟩⟩
  · cases n <;> first | exact absurd rfl hc | exact ⟨th, hth, .inl ⟨x, _, a, e, _, rs, hterm, hc, resultsL_num hc hrs, rfl⟩⟩

/-- (C) `extSteps_shape` at a known thread `i`. -/
theorem extSteps_thread {c c' : Cfg} {i : Nat} {th : TTh} (h : c' ∈ extSteps c i) (hth : c.ths[i]? = some th) :
    (∃ x n a e evs rs, th.term = .let_ x (.ext n a) e ∧ n ≠ .current ∧ (∀ w ∈ rs, ∃ m, w = cst (.num m)) ∧
      c' = { c with ths := c.ths.set! i { th with term := e, env := (x, n.sig.2, rs) :: th.env,
                                                  vs := if n = .park then parkVs c.mem.size th else th.vs,
                                                  permit := if n = .park then none else th.permit },
                    trace := c.trace ++ evs }) ∨
    (∃ x a e l, th.term = .let_ x (.ext .current a) e ∧ th.tidLbl = some l ∧
      c' = { c with ths := c.ths.set! i { th with term := e, env := (x, .tid, [cst (.loc ⟨l, 0⟩ 0)]) :: th.env } }) := by
  obtain ⟨th0, h0, hs⟩ := extSteps_shape h
  rw [hth] at h0; cases h0
  exact hs

/-- Thread `i` after replacing it. -/
theorem set_self {c : Cfg} {i : Nat} {th t : TTh} {tr : List Event} (hth : c.ths[i]? = some th) :
    ({ c with ths := c.ths.set! i t, trace := tr } : Cfg).ths[i]? = some t := by
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  simp [Array.set!, hi]

theorem extSteps_mem {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.mem = c.mem := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; rfl

theorem extSteps_pairs {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.pairs = c.pairs := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; rfl

theorem extSteps_lbase {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.lbase = c.lbase := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; rfl

theorem extSteps_boxFence {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.boxFence = c.boxFence := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; rfl

theorem extSteps_size {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.ths.size = c.ths.size := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; simp

theorem extSteps_n {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : c'.n = c.n := by
  rfl

/-- The other threads are untouched. -/
theorem extSteps_ne {c c' : Cfg} {i j : Nat} (h : c' ∈ extSteps c i) (hj : j ≠ i) : c'.ths[j]? = c.ths[j]? := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extSteps_frame h; simp [Array.set!, Ne.symm hj]

/-- Thread `i` before and after. -/
theorem extSteps_self {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th e v w b, c.ths[i]? = some th ∧ c'.ths[i]? = some { th with term := e, env := v :: th.env, vs := w, permit := b } := by
  obtain ⟨th, e, v, _, w, b, hth, rfl⟩ := extSteps_frame h
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  exact ⟨th, e, v, w, b, hth, by simp [Array.set!, hi]⟩

/-- Thread `i`'s machine state (`stOf`) is unchanged but for its view (`park` acquires its permit's view). -/
theorem extSteps_stOf {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧
      stOf c'.mem c'.pairs th' = { stOf c.mem c.pairs th with vs := th'.vs } := by
  obtain ⟨th, e, v, _w, _b, h1, h2⟩ := extSteps_self h
  exact ⟨th, _, h1, h2, by rw [extSteps_mem h, extSteps_pairs h]; rfl⟩

/-- `park` only raises the view: `vRd`/`vPreBase` are joined with the permit's (capped) view, the rest is unchanged. -/
theorem parkVs_vle (n : Nat) (th : TTh) : Promises.VLe th.vs (parkVs n th) := by
  unfold parkVs
  split
  · exact ⟨fun _ => Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _,
      Nat.le_refl _, rfl, Promises.FwdLe.refl _⟩
  · exact Promises.VLe.refl _

/-- `extSteps_stOf`, with thread `i`'s view only raised (`parkVs_vle`). -/
theorem extSteps_vle {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) :
    ∃ th th', c.ths[i]? = some th ∧ c'.ths[i]? = some th' ∧
      stOf c'.mem c'.pairs th' = { stOf c.mem c.pairs th with vs := th'.vs } ∧ Promises.VLe th.vs th'.vs := by
  obtain ⟨th, th', h1, h2, hst⟩ := extSteps_stOf h
  refine ⟨th, th', h1, h2, hst, ?_⟩
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at h1
  rcases extSteps_thread h h1 with ⟨x, n, a, e, evs, rs, -, -, -, rfl⟩ | ⟨x, a, e, l, -, -, rfl⟩
  · simp only [Array.set!, Array.getElem?_setIfInBounds_self_of_lt hi, Option.some.injEq] at h2
    subst h2
    by_cases hp : n = .park
    · simp only [hp, ↓reduceIte]; exact parkVs_vle _ _
    · simp only [hp, ↓reduceIte]; exact Promises.VLe.refl _
  · simp only [Array.set!, Array.getElem?_setIfInBounds_self_of_lt hi, Option.some.injEq] at h2
    subst h2; exact Promises.VLe.refl _

/-- Every thread keeps its promises (and the rest of its state but term and environment). -/
theorem extSteps_promises {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) (j : Nat) :
    c'.ths[j]?.map (·.promises) = c.ths[j]?.map (·.promises) := by
  by_cases hj : j = i
  · subst hj
    obtain ⟨th, e, v, _w, _b, h1, h2⟩ := extSteps_self h
    simp [h1, h2]
  · rw [extSteps_ne h hj]

theorem findSome_set_same {α β : Type} (f : α → Option β) {a b : α} (hab : f b = f a) :
    ∀ (l : List α) (i : Nat), l[i]? = some a → (l.set i b).findSome? f = l.findSome? f
  | [], _, h => by simp at h
  | x :: xs, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.findSome?_cons, hab]
  | x :: xs, i+1, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.findSome?_cons, findSome_set_same f hab xs i h]

/-- Replacing one thread by one with the same allocation records keeps `tysOf`. -/
theorem tysOf_set {c d : Cfg} {i : Nat} {th th' : TTh} (hth : c.ths[i]? = some th)
    (hd : d.ths = c.ths.set! i th') (ht : th'.tys = th.tys) : tysOf d = tysOf c := by
  funext l
  simp only [tysOf, hd, Array.toList_set!]
  have hl : c.ths.toList[i]? = some th := by simpa using hth
  refine findSome_set_same _ ?_ _ _ hl
  simp [ht]

/-- `tysOf` reads only each thread's allocation records. -/
theorem tysOf_ext {c d : Cfg} (h : ∀ j : Nat, (c.ths[j]?).map TTh.tys = (d.ths[j]?).map TTh.tys) :
    tysOf c = tysOf d := by
  have hm : c.ths.toList.map TTh.tys = d.ths.toList.map TTh.tys := by
    apply List.ext_getElem?
    intro j
    simpa only [List.getElem?_map, Array.getElem?_toList] using h j
  funext l
  have e : ∀ d : Cfg, tysOf d l = (d.ths.toList.map TTh.tys).findSome? (fun ts => (ts.find? (·.1 == l)).map (·.2)) := by
    intro d; simp only [tysOf, List.findSome?_map]; rfl
  rw [e, e, hm]

/-- A promise keeps every thread's allocation records. -/
theorem tysOf_promise (c : Cfg) (i : Nat) (a : Address) (v : Val) (w : Ts) :
    tysOf (promise c i a v w) = tysOf c := by
  unfold promise
  split
  · rfl
  · rename_i th hth
    exact tysOf_set hth rfl rfl

/-- An extern move keeps every thread's allocation records. -/
theorem extSteps_tysOf {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) : tysOf c' = tysOf c := by
  obtain ⟨th, e, v, evs, w, bb, hth, rfl⟩ := extSteps_frame h
  funext l
  simp only [tysOf, Array.toList_set!]
  have hl : c.ths.toList[i]? = some th := by simpa using hth
  refine findSome_set_same _ ?_ _ _ hl
  rfl

/-- `gOf` is unchanged by an extern move. -/
theorem gOf_ext {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i j : Nat} (h : c' ∈ extSteps c i) :
    gOf p k arch c' j = gOf p k arch c j := by
  simp only [gOf, extSteps_n h, extSteps_lbase h, extSteps_boxFence h, extSteps_tysOf h]

/-- Reading a thread of `xs.set! i y`. -/
theorem set_get_cases {xs : Array TTh} {i j : Nat} {y t : TTh} (h : (xs.set! i y)[j]? = some t) :
    (j = i ∧ t = y) ∨ (j ≠ i ∧ xs[j]? = some t) := by
  simp only [Array.set!, Array.getElem?_setIfInBounds] at h
  by_cases hji : i = j
  · subst hji
    by_cases hi : i < xs.size
    · simp only [hi, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨rfl, h.symm⟩
    · simp [hi] at h
  · simp only [hji, ↓reduceIte] at h
    exact .inr ⟨Ne.symm hji, h⟩

/-- A thread not at an extern call has no extern move. -/
theorem extSteps_nil {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th)
    (h : ∀ x n a e, th.term ≠ .let_ x (.ext n a) e) : extSteps c i = [] := by
  cases hc : extSteps c i with
  | nil => rfl
  | cons c' l =>
    obtain ⟨th', x, n, a, e, -, -, -, h1, h2, -⟩ := extSteps_elim (c' := c') (hc ▸ List.mem_cons_self ..)
    rw [hth] at h1
    cases h1
    exact absurd h2 (h x n a e)

def noPromises (c : Cfg) (i : Nat) : Bool := (c.ths[i]?.map (·.promises.isEmpty)).getD true

theorem extSteps_noPromises {c c' : Cfg} {i : Nat} (h : c' ∈ extSteps c i) (j : Nat) :
    noPromises c' j = noPromises c j := by
  have := extSteps_promises h j
  unfold noPromises
  cases h1 : c'.ths[j]? <;> cases h2 : c.ths[j]? <;> simp_all


def Certified (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : Prop :=
  ∃ c', Solo p k arch i c c' ∧ noPromises c' i = true

/-- The machine step: a thread or promise step of thread `i`, after which `i`
is certified. -/
inductive Step (p : Prog) (k : Promises.Knobs) (arch : Arch) : Cfg → Cfg → Prop
  | thread {c c'} (i) : c' ∈ threadSteps p k arch c i → Certified p k arch c' i →
      Step p k arch c c'
  | prom {c} (i a v w) : i < c.ths.size → w < c.mem.size →
      Certified p k arch (promise c i a v w) i → Step p k arch c (promise c i a v w)
  /-- (Dev) a havoc move (`HavocStep`), after which `i` is certified. -/
  | havoc {c c'} (i) : i < c.ths.size → HavocStep k arch c i c' → Certified p k arch c' i → Step p k arch c c'

def Cfg.final (c : Cfg) : Bool := c.ths.all fun th => isDone th && th.promises.isEmpty

/-! ### A bounded explorer

Under-approximates `Step` and the extern step (`TermExtStep.Ext`): promises are
drawn from what bounded solo runs of the thread actually store, and certification
is a bounded solo search (thread and extern moves, `Solo.thread`/`Solo.ext`)
without further promises.  So everything it finds is a real behaviour; what it
does not find within the bounds is merely not found. -/

/-- (arrays, P2) The explorer's extern moves for certification: `extSteps`, except that at `devMap` only the failure
result `0` is offered (its `2 ^ 64` list is never built), and at `devMapR`, `lnTry`, `lendTry` and `devMapO`; (counter) likewise at `counter`, only the value `0`. A subset of `extSteps` (`extStepsX_sub`), so whatever the
explorer certifies is certified; a promise kept only through a successful map is not found. -/
def extStepsX (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext (.devMap d τ k) a) e =>
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.devMap d τ k) e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext (.devMapR d τ k) a) e =>
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.devMapR d τ k) e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext (.lnTry d τ k) a) e =>     -- (Lend) only the status 0 (failure), as at `devMapR`
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.lnTry d τ k) e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext (.lendTry d τ k) a) e =>     -- (lendTry) only the status 0 (refused), as at `lnTry`
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.lendTry d τ k) e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext (.devMapO d τ k) a) e =>     -- (devMapO) only the failure result 0, as at `devMapR`
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.devMapO d τ k) e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext .counter a) e =>
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x .counter e ws [cst (.num 0)]]
        | none => []
    | .let_ x (.ext (.lend d τ k) a) e =>     -- (Lend) only the bus word 0, as at `devMap`
        match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x (.lend d τ k) e ws [cst (.num 0), cst (.num 0)]]
        | none => []
    | _ => extSteps c i
  | none => []

/-- Bounded certification: some solo run of at most `fuel` thread or extern
moves (no promises) discharges every promise of thread `i`. -/
def certB (p : Prog) (k : Promises.Knobs) (arch : Arch) : Nat → Cfg → Nat → Bool
  | 0, c, i => noPromises c i
  | f + 1, c, i => noPromises c i || (threadSteps p k arch c i).any (fun c' => certB p k arch f c' i) ||
      (extStepsX c i).any fun c' => certB p k arch f c' i

/-- Messages (other than `undef` initialisation) that thread `i` can append
running alone for at most `fuel` thread or extern moves: the promise candidates. -/
def soloWrites (p : Prog) (k : Promises.Knobs) (arch : Arch) (i : Nat) : Nat → Cfg → List (Address × Val)
  | 0, _ => []
  | f + 1, c =>
      (threadSteps p k arch c i ++ extStepsX c i).flatMap fun c' =>
        let fresh := ((c'.mem.toList.drop c.mem.size).filter (·.val != .undef)).map fun m => (m.loc, m.val)
        fresh ++ soloWrites p k arch i f c'

structure Bounds where
  depth  : Nat := 40
  solo   : Nat := 30
  /-- promises per thread outstanding at once -/
  maxP   : Nat := 1
  /-- (M1, Q6) the scenario's device value set: the results a `devChoice` may take in the explorer -/
  io     : List Nat := []

/-! ### What a bounded search left out

The explorer under-approximates the machine in five ways.  `Trunc` records which of them a search
actually hit; `Trunc.isCut` is the report's "cut" flag and `Trunc.reasons` its words for the
reasons (they live here and nowhere else).  Each flag is set only where the search stopped short,
not merely because a bound exists. -/

/-- The truncations a bounded search hit. -/
structure Trunc where
  /-- the depth bound left configurations unexpanded -/
  depth : Bool := false
  /-- a certification search (`certB`) failed for want of fuel (`certCut`).  Relative to
  promise-free certification: `certB` never takes the promise steps `Solo` allows -/
  cert  : Bool := false
  /-- a promise-candidate search (`soloWrites`) ran out of fuel with a move still to try
  (`candCut`) -/
  cand  : Bool := false
  /-- an unfinished thread took no promise step because of the promise cap (`Bounds.maxP`) or
  because promises are switched off -/
  maxP  : Bool := false
  /-- a thread waited at a spawn site in an explorer without spawn moves -/
  spawn : Bool := false
  /-- (M1, Q6) a thread at a device choice whose width admits no value of the device set `Bounds.io`; (counter) or a
  thread at a counter read, where the explorer offers no value (`atCounterB`) -/
  io    : Bool := false
  /-- (arrays, P2) a certification or promise-candidate search passed a `devMap`, where it takes only map's failure
  result (`extStepsX`, `soloMap`): a promise kept only through a successful map is not found; (counter) likewise a
  counter read, where it takes only the value `0` -/
  map   : Bool := false
  deriving Repr, BEq, Inhabited

def Trunc.or (a b : Trunc) : Trunc :=
  ⟨a.depth || b.depth, a.cert || b.cert, a.cand || b.cand, a.maxP || b.maxP, a.spawn || b.spawn, a.io || b.io,
    a.map || b.map⟩

/-- **Policy switch** (user-facing, one line): does the promise cap count as a cut?  `false`: the
cap is the search's declared scope, stated next to the verdict; `true`: a cut like the others. -/
def Trunc.capIsCut : Bool := false

/-- The report's "cut" flag: some truncation happened. -/
def Trunc.isCut (t : Trunc) : Bool :=
  t.depth || t.cert || t.cand || t.spawn || (Trunc.capIsCut && t.maxP) || t.io || t.map

/-- The reasons for a cut, in report words (plain text, LaTeX-safe). -/
def Trunc.reasons (t : Trunc) : List String :=
  (if t.depth then ["depth bound"] else []) ++
  (if t.cert then ["certification fuel"] else []) ++
  (if t.cand then ["promise-candidate fuel"] else []) ++
  (if Trunc.capIsCut && t.maxP then ["promise cap"] else []) ++
  (if t.spawn then ["spawn not explored"] else []) ++
  (if t.io then ["device value set or counter"] else []) ++
  (if t.map then ["device map or counter results"] else [])

/-- A thread at a spawn site with no promise out. -/
def atSpawnB (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.tcall ..) _ => th.promises.isEmpty
  | _ => false

/-- (the device-set cut) A promise-free thread at `devChoice w` whose scenario set has no in-range value: the node is
cut (`Trunc.io`), no certificate. -/
def atChoiceCutB (b : Bounds) (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.ext (.devChoice w) _) _ => th.promises.isEmpty && (b.io.filter (· < 2 ^ Wd.bits w)).isEmpty
  | _ => false

/-- (counter) A thread at a counter read with no promise out: the explorer offers no value there (`extRs`), so its
run stops; reported as the `io` cut (not in `nodeTrunc`, so that no frozen text moves). -/
def atCounterB (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.ext .counter _) _ => th.promises.isEmpty
  | _ => false

/-- The truncations visible at a node: an unfinished thread held back by the promise cap (or by
`promOn = false`: promises off), and (`spawnOff`: the explorer has no spawn moves) a thread at a
spawn site. -/
def nodeTrunc (promOn spawnOff : Bool) (b : Bounds) (c : Cfg) : Trunc :=
  { maxP := c.ths.any fun th => !isDone th && (!promOn || decide (b.maxP ≤ th.promises.length))
    spawn := spawnOff && c.ths.any atSpawnB
    io := c.ths.any (atChoiceCutB b) }

/-- The result lists the explorer enumerates: the scenario's device set at `devChoice` (in-range values); at `devMap`,
`0` (failure) and the scenario's nonzero values below `2 ^ 64`; `resultsL` else. With no value of the set in range, a `devChoice` site offers no result; with no nonzero value below `2 ^ 64`, only
`devMap`'s failure result is offered. -/
def extRs (b : Bounds) (n : ExtName) (i : Nat) (ws : List Word) (tr : List Event) : List (List Word) :=
  match n with
  | .devChoice w => (b.io.filter (· < 2 ^ Wd.bits w)).map fun v => [cst (.num v)]
  | .devMap .. => [[cst (.num 0)]] ++ (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num v)]
  | .devMapR .. => [[cst (.num 0)]] ++ (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num v)]
  | .lnTry .. => [[cst (.num 0)]] ++ (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num v)]   -- (lnTry)
  | .lendTry .. => [[cst (.num 0)]] ++ (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num v)]   -- (lendTry)
  | .devMapO .. => [[cst (.num 0)]] ++ (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num v)]   -- (devMapO)
  | .counter => []                                   -- (counter) the explorer stops at a counter read
  | .lend .. => [[cst (.num 0), cst (.num 0)]] ++     -- (Lend) the bus word as `devMap`'s result
      (b.io.filter (fun v => v ≠ 0 ∧ v < 2 ^ 64)).map fun v => [cst (.num 0), cst (.num v)]
  | _ => n.resultsL i ws tr
/-- Extern THREAD moves (`ExtBy`): enabled, certified on the pre-wake state, then woken. -/
def extSuccs (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext n a) e =>
        if (decide (ExtNeedsNoProm n th) && !th.promises.isEmpty) || !decide (ExtEnabled n th) then [] else
        match evalAt th.env a with
        | some (_, ws) => ((extRs b n i ws c.trace).filter fun rs => certB p k arch b.solo (extCfg c i th x n e ws rs) i).map
            fun rs => wake (extCfg c i th x n e ws rs) i (relView th.vs) n ws
        | none => []
    | _ => []
  | none => []
/-- The environment's spurious wake of a permit-less parked thread (certified): a `StepsE` step, listed separately. -/
def wakeSuccs (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext .park a) e =>
        if th.permit.isSome then [] else match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x .park e ws []].filter fun c' => certB p k arch b.solo c' i
        | none => []
    | _ => []
  | none => []

def successorsAll (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) : List Cfg :=
  (List.range c.ths.size).flatMap fun i =>
    let ts := (threadSteps p k arch c i).filter fun c' => certB p k arch b.solo c' i
    let ps :=
      match c.ths[i]? with
      | some th =>
          -- `k.promises = false` means no promise steps, as in
          -- `Promises.promiseSteps`.  (Runs with that knob off
          -- never explore promises.)
          if k.promises && th.promises.length < b.maxP && !isDone th then
            ((soloWrites p k arch i b.solo c).eraseDups.flatMap fun (a, v) =>
              (List.range c.mem.size).map fun w => promise c i a v w).filter
                fun c' => certB p k arch b.solo c' i
          else []
      | none => []
    ts ++ ps ++ extSuccs p k arch b c i ++ wakeSuccs p k arch b c i

/-- Does the next step of this term touch memory or the thread's views?  The
others (moves, branches, calls, returns) are *silent*. -/
def touchesMem (th : TTh) : Bool :=
  let boxedAt (a : At) : Bool :=
    match evalAt th.env a with
    | some (t, _) => isBoxed t || (match t with | .sum u w => isBoxed u || isBoxed w | _ => false)
    | none => false
  match th.term with
  | .let_ _ op _ =>
      match op with
      | .load .. | .store .. | .xchg .. | .fetch .. | .xchgAt .. | .loadAt .. | .xchgAtF .. | .loadAtF .. | .ldl .. | .stl .. | .ldlw .. | .stlw .. | .new _ _ | .publish _ | .intoRgn .. | .fence _ | .newBuf .. | .bufInit .. | .ldp .. | .stp .. | .tcall .. | .ext .. | .devNew .. => true
      -- an injection allocates when the source or the sum is boxed
      | .inl τ a | .inr τ a =>
          boxedAt a || isBoxed τ ||
          (match evalAt th.env a with
           | some (t, _) => isBoxed (.sum t (close th.σs τ)) || isBoxed (.sum (close th.σs τ) t)
           | none => false)
      | _ => false
  | .cas .. | .casp .. => true
  -- opening a region fences (D1)
  | .region .. => true
  -- a case on a boxed sum loads; re-injecting into a boxed arm allocates
  | .case a .. => boxedAt a
  | _ => false

/-- Partial-order reduction.  A silent step reads and writes only its own
thread's term and environment, so it commutes with every step of every other
thread and with every promise, and it leaves certification unchanged (the
thread's future is the same).  Taking the first one available as the *only*
successor therefore loses no final configuration.  (F2) An extern move is never
silent: `touchesMem` counts every `.ext` (it appends to the trace or allocates a
box). -/
def successors (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) : List Cfg :=
  let silent := (List.range c.ths.size).find? fun i =>
    match c.ths[i]? with
    | some th => !isDone th && !touchesMem th && !(threadSteps p k arch c i).isEmpty
    | none => false
  match silent with
  | some i => threadSteps p k arch c i
  | none => successorsAll p k arch b c

/-- Final configurations reachable within `fuel` steps (with repetition). -/
def explore (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) : Nat → Cfg → List Cfg
  | 0, _ => []
  | f + 1, c => if c.final then [c] else (successors p k arch b c).flatMap (explore p k arch b f)

/-! ### Memoised exploration

A spin loop (a failed `cas`, then `tail` back) re-reads the same message and
comes back to the *same* configuration, so the tree search above is
exponential in the depth.  This one is breadth-first over configurations
identified by a canonical key: memory, (F2) the trace, the run constants
(`lbase`, `boxFence`), and for each thread its term, frames, environment,
promises, views, own writes (`mine`: rfi vs rfe), forwarding views (`fwd`) and
box, with `coh` read only at addresses that occur in memory (the only ones it
can matter at: `coh` is 0 elsewhere, `TermLiveProps.CohAt`).  A loop that
emits forever never revisits a key, so it runs to the depth bound (`cut`). -/

deriving instance Hashable for WeakMem.Address, Val
deriving instance BEq, Hashable for Promises.TVal, Msg
deriving instance Hashable for Idx, Mode, Cap, Pred, Atom, Kind, Clause, Proto, Rel2, Clause2, Proto2, ECounter, Wd, RegAcc, Mo, LCell, Opq, CodeKind, Ty
deriving instance Hashable for Trusted, At, Fence, FOp, FCmp, FOp1, BitOp, BitOp1, FetchOp, ExtName
deriving instance BEq, Hashable for Op, Expr
deriving instance Hashable for Event

/-- A thread's part of the key.  `coh` is read at the given addresses only. -/
structure ThKey where
  term     : Expr
  env      : Env
  σs       : List Ty
  stack    : List (String × Expr × Env × List Ty × Ty)
  coh      : List Ts
  views    : Ts × Ts × Ts × Ts × Ts
  promises : List Ts
  nalloc   : Nat
  undefs   : Nat
  tidLbl   : Option AllocLabel
  /-- the park permit -/
  permit   : Option Ts
  /-- `VState.mine`: which messages are the thread's own (a read of one is rfi) -/
  mine     : List Ts
  /-- `VState.fwd`: the forwarding views of the thread's own plain writes -/
  fwd      : List (Ts × Ts)
  tys      : List (AllocLabel × Ty × Bool)
  deriving BEq, Hashable

structure CfgKey where
  mem   : List Msg
  pairs : List Ts
  ths   : List ThKey
  trace : List Event
  lbase : Nat
  boxFence : Bool
  devLo : Nat
  nDev  : Nat
  deriving BEq, Hashable

def thKey (addrs : List Address) (th : TTh) : ThKey :=
  { term := th.term, env := th.env, σs := th.σs
    stack := th.stack.map fun f => (f.x, f.body, f.env, f.σs, f.ty)
    coh := addrs.map th.vs.coh
    views := (th.vs.vRd, th.vs.vWr, th.vs.vCtrl, th.vs.vPreBase, th.vs.vRelSt)
    promises := th.promises, nalloc := th.nalloc, undefs := th.undefs, tidLbl := th.tidLbl, permit := th.permit
    mine := th.vs.mine, fwd := th.vs.fwd, tys := th.tys }

/-- The key is the data itself (structural equality and hashing), not its
`repr`: pretty-printing a configuration's terms was the whole cost of a run. -/
def cfgKey (c : Cfg) : CfgKey :=
  let ms := c.mem.toList
  let addrs := (ms.map (·.loc)).eraseDups
  { mem := ms, pairs := c.pairs, ths := c.ths.toList.map (thKey addrs), trace := c.trace
    lbase := c.lbase, boxFence := c.boxFence, devLo := c.devLo, nDev := c.nDev }

/-! ### The successors with their truncations -/

/-- Breadth-first over thread `i`'s solo configurations from `c` (its thread and extern moves, as
`certB` and `soloWrites` take them; configurations identified by `cfgKey`), `fuel` layers deep:
does some configuration of the last layer, not seen before, still have a move?  If not, every solo
configuration reachable from `c` lies within `fuel - 1` moves and had all its moves taken by a
depth-`fuel` search (`certB`, `soloWrites`), so more fuel would find nothing new. -/
def soloOpen (p : Prog) (k : Promises.Knobs) (arch : Arch) (i fuel : Nat) (c : Cfg) : Bool := Id.run do
  let mut seen : Std.HashSet CfgKey := Std.HashSet.emptyWithCapacity.insert (cfgKey c)
  let mut frontier : List Cfg := [c]
  for _ in [0:fuel] do
    if frontier.isEmpty then break
    let mut next : List Cfg := []
    for d in frontier do
      for e in threadSteps p k arch d i ++ extStepsX d i do
        let key := cfgKey e
        if !seen.contains key then
          seen := seen.insert key
          next := e :: next
    frontier := next
  return frontier.any fun d => !(threadSteps p k arch d i ++ extStepsX d i).isEmpty

/-- (arrays, P2) Thread `i` is at a `devMap` whose argument evaluates: there `extStepsX` offers only map's failure
result. -/
def atMapB (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ _ (.ext (.devMap ..) a) _ => (evalAt th.env a).isSome
    | .let_ _ (.ext (.devMapR ..) a) _ => (evalAt th.env a).isSome   -- (devMapR) as `devMap`
    | .let_ _ (.ext (.lnTry ..) a) _ => (evalAt th.env a).isSome   -- (Lend) only the status 0 there too
    | .let_ _ (.ext (.lendTry ..) a) _ => (evalAt th.env a).isSome   -- (lendTry) likewise
    | .let_ _ (.ext (.devMapO ..) a) _ => (evalAt th.env a).isSome   -- (devMapO) as `devMapR`
    | .let_ _ (.ext .counter a) _ => (evalAt th.env a).isSome   -- (counter) `extStepsX` offers only `0` there too
    | .let_ _ (.ext (.lend ..) a) _ => (evalAt th.env a).isSome   -- (Lend) only the bus word 0 there too
    | _ => false
  | none => false

/-- (arrays, P2) Does thread `i`'s solo search from `c`, `fuel` moves deep (thread moves and `extStepsX`, as `certB`,
`soloWrites` and `soloOpen` take them), expand a configuration at a `devMap` (`atMapB`)?  If so, the search took only
map's failure result there, so it may have missed a certificate or a promise candidate (`Trunc.map`). -/
def soloMap (p : Prog) (k : Promises.Knobs) (arch : Arch) (i fuel : Nat) (c : Cfg) : Bool := Id.run do
  let mut seen : Std.HashSet CfgKey := Std.HashSet.emptyWithCapacity.insert (cfgKey c)
  let mut frontier : List Cfg := [c]
  for _ in [0:fuel] do
    if frontier.isEmpty then break
    if frontier.any (atMapB · i) then return true
    let mut next : List Cfg := []
    for d in frontier do
      for e in threadSteps p k arch d i ++ extStepsX d i do
        let key := cfgKey e
        if !seen.contains key then
          seen := seen.insert key
          next := e :: next
    frontier := next
  return false

/-- Did a failed `certB p k arch f c i` stop short for want of fuel?  (No configuration within `f`
solo moves is promise-free, since `certB` failed; more fuel can only help if `soloOpen`.) -/
def certCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (f : Nat) (c : Cfg) (i : Nat) : Bool :=
  soloOpen p k arch i f c

/-- Did `soloWrites p k arch i f c` stop short for want of fuel (`soloOpen`)? -/
def candCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (i f : Nat) (c : Cfg) : Bool :=
  soloOpen p k arch i f c

/-- Did certification drop thread `i`'s extern move (the candidate of `extSuccs`) for want of
fuel? -/
def extCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext n a) e =>
        if (decide (ExtNeedsNoProm n th) && !th.promises.isEmpty) || !decide (ExtEnabled n th) then false else
        match evalAt th.env a with
        | some (_, ws) => (extRs b n i ws c.trace).any fun rs =>
            !certB p k arch b.solo (extCfg c i th x n e ws rs) i && certCut p k arch b.solo (extCfg c i th x n e ws rs) i
        | none => false
    | _ => false
  | none => false

/-- Did certification drop thread `i`'s spurious wake (the candidate of `wakeSuccs`) for want of fuel? Feeds the
`cert` cut flag beside `extCut`, so a lost wake is never silently absent. -/
def wakeCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext .park a) e =>
        if th.permit.isSome then false else match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x .park e ws []].any fun c' =>
            !certB p k arch b.solo c' i && certCut p k arch b.solo c' i
        | none => false
    | _ => false
  | none => false

/-- (arrays, P2) `extCut` for `Trunc.map`: did a failed certification of thread `i`'s extern move pass a `devMap`? -/
def extMapCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext n a) e =>
        if (decide (ExtNeedsNoProm n th) && !th.promises.isEmpty) || !decide (ExtEnabled n th) then false else
        match evalAt th.env a with
        | some (_, ws) => (extRs b n i ws c.trace).any fun rs =>
            !certB p k arch b.solo (extCfg c i th x n e ws rs) i && soloMap p k arch i b.solo (extCfg c i th x n e ws rs)
        | none => false
    | _ => false
  | none => false

/-- (arrays, P2) `wakeCut` for `Trunc.map`: did a failed certification of thread `i`'s spurious wake pass a `devMap`? -/
def wakeMapCut (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.ext .park a) e =>
        if th.permit.isSome then false else match evalAt th.env a with
        | some (_, ws) => [extCfg c i th x .park e ws []].any fun c' =>
            !certB p k arch b.solo c' i && soloMap p k arch i b.solo c'
        | none => false
    | _ => false
  | none => false

/-- Thread `i`'s part of `successorsAll`, with the certification and candidate truncations. -/
def thMovesT (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) (i : Nat) :
    List Cfg × Trunc :=
  let ts := (threadSteps p k arch c i).partition fun c' => certB p k arch b.solo c' i
  let ps : List Cfg × List Cfg × Bool :=
    match c.ths[i]? with
    | some th =>
        if k.promises && th.promises.length < b.maxP && !isDone th then
          let q := ((soloWrites p k arch i b.solo c).eraseDups.flatMap fun (a, v) =>
            (List.range c.mem.size).map fun w => promise c i a v w).partition
              fun c' => certB p k arch b.solo c' i
          (q.1, q.2, candCut p k arch i b.solo c)
        else ([], [], false)
    | none => ([], [], false)
  -- (arrays, P2) the candidate search ran (`soloWrites`) and passed a `devMap`
  let pm : Bool :=
    match c.ths[i]? with
    | some th => k.promises && th.promises.length < b.maxP && !isDone th && soloMap p k arch i b.solo c
    | none => false
  (ts.1 ++ ps.1 ++ extSuccs p k arch b c i ++ wakeSuccs p k arch b c i,
   { cert := (ts.2 ++ ps.2.1).any (fun c' => certCut p k arch b.solo c' i) || extCut p k arch b c i ||
       wakeCut p k arch b c i
     cand := ps.2.2
     map := (ts.2 ++ ps.2.1).any (fun c' => soloMap p k arch i b.solo c') || pm || extMapCut p k arch b c i ||
       wakeMapCut p k arch b c i })

/-- `successorsAll`, with the truncations its bounds caused. -/
def successorsAllT (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) :
    List Cfg × Trunc :=
  let rs := (List.range c.ths.size).map (thMovesT p k arch b c)
  (rs.flatMap (·.1), rs.foldl (fun t r => t.or r.2) {})

/-- The flags change nothing else: `successorsAllT` offers exactly `successorsAll`'s moves. -/
theorem successorsAllT_fst (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (c : Cfg) :
    (successorsAllT p k arch b c).1 = successorsAll p k arch b c := by
  simp only [successorsAllT, successorsAll, List.flatMap_map]
  congr 1
  funext i
  simp only [thMovesT, List.partition_eq_filter_filter]
  split <;> (try split) <;> simp_all

/-- `successors`, with the truncations: `successorsAllT`'s, and the node's (`nodeTrunc`; spawn
sites count iff `spawnOff`). -/
def successorsT (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (spawnOff : Bool)
    (c : Cfg) : List Cfg × Trunc :=
  let silent := (List.range c.ths.size).find? fun i =>
    match c.ths[i]? with
    | some th => !isDone th && !touchesMem th && !(threadSteps p k arch c i).isEmpty
    | none => false
  let nt := (nodeTrunc k.promises spawnOff b c).or { io := c.ths.any atCounterB }   -- (counter)
  match silent with
  | some i => (threadSteps p k arch c i, nt)
  | none => let r := successorsAllT p k arch b c; (r.1, r.2.or nt)

theorem successorsT_fst (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (s : Bool)
    (c : Cfg) : (successorsT p k arch b s c).1 = successors p k arch b c := by
  simp only [successorsT, successors]
  split <;> simp [successorsAllT_fst]

structure Explored where
  finals : List Cfg
  /-- configurations visited -/
  seen : Nat
  /-- `true` if the search was cut (`Trunc.isCut`: the depth bound, or another truncation) -/
  cut : Bool

/-- The memoised search for a successor function that also reports its truncations: the result,
and every truncation the search hit (`depth` if the bound left a frontier); `cut` is
`Trunc.isCut` of it. -/
def exploreMT (succ : Cfg → List Cfg × Trunc) (fuel : Nat) (c : Cfg) : Explored × Trunc :=
    Id.run do
  let mut seen : Std.HashSet CfgKey := Std.HashSet.emptyWithCapacity.insert (cfgKey c)
  let mut frontier : List Cfg := [c]
  let mut finals : List Cfg := []
  let mut tr : Trunc := {}
  for _ in [0:fuel] do
    if frontier.isEmpty then break
    let mut next : List Cfg := []
    for d in frontier do
      if d.final then finals := d :: finals
      else
        let (es, t) := succ d
        tr := tr.or t
        for e in es do
          let key := cfgKey e
          if !seen.contains key then
            seen := seen.insert key
            next := e :: next
    frontier := next
  let all := { tr with depth := !frontier.isEmpty }
  return (⟨finals, seen.size, all.isCut⟩, all)

def exploreM (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (fuel : Nat) (c : Cfg) :
    Explored :=
  (exploreMT (successorsT p k arch b true) fuel c).1

/-! ## §5 Message passing: the ill-typed version reads `undef`, the repair never does -/

namespace MP

def flagTy : Ty := .ptr .pub (.ptrOpt .pub .int)

/-- Allocate a cell holding `x` and store the *owned* pointer to the flag:
no `publish`, so no `fence st` between the initialising store and the flag. -/
def writerBad : Decl where
  name := "writer"; idx := []; arg := "a"
  argTy := .prod flagTy .int
  retTy := .unit
  body := .split (v "a") "f" "x"
    (lets [("c", .new (v "x") (some .int)), ("u", .store false (v "f") (v "c") none)] (.ret .unit))

/-- The repair: `publish` first. -/
def writerGood : Decl where
  name := "writer"; idx := []; arg := "a"
  argTy := .prod flagTy .int
  retTy := .unit
  body := .split (v "a") "f" "x"
    (lets [("c", .new (v "x") (some .int)), ("q", .publish (v "c")),
           ("u", .store false (v "f") (v "q") none)] (.ret .unit))

/-- Plain load of the flag; if set, plain load through it. -/
def reader : Decl where
  name := "reader"; idx := []; arg := "f"
  argTy := flagTy
  retTy := .int
  body := lets [("r", .load false (v "f"))]
    (.ifnull (v "r") (.ret (.lit 0)) "p"
      (lets [("y", .load false (v "p"))] (.ret (v "y"))))

def progBad : Prog := [writerBad, reader]
def progGood : Prog := [writerGood, reader]

#guard !accepts (checkProg progBad)
#guard accepts (checkProg progGood)
#eval match checkProg progBad with | .error e => e | .ok _ => "accepted"

/-- The flag is label 0, initially null; fresh labels start at 1. -/
def init : Cfg where
  mem := #[⟨⟨0, 0⟩, .null, 0⟩]
  lbase := 1
  ths := #[
    { term := .tail "writer" [] (v "a"),
      env := [("a", .prod flagTy .int, [cst (.loc ⟨0, 0⟩ 0), cst (.num 42)])] },
    { term := .tail "reader" [] (v "a"),
      env := [("a", flagTy, [cst (.loc ⟨0, 0⟩ 0)])] }]

def resultOf (th : TTh) : Option Val :=
  match th.term with
  | .ret a => (evalAt th.env a).bind fun (_, ws) => ws.head?.map (·.val)
  | _ => none

/-- Distinct outcomes: the reader's result and whether any load saw `undef`. -/
def outcomes (p : Prog) (arch : Arch) (b : Bounds := {}) : List (Option Val × Bool) :=
  ((explore p Promises.Knobs.all arch b b.depth init).map fun c =>
    ((c.ths[1]?).bind resultOf, c.ths.any (·.undefs > 0))).eraseDups

def sawUndef (p : Prog) (arch : Arch) : Bool := (outcomes p arch).any (·.2)

-- ARM: without `publish` the flag store may be promised ahead of the
-- initialising store, and the reader then sees the cell's `undef`.
#guard sawUndef progBad .arm
#guard (outcomes progBad .arm).contains (some .undef, true)
-- The repair never does, on either architecture; TSO orders the stores anyway.
#guard !sawUndef progGood .arm
#guard !sawUndef progBad .tso
#guard !sawUndef progGood .tso
-- ... and it still has both real outcomes (the explorer is not vacuous).
#guard (outcomes progGood .arm).contains (some (.num 42), false)
#guard (outcomes progGood .arm).contains (some (.num 0), false)

/-- The witness: memory, in timestamp order, of a run where the reader saw
`undef`.  Expect the promised flag store *before* the `undef` initialisation
and the store of 42. -/
def witness : List (Nat × Nat × String × Nat) :=
  match (explore progBad Promises.Knobs.all .arm {} 40 init).find? (·.ths.any (·.undefs > 0)) with
  | some c => c.mem.toList.map fun m => (m.loc.label, m.loc.offset, toString (repr m.val), m.view)
  | none => []

#eval witness

/-- Does any reachable configuration (within `fuel` explorer steps) hold an
outstanding promise? -/
def anyProm (k : Promises.Knobs) (p : Prog) (arch : Arch) : Nat → Cfg → Bool
  | 0, _ => false
  | f + 1, c => c.ths.any (!·.promises.isEmpty) ||
      (successorsAll p k arch {} c).any (anyProm k p arch f)

-- The `promises` knob is honoured by the explorer: off, no promise is ever
-- made; on, the run above that needs one makes it.
#guard !anyProm { promises := false } progBad .arm 8 init
#guard anyProm Promises.Knobs.all progBad .arm 8 init

end MP

/-! ## (F2) An `emit` inside a would-be certification window

Load buffering, with thread 0 emitting what it loaded before it stores.  The
`r0 = r1 = 1` outcome would need thread 0's promise of `y := 1` certified by a
solo run through the `emit`; but an `emit` needs an empty promise set and
`extSteps` stops there, so the outcome is excluded on every arch. -/
namespace LBE

def cellTy : Ty := .ptr .pub .int

def env0 : Env := [("x", cellTy, [cst (.loc ⟨0, 0⟩ 0)]), ("y", cellTy, [cst (.loc ⟨1, 0⟩ 0)])]

def init : Cfg where
  mem := #[⟨⟨0, 0⟩, .num 0, 0⟩, ⟨⟨1, 0⟩, .num 0, 0⟩]
  lbase := 2
  ths := #[
    { term := lets [("r", .load false (v "x")), ("u", .ext .emit (v "r")),
        ("s", .store false (v "y") (.lit 1) none)] (.ret (v "r")),
      env := env0 },
    { term := lets [("r", .load false (v "y")), ("s", .store false (v "x") (v "r") none)] (.ret (v "r")),
      env := env0 }]

/-- Distinct outcomes: both results and the trace. -/
def outs (arch : Arch) : List (Option Val × Option Val × List Event) :=
  ((explore [] Promises.Knobs.all arch {} 40 init).map fun c =>
    ((c.ths[0]?).bind MP.resultOf, (c.ths[1]?).bind MP.resultOf, c.trace)).eraseDups

-- ARM: no promise spans the `emit`, so `r0 = r1 = 1` is not found.
#guard !(outs .arm).contains (some (.num 1), some (.num 1), [.out 1])
#guard (outs .arm).contains (some (.num 0), some (.num 0), [.out 0])
-- TSO: no load buffering.
#guard !(outs .tso).contains (some (.num 1), some (.num 1), [.out 1])
-- The memoised search agrees on the ARM outcome.
#guard !((exploreM [] Promises.Knobs.all .arm {} 40 init).finals.map fun c =>
    ((c.ths[0]?).bind MP.resultOf, (c.ths[1]?).bind MP.resultOf, c.trace)).contains
      (some (.num 1), some (.num 1), [.out 1])

#eval outs .arm

end LBE

#print axioms freshLabel_inj

end TermRun

namespace TermSpawn
open CoreLang CoreTerm TermRun
open WeakMem (Ts)

/-- (barrier spawn) An argument word carries the setup's release view. -/
def bumpW (V : Ts) (w : Word) : Word := { w with view := max w.view V, rts := max w.rts V }

end TermSpawn

#print axioms TermRun.Cfg.n_pos
#print axioms TermRun.extSteps_elim
#print axioms TermRun.extSteps_intro
#print axioms TermRun.extSteps_frame
#print axioms TermRun.extSteps_shape
#print axioms TermRun.extSteps_thread
#print axioms TermRun.set_self
#print axioms TermRun.extSteps_mem
#print axioms TermRun.extSteps_pairs
#print axioms TermRun.extSteps_lbase
#print axioms TermRun.extSteps_boxFence
#print axioms TermRun.extSteps_size
#print axioms TermRun.extSteps_n
#print axioms TermRun.extSteps_ne
#print axioms TermRun.extSteps_self
#print axioms TermRun.extSteps_stOf
#print axioms TermRun.extSteps_promises
#print axioms TermRun.gOf_ext
#print axioms TermRun.set_get_cases
#print axioms TermRun.extSteps_nil
#print axioms TermRun.extSteps_noPromises
