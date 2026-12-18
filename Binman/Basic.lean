/-!
# Basic types of the binman cycle model

References carry an address and a colour. The colour is the only thing a mutator or the
collector can observe; the model also carries two ghost fields that no step ever inspects:
the mask epoch at which the colour was assigned (so that colour reuse across cycles, the
"colour ABA", is visible to the invariants) and the identity of the object the reference is
meant to denote (so that reference equality can be stated).
-/

namespace Binman

/-- The three reference colours: marked in an even cycle, marked in an odd cycle, remapped. -/
inductive Col where
  | m0 | m1 | r
  deriving DecidableEq, Repr

/-- Mask epochs: epoch 0 is the initial state (good colour `R`, nothing to relocate).
Odd epochs are marking phases (good colour alternates `M0`, `M1`), even epochs `> 0` are
relocation phases (good colour `R`). -/
def colOf (e : Nat) : Col :=
  if e % 2 = 0 then .r else if e % 4 = 1 then .m0 else .m1

/-- An epoch is a marking epoch. -/
def isMark (e : Nat) : Prop := e % 2 = 1

instance : DecidablePred isMark := fun e => inferInstanceAs (Decidable (e % 2 = 1))

/-- A reference: `null` (colour 0, always passes the barrier) or a pointer to address `a`,
coloured `colOf e`, meant to denote the object with ghost identity `o`. -/
inductive Ref where
  | null
  | ptr (a e o : Nat)
  deriving DecidableEq, Repr

/-- The barrier's fast-path test against the mask of epoch `m`. Only the colour is used. -/
def Ref.good (m : Nat) : Ref → Bool
  | .null => true
  | .ptr _ e _ => colOf e == colOf m

/-- Per-object relocation state for objects of the evacuation set. -/
inductive RS where
  | untouched | pinned | moved (b : Nat)
  deriving DecidableEq, Repr

/-- Program counter of one mutator context (a thread, or a handler running over it)
inside a load: `slow a f j sr v`: the context loaded `v` from field `f` of object `a` (named by
the slot reference `sr`, kept as a ghost) into destination slot `j`, and `v` failed the fast
path; `heal a f j sr v w`: the slow path has
computed the healed value `w`; what remains is the heal compare-and-swap and the delivery. -/
inductive Pc where
  | idle
  | slow (a f j : Nat) (sr v : Ref)
  | heal (a f j : Nat) (sr v w : Ref)
  deriving DecidableEq, Repr

/-- Collector progress within the current mask epoch. -/
inductive CP where
  | h1wait | trace | ended | chosen | h3wait | copy | done
  deriving DecidableEq, Repr

/-- Point update of a function. -/
def upd {α β : Sort _} [DecidableEq α] (f : α → β) (a : α) (v : β) : α → β :=
  fun x => if x = a then v else f x

@[simp] theorem upd_same {α β : Sort _} [DecidableEq α] (f : α → β) (a : α) (v : β) :
    upd f a v a = v := by simp [upd]

theorem upd_ne {α β : Sort _} [DecidableEq α] (f : α → β) {a x : α} (v : β) (h : x ≠ a) :
    upd f a v x = f x := by simp [upd, h]

end Binman
