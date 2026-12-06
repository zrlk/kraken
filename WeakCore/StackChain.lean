import WeakCore.Complete

/-!
# StackChain — the stack counting rule covers every callee

The checker's stack rule (`CoreTerm.cellsDecl`, `frameCells`, `liveWords`, `declCells`, `codeCellsOf`) charges a
restricted function one cell plus, at every node of its body, the words of the live binders, and at a call node the
callee's DECLARED budget on top.  This module proves, from the checker's acceptance alone, that the rule is
compositional:

* `frameCells_mono`: raising any callee's declared budget never lowers a caller's count;
* `frameCells_sub`: a frame's count covers the count at every sub-node (with the binders in scope there);
* `stack_chain`: in an accepted program, every nesting of calls that starts in a restricted function `f` (its frame
  with the live words at the call, then the callee's own nesting, and so on down) needs at most `f`'s declared budget.

This is a statement about the counting rule only (the checker's numbers), not about runs: no theorem here says that a
run's stack stays within the budget (that would be S2).  A call through a code value (`callc`) is charged the `S` of
the code value's restricted type; `Chain.callc` takes as its hypothesis that the callee's nesting fits that `S`.
-/

namespace StackChain

open CoreLang CoreTerm CoreTyping Complete

/-- `Sub vs e vs' e'`: `e'` is a sub-node of `e`, reached with the binders `vs'` in scope, where `frameCells` scans
the body from `e` with the binders `vs` (the same binder order as `frameCells`). -/
inductive Sub : List String → Expr → List String → Expr → Prop
  | refl (vs : List String) (e : Expr) : Sub vs e vs e
  | let_ {vs vs' x op e e'} : Sub (vs ++ [x]) e vs' e' → Sub vs (.let_ x op e) vs' e'
  | split {vs vs' a x y e e'} : Sub (vs ++ [x, y]) e vs' e' → Sub vs (.split a x y e) vs' e'
  | unpack {vs vs' a i x e e'} : Sub (vs ++ [x]) e vs' e' → Sub vs (.unpack a i x e) vs' e'
  | unpackT {vs vs' a α x e e'} : Sub (vs ++ [x]) e vs' e' → Sub vs (.unpackT a α x e) vs' e'
  | region {vs vs' a r q t e e'} : Sub (vs ++ [q, t]) e vs' e' → Sub vs (.region a r q t e) vs' e'
  | openPub {vs vs' a r q c e e'} : Sub (vs ++ [q, c]) e vs' e' → Sub vs (.openPub a r q c e) vs' e'
  | case1 {vs vs' a x e₁ y e₂ e'} : Sub (vs ++ [x]) e₁ vs' e' → Sub vs (.case a x e₁ y e₂) vs' e'
  | case2 {vs vs' a x e₁ y e₂ e'} : Sub (vs ++ [y]) e₂ vs' e' → Sub vs (.case a x e₁ y e₂) vs' e'
  | ifnull1 {vs vs' a e₁ x e₂ e'} : Sub vs e₁ vs' e' → Sub vs (.ifnull a e₁ x e₂) vs' e'
  | ifnull2 {vs vs' a e₁ x e₂ e'} : Sub (vs ++ [x]) e₂ vs' e' → Sub vs (.ifnull a e₁ x e₂) vs' e'
  | parity1 {vs vs' a k e₁ e₂ e'} : Sub vs e₁ vs' e' → Sub vs (.parity a k e₁ e₂) vs' e'
  | parity2 {vs vs' a k e₁ e₂ e'} : Sub vs e₂ vs' e' → Sub vs (.parity a k e₁ e₂) vs' e'
  | ifeq1 {vs vs' a b e₁ e₂ e'} : Sub vs e₁ vs' e' → Sub vs (.ifeq a b e₁ e₂) vs' e'
  | ifeq2 {vs vs' a b e₁ e₂ e'} : Sub vs e₂ vs' e' → Sub vs (.ifeq a b e₁ e₂) vs' e'
  | iflt1 {vs vs' a b x e₁ e₂ e'} : Sub (vs ++ [x]) e₁ vs' e' → Sub vs (.iflt a b x e₁ e₂) vs' e'
  | iflt2 {vs vs' a b x e₁ e₂ e'} : Sub (vs ++ [x]) e₂ vs' e' → Sub vs (.iflt a b x e₁ e₂) vs' e'
  | cas1 {vs vs' acq rel w e v t ok fail e'} : Sub (vs ++ [t]) ok vs' e' → Sub vs (.cas acq rel w e v t ok fail) vs' e'
  | cas2 {vs vs' acq rel w e v t ok fail e'} : Sub (vs ++ [t]) fail vs' e' → Sub vs (.cas acq rel w e v t ok fail) vs' e'
  | casp1 {vs vs' acq rel w e0 e1 v0 v1 t ok fail e'} :
      Sub (vs ++ [t]) ok vs' e' → Sub vs (.casp acq rel w e0 e1 v0 v1 t ok fail) vs' e'
  | casp2 {vs vs' acq rel w e0 e1 v0 v1 t ok fail e'} :
      Sub (vs ++ [t]) fail vs' e' → Sub vs (.casp acq rel w e0 e1 v0 v1 t ok fail) vs' e'

section frame
variable {ws : List (String × Nat)} {self : String}

/-- Monotonicity: larger callee budgets give a frame count at least as large. -/
theorem frameCells_mono {cc₁ cc₂ : String → Nat} {cd₁ cd₂ : At → Nat}
    (hc : ∀ f, cc₁ f ≤ cc₂ f) (hd : ∀ g, cd₁ g ≤ cd₂ g) :
    ∀ (e : Expr) (vs : List String), frameCells ws cc₁ cd₁ self vs e ≤ frameCells ws cc₂ cd₂ self vs e := by
  intro e
  induction e with
  | let_ x op e ih =>
      intro vs
      have hb : (match op with | .call f _ _ _ => cc₁ f | .callc g _ => cd₁ g | _ => 0) ≤
          (match op with | .call f _ _ _ => cc₂ f | .callc g _ => cd₂ g | _ => 0) := by
        split <;> simp_all
      simp only [frameCells]
      exact Nat.max_le.2 ⟨Nat.le_trans (Nat.add_le_add_left hb _) (Nat.le_max_left _ _),
        Nat.le_trans (ih (vs ++ [x])) (Nat.le_max_right _ _)⟩
  | split _ x y _ ih => intro vs; simp only [frameCells]; have := ih (vs ++ [x, y]); omega
  | unpack _ _ x _ ih => intro vs; simp only [frameCells]; have := ih (vs ++ [x]); omega
  | unpackT _ _ x _ ih => intro vs; simp only [frameCells]; have := ih (vs ++ [x]); omega
  | region _ _ q t _ ih => intro vs; simp only [frameCells]; have := ih (vs ++ [q, t]); omega
  | openPub _ _ q c _ ih => intro vs; simp only [frameCells]; have := ih (vs ++ [q, c]); omega
  | case _ x _ y _ ih₁ ih₂ =>
      intro vs; simp only [frameCells]; have := ih₁ (vs ++ [x]); have := ih₂ (vs ++ [y]); omega
  | ifnull _ _ x _ ih₁ ih₂ =>
      intro vs; simp only [frameCells]; have := ih₁ vs; have := ih₂ (vs ++ [x]); omega
  | parity _ _ _ _ ih₁ ih₂ | ifeq _ _ _ _ ih₁ ih₂ =>
      intro vs; simp only [frameCells]; have := ih₁ vs; have := ih₂ vs; omega
  | iflt _ _ x _ _ ih₁ ih₂ =>
      intro vs; simp only [frameCells]; have := ih₁ (vs ++ [x]); have := ih₂ (vs ++ [x]); omega
  | cas _ _ _ _ _ t _ _ ih₁ ih₂ | casp _ _ _ _ _ _ _ t _ _ ih₁ ih₂ =>
      intro vs; simp only [frameCells]; have := ih₁ (vs ++ [t]); have := ih₂ (vs ++ [t]); omega
  | ret _ => intro vs; simp only [frameCells]; omega
  | tail f _ _ _ =>
      intro vs; have := hc f; simp only [frameCells]; split <;> omega

/-- A frame's count covers the count at every sub-node. -/
theorem frameCells_sub {cc : String → Nat} {cd : At → Nat} {vs vs' : List String} {e e' : Expr}
    (h : Sub vs e vs' e') : frameCells ws cc cd self vs' e' ≤ frameCells ws cc cd self vs e := by
  induction h with
  | refl => exact Nat.le_refl _
  | _ => simp only [frameCells]; omega

/-- At every node, the frame's count covers the node's live words. -/
theorem liveWords_le {cc : String → Nat} {cd : At → Nat} (vs : List String) (e : Expr) :
    liveWords ws vs e ≤ frameCells ws cc cd self vs e := by
  cases e <;> simp only [frameCells] <;> (try split) <;> omega

/-- At a call node, the frame's count covers the live words plus the callee's declared budget. -/
theorem call_le {cc : String → Nat} {cd : At → Nat} (vs : List String) (x g : String) (is : List String) (a : At)
    (ts : List Ty) (e : Expr) :
    liveWords ws vs (.let_ x (.call g is a ts) e) + cc g ≤ frameCells ws cc cd self vs (.let_ x (.call g is a ts) e) := by
  simp only [frameCells]; omega

/-- At a call through a code value, the frame's count covers the live words plus the code type's `S`. -/
theorem callc_le {cc : String → Nat} {cd : At → Nat} (vs : List String) (x : String) (g a : At) (e : Expr) :
    liveWords ws vs (.let_ x (.callc g a) e) + cd g ≤ frameCells ws cc cd self vs (.let_ x (.callc g a) e) := by
  simp only [frameCells]; omega

/-- At a tail call to another function, the frame's count covers the callee's declared budget. -/
theorem tail_le {cc : String → Nat} {cd : At → Nat} (vs : List String) (g : String) (is : List String) (a : At)
    (ts : List Ty) (hg : g ≠ self) : cc g ≤ frameCells ws cc cd self vs (.tail g is a ts) := by
  simp only [frameCells, beq_iff_eq, hg, ↓reduceIte]; omega

end frame

/-- The binder table the checker gives a declaration (`checkBinders` over the declaration's context). -/
def tblOf (p : Prog) (d : Decl) : List (String × Ty) :=
  match checkBinders p (declCx d) d.body with | .ok t => t | .error _ => []

/-- The width table `cellsDecl` builds (the same `mapM`); `[]` when a binder has no fixed width. -/
def wsOf (d : Decl) (tbl : List (String × Ty)) : List (String × Nat) :=
  match ((d.arg, d.argTy) :: tbl).mapM (fun (x, t) =>
      match Ty.wordsClosed t with
      | some w => (pure (x, w) : Except String (String × Nat))
      | none => throw s!"{d.name}: a restricted function's binders must have a fixed width") with
  | .ok ws => ws
  | .error _ => []

/-- What `cellsDecl` computes, when it succeeds. -/
theorem cellsDecl_ok {p : Prog} {d : Decl} {tbl : List (String × Ty)} {c : Nat} (h : cellsDecl p d tbl = .ok c) :
    c = 1 + frameCells (wsOf d tbl) (declCells p) (codeCellsOf ((d.arg, d.argTy) :: tbl)) d.name [d.arg] d.body := by
  unfold cellsDecl at h; unfold wsOf
  generalize (List.mapM (m := Except String) (α := String × Ty) (β := String × Nat) _ ((d.arg, d.argTy) :: tbl)) = r at h ⊢
  cases r with
  | ok ws => simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | error e => simp [bind, Except.bind] at h

/-- `d` is the declaration `p` finds under its name, and it is restricted with stack budget `s`. -/
def RFind (p : Prog) (d : Decl) (s : Nat) : Prop :=
  p.find? (·.name == d.name) = some d ∧ ∃ fuel ro loop, d.kind = .restricted fuel s ro loop

/-- `Chain p f n`: some nesting of calls that starts in the restricted function `f` holds `n` cells by the counting
rule's own unit: each caller's frame (1 cell) with the words live at its call, then the callee's nesting.
`here`: the innermost frame, at any node of its body.  `call`: a call to `g`.  `tail`: a tail call to another function
(the caller's frame is charged 1 cell on top).  `callc`: a call through a code value whose nesting fits the code
value's restricted type (its `S`, by hypothesis). -/
inductive Chain (p : Prog) : String → Nat → Prop
  | here {d s vs e} : RFind p d s → Sub [d.arg] d.body vs e →
      Chain p d.name (1 + liveWords (wsOf d (tblOf p d)) vs e)
  | call {d s vs x g is a ts e m} : RFind p d s → Sub [d.arg] d.body vs (.let_ x (.call g is a ts) e) → Chain p g m →
      Chain p d.name (1 + liveWords (wsOf d (tblOf p d)) vs (.let_ x (.call g is a ts) e) + m)
  | tail {d s vs g is a ts m} : RFind p d s → Sub [d.arg] d.body vs (.tail g is a ts) → g ≠ d.name → Chain p g m →
      Chain p d.name (1 + m)
  | callc {d s vs x g a e m} : RFind p d s → Sub [d.arg] d.body vs (.let_ x (.callc g a) e) →
      m ≤ codeCellsOf ((d.arg, d.argTy) :: tblOf p d) g →
      Chain p d.name (1 + liveWords (wsOf d (tblOf p d)) vs (.let_ x (.callc g a) e) + m)

/-- An accepted program: a found restricted declaration's frame count (plus one) is within its declared budget,
which is what `declCells` charges for it. -/
theorem frame_le_budget {p : Prog} (hp : checkProg p = .ok ()) {d : Decl} {s : Nat} (hd : RFind p d s) :
    1 + frameCells (wsOf d (tblOf p d)) (declCells p) (codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) d.name [d.arg] d.body
      ≤ s ∧ declCells p d.name = s := by
  obtain ⟨hf, fuel, ro, loop, hk⟩ := hd
  have hmem : d ∈ p := List.mem_of_find?_eq_some hf
  have hka := ((checkProg_iff.1 hp).2.1 d hmem).2.2.2.2.2.2.2.2
  rw [hk] at hka
  obtain ⟨-, tbl, c, hb, hc, hcs⟩ := hka
  have ht : tblOf p d = tbl := by simp [tblOf, hb]
  refine ⟨?_, by simp [declCells, hf, hk]⟩
  rw [ht, ← cellsDecl_ok hc]; exact hcs

/-- **The counting rule covers every callee.** In a program the checker accepts, every nesting of calls that starts in
a restricted function `f` holds at most `f`'s declared stack budget (`declCells p f`). -/
theorem stack_chain {p : Prog} (hp : checkProg p = .ok ()) {f : String} {n : Nat} (h : Chain p f n) :
    n ≤ declCells p f := by
  induction h with
  | @here d s vs e hd hs =>
      obtain ⟨hb, hdc⟩ := frame_le_budget hp hd
      have h1 := liveWords_le (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) vs e
      have h2 := frameCells_sub (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) hs
      omega
  | @call d s vs x g is a ts e m hd hs _ ih =>
      obtain ⟨hb, hdc⟩ := frame_le_budget hp hd
      have h1 := call_le (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) vs x g is a ts e
      have h2 := frameCells_sub (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) hs
      omega
  | @tail d s vs g is a ts m hd hs hg _ ih =>
      obtain ⟨hb, hdc⟩ := frame_le_budget hp hd
      have h1 := tail_le (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) vs g is a ts hg
      have h2 := frameCells_sub (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) hs
      omega
  | @callc d s vs x g a e m hd hs hm =>
      obtain ⟨hb, hdc⟩ := frame_le_budget hp hd
      have h1 := callc_le (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) vs x g a e
      have h2 := frameCells_sub (ws := wsOf d (tblOf p d)) (cc := declCells p)
        (cd := codeCellsOf ((d.arg, d.argTy) :: tblOf p d)) (self := d.name) hs
      omega

end StackChain

#print axioms StackChain.stack_chain
#print axioms StackChain.frameCells_mono
