import WeakCore.S4Start
import WeakCore.S4Core
import WeakCore.TermStartD
import WeakCore.TermStartDI
import WeakCore.Complete
/-! # S4StartLem: the shipped starts satisfy `StartCallsOK`

The lemmas `StartCallsOK`'s docstring names: the wrapper start (`startW`) and the two device starts (`startD`,
`startDI`) satisfy the start condition when `main` and `setup` are not `loop` functions (`NoLoopFn`); for checked
programs that rests on `noLoopFn_of_checked`. -/

namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun

/-- `f` is not declared as a `loop` function (no declaration named `f` has the kind `restricted … (some B)`). -/
def NoLoopFn (p : Prog) (f : String) : Prop :=
  ∀ d, p.find? (·.name == f) = some d → ∀ fu s ro B, d.kind ≠ .restricted fu s ro (some B)

/-- The call-site test passes a call of a function that is not a `loop` function. -/
theorem callBad_noLoop {p : Prog} {f : String} (h : NoLoopFn p f) (bs : List String) (nam : List (String × Nat))
    (is : List String) : callBad p bs nam f is = none := by
  unfold callBad
  cases hf : p.find? (·.name == f) with
  | none => rfl
  | some d =>
    dsimp only
    split
    next fu s ro B hk => exact absurd hk (h d hf fu s ro B)
    next => rfl

/-- The counter test passes a call of a function that is not a `loop` function. -/
theorem argBad_noLoop {p : Prog} {f : String} (h : NoLoopFn p f) (bs : List String) (lits : List (String × Nat))
    (prs : Prs) (a : At) : argBad p bs lits prs f a = none := by
  unfold argBad
  cases hf : p.find? (·.name == f) with
  | none => rfl
  | some d =>
    dsimp only
    split
    next fu s ro B hk => exact absurd hk (h d hf fu s ro B)
    next => rfl

/-- The wrapper's exit tail makes no call. -/
theorem loopCallBad_exitTail (p : Prog) (self : String) (bs : List String) (lits : List (String × Nat))
    (nam : List (String × Nat)) (rt : Option Ty) :
    loopCallBad p self bs lits nam (TermStartW.exitTail rt) = none := by
  cases rt with
  | none => simp [TermStartW.exitTail, loopCallBad]
  | some t =>
    simp only [TermStartW.exitTail]
    repeat' split
    all_goals simp [loopCallBad]

/-- The wrapper's exit tail makes no call (counter test). -/
theorem loopArgBad_exitTail (p : Prog) (self : String) (bs : List String) (lits : List (String × Nat)) (prs : Prs)
    (rt : Option Ty) : loopArgBad p self bs lits prs (TermStartW.exitTail rt) = none := by
  cases rt with
  | none => simp [TermStartW.exitTail, loopArgBad]
  | some t =>
    simp only [TermStartW.exitTail]
    repeat' split
    all_goals simp [loopArgBad]

/-- **The wrapper start satisfies the start condition** when `main` is not a `loop` function. -/
theorem startCallsOK_startW {p : Prog} (hm : NoLoopFn p "main") :
    StartCallsOK p (TermStartW.startW p) := by
  simp [StartCallsOK, TermStartW.startW, TermStartW.wrapTh, startThOK, startCodeOK, TermStartW.wrapTerm,
    loopCallBad, loopArgBad, callBad_noLoop hm, argBad_noLoop hm, loopCallBad_exitTail, loopArgBad_exitTail]

/-- **The device start satisfies the start condition** when `setup` and `main` are not `loop` functions. -/
theorem startCallsOK_startD {p : Prog} (hs : NoLoopFn p "setup") (hm : NoLoopFn p "main") (b : TermStartD.Board) :
    StartCallsOK p (TermStartD.startD p b) := by
  simp [StartCallsOK, TermStartD.startD, TermStartD.boardTh, startThOK, startCodeOK, TermStartD.boardTerm,
    loopCallBad, loopArgBad, callBad_noLoop hs, callBad_noLoop hm, argBad_noLoop hs, argBad_noLoop hm,
    loopCallBad_exitTail, loopArgBad_exitTail]

/-- **The `spawnI` device start satisfies the start condition** when `setup` and `main` are not `loop` functions. -/
theorem startCallsOK_startDI {p : Prog} (hs : NoLoopFn p "setup") (hm : NoLoopFn p "main") (b : TermStartD.Board) :
    StartCallsOK p (TermStartDI.startDI p b) := by
  simp [StartCallsOK, TermStartDI.startDI, TermStartDI.boardThI, startThOK, startCodeOK, TermStartDI.boardTermI,
    loopCallBad, loopArgBad, callBad_noLoop hs, callBad_noLoop hm, argBad_noLoop hs, argBad_noLoop hm,
    loopCallBad_exitTail, loopArgBad_exitTail]

/-- A checked call with no index arguments is of a declaration with no index parameters (the `call` arm's
`instantiate` arity check). -/
theorem idx_nil_of_check_call {p : Prog} {cx : Cx} {x f : String} {a : At} {ts : List Ty} {e : Expr}
    (hc : CoreTerm.check p cx (.let_ x (.call f [] a ts) e) = .ok ()) {d : Decl}
    (hd : p.find? (·.name == f) = some d) : d.idx = [] := by
  rw [check_let] at hc
  cases hop : checkOp p cx x (.call f [] a ts) with
  | error m => simp [hop, bind, Except.bind] at hc
  | ok cx' =>
    cases hi : instantiate cx d [] ts with
    | error m =>
      rw [checkOp] at hop
      simp only [Prog.find, hd, hi, bind, Except.bind, pure, Except.pure] at hop
      cases hop
    | ok r =>
      unfold instantiate at hi
      simp only [bind, Except.bind] at hi
      split at hi
      · simp at hi
      · rename_i hlen
        cases hl : d.idx with
        | nil => rfl
        | cons i is => simp [hl] at hlen

/-- **A function the start code calls with no index arguments is not a `loop` function**, in a checked program. `hc` is
the start term's own shape: the call of `f` with no index arguments, checked in the start's context. The checker then
gives the restricted-function rules whenever `f` is a restricted declaration (`Complete.checkProg_restricted`), and a
`loop` function needs an index parameter (`S4Core.not_loop_of_idx_nil`), which the arity check rules out. -/
theorem noLoopFn_of_checked {p : Prog} {f : String} (hP : checkProg p = .ok ()) {cx : Cx} {x : String} {a : At}
    {ts : List Ty} {e : Expr} (hc : CoreTerm.check p cx (.let_ x (.call f [] a ts) e) = .ok ()) : NoLoopFn p f := by
  intro d hd fu s ro B hk
  have hmem : d ∈ p := List.mem_of_find?_eq_some hd
  have hR : RestrictedProg p := Complete.checkProg_restricted hP ⟨d, hmem, fu, s, ro, some B, hk⟩
  exact S4Core.not_loop_of_idx_nil (checkProg_sound p hP) (S4Core.RestrictedProg.shape hR) hmem
    (idx_nil_of_check_call hc hd) fu s ro B hk

/-! ### For checked programs: the start lemmas from the checked start term -/

/-- A successful bind has a successful first step. -/
theorem bind_ok {α β : Type} {m : M α} {k : α → M β} {b : β} (h : (m >>= k) = .ok b) : ∃ a, m = .ok a ∧ k a = .ok b := by
  cases hm : m with
  | error e => simp [hm, bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [hm, bind, Except.bind] using h⟩

/-- The rest of a checked `let` is checked in some context. -/
theorem check_let_rest {p : Prog} {cx : Cx} {x : String} {op : Op} {e : Expr} (h : check p cx (.let_ x op e) = .ok ()) :
    ∃ cx', check p cx' e = .ok () := by
  rw [check_let] at h
  obtain ⟨cx', -, h'⟩ := bind_ok h
  exact ⟨cx', h'⟩

/-- The rest of a checked `split` is checked in some context. -/
theorem check_split_rest {p : Prog} {cx : Cx} {a : At} {x y : String} {e : Expr} (h : check p cx (.split a x y e) = .ok ()) :
    ∃ cx', check p cx' e = .ok () := by
  rw [check_split] at h
  obtain ⟨⟨t, c⟩, -, h'⟩ := bind_ok h
  simp only at h'
  split at h'
  · obtain ⟨c1, -, h1⟩ := bind_ok h'
    obtain ⟨c2, -, h2⟩ := bind_ok h1
    exact ⟨c2, h2⟩
  · cases h'

/-- In a checked device-start body, the call of `main` (after `setup`, the split, the device spawn and the pair) is checked
in some context. -/
theorem board_main_check {p : Prog} {cx : Cx} {dev : String} {T : Ty} {rt : Option Ty}
    (hc : check p cx (TermStartD.boardTerm dev T rt) = .ok ()) :
    ∃ cx', check p cx' (.let_ "r" (.call "main" [] (.var "m")) (TermStartW.exitTail rt)) = .ok () := by
  obtain ⟨c1, h1⟩ := check_let_rest hc
  obtain ⟨c2, h2⟩ := check_split_rest h1
  obtain ⟨c3, h3⟩ := check_let_rest h2
  exact check_let_rest h3

/-- As `board_main_check`, for the `spawnI` device start's body. -/
theorem boardI_main_check {p : Prog} {cx : Cx} {dev : String} {T : Ty} {rt : Option Ty}
    (hc : check p cx (TermStartDI.boardTermI dev T rt) = .ok ()) :
    ∃ cx', check p cx' (.let_ "r" (.call "main" [] (.var "m")) (TermStartW.exitTail rt)) = .ok () := by
  obtain ⟨c1, h1⟩ := check_let_rest hc
  obtain ⟨c2, h2⟩ := check_split_rest h1
  obtain ⟨c3, h3⟩ := check_let_rest h2
  exact check_let_rest h3

/-- **The wrapper start of a checked program satisfies the start condition** when its body is checked. -/
theorem startCallsOK_startW_of_check {p : Prog} (hP : checkProg p = .ok ())
    (hc : check p TermStartW.wcx (TermStartW.wrapTerm (TermStartW.mainRet p)) = .ok ()) :
    StartCallsOK p (TermStartW.startW p) :=
  startCallsOK_startW (noLoopFn_of_checked hP hc)

/-- **The device start of a checked program satisfies the start condition** when its body is checked. -/
theorem startCallsOK_startD_of_check {p : Prog} (hP : checkProg p = .ok ()) {b : TermStartD.Board}
    (hc : check p (TermStartD.bcx b) (TermStartD.boardTerm b.dev b.devTy (TermStartW.mainRet p)) = .ok ()) :
    StartCallsOK p (TermStartD.startD p b) :=
  have ⟨_, hm⟩ := board_main_check hc
  startCallsOK_startD (noLoopFn_of_checked hP hc) (noLoopFn_of_checked hP hm) b

/-- **The `spawnI` device start of a checked program satisfies the start condition** when its body is checked. -/
theorem startCallsOK_startDI_of_check {p : Prog} (hP : checkProg p = .ok ()) {b : TermStartD.Board}
    (hc : check p (TermStartD.bcx b) (TermStartDI.boardTermI b.dev b.devTy (TermStartW.mainRet p)) = .ok ()) :
    StartCallsOK p (TermStartDI.startDI p b) :=
  have ⟨_, hm⟩ := boardI_main_check hc
  startCallsOK_startDI (noLoopFn_of_checked hP hc) (noLoopFn_of_checked hP hm) b

end TermSound

#print axioms TermSound.board_main_check
#print axioms TermSound.boardI_main_check
#print axioms TermSound.startCallsOK_startW_of_check
#print axioms TermSound.startCallsOK_startD_of_check
#print axioms TermSound.startCallsOK_startDI_of_check
#print axioms TermSound.idx_nil_of_check_call
#print axioms TermSound.noLoopFn_of_checked
#print axioms TermSound.startCallsOK_startW
#print axioms TermSound.startCallsOK_startD
#print axioms TermSound.startCallsOK_startDI
