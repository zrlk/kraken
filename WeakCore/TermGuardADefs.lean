import WeakCore.TermOverCrDefs
import WeakCore.TermPoolDefs
import WeakCore.TermStepper
/-! # TermGuardADefs: the widened guard `WinGA` and the side condition `OwnCohNoProm`, for `SysInvN`

Definitions by which `TermMainDefs` states `SysInvN`'s pool cover at the widened guard `WinGA` and the
`cohNPE` field.  Suffix rule: the guard is `WinGA`, and a lemma whose subject is the guard itself ends in
`_WinGA` (`guardOK_WinGA`); a constant about another object taken at that guard carries the short suffix
`GA` (`OverCrGA`, `fgnCovGA_of`), as `OverCrGG` carries `G` for "at the guard `G`".
* `WinA`, `AffAt`, `WinGA` / `OverCrGA`, `OwnCohNoProm`;
* `EPairUnitAt` is `TermReadCls.EPairUnit`'s body verbatim (TermReadCls imports TermMainDefs, so it cannot
  be imported here); the two are definitionally equal (TermCohNPStep uses one for the other). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The window condition (A) at unit `a` for bound `tw`. -/
def WinA (s : St) (a : Address) (tw : Ts) : Prop :=
  ∀ t m, s.mem[t]? = some m → m.loc = a → t ≤ tw → t ∈ s.promises ∨ t ≤ s.vs.coh m.loc

/-- The unit `⟨l, o⟩` of cell type `T` lies in an affine piece. -/
def AffAt (T : Ty) (o : Nat) : Prop :=
  ∃ q U us, TermPiece.Piece T q U ∧ accs U = some us ∧ q ≤ o ∧ o < q + nWords us ∧ Ty.affine U = true

/-- The widened guard: `WinG`, or (A) at an affine unit. -/
def WinGA (E : TEnv) (s : St) (l : AllocLabel) (cl : Cell) (o : Nat) (tw : Ts) : Prop :=
  TermOverCr.WinG E s l o tw ∨ (AffAt cl.ty o ∧ WinA s ⟨l, o⟩ tw)

/-- `OverCrG` at the guard `WinGA`. -/
def OverCrGA (Eg : GEnv) (c : Cfg) (cv : Nat → Ts → Res) : Prop :=
  ∀ i th (S : AllocLabel → Prop), c.ths[i]? = some th → ∀ l cl, (Cut Eg i S).sto l = some cl →
    cl.owner = some i → Eg.pfr l ≠ none →
    ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      TermOverCr.OverCrL (Cut Eg i S) (stOf c.mem c.pairs th) (cv i) l cl
        (WinGA (Cut Eg i S) (stOf c.mem c.pairs th) l cl) Gs ∧ TermOverCr.HolderLow (stOf c.mem c.pairs th) l Gs

/-- `TermReadCls.EPairUnit`'s body (verbatim; see the module note). -/
def EPairUnitAt (E : TEnv) (a : Address) : Prop :=
  ∃ c, E.sto a.label = some c ∧ ∃ n P, AtOff c.ty a.offset (.epair (.lit n) P) ∨
    (1 ≤ a.offset ∧ AtOff c.ty (a.offset - 1) (.epair (.lit n) P))

/-- At an affine non-word, non-epoch-pair unit of an own frontier cell, the owner's coherence message
is no outstanding promise of any thread. -/
def OwnCohNoProm (Eg : GEnv) (c : Cfg) : Prop :=
  ∀ j thj (S : AllocLabel → Prop) l cl o m, c.ths[j]? = some thj → (Cut Eg j S).sto l = some cl →
    cl.owner = some j → Eg.pfr l ≠ none → ¬ WordUnit (Cut Eg j S) ⟨l, o⟩ →
    ¬ EPairUnitAt (Cut Eg j S) ⟨l, o⟩ → AffAt cl.ty o →
    c.mem[thj.vs.coh ⟨l, o⟩]? = some m → m.loc = ⟨l, o⟩ → thj.vs.coh ⟨l, o⟩ ∉ allProms c

end TermGuardA
