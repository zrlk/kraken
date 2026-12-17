/-
**The ISA-free node steps with buffers and slices** (the IR side of an
`Accepted2` edge).

`NIB` is `NJB` (`Spike/Lib/Src/NJLB.lean`) over an IR valuation `ι`
(`NodeIE`); `NJB` is `NIB` at the slot valuation (`njb_iff_slot`) and at any
valuation the slots agree with (`njb_iff`). At an `NIB` node, the IR step
of the instruction or terminator the lowering emits moves the source along.

- `NIB.ops`, `NIB.opd`: two one-word operands at a node; a placed operand
  is valued.
- `NIB.addOk`, `NIB.subSat`: a checked `+` without carry and a saturating
  `-` at the IR step's next valuation.
- `NIB.brEq`: the integer `if` at the terminator step's outcome.
- `localStep_tailEnter`, `NIB.tail`: a tail call enters the callee's body,
  its argument words representing the passed values.
- `NIB.vals`: operands placing an atom are valued.
- `NIB.retVals`, `NIB.retN`: a `ret` of one-word operands is valued; at its
  terminator step the returned values are the source's words' (with
  `irVals_getElem`, `irVals_of_getElem`, `wordsRep_onesI`).
-/
import Spike.Lib.IR.NodeStep
import Spike.Lib.Src.NJLB

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Spike.Lib
open Spike.Lib.Form (SEnv sevalAt lookupS WordPl SRepE irVal slotVal LocOk NodeIE NodeJE)
open Spike.Lib.IR (IROut IRStep IRTerm)
open Scc.Lower (LitV litAt csAfter bufsAfter)
open Scc.Sem (ValRep)

set_option linter.unusedSimpArgs false

section NIB

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {rs : Scc.IR.Reg → Option Int}
  {lits : List (String × LitV)} {cs bufs : List (String × Nat)} {L : WeakMem.AllocLabel → Prop}
  {sm : WeakMem.Memory} {lsize : WeakMem.AllocLabel → Nat} {B : Nat}

/-- **The ISA-free node invariant with buffers and slices**: `NJB` over the
IR valuation `ι`. -/
def NIB (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat)
    (lits : List (String × LitV)) (cs bufs : List (String × Nat)) (L : WeakMem.AllocLabel → Prop)
    (sm : WeakMem.Memory) (lsize : WeakMem.AllocLabel → Nat) (B : Nat) (t : Expr) (s : SEnv)
    (ι : Scc.IR.Reg → Option Nat) (c : Ctl) : Prop :=
  ∃ c', LocalRun p c c' ∧ NodeIE lbl t s ι c' ∧ EnvLit lits c'.env ∧ EnvB lits cs bufs L sm lsize c'.env ∧
    MemB L sm B ∧ EnvSmall c'.env

/-- **`NJB` is `NIB` at the slot valuation.** -/
theorem njb_iff_slot {t : Expr} {s : SEnv} {sl : Int → BitVec 64} {c : Ctl} :
    NJB p lbl rs lits cs bufs L sm lsize B t s sl c ↔ NIB p lbl lits cs bufs L sm lsize B t s (slotVal rs sl) c :=
  ⟨fun ⟨c', hr, hj, h⟩ => ⟨c', hr, Spike.Lib.Form.nodeJE_iff_slot.mp hj, h⟩,
    fun ⟨c', hr, hj, h⟩ => ⟨c', hr, Spike.Lib.Form.nodeJE_iff_slot.mpr hj, h⟩⟩

/-- **`NJB` is `NIB` at any valuation the slots agree with.** -/
theorem njb_iff {t : Expr} {s : SEnv} {sl : Int → BitVec 64} {c : Ctl} :
    NJB p lbl rs lits cs bufs L sm lsize B t s sl c ↔ ∃ ι, NIB p lbl lits cs bufs L sm lsize B t s ι c ∧ LocOk rs ι sl :=
  ⟨fun h => ⟨_, njb_iff_slot.mp h, Spike.Lib.Form.locOk_slotVal rs sl⟩,
    fun ⟨_, ⟨c', hr, hj, h⟩, hl⟩ => ⟨c', hr, Spike.Lib.Form.nodeJE_iff.mpr ⟨_, hj, hl⟩, h⟩⟩

/-- **A placed one-word operand is valued** at an `NIB` node. -/
theorem NIB.opd {t : Expr} {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta : Ty}
    {pa : Scc.IR.Operand} (h : NIB p lbl lits cs bufs L sm lsize B t s ι c) (ha : sevalAt s a = some (ta, [.one pa])) :
    ∃ v, irVal ι pa = some v := by
  obtain ⟨c1, -, hj, -⟩ := h
  obtain ⟨_, ws, -, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  match ws, hw with
  | [_], ⟨⟨v, hv, _⟩, _⟩ => exact ⟨v, hv⟩

/-- **Two one-word operands at an `NIB` node** (`NJB.ops` over `ι`). -/
theorem NIB.ops {t : Expr} {a b : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta tb : Ty}
    {pa pb : Scc.IR.Operand} {va vb : Nat} (h : NIB p lbl lits cs bufs L sm lsize B t s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hsa : InLits lits a) (hsb : InLits lits b)
    (hma : litMask (litAt lits a) = [true]) (hmb : litMask (litAt lits b) = [true])
    (hva : irVal ι pa = some va) (hvb : irVal ι pb = some vb) :
    ∃ c1 wa wb ta' tb', LocalRun p c c1 ∧ NodeIE lbl t s ι c1 ∧ EnvLit lits c1.env ∧
      EnvB lits cs bufs L sm lsize c1.env ∧ MemB L sm B ∧ EnvSmall c1.env ∧ TermRun.evalAt c1.env a = some (ta', [wa]) ∧
      TermRun.evalAt c1.env b = some (tb', [wb]) ∧
      ValRep lbl wa.val va ∧ ValRep lbl wb.val vb ∧ wa.val = .num va ∧ wb.val = .num vb ∧
      va < 2 ^ 64 ∧ vb < 2 ^ 64 := by
  obtain ⟨c1, hr, hj, hn, hB, hm, hS⟩ := h
  obtain ⟨ta', wsa, hea, -, hwa⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  obtain ⟨tb', wsb, heb, -, hwb⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) hb
  have hna := (hn.evalAt hsa ha hea).2
  have hnb := (hn.evalAt hsb hb heb).2
  match wsa, wsb, hwa, hwb, hna, hnb with
  | [wa], [wb], ⟨⟨v, hv, hra⟩, _⟩, ⟨⟨u, hu, hrb⟩, _⟩, hna, hnb =>
    rw [hva] at hv; rw [hvb] at hu
    cases hv; cases hu
    obtain ⟨n, hn1, hn2⟩ := hna.one hma
    obtain ⟨m, hm1, hm2⟩ := hnb.one hmb
    have e1 := hra; rw [hn1] at e1
    have e2 := hrb; rw [hm1] at e2
    rw [valRep_num e1] at hra ⊢; rw [valRep_num e2] at hrb ⊢
    exact ⟨c1, wa, wb, ta', tb', hr, hj, hn, hB, hm, hS, hea, heb, hra, hrb, hn1, hm1, hn2, hm2⟩

/-- **The checked `+` at its IR step, without carry** (`addChk d pa pb` with
a next valuation): `x` bound to the sum at `d` (fresh for the placed
operands). -/
theorem NIB.addOk {x : String} {a b : At} {e : Expr} {s : SEnv} {ι ι' : Scc.IR.Reg → Option Nat} {c : Ctl}
    {ta tb : Ty} {pa pb : Scc.IR.Operand} {d : Scc.IR.Reg}
    (h : NIB p lbl lits cs bufs L sm lsize B (.let_ x (.add a b) e) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hsa : InLits lits a) (hsb : InLits lits b)
    (hma : litMask (litAt lits a) = [true]) (hmb : litMask (litAt lits b) = [true])
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d)
    (hst : IRStep (.addChk d pa pb) ι (.next ι')) :
    NIB p lbl ((x, .leaf none) :: lits) (csAfter x cs (.add a b)) (bufsAfter x cs bufs (.add a b)) L sm lsize B e
      ((x, .int, [.one (.reg d)]) :: s) ι' c := by
  cases hst with
  | @addOk _ _ _ _ va vb hva hvb hlt =>
  obtain ⟨c1, wa, wb, _, _, hr, hj, hn, hB, hm, hS, hea, heb, hra, hrb, hna, hnb, -, -⟩ :=
    h.ops ha hb hsa hsb hma hmb hva hvb
  have hst := localStep_add (p := p) hj.1 hea heb
  refine ⟨_, hr.trans (.single hst), (hj.step hst rfl ?_ (irVal_setV_placed _ hfr)).2,
    hn.cons rfl (NumL.of_all fun w hw => ?_),
    hB.cons (SliceL.leaf _ _) (by rintro _ (h | h) <;> cases h) (by intro _ _ h; cases h), hm,
    EnvSmall.cons hS ?_⟩
  · exact ⟨⟨_, irVal_setV_self ι d _, Scc.Sem.valRep_addW hra hrb hlt⟩, trivial⟩
  · simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨_, by simp [TermRun.addW, hna, hnb, TermRun.cst]; rfl, hlt⟩
  · have : TermRun.addW wa wb = TermRun.cst (.num (va + vb)) := by simp [TermRun.addW, hna, hnb]
    rw [this]; exact WordsSmall.num hlt

/-- **The saturating `-` at its IR step** (`subSat d pa pb`): `x` bound to
the difference at `d` (fresh for the placed operands). -/
theorem NIB.subSat {x : String} {a b : At} {e : Expr} {s : SEnv} {ι ι' : Scc.IR.Reg → Option Nat} {c : Ctl}
    {ta tb : Ty} {pa pb : Scc.IR.Operand} {d : Scc.IR.Reg}
    (h : NIB p lbl lits cs bufs L sm lsize B (.let_ x (.sub a b) e) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hsa : InLits lits a) (hsb : InLits lits b)
    (hma : litMask (litAt lits a) = [true]) (hmb : litMask (litAt lits b) = [true])
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d)
    (hst : IRStep (.subSat d pa pb) ι (.next ι')) :
    NIB p lbl ((x, .leaf none) :: lits) (csAfter x cs (.sub a b)) (bufsAfter x cs bufs (.sub a b)) L sm lsize B e
      ((x, .int, [.one (.reg d)]) :: s) ι' c := by
  cases hst with
  | @subSat _ _ _ _ va vb hva hvb =>
  obtain ⟨c1, wa, wb, _, _, hr, hj, hn, hB, hm, hS, hea, heb, hra, hrb, hna, hnb, hlta, -⟩ :=
    h.ops ha hb hsa hsb hma hmb hva hvb
  have hst := localStep_sub (p := p) hj.1 hea heb
  refine ⟨_, hr.trans (.single hst), (hj.step hst rfl ?_ (irVal_setV_placed _ hfr)).2,
    hn.cons rfl (NumL.of_all fun w hw => ?_),
    hB.cons (SliceL.leaf _ _) (by rintro _ (h | h) <;> cases h) (by intro _ _ h; cases h), hm,
    EnvSmall.cons hS ?_⟩
  · exact ⟨⟨_, irVal_setV_self ι d _, Scc.Sem.valRep_subW hra hrb⟩, trivial⟩
  · simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨_, by simp [TermRun.subW, hna, hnb, TermRun.cst]; rfl, by omega⟩
  · have : TermRun.subW wa wb = TermRun.cst (.num (va - vb)) := by simp [TermRun.subW, hna, hnb]
    rw [this]; exact WordsSmall.num (by omega)

/-- **The integer `if` at its terminator step** (`br eq pa pb lt lf`): the
jump's label is the branch the source takes, at the same valuation. -/
theorem NIB.brEq {a b : At} {yes no : Expr} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta tb : Ty}
    {pa pb : Scc.IR.Operand} {lt lf : Scc.IR.Label} {out : IROut}
    (h : NIB p lbl lits cs bufs L sm lsize B (.ifeq a b yes no) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hsa : InLits lits a) (hsb : InLits lits b)
    (hma : litMask (litAt lits a) = [true]) (hmb : litMask (litAt lits b) = [true])
    (hst : IRTerm (.br .eq pa pb lt lf) ι out) :
    ∃ va vb : Nat, irVal ι pa = some va ∧ irVal ι pb = some vb ∧ out = .jump (if va = vb then lt else lf) ι ∧
      NIB p lbl lits cs bufs L sm lsize B (if va = vb then yes else no) s ι c := by
  cases hst with
  | brEq hva hvb =>
    refine ⟨_, _, hva, hvb, rfl, ?_⟩
    obtain ⟨c1, wa, wb, _, _, hr, hj, hn, hB, hm, hS, hea, heb, -, -, hna, hnb, -, -⟩ :=
      h.ops ha hb hsa hsb hma hmb hva hvb
    have hst := localStep_ifeq (p := p) hj.1 hea heb hna hnb
    exact ⟨_, hr.trans (.single hst), ⟨rfl, rfl, hj.2.2⟩, hn, hB, hm, hS⟩

/-- **The values of a list of operands, by index.** -/
theorem irVals_getElem {ι : Scc.IR.Reg → Option Nat} :
    ∀ {os : List Scc.IR.Operand} {ns : List Nat}, Spike.Lib.IR.irVals ι os = some ns →
      ∀ j (h1 : j < os.length) (h2 : j < ns.length), irVal ι os[j] = some ns[j]
  | [], _, _, j, h1, _ => absurd h1 (by simp)
  | o :: os, ns, h, j, h1, h2 => by
    simp only [Spike.Lib.IR.irVals, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hs, rfl⟩ := h
    match j, h1, h2 with
    | 0, _, _ => exact hv
    | j + 1, h1, h2 => exact irVals_getElem hs j (by simpa using h1) (by simpa using h2)

/-- **Operands each valued have their list of values.** -/
theorem irVals_of_getElem {ι : Scc.IR.Reg → Option Nat} :
    ∀ {os : List Scc.IR.Operand}, (∀ j (h : j < os.length), ∃ v, irVal ι os[j] = some v) →
      ∃ ns, Spike.Lib.IR.irVals ι os = some ns
  | [], _ => ⟨[], rfl⟩
  | o :: os, h => by
    obtain ⟨v, hv⟩ := h 0 (by simp)
    obtain ⟨ns, hs⟩ := irVals_of_getElem (os := os) fun j hj => h (j + 1) (by simpa using hj)
    exact ⟨v :: ns, Spike.Lib.IR.irVals_cons hv hs⟩

/-- **Words at one-word placements**, by index (any operand values). -/
theorem wordsRep_onesI {lbl : WeakMem.AllocLabel → Option Nat} {val : Scc.IR.Operand → Option Nat} :
    ∀ {ws : List TermRun.Word} {vs : List Scc.IR.Operand}, Spike.Lib.Form.WordsRep lbl val ws (vs.map .one) →
      ws.length = vs.length ∧
        ∀ j (h1 : j < ws.length) (h2 : j < vs.length), ∃ v, val vs[j] = some v ∧ ValRep lbl ws[j].val v
  | [], [], _ => ⟨rfl, fun j h => absurd h (by simp)⟩
  | w :: ws, v :: vs, h => by
    obtain ⟨hw, hr⟩ := h
    obtain ⟨hl, hi⟩ := wordsRep_onesI hr
    refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
    match j, h1, h2 with
    | 0, _, _ => exact hw
    | j + 1, h1, h2 => exact hi j (by simpa using h1) (by simpa using h2)
  | [], _ :: _, h => by simp [Spike.Lib.Form.WordsRep] at h
  | _ :: _, [], h => by simp [Spike.Lib.Form.WordsRep] at h

/-- **Operands placing an atom are valued** at an `NIB` node (`a` placed
at one-word operands `vs`, at any term). -/
theorem NIB.vals {t : Expr} {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta : Ty}
    {vs : List Scc.IR.Operand} (h : NIB p lbl lits cs bufs L sm lsize B t s ι c)
    (ha : sevalAt s a = some (ta, vs.map .one)) : ∃ ns, Spike.Lib.IR.irVals ι vs = some ns := by
  obtain ⟨c1, -, hj, -⟩ := h
  obtain ⟨_, ws, -, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  obtain ⟨hwl, hwi⟩ := wordsRep_onesI hw
  exact irVals_of_getElem fun j hj =>
    let ⟨v, hv, _⟩ := hwi j (hwl ▸ hj) hj
    ⟨v, hv⟩

/-- **A `ret`'s operands are valued** at an `NIB` node at `ret a` (`a`
placed at one-word operands `vs`). -/
theorem NIB.retVals {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {t : Ty}
    {vs : List Scc.IR.Operand} (h : NIB p lbl lits cs bufs L sm lsize B (.ret a) s ι c)
    (ha : sevalAt s a = some (t, vs.map .one)) : ∃ ns, Spike.Lib.IR.irVals ι vs = some ns := by
  obtain ⟨c1, -, hj, -⟩ := h
  obtain ⟨_, ws, -, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  obtain ⟨hwl, hwi⟩ := wordsRep_onesI hw
  exact irVals_of_getElem fun j hj =>
    let ⟨v, hv, _⟩ := hwi j (hwl ▸ hj) hj
    ⟨v, hv⟩

/-- **`ret a` at its terminator step** (`ret vs`, `a` placed at one-word
operands `vs`): the returned values are the ones the source's words at `a`
represent; the source reaches a control at `ret a` with no hold. -/
theorem NIB.retN {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {t : Ty}
    {vs : List Scc.IR.Operand} {out : IROut} (h : NIB p lbl lits cs bufs L sm lsize B (.ret a) s ι c)
    (ha : sevalAt s a = some (t, vs.map .one)) (hst : IRTerm (.ret vs) ι out) :
    ∃ ns, out = .ret ns ∧ ∃ c1 t' ws, LocalRun p c c1 ∧ c1.term = .ret a ∧ c1.hold = none ∧
      TermRun.evalAt c1.env a = some (t', ws) ∧ ws.length = vs.length ∧
      ∀ j (h1 : j < ws.length) (h2 : j < ns.length), ValRep lbl ws[j].val ns[j] := by
  cases hst with
  | @ret _ _ ns hs =>
    obtain ⟨c1, hr, hj, -⟩ := h
    obtain ⟨t', ws, he, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
    obtain ⟨hwl, hwi⟩ := wordsRep_onesI hw
    refine ⟨ns, rfl, c1, t', ws, hr, hj.1, hj.2.1, he, hwl, fun j h1 h2 => ?_⟩
    obtain ⟨v, hv, hrep⟩ := hwi j h1 (hwl ▸ h1)
    rw [irVals_getElem hs j (hwl ▸ h1) h2] at hv
    cases hv
    exact hrep

/-- **`tail f [] a []` enters `f`'s body** with its argument bound to `a`'s
words: a local step. -/
theorem localStep_tailEnter {c : Ctl} {f : String} {is : List String} {a : At} {d : Decl}
    {t : Ty} {ws : List TermRun.Word} (ht : c.term = .tail f is a [])
    (hd : p.find? (·.name == f) = some d) (ha : TermRun.evalAt c.env a = some (t, ws)) :
    LocalStep p c ⟨d.body, [(d.arg, TermRun.close [] d.argTy, ws)], none⟩ := by
  refine ⟨rfl, ?_⟩
  intro g mem pairs th hg ht' he hσ _
  subst hg
  simp [TermRun.tstep, ht', ht, TermRun.enter, hd, he, ha, hσ, TermRun.ol]

/-- **A tail call at its terminator step** (`tail g vs`, `a` placed at
one-word operands `vs`): the passed values are the ones the source's words
at `a` represent, and the source enters `f`'s body with its argument bound to
those words (each a number below `2^64`). -/
theorem NIB.tail {f : String} {is : List String} {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl}
    {t : Ty} {vs : List Scc.IR.Operand} {g : Scc.IR.Sym} {out : IROut} {d : Decl}
    (h : NIB p lbl lits cs bufs L sm lsize B (.tail f is a []) s ι c)
    (ha : sevalAt s a = some (t, vs.map .one)) (hd : p.find? (·.name == f) = some d)
    (hst : IRTerm (.tail g vs) ι out) :
    ∃ ns, out = .tcall g ns ∧ ∃ c1 ws, LocalRun p c c1 ∧
      LocalStep p c1 ⟨d.body, [(d.arg, TermRun.close [] d.argTy, ws)], none⟩ ∧ ws.length = vs.length ∧
      (∀ j (h1 : j < ws.length) (h2 : j < ns.length), ValRep lbl ws[j].val ns[j]) ∧
      EnvSmall [(d.arg, TermRun.close [] d.argTy, ws)] ∧ EnvLit lits c1.env ∧ EnvB lits cs bufs L sm lsize c1.env ∧
      MemB L sm B := by
  cases hst with
  | @tail _ _ _ ns hs =>
    obtain ⟨c1, hr, hj, hn, hB, hm, hS⟩ := h
    obtain ⟨t', ws, he, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
    obtain ⟨hwl, hwi⟩ := wordsRep_onesI hw
    refine ⟨ns, rfl, c1, ws, hr, localStep_tailEnter hj.1 hd he, hwl, fun j h1 h2 => ?_, ?_, hn, hB, hm⟩
    · obtain ⟨v, hv, hrep⟩ := hwi j h1 (hwl ▸ h1)
      rw [irVals_getElem hs j (hwl ▸ h1) h2] at hv
      cases hv
      exact hrep
    · exact EnvSmall.cons (fun _ hb => absurd hb (List.not_mem_nil)) (EnvSmall.evalAt hS ha he)

/-- **A tail call at its terminator step, its argument one number**
(`NIB.tail` with `a` in the walk's layouts at a one-word leaf, `hm`, at
one placement, `hpl`): the passed word a number below `2^64`. -/
theorem NIB.tail_num {f : String} {is : List String} {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat}
    {c : Ctl} {t : Ty} {vs : List Scc.IR.Operand} {g : Scc.IR.Sym} {out : IROut} {d : Decl}
    (h : NIB p lbl lits cs bufs L sm lsize B (.tail f is a []) s ι c)
    (ha : sevalAt s a = some (t, vs.map .one)) (hd : p.find? (·.name == f) = some d)
    (hst : IRTerm (.tail g vs) ι out) (hin : InLits lits a) (hpl : plLen t = some vs.length)
    (hmk : litMask (litAt lits a) = [true]) :
    ∃ ns, out = .tcall g ns ∧ ∃ c1 w, LocalRun p c c1 ∧
      LocalStep p c1 ⟨d.body, [(d.arg, TermRun.close [] d.argTy, [w])], none⟩ ∧ [w].length = vs.length ∧
      (∀ j (h1 : j < [w].length) (h2 : j < ns.length), ValRep lbl [w][j].val ns[j]) ∧
      EnvSmall [(d.arg, TermRun.close [] d.argTy, [w])] ∧ EnvLit lits c1.env ∧ EnvB lits cs bufs L sm lsize c1.env ∧
      MemB L sm B ∧ IsNum w := by
  cases hst with
  | @tail _ _ _ ns hs =>
    obtain ⟨c1, hr, hj, hn, hB, hm, hS⟩ := h
    obtain ⟨t', ws, he, hE, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
    obtain ⟨hwl, hwi⟩ := wordsRep_onesI hw
    have hev := hn.evalAt hin ha he
    have h1 : ws.length = 1 := by
      have := compat_plLen _ _ hev.1
      rw [plLen_of_eraseLen hE, hpl] at this
      rw [hwl, Option.some.inj this, ← litMask_length, hmk]; rfl
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 h1
    refine ⟨ns, rfl, c1, w, hr, localStep_tailEnter hj.1 hd he, hwl, fun j h1 h2 => ?_, ?_, hn, hB, hm,
      NumL.one hev.2 hmk⟩
    · obtain ⟨v, hv, hrep⟩ := hwi j h1 (hwl ▸ h1)
      rw [irVals_getElem hs j (hwl ▸ h1) h2] at hv
      cases hv
      exact hrep
    · exact EnvSmall.cons (fun _ hb => absurd hb (List.not_mem_nil)) (EnvSmall.evalAt hS ha he)

end NIB

end Spike.Lib.LowerNode

/-- info: 'Spike.Lib.LowerNode.NIB.tail_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.NIB.tail_num
