/-
**The ISA-free node steps** (the IR side of an edge).

At a node invariant `NI` over an IR valuation `ι`, an IR step of the
instruction or terminator the lowering emits for the node's term moves the
source along: the outcome of the IR step (`Spike.Lib.IR.IRStep`,
`Spike.Lib.IR.IRTerm`) determines where the source goes.

- `NI.ops`: at a node whose term reads two one-word operands, the source
  reaches a control at that term whose operand words are their values.
- `locOk_agree`, `irVal_setV_placed`, `srep_bind_setV`: `LocOk` under
  agreeing slots; binding a fresh register keeps the placed operands' values
  and extends the relation.
- `NI.opd`, `nj_iff`: a placed operand is valued; `NJ` is `NI` at any
  valuation the slots agree with (`LocOk`).
- `AbSrcI`, `abSrc_iff_slot`: the overflow abort's source over `ι`
  (`AbSrc` is its instance at the slot valuation).
- `NI.sub_ok`: the saturating `-`'s fall-through over `ι`.
- `NI.addChk`, `NI.subSat`: a checked `+` (fall-through or carry) and a
  saturating `-` at the IR step's outcome.
- `NI.brEq`, `NI.jmp`, `NI.ret`: the integer `if`, a jump, and `ret a` at
  the terminator step's outcome.
-/
import Spike.Lib.IR.Step
import Spike.Lib.LowerNode1

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Spike.Lib
open Spike.Lib.Form (SEnv sevalAt lookupS WordPl SRep irVal NodeI irVal_slotVal LocOk)
open Spike.Lib.IR (IROut IRStep IRTerm irVals)
open Scc.Sem (ValRep)

set_option linter.unusedSimpArgs false

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat}

/-- **Two one-word operands at a node** (ISA-free): each placed at one
operand, valued `va`, `vb` by `ι`; the source reaches a control at the
node's term whose operand words are the numbers `va`, `vb` (below `2^64`). -/
theorem NI.ops {t : Expr} {a b : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta tb : Ty}
    {pa pb : Scc.IR.Operand} {va vb : Nat} (h : NI p lbl t s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hva : irVal ι pa = some va) (hvb : irVal ι pb = some vb) :
    ∃ c1 wa wb, LocalRun p c c1 ∧ NodeI lbl t s ι c1 ∧ EnvNum c1.env ∧
      TermRun.evalAt c1.env a = some (ta, [wa]) ∧ TermRun.evalAt c1.env b = some (tb, [wb]) ∧
      ValRep lbl wa.val va ∧ ValRep lbl wb.val vb ∧ wa.val = .num va ∧ wb.val = .num vb ∧
      va < 2 ^ 64 ∧ vb < 2 ^ 64 := by
  obtain ⟨c1, hr, hj, hn⟩ := h
  obtain ⟨wsa, hea, hwa⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  obtain ⟨wsb, heb, hwb⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) hb
  have hna := hn.evalAt ha hea
  have hnb := hn.evalAt hb heb
  match wsa, wsb, hwa, hwb, hna, hnb with
  | [wa], [wb], ⟨⟨v, hv, hra⟩, _⟩, ⟨⟨u, hu, hrb⟩, _⟩, hna, hnb =>
    rw [hva] at hv; rw [hvb] at hu
    cases hv; cases hu
    obtain ⟨n, hn1, hn2⟩ := hna wa (by simp)
    obtain ⟨m, hm1, hm2⟩ := hnb wb (by simp)
    have e1 := hra; rw [hn1] at e1
    have e2 := hrb; rw [hm1] at e2
    rw [valRep_num e1] at hra ⊢; rw [valRep_num e2] at hrb ⊢
    exact ⟨c1, wa, wb, hr, hj, hn, hea, heb, hra, hrb, hn1, hm1, hn2, hm2⟩

/-- **A placed one-word operand is valued** by the valuation of a node. -/
theorem NI.opd {t : Expr} {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta : Ty}
    {pa : Scc.IR.Operand} (h : NI p lbl t s ι c) (ha : sevalAt s a = some (ta, [.one pa])) :
    ∃ v, irVal ι pa = some v := by
  obtain ⟨c1, -, hj, -⟩ := h
  obtain ⟨ws, -, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
  match ws, hw with
  | [_], ⟨⟨v, hv, _⟩, _⟩ => exact ⟨v, hv⟩

/-- **`NJ` is `NI` at any valuation the slots agree with.** -/
theorem nj_iff {rs : Scc.IR.Reg → Option Int} {t : Expr} {s : SEnv} {sl : Int → BitVec 64} {c : Ctl} :
    NJ p lbl rs t s sl c ↔ ∃ ι, NI p lbl t s ι c ∧ LocOk rs ι sl :=
  ⟨fun h => ⟨_, nj_iff_slot.mp h, Spike.Lib.Form.locOk_slotVal rs sl⟩,
    fun ⟨_, ⟨c', hr, hj, hn⟩, hl⟩ => ⟨c', hr, Spike.Lib.Form.nodeJ_iff.mpr ⟨_, hj, hl⟩, hn⟩⟩

/-- **`d` is fresh for the placed operands**: binding it keeps their values. -/
theorem irVal_setV_placed {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {d : Scc.IR.Reg} (n : Nat)
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d) :
    ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, irVal (setV ι d n) o = irVal ι o :=
  fun q hq pl hpl o ho => irVal_setV_of_ne (hfr q hq pl hpl o ho)

/-- **Slots agreeing at every location keep `LocOk`.** -/
theorem locOk_agree {rs : Scc.IR.Reg → Option Int} {ι : Scc.IR.Reg → Option Nat} {sl sl' : Int → BitVec 64}
    (h : LocOk rs ι sl) (hag : ∀ r k, rs r = some k → sl' k = sl k) : LocOk rs ι sl' := by
  intro r v hr
  obtain ⟨k, hk, hv⟩ := h r v hr
  exact ⟨k, hk, by rw [hag r k hk]; exact hv⟩

/-- **Binding `x` at a fresh IR register `d`** valued `v`: the relation
extends to `x` bound to a word representing `v`. -/
theorem srep_bind_setV {s : SEnv} {env : TermRun.Env} {ι : Scc.IR.Reg → Option Nat} {d : Scc.IR.Reg} {v : Nat}
    (h : SRep lbl (irVal ι) s env) (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d)
    (x : String) (t : Ty) {w : TermRun.Word} (hw : ValRep lbl w.val v) :
    SRep lbl (irVal (setV ι d v)) ((x, t, [.one (.reg d)]) :: s) ((x, t, [w]) :: env) :=
  (h.congr (irVal_setV_placed v hfr)).bind x t (ws := [w]) (pls := [.one (.reg d)])
    ⟨⟨v, irVal_setV_self ι d v, hw⟩, trivial⟩

/-- **The source at the overflow abort** over an IR valuation `ι`: about to
overflow, every bound word a number, the environment represented by `s`
(operands valued by `ι`), every free variable of the term placed. -/
def AbSrcI (lbl : WeakMem.AllocLabel → Option Nat) (s : SEnv) (ι : Scc.IR.Reg → Option Nat) (c : Ctl) : Prop :=
  OvfReady c ∧ EnvNum c.env ∧ SRep lbl (irVal ι) s c.env ∧ ∀ y ∈ Scc.Sem.exprFv c.term, (lookupS s y).isSome

/-- **`AbSrc` is `AbSrcI` at the slot valuation.** -/
theorem abSrc_iff_slot {rs : Scc.IR.Reg → Option Int} {s : SEnv} {sl : Int → BitVec 64} {c : Ctl} :
    AbSrc lbl rs s sl c ↔ AbSrcI lbl s (Spike.Lib.Form.slotVal rs sl) c := by
  rw [AbSrc, AbSrcI, irVal_slotVal]

/-- **The saturating `-`** (ISA-free): the source subtracts (truncated); `x`
bound to the difference at IR register `d`, which the new valuation `ι'`
values at the difference, `ι'` agreeing with `ι` on the other placed
operands. -/
theorem NI.sub_ok {x : String} {a b : At} {e : Expr} {s : SEnv} {ι ι' : Scc.IR.Reg → Option Nat} {c : Ctl}
    {ta tb : Ty} {pa pb : Scc.IR.Operand} {va vb : Nat} (h : NI p lbl (.let_ x (.sub a b) e) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hva : irVal ι pa = some va) (hvb : irVal ι pb = some vb)
    {d : Scc.IR.Reg} (hd : ι' d = some (va - vb))
    (hι : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, irVal ι' o = irVal ι o) :
    NI p lbl e ((x, .int, [.one (.reg d)]) :: s) ι' c := by
  obtain ⟨c1, wa, wb, hr, hj, hn, hea, heb, hra, hrb, hna, hnb, hlta, -⟩ := h.ops ha hb hva hvb
  have hst := localStep_sub (p := p) hj.1 hea heb
  refine ⟨_, hr.trans (.single hst), (hj.step hst ?_ hι).2, hn.cons ?_⟩
  · exact ⟨⟨va - vb, hd, Scc.Sem.valRep_subW hra hrb⟩, trivial⟩
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨va - vb, by simp [TermRun.subW, hna, hnb, TermRun.cst]; rfl, by omega⟩

/-- **The checked `+` at its IR step** (`addChk d pa pb`): a next valuation
is the source's fall-through, `x` bound at `d` (fresh for the placed
operands); the overflow abort is the source at the `+` about to carry. -/
theorem NI.addChk {x : String} {a b : At} {e : Expr} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl}
    {ta tb : Ty} {pa pb : Scc.IR.Operand} {d : Scc.IR.Reg} {out : IROut}
    (h : NI p lbl (.let_ x (.add a b) e) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d)
    (htot : ∀ y ∈ Scc.Sem.exprFv (.let_ x (.add a b) e), (lookupS s y).isSome)
    (hst : IRStep (.addChk d pa pb) ι out) :
    (∀ ι', out = .next ι' → NI p lbl e ((x, .int, [.one (.reg d)]) :: s) ι' c) ∧
    (out = .abort .overflow →
      ∃ c1, LocalRun p c c1 ∧ AbSrcI lbl s ι c1 ∧ c1.term = .let_ x (.add a b) e) := by
  cases hst with
  | addOk hva hvb hlt =>
    refine ⟨fun ι' he => ?_, fun he => by cases he⟩
    injection he with he
    subst he
    exact NI.add_ok h ha hb hva hvb hlt (by simp [setV]) (irVal_setV_placed _ hfr)
  | addOvf hva hvb hge =>
    refine ⟨fun _ he => (by cases he), fun _ => ?_⟩
    obtain ⟨c1, wa, wb, hr, hj, hn, hea, heb, -, -, hna, hnb⟩ := NI.add h ha hb hva hvb
    refine ⟨c1, hr, ⟨⟨x, a, b, e, ta, tb, wa, wb, _, _, hj.1, hea, heb, hna, hnb, hge⟩, hn, hj.2.2, ?_⟩, hj.1⟩
    rw [hj.1]; exact htot

/-- **The saturating `-` at its IR step** (`subSat d pa pb`): the next
valuation is the source's difference, `x` bound at `d` (fresh for the
placed operands). -/
theorem NI.subSat {x : String} {a b : At} {e : Expr} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl}
    {ta tb : Ty} {pa pb : Scc.IR.Operand} {d : Scc.IR.Reg} {out : IROut}
    (h : NI p lbl (.let_ x (.sub a b) e) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r, o = .reg r → r ≠ d)
    (hst : IRStep (.subSat d pa pb) ι out) :
    ∃ ι', out = .next ι' ∧ NI p lbl e ((x, .int, [.one (.reg d)]) :: s) ι' c := by
  cases hst with
  | subSat hva hvb => exact ⟨_, rfl, NI.sub_ok h ha hb hva hvb (by simp [setV]) (irVal_setV_placed _ hfr)⟩

/-- **The integer `if` at its terminator step** (`br eq pa pb lt lf`): the
jump's label is the branch the source takes (at the operands' values), at
the same valuation. -/
theorem NI.brEq {a b : At} {yes no : Expr} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {ta tb : Ty}
    {pa pb : Scc.IR.Operand} {lt lf : Scc.IR.Label} {out : IROut} (h : NI p lbl (.ifeq a b yes no) s ι c)
    (ha : sevalAt s a = some (ta, [.one pa])) (hb : sevalAt s b = some (tb, [.one pb]))
    (hst : IRTerm (.br .eq pa pb lt lf) ι out) :
    ∃ va vb : Nat, irVal ι pa = some va ∧ irVal ι pb = some vb ∧ out = .jump (if va = vb then lt else lf) ι ∧
      NI p lbl (if va = vb then yes else no) s ι c := by
  cases hst with
  | brEq hva hvb =>
    refine ⟨_, _, hva, hvb, rfl, ?_⟩
    obtain ⟨c1, wa, wb, hr, hj, hn, hea, heb, -, -, hna, hnb, -, -⟩ := h.ops ha hb hva hvb
    have hst := localStep_ifeq (p := p) hj.1 hea heb hna hnb
    exact ⟨_, hr.trans (.single hst), ⟨rfl, rfl, hj.2.2⟩, hn⟩

/-- **A jump's terminator step** keeps the valuation. -/
theorem NI.jmp {l : Scc.IR.Label} {ι : Scc.IR.Reg → Option Nat} {out : IROut} (hst : IRTerm (.jmp l) ι out) :
    out = .jump l ι := by
  cases hst; rfl

/-- **`ret a` at its terminator step** (`ret [pa]`): the returned value `v`
is the one the source's word at `a` represents; the source reaches a control
at `ret a` with no hold, `a`'s one word a number. -/
theorem NI.ret {a : At} {s : SEnv} {ι : Scc.IR.Reg → Option Nat} {c : Ctl} {t : Ty} {pa : Scc.IR.Operand}
    {out : IROut} (h : NI p lbl (.ret a) s ι c) (ha : sevalAt s a = some (t, [.one pa]))
    (hst : IRTerm (.ret [pa]) ι out) :
    ∃ v, out = .ret [v] ∧ ∃ c1 w, LocalRun p c c1 ∧ c1.term = .ret a ∧ c1.hold = none ∧
      TermRun.evalAt c1.env a = some (t, [w]) ∧ (∃ n, w.val = .num n) ∧ ValRep lbl w.val v := by
  cases hst with
  | ret hs =>
    obtain ⟨c1, hr, hj, hnum⟩ := h
    obtain ⟨ws, he, hw⟩ := hj.2.2.evalAt (Spike.Lib.Form.irVal_imm ι) ha
    have hwn := hnum.evalAt ha he
    match ws, hw with
    | [w], ⟨⟨v, hv, hrep⟩, _⟩ =>
      simp only [irVals, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hs
      cases hs
      obtain ⟨n, hn, -⟩ := hwn w (List.mem_singleton_self w)
      exact ⟨v, rfl, c1, w, hr, hj.1, hj.2.1, he, ⟨n, hn⟩, hrep⟩

end Spike.Lib.LowerNode
