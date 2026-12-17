/-
**A tail block's resumption points** (x86-64): the twin of
`Spike/Lib/LowerX64/BodyPt2.lean` at the tail blocks' code facts. The only
difference: `FnCode3` in place of `FnCode2` (no `hnt` field); the body
segments from a resumption point (`bodyAtPt2`, `bodyAtPt2W`) are not
copied (they need `hnt`).

- `BodyPt3`, `BodyPtW3`, `BodyPt3.toW`: `BodyPt`, `BodyPtW`, `BodyPt.toW`;
- `bodyPt3_entry`, `bodyPtW3_entry`: the body's entry is one;
- `BodyPt3.call`, `BodyPt3.newBuf`, `BodyPtW3.call`, `BodyPtW3.newBuf`:
  past a plain call / a buffer allocation.
-/
import Spike.Lib.LowerX64.BodyPt2
import Spike.Lib.LowerX64.ProgC3

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Lower.InvX64
open Spike.Lib.LowerNode
open Spike.Lib.LowerShape (lowerC2 Res2 lowerC2_call_inv lowerC2_newBuf_inv walk2_tail_call walk2_tail_newBuf
  newBufCall newBufTy unitsOf countsO)
open Scc.Lower.Inv (atomV regName)

section BodyPt3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isa}
  {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {cells : List (Directive × Nat)}
  {endPc : Int64} {W : FragS isa} {K : State → State → Prop}
  {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
  {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}

/-- **A resumption point of compiled block `c` at return address `ra`**:
the term `t` at `pc` from the environment `env` and counter `n` (fresh),
with its closed form `r`'s code at `pc` (label counter `kk`) and its later
blocks', its lowering and literal walks (from `lits`) inside the body's,
its pairs' counts and lane stores' range at the known values `cs` and
buffers `bufs`. -/
def BodyPt3 (c : FnCode3 exe cells endPc RaOk Cd i T d) (ra : BitVec 64) (pc : Int64) (t : Expr)
    (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat)) :
    Prop :=
  ∃ l k r kk, lowerC2 c.lcx env n l k t = some r ∧ Fresh env n ∧
    CodeC2 c.fr (Cd ra) (c.Bl ra) kk pc r.insts r.term ∧
    BlocksCodeC2 c.fr (Cd ra) (c.Bl ra) (_root_.Executable.labels exe).label r.blocks ∧
    (∀ q ∈ lowerEnvs2 c.lcx env n t, q ∈ lowerEnvs2 c.lcx c.env 0 d.body) ∧
    (∀ q ∈ Scc.Lower.litWalk2 c.lcx.prog lits t, q ∈ Scc.Lower.litWalk2 c.lcx.prog c.lits d.body) ∧
    Scc.Lower.countsB c.lcx.prog cs bufs lits t = true ∧ xchgsB cs bufs t = true

/-- **A resumption point with the walk facts stated directly** (`BodyPt3`
with its lowering and literal walks' inclusions in the body's replaced by
the facts `c` gives there: `FnCode3.hWk`'s at the lowering walk, `hlit`,
`hcallL`, `hretL` (`RetLk`) at the literal walk). -/
def BodyPtW3 (c : FnCode3 exe cells endPc RaOk Cd i T d) (ra : BitVec 64) (pc : Int64) (t : Expr)
    (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat)) :
    Prop :=
  ∃ l k r kk, lowerC2 c.lcx env n l k t = some r ∧ Fresh env n ∧
    CodeC2 c.fr (Cd ra) (c.Bl ra) kk pc r.insts r.term ∧
    BlocksCodeC2 c.fr (Cd ra) (c.Bl ra) (_root_.Executable.labels exe).label r.blocks ∧
    (∀ q ∈ lowerEnvs2 c.lcx env n t, ImmIn i (ofEnv2 q.2.1) q.1 ∧ T q.1 ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
      LocBaseRegAt (ofEnv2 q.2.1) q.1) ∧
    (∀ q ∈ Scc.Lower.litWalk2 c.lcx.prog lits t, LitPt q ∧ CallLk c.lcx.prog q ∧ RetLk d.retTy q) ∧
    Scc.Lower.countsB c.lcx.prog cs bufs lits t = true ∧ xchgsB cs bufs t = true

omit [Kraken.Executable.ValidLayout exe] in
/-- **The body's entry is a resumption point** (at a return address of
`RaOk`). -/
theorem bodyPt3_entry (c : FnCode3 exe cells endPc RaOk Cd i T d) {ra : BitVec 64} (hra : RaOk ra) :
    BodyPt3 c ra ((_root_.Executable.labels exe).label c.entry) d.body c.env 0 c.lits [] [] :=
  ⟨"entry", 0, c.r, c.kk, c.hr, c.hfr, c.hcode ra hra, c.hbl ra hra, fun _ h => h, fun _ h => h, c.hcnt, c.hxchg⟩

omit [Kraken.Executable.ValidLayout exe] in
/-- **Past a plain call**: at a resumption point at `let x = g(a)`, `g` no
extern, the callee `dg` of return type `int`, `a` one word `w`, the call's
code from `pc` to `pc'` (`CallC2`'s premises), and the continuation `e` a
resumption point at `pc'` at `CallC2`'s `ContC` arguments (counter
`n + 1`). -/
theorem BodyPt3.call {c : FnCode3 exe cells endPc RaOk Cd i T d} {ra : BitVec 64} {pc : Int64} {x g : String}
    {is : List String} {a : At} {ts : List Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    (h : BodyPt3 c ra pc (.let_ x (.call g is a ts) e) env n lits cs bufs)
    (hx : c.lcx.externs.find? (·.1 == g) = none) :
    ∃ (dg : Decl) (t : Ty) (w : Scc.IR.Operand) (kk kk' : Nat) (pc' : Int64),
      c.lcx.prog.find? (·.name == g) = some dg ∧ dg.retTy = .int ∧ atomV env a = some (t, [w]) ∧
      InstsC2 c.fr (Cd ra) (c.Bl ra) kk pc [.call [regName "r" n] (Scc.Lower.Names.user g) [w]] kk' pc' ∧
      BodyPt3 c ra pc' e ((x, .int, [.reg (regName "r" n)]) :: env) (n + 1)
        ((x, Scc.Lower.opLit c.lcx.prog lits (.call g is a ts)) :: lits) (Scc.Lower.csAfter x cs (.call g is a ts))
        (Scc.Lower.bufsAfter x cs bufs (.call g is a ts)) := by
  obtain ⟨l, k, r, kk, hr, hfr, hcode, hbl, hWs, hLs, hC, hX⟩ := h
  rcases lowerC2_call_inv hr with ⟨dg, t, w, r', -, hdg, hrt, ha, hr', rfl⟩
      | ⟨xe, -, -, -, -, -, -, r', hx', -⟩
  · obtain ⟨kk', pc', hi, hrest⟩ := (codeC2_append r'.insts [_] kk pc).1 hcode
    simp only [Scc.Lower.countsB, Bool.and_eq_true] at hC
    exact ⟨dg, t, w, kk, kk', pc', hdg, hrt, ha, hi, l, k + 1, r', _, hr', fresh_callC1 hfr x, hrest, hbl,
      walk2_tail_call c.hfrm hx hdg hrt ha hWs,
      fun q hq => hLs q (by simp only [Scc.Lower.litWalk2]; exact List.mem_cons_of_mem _ hq), hC.2,
      xchgsB_tail hX⟩
  · rw [hx] at hx'; cases hx'

omit [Kraken.Executable.ValidLayout exe] in
/-- **Past a buffer allocation**: at a resumption point at
`let x = newBuf[τ] cn`, `NewBufC`'s premise data (`cn`'s immediate `kv`,
the counts, the header, the words' bound, the allocator call's code from
`pc` to `pc'`), and the continuation `e` a resumption point at `pc'` at
`NewBufC`'s `ContC` arguments (counter `n + 1`). -/
theorem BodyPt3.newBuf {c : FnCode3 exe cells endPc RaOk Cd i T d} {ra : BitVec 64} {pc : Int64} {x : String}
    {cn : At} {τ : Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    (h : BodyPt3 c ra pc (.let_ x (.newBuf cn τ) e) env n lits cs bufs) :
    ∃ (tk : Ty) (kv : UInt64) (en em hh kk kk' : Nat) (pc' : Int64),
      atomV env cn = some (tk, [.imm kv]) ∧ countsO c.lcx.obj τ = some (en, em) ∧
      Scc.Obj.header0 c.lcx.obj .array en em = some hh ∧ en + em ≤ 2 * (Scc.Frontend.words τ).getD (en + em) ∧
      InstsC2 c.fr (Cd ra) (c.Bl ra) kk pc
        [newBufCall (regName x n) hh kv (unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)] kk' pc' ∧
      BodyPt3 c ra pc' e ((x, newBufTy τ, [.reg (regName x n), Scc.Lower.imm 0]) :: env) (n + 1)
        ((x, Scc.Lower.opLit c.lcx.prog lits (.newBuf cn τ)) :: lits) (Scc.Lower.csAfter x cs (.newBuf cn τ))
        (Scc.Lower.bufsAfter x cs bufs (.newBuf cn τ)) := by
  obtain ⟨l, k, r, kk, hr, hfr, hcode, hbl, hWs, hLs, hC, hX⟩ := h
  obtain ⟨tk, kv, en, em, hh, sc, hq, r', ha, hc, hhd, hw, hm, hr', rfl⟩ := lowerC2_newBuf_inv hr
  obtain ⟨kk', pc', hi, hrest⟩ := (codeC2_append r'.insts [_] kk pc).1 hcode
  simp only [Scc.Lower.countsB, Bool.and_eq_true] at hC
  exact ⟨tk, kv, en, em, hh, kk, kk', pc', ha, hc, hhd, hw, hi, l, k + 1, r', _, hr', hfr.newBuf x τ, hrest, hbl,
    walk2_tail_newBuf ha hc hhd hw (Spike.Lib.LowerShape.lowerC2_newBuf_zero hr) hm hWs,
    fun q hq => hLs q (by simp only [Scc.Lower.litWalk2]; exact List.mem_cons_of_mem _ hq), hC.2,
    xchgsB_tail hX⟩

omit [Kraken.Executable.ValidLayout exe] in
/-- **A resumption point has the walk facts** (`BodyPt3` to `BodyPtW3`): `c`'s
walk facts (`hWk`, `hlit`, `hcallL`, `hretL`) at the point's walks through
their inclusions in the body's. -/
theorem BodyPt3.toW {c : FnCode3 exe cells endPc RaOk Cd i T d} {ra : BitVec 64} {pc : Int64} {t : Expr}
    {env : Scc.Lower.Env} {n : Nat} {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    (h : BodyPt3 c ra pc t env n lits cs bufs) : BodyPtW3 c ra pc t env n lits cs bufs := by
  obtain ⟨l, k, r, kk, hr, hfr, hcode, hbl, hWs, hLs, hC, hX⟩ := h
  refine ⟨l, k, r, kk, hr, hfr, hcode, hbl, fun q hq => c.hWk q (hWs q hq),
    fun q hq => ⟨c.hlit q (hLs q hq), c.hcallL q (hLs q hq), fun a ha => ?_⟩, hC, hX⟩
  obtain ⟨q1, q2⟩ := q
  cases ha
  exact c.hretL a q2 (hLs _ hq)

omit [Kraken.Executable.ValidLayout exe] in
/-- **The body's entry is a resumption point with the walk facts**
(`bodyPt3_entry`, `BodyPt3.toW`). -/
theorem bodyPtW3_entry (c : FnCode3 exe cells endPc RaOk Cd i T d) {ra : BitVec 64} (hra : RaOk ra) :
    BodyPtW3 c ra ((_root_.Executable.labels exe).label c.entry) d.body c.env 0 c.lits [] [] :=
  (bodyPt3_entry c hra).toW

omit [Kraken.Executable.ValidLayout exe] in
/-- **Past a plain call** at a `BodyPtW3` (`BodyPt3.call`): the walk facts
pass to the continuation's walks (`walk2_tail_call`, the literal walk's
tail). -/
theorem BodyPtW3.call {c : FnCode3 exe cells endPc RaOk Cd i T d} {ra : BitVec 64} {pc : Int64} {x g : String}
    {is : List String} {a : At} {ts : List Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    (h : BodyPtW3 c ra pc (.let_ x (.call g is a ts) e) env n lits cs bufs)
    (hx : c.lcx.externs.find? (·.1 == g) = none) :
    ∃ (dg : Decl) (t : Ty) (w : Scc.IR.Operand) (kk kk' : Nat) (pc' : Int64),
      c.lcx.prog.find? (·.name == g) = some dg ∧ dg.retTy = .int ∧ atomV env a = some (t, [w]) ∧
      InstsC2 c.fr (Cd ra) (c.Bl ra) kk pc [.call [regName "r" n] (Scc.Lower.Names.user g) [w]] kk' pc' ∧
      BodyPtW3 c ra pc' e ((x, .int, [.reg (regName "r" n)]) :: env) (n + 1)
        ((x, Scc.Lower.opLit c.lcx.prog lits (.call g is a ts)) :: lits) (Scc.Lower.csAfter x cs (.call g is a ts))
        (Scc.Lower.bufsAfter x cs bufs (.call g is a ts)) := by
  obtain ⟨l, k, r, kk, hr, hfr, hcode, hbl, hWs, hLs, hC, hX⟩ := h
  rcases lowerC2_call_inv hr with ⟨dg, t, w, r', -, hdg, hrt, ha, hr', rfl⟩
      | ⟨xe, -, -, -, -, -, -, r', hx', -⟩
  · obtain ⟨kk', pc', hi, hrest⟩ := (codeC2_append r'.insts [_] kk pc).1 hcode
    simp only [Scc.Lower.countsB, Bool.and_eq_true] at hC
    exact ⟨dg, t, w, kk, kk', pc', hdg, hrt, ha, hi, l, k + 1, r', _, hr', fresh_callC1 hfr x, hrest, hbl,
      walk2_tail_call c.hfrm hx hdg hrt ha hWs,
      fun q hq => hLs q (by simp only [Scc.Lower.litWalk2]; exact List.mem_cons_of_mem _ hq), hC.2,
      xchgsB_tail hX⟩
  · rw [hx] at hx'; cases hx'

omit [Kraken.Executable.ValidLayout exe] in
/-- **Past a buffer allocation** at a `BodyPtW3` (`BodyPt3.newBuf`): the
walk facts pass to the continuation's walks (`walk2_tail_newBuf`, the
literal walk's tail). -/
theorem BodyPtW3.newBuf {c : FnCode3 exe cells endPc RaOk Cd i T d} {ra : BitVec 64} {pc : Int64} {x : String}
    {cn : At} {τ : Ty} {e : Expr} {env : Scc.Lower.Env} {n : Nat}
    {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    (h : BodyPtW3 c ra pc (.let_ x (.newBuf cn τ) e) env n lits cs bufs) :
    ∃ (tk : Ty) (kv : UInt64) (en em hh kk kk' : Nat) (pc' : Int64),
      atomV env cn = some (tk, [.imm kv]) ∧ countsO c.lcx.obj τ = some (en, em) ∧
      Scc.Obj.header0 c.lcx.obj .array en em = some hh ∧ en + em ≤ 2 * (Scc.Frontend.words τ).getD (en + em) ∧
      InstsC2 c.fr (Cd ra) (c.Bl ra) kk pc
        [newBufCall (regName x n) hh kv (unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)] kk' pc' ∧
      BodyPtW3 c ra pc' e ((x, newBufTy τ, [.reg (regName x n), Scc.Lower.imm 0]) :: env) (n + 1)
        ((x, Scc.Lower.opLit c.lcx.prog lits (.newBuf cn τ)) :: lits) (Scc.Lower.csAfter x cs (.newBuf cn τ))
        (Scc.Lower.bufsAfter x cs bufs (.newBuf cn τ)) := by
  obtain ⟨l, k, r, kk, hr, hfr, hcode, hbl, hWs, hLs, hC, hX⟩ := h
  obtain ⟨tk, kv, en, em, hh, sc, hq, r', ha, hc, hhd, hw, hm, hr', rfl⟩ := lowerC2_newBuf_inv hr
  obtain ⟨kk', pc', hi, hrest⟩ := (codeC2_append r'.insts [_] kk pc).1 hcode
  simp only [Scc.Lower.countsB, Bool.and_eq_true] at hC
  exact ⟨tk, kv, en, em, hh, kk, kk', pc', ha, hc, hhd, hw, hi, l, k + 1, r', _, hr', hfr.newBuf x τ, hrest, hbl,
    walk2_tail_newBuf ha hc hhd hw (Spike.Lib.LowerShape.lowerC2_newBuf_zero hr) hm hWs,
    fun q hq => hLs q (by simp only [Scc.Lower.litWalk2]; exact List.mem_cons_of_mem _ hq), hC.2,
    xchgsB_tail hX⟩

end BodyPt3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.BodyPt3.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.BodyPt3.call

/-- info: 'Spike.Lib.LowerX64.BodyPt3.newBuf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.BodyPt3.newBuf

/-- info: 'Spike.Lib.LowerX64.BodyPt3.toW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.BodyPt3.toW

/-- info: 'Spike.Lib.LowerX64.bodyPtW3_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.bodyPtW3_entry

/-- info: 'Spike.Lib.LowerX64.BodyPtW3.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.BodyPtW3.call

/-- info: 'Spike.Lib.LowerX64.BodyPtW3.newBuf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.BodyPtW3.newBuf
