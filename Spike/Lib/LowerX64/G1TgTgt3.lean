/-
**A user function's direct jumps with tail calls** (x86-64; the twin of
`Spike/Lib/LowerX64/G1TgTgt.lean`): every `jmp` or `jcc` to a label in the
items `emitFuncAt` emits for a user function whose blocks have `lowerC2`'s
shape, branch to its blocks and tail-call blocks of `Ns` goes to a user
run's label of those items or to a user name of `Ns`.

- `emitTerm_tg3`: a tail terminator jumps to its callee;
- `emitFunc_tg3`: a function's items jump to `tgLabs` or `Ns` only;
- `userFunc_tgts3`: the targets of a user function's items.
-/
import Spike.Lib.LowerX64.G1TgTgt
import Spike.Lib.LowerX64.G1TgSeg3

namespace Spike.Lib.LowerX64

open Kraken
open Scc.Emit.X64
open Spike.Lib.X64.AllocG (abLabs)
open Spike.Lib.LowerShape (InstC2 TermC2 BlockC2 termTgts)

/-- **A terminator of `lowerC2`'s shape jumps to its targets' labels or its
tail callee only.** -/
theorem emitTerm_tg3 {Ls : List String} (fr : Frame) {t : Scc.IR.Term}
    (ht : TermC2 t) (hnt : ∀ g ws, t = .tail g ws → g ∈ Ls) (hL : ∀ L ∈ termTgts t, labelOf fr.fn L ∈ Ls) :
    PreP (tgIn Ls) (emitTerm fr t) := by
  cases ht
  case tail g ws _ =>
    have h1 := hnt _ _ rfl
    simp only [emitTerm]
    repeat tg_step
  case ret ws =>
    simp only [emitTerm]
    repeat tg_step
  case br p q l1 l2 =>
    have h1 := hL l1 (by simp [termTgts])
    have h2 := hL l2 (by simp [termTgts])
    simp only [emitTerm]
    repeat tg_step


section
variable {f : Scc.IR.Func} {Ls : List String}
  (hblk : ∀ b ∈ f.blocks, BlockC2 b)
  (hov : ∀ b ∈ f.blocks, ∀ i ∈ b.insts, ∀ d p q, i = .addChk d p q → labelOf f.name "ovf" ∈ Ls)
  (hbl : ∀ b ∈ f.blocks, ∀ L ∈ termTgts b.term, labelOf f.name L ∈ Ls)
  (hnt : ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ Ls)

include hblk hbl hnt in
/-- A terminator of the blocks loop jumps to `Ls` only. -/
theorem emitTerm_blk_tg3 (fr : Frame) (hfn : fr.fn = f.name)
    {ms : List (List (Option Scc.IR.StackMap.Entry))} {x : Scc.IR.Block × List (Option Scc.IR.StackMap.Entry)}
    (hx : x ∈ f.blocks.zip ms) : PreP (tgIn Ls) (emitTerm fr x.1.term) :=
  emitTerm_tg3 fr (hblk x.1 (List.of_mem_zip hx).1).2 (hnt x.1 (List.of_mem_zip hx).1)
    (fun L hL => hfn ▸ hbl x.1 (List.of_mem_zip hx).1 L hL)

end

set_option hygiene false in
/-- A `PreP (tgIn Ls)` proof of `emitFunc`, step by step (reading the hypotheses `hblk`, `hov`, `hbl`). -/
macro "tg_fn_tac3" : tactic => `(tactic| repeat (first
  | (exact emitInst_blk_tg hblk hov _ rfl ‹_› ‹_›)
  | (exact emitTerm_blk_tg3 hblk hbl hnt _ rfl ‹_›)
  | (with_reducible apply PreP.forIn_mem)
  | tg_step | (dsimp only)))

section
variable (a : Scc.IR.Sym) (ar : List (Scc.IR.Sym × Nat)) (f : Scc.IR.Func) (Ls : List String)
  (hpar : ¬ f.params.length > Scc.IR.maxArgs)
  (hblk : ∀ b ∈ f.blocks, BlockC2 b)
  (hov : ∀ b ∈ f.blocks, ∀ i ∈ b.insts, ∀ d p q, i = .addChk d p q → labelOf f.name "ovf" ∈ Ls)
  (hbl : ∀ b ∈ f.blocks, ∀ L ∈ termTgts b.term, labelOf f.name L ∈ Ls)
  (hnt : ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ Ls)
include hpar hblk hov hbl hnt

set_option linter.unusedSimpArgs false in
/-- `emitFunc` jumps to `Ls` only (growth `none`, stack check `false`). -/
theorem emitFunc_tg_none_false3 (hcs : f.checkStack = false) : PreP (tgIn Ls) (emitFunc a none ar f) := by
  unfold emitFunc
  simp only [hpar, hcs, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  tg_fn_tac3

set_option linter.unusedSimpArgs false in
/-- `emitFunc` jumps to `Ls` only (growth `none`, stack check `true`). -/
theorem emitFunc_tg_none_true3 (hcs : f.checkStack = true) (hstk : labelOf f.name "stk" ∈ Ls) :
    PreP (tgIn Ls) (emitFunc a none ar f) := by
  unfold emitFunc
  simp only [hpar, hcs, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  tg_fn_tac3

set_option linter.unusedSimpArgs false in
/-- `emitFunc` jumps to `Ls` only (growth `some`, stack check `false`). -/
theorem emitFunc_tg_some_false3 (gr : Scc.IR.Growth) (hcs : f.checkStack = false) :
    PreP (tgIn Ls) (emitFunc a (some gr) ar f) := by
  unfold emitFunc
  simp only [hpar, hcs, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  tg_fn_tac3

set_option linter.unusedSimpArgs false in
/-- `emitFunc` jumps to `Ls` only (growth `some`, stack check `true`). -/
theorem emitFunc_tg_some_true3 (gr : Scc.IR.Growth) (hcs : f.checkStack = true)
    (hstk : labelOf f.name "stk" ∈ Ls) (hchk : labelOf f.name "chk" ∈ Ls) :
    PreP (tgIn Ls) (emitFunc a (some gr) ar f) := by
  unfold emitFunc
  simp only [hpar, hcs, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  tg_fn_tac3

end

/-- **`emitFunc` jumps to `tgLabs` or the tail callees `Ns` only** (blocks
of `lowerC2`'s shape whose branches go to blocks of the function, whose tail
calls go to `Ns`). -/
theorem emitFunc_tg3 (a g ar) (f : Scc.IR.Func) (Ns : List String) (hpar : ¬ f.params.length > Scc.IR.maxArgs)
    (hblk : ∀ b ∈ f.blocks, BlockC2 b)
    (hbr : ∀ b ∈ f.blocks, ∀ L ∈ termTgts b.term, ∃ b' ∈ f.blocks, b'.label = L)
    (hnt : ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ Ns) :
    PreP (tgIn (tgLabs g f ++ Ns)) (emitFunc a g ar f) := by
  have hov : ∀ b ∈ f.blocks, ∀ i ∈ b.insts, ∀ d p q, i = .addChk d p q →
      labelOf f.name "ovf" ∈ tgLabs g f ++ Ns := by
    intro b hb i hi d p q e
    subst e
    have hany : f.blocks.any (·.insts.any fun | .addChk .. => true | _ => false) = true :=
      List.any_eq_true.mpr ⟨b, hb, List.any_eq_true.mpr ⟨_, hi, rfl⟩⟩
    refine List.mem_append_left _ ?_
    unfold tgLabs
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    split
    · exact List.mem_singleton_self _
    · exact absurd hany ‹_›
  have hbl : ∀ b ∈ f.blocks, ∀ L ∈ termTgts b.term, labelOf f.name L ∈ tgLabs g f ++ Ns := by
    intro b hb L hL
    obtain ⟨b', hb', rfl⟩ := hbr b hb L hL
    refine List.mem_append_left _ ?_
    unfold tgLabs
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨b', hb', rfl⟩))
  have hnt' : ∀ b ∈ f.blocks, ∀ g' ws, b.term = .tail g' ws → g' ∈ tgLabs g f ++ Ns :=
    fun b hb g' ws e => List.mem_append_right _ (hnt b hb g' ws e)
  cases g <;> cases hcs : f.checkStack
  · exact emitFunc_tg_none_false3 a ar f _ hpar hblk hov hbl hnt' hcs
  · exact emitFunc_tg_none_true3 a ar f _ hpar hblk hov hbl hnt' hcs
      (List.mem_append_left _ (by unfold tgLabs; simp [hcs]))
  · exact emitFunc_tg_some_false3 a ar f _ hpar hblk hov hbl hnt' _ hcs
  · exact emitFunc_tg_some_true3 a ar f _ hpar hblk hov hbl hnt' _ hcs
      (List.mem_append_left _ (by unfold tgLabs; simp [hcs])) (List.mem_append_left _ (by unfold tgLabs; simp [hcs]))

/-- **A user function's direct jumps go to labels of its own code or to its
tail callees `Ns`**: a user run's label (`WcL`) of its code, or a user name
of `Ns`, none of the write abort's. -/
theorem userFunc_tgts3 {p : Scc.IR.Program} {areas} {f : Scc.IR.Func} {n : Nat} {r}
    (h : Scc.Emit.X64.emitFuncAt p areas f n = .ok r) (g : String) (hname : f.name = Scc.Lower.Names.user g)
    (Ns : List String) (hNs : ∀ T ∈ Ns, UsrN T ∧ T ∉ abLabs)
    (hblk : ∀ b ∈ f.blocks, Spike.Lib.LowerShape.BlockC2 b)
    (hbr : ∀ b ∈ f.blocks, ∀ L ∈ Spike.Lib.LowerShape.termTgts b.term, ∃ b' ∈ f.blocks, b'.label = L)
    (hnt : ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ Ns) :
    ∀ d ∈ dOf r.1, ∀ T, dirTgt d = some T → T ∉ abLabs ∧
      ((WcL T ∧ Directive.label T ∈ dOf r.1) ∨ (UsrN T ∧ T ∈ Ns)) := by
  unfold emitFuncAt at h
  cases hr : (emitFunc p.abortFn p.growth areas f).run {} with
  | error e => rw [hr] at h; cases h
  | ok v =>
    obtain ⟨⟨⟩, s⟩ := v
    rw [hr] at h
    cases h
    have h' : emitFunc p.abortFn p.growth areas f {} = .ok ((), s) := hr
    have hpar : ¬ f.params.length > Scc.IR.maxArgs := by
      intro hpar
      unfold emitFunc at h'
      simp only [hpar, ite_true] at h'
      obtain ⟨_, _, h1, -⟩ := bind_inv_E h'
      cases h1
    obtain ⟨c, hc, hp⟩ := (emitFunc_tg3 p.abortFn p.growth areas f Ns hpar hblk hbr hnt).out _ _ _ h'
    simp only [List.append_nil] at hc
    intro d hd T hT
    obtain ⟨it, hit, e⟩ := List.mem_filterMap.mp hd
    cases it with
    | d x =>
      simp only [Option.some.injEq] at e
      subst e
      have hin := hp _ (by rw [hc] at hit; exact List.mem_reverse.mp hit)
      simp only [tgIn, hT, decide_eq_true_eq, List.mem_append] at hin
      rcases hin with hin | hin
      · obtain ⟨y, rfl⟩ := tgLabs_labelOf hin
        rw [hname] at hin ⊢
        obtain ⟨hab, hw⟩ := labelOf_user_usr g y
        refine ⟨hab, .inl ⟨hw, List.mem_filterMap.mpr ⟨Item.d (.label _), List.mem_reverse.mpr ?_, rfl⟩⟩⟩
        have := emitFunc_tgLabs h' _ (hname ▸ hin)
        rw [hname] at this
        exact this
      · exact ⟨(hNs T hin).2, .inr ⟨(hNs T hin).1, hin⟩⟩
    | _ => cases e

/-- info: 'Spike.Lib.LowerX64.userFunc_tgts3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms userFunc_tgts3

end Spike.Lib.LowerX64
