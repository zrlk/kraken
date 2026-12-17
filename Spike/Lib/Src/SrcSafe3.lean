import Spike.Lib.Src.SrcSafe2P
import Spike.Lib.Src.Accepted3Out

/-!
**The source safety of an `Accepted3a` program** (both ISAs): the twins of
`Spike/Lib/Src/SrcSafe2*.lean` at `Accepted3a`.

- `noS_acq_of_body3`, `blocks_of_accepted3a`, `blocksB_of_accepted3a`,
  `progNoS_acq_of_accepted3a`: every block is E or a `body3` body from no
  buffer, and none has an acquire load, a release store or a spawn;
- `progInit_cfgB3`: every start keeps the invariant and is free of `AcqOp`;
- the ISA ends in `SrcSafe3X.lean` (x64) and `SrcSafe3A.lean` (A64).
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm A9NoSpawn TermRun Scc.Sem
open Scc.Lower (body2 body3 Cx3 decl3 decls3 main2 setup2 plain3 Accepted3a)

/-- **An `Accepted3a` body has no acquire load, release store nor spawn.** -/
theorem noS_acq_of_body3 {cx : Cx3} {cs bufs : List (String × Nat)} {scope : List String} {e : Expr}
    (h : body3 cx cs bufs scope e = true) : NoS AcqOp e := by
  fun_induction body3 cx cs bufs scope e <;> simp_all [NoS, AcqOp]
  case case6 ih =>
    obtain ⟨-, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true] at h; exact ih _ h.2
    · cases h

/-- **A block of `decl3`**: the extern, its loop, or a `body3` body from no buffer. -/
theorem block_of_decl3 {E T : List String} {s : Option Ty} {x : Bool} {d : Decl} (h : decl3 E s x T d = true) :
    (d = Scc.Frontend.printExtD ∨ d = Scc.Frontend.printLoopD) ∨
      ∃ cx scope, body3 cx [] [] scope d.body = true := by
  unfold decl3 at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact Or.inl (Or.inl (Scc.Frontend.declIs_eq h.1))
  · split at h
    · exact Or.inl (Or.inr (Scc.Frontend.declIs_eq h))
    · split at h
      · simp only [main2, Bool.and_eq_true] at h
        exact Or.inr ⟨_, _, Spike.Lib.LowerShape.body3_of_body2 _ [] _ _ _ _ h.2⟩
      · split at h
        · split at h
          · simp only [setup2, Bool.and_eq_true] at h
            exact Or.inr ⟨_, _, Spike.Lib.LowerShape.body3_of_body2 _ [] _ _ _ _ h.2⟩
          · simp only [plain3, Bool.and_eq_true] at h
            exact Or.inr ⟨_, _, h.2⟩
        · simp only [plain3, Bool.and_eq_true] at h
          exact Or.inr ⟨_, _, h.2⟩

theorem blocks_of_accepted3a {p : Prog} (hp : Accepted3a p = true) :
    ∀ d ∈ p, (d = Scc.Frontend.printExtD ∨ d = Scc.Frontend.printLoopD) ∨
      ∃ cx scope, body3 cx [] [] scope d.body = true := by
  intro d hd
  obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 (Spike.Lib.LowerShape.acc3_parts hp).2.2.1 d hd
  exact block_of_decl3 hE

/-- **Every block of an `Accepted3a` program is E or W from no buffer.** -/
theorem blocksB_of_accepted3a {p : Prog} (hp : Accepted3a p = true) : BlocksB p := by
  intro d hd
  rcases blocks_of_accepted3a hp d hd with (rfl | rfl) | h
  · exact Or.inl printExt_noX
  · exact Or.inl printLoop_noX
  · exact Or.inr h

/-- **No block of an `Accepted3a` program has an acquire load, a release store or a spawn.** -/
theorem progNoS_acq_of_accepted3a {p : Prog} (hp : Accepted3a p = true) : ProgNoS AcqOp p := by
  intro d hd
  rcases blocks_of_accepted3a hp d hd with (rfl | rfl) | ⟨cx, scope, h⟩
  · exact printExt_noAcq
  · exact printLoop_noAcq
  · exact noS_acq_of_body3 h

/-- **Every start of an `Accepted3a` program** keeps the invariant and is
free of `AcqOp`. -/
theorem progInit_cfgB3 {p : Prog} (hA : Accepted3a p = true) {c : Cfg}
    (h : SrcSem.progInit p c) : CfgB c ∧ CfgNoS AcqOp c := by
  cases hs : Scc.Lower.setupOf p with
  | some _ =>
    rw [progInit_of_setupOf_some hs] at h
    exact ⟨cfgB_setupStart h, setupInit_noAcq h⟩
  | none =>
    rw [progInit_of_setupOf_none3 hA hs] at h
    change c = _ at h
    subst h
    exact ⟨cfgB_mainStart, mainStart_noAcq⟩

/--
info: 'Spike.Lib.LowerNode.progInit_cfgB3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms progInit_cfgB3

end Spike.Lib.LowerNode
