import Spike.Lib.Src.Accepted2Out
import Spike.Lib.LowerC3Accepted
import Spike.Lib.Src.SFacts

/-!
**An `Accepted3a` program never exits through an extern** (ISA-neutral):
the `Accepted3a` twin of `Spike/Lib/Src/Accepted2Out.lean`. A `body3` body
has no exit extern and no spawn (its tail call is a leaf), so neither has
any block of `decls3`; under WeakCore's output hook `srcP1o arch p`'s hook
is accepted (`HookOK`); without a setup block the program starts at `main`.

- `noS_of_body3`, `noS_of_decl3`, `noS_of_decls3`, `noExitOp_of_accepted3a`;
- `noExit_hook_of_accepted3a`, `hookOK_srcP1o3`;
- `progInit_of_setupOf_none3`.
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm A9NoSpawn TermRun Scc.Sem Scc.Lower

/-- An `Accepted3a` body has no exit extern and no spawn (`body3` admits
neither; a tail call is a leaf). -/
theorem noS_of_body3 {cx : Cx3} {cs bufs : List (String × Nat)} {scope : List String} {e : Expr}
    (h : body3 cx cs bufs scope e = true) : NoS ExitOp e := by
  fun_induction body3 cx cs bufs scope e <;> simp_all [NoS, ExitOp]
  case case6 ih =>
    obtain ⟨-, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true] at h; exact ih _ h.2
    · cases h

/-- An `Accepted3a` block's body has none. -/
theorem noS_of_decl3 {earlier : List String} {setup : Option Ty} {ext : Bool} {T : List String} {d : Decl}
    (h : decl3 earlier setup ext T d = true) : NoS ExitOp d.body := by
  unfold decl3 at h
  split at h
  · simp only [Bool.and_eq_true] at h
    rw [Scc.Frontend.declIs_eq h.1]
    simp [NoS, ExitOp, Scc.Frontend.printExtD, Scc.Frontend.printBody]
  split at h
  · rw [Scc.Frontend.declIs_eq h]
    simp [NoS, ExitOp, Scc.Frontend.printLoopD, Scc.Frontend.printLBody, Scc.Frontend.printAdv,
      Scc.Frontend.printNext]
  split at h
  · simp only [main2, Bool.and_eq_true] at h; exact noS_of_body2 h.2
  split at h
  · split at h
    · simp only [setup2, Bool.and_eq_true] at h; exact noS_of_body2 h.2
    · simp only [plain3, Bool.and_eq_true] at h; exact noS_of_body3 h.2
  · simp only [plain3, Bool.and_eq_true] at h; exact noS_of_body3 h.2

/-- The blocks of `decls3` have none. -/
theorem noS_of_decls3 {setup : Option Ty} {ext : Bool} {T : List String} :
    ∀ {earlier : List String} {p : Prog}, decls3 earlier setup ext T p = true → ProgNoS ExitOp p
  | _, [], _ => by intro d hd; cases hd
  | _, d :: ds, h => by
    simp only [decls3, Bool.and_eq_true] at h
    intro d' hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact noS_of_decl3 h.1
    · exact noS_of_decls3 h.2 d' hd'

/-- **No block of an `Accepted3a` program has an exit extern or a spawn.** -/
theorem noExitOp_of_accepted3a {p : Prog} (h : Accepted3a p = true) : ProgNoS ExitOp p :=
  noS_of_decls3 (Spike.Lib.LowerShape.acc3_parts h).2.2.1

/-- **An `Accepted3a` program's hook trace has no exit**, from `progInit`'s starts. -/
theorem noExit_hook_of_accepted3a {P : SrcSem.SrcParams} {p : Prog} (hA : Accepted3a p = true)
    (hU : SrcOutProto.UsesWc P p) (hinit : ∀ c, P.init c → SrcSem.progInit p c) :
    ∀ tr s, (SrcSem.source P p).Reach tr s → ∀ x, Ev.exit x ∉ P.hooks.trace s :=
  fun _ _ h => Spike.Lib.PrintSrc.noExit_hook hU
    (noExit_of_progNoS (noExitOp_of_accepted3a hA) hU (fun c hc => progInit_startNoExit (hinit c hc)) h)

/-- **`srcP1o` of an `Accepted3a` program has an accepted hook** (`HookOK.wc`). -/
theorem hookOK_srcP1o3 {p : Prog} (hA : Accepted3a p = true) (arch : WeakMem.Arch) :
    HookOK (SrcSem.srcP1o arch p) p :=
  .wc (usesWc_srcP1o arch p) (noExit_hook_of_accepted3a hA (usesWc_srcP1o arch p) fun _ h => h)

/-- **Without a setup block, an `Accepted3a` program starts at `main`.** -/
theorem progInit_of_setupOf_none3 {p : Prog} (hA : Accepted3a p = true) (h : setupOf p = none) :
    SrcSem.progInit p = SrcSem.mainInit (SrcSem.labelBase p) := by
  obtain ⟨-, -, hD, -⟩ := Spike.Lib.LowerShape.acc3_parts hA
  rw [h] at hD
  have hm : p.any (·.name == "main") = true := (SFacts.ofAcc3a hA).main
  unfold SrcSem.progInit
  cases hf : p.find? (·.name == "main") with
  | none =>
    obtain ⟨d, hd, hn⟩ := List.any_eq_true.1 hm
    exact absurd hn (by simp only [List.find?_eq_none] at hf; exact hf d hd)
  | some d =>
    have hdp := List.mem_of_find?_eq_some hf
    have hdn : d.name = "main" := by simpa using List.find?_some hf
    obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hD d hdp
    have hpe : isPrintExt d = false := by simp [isPrintExt, hdn]
    unfold decl3 at hE
    have hnp : ¬ (hasPrint p = true ∧ "main" = "printL") := by simp
    simp only [hpe, hdn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, main2, Bool.and_eq_true,
      beq_iff_eq, hnp] at hE
    simp only [hE.1.2]

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.hookOK_srcP1o3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.hookOK_srcP1o3

/-- info: 'Spike.Lib.LowerNode.progInit_of_setupOf_none3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.progInit_of_setupOf_none3
