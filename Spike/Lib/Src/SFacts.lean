/-
**The program facts the setup and `main` chain reads** (ISA-neutral): the
lowering's shape, no `ZBad` operation, `main`'s and the setup block's
declaration checks (`main2`, `setup2`) and the setup result's word count,
as one record `SFacts` with an instance for `Accepted2` and one for
`Accepted3a`. `decl3` checks `main` and `rodata` as `decl2` does.

- `SFacts`, `SFacts.ofAcc2`, `SFacts.ofAcc3a`;
- `SFacts.rodata`, `SFacts.simpleTy`, `SFacts.hloc`, `SFacts.mainRetInt`,
  `SFacts.mainCompiled`, `SFacts.rodataCompiled`: the derived facts (the
  twins of `rodata_of_setupOf`, `simpleTy_of_accepted2`, `hloc_of_accepted2`,
  `mainRetInt_of_accepted2`, `main_compiled2_ofAccepted2`,
  `rodata_compiled2_ofSetupOf`).
-/
import Spike.Lib.Src.G1Facts3
import Spike.Lib.Src.NumQLower
import Spike.Lib.MainCompiled2

namespace Spike.Lib.LowerNode

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Scc Scc.IR Scc.Lower Scc.Lower.Inv

/-- **The setup and `main` chain's program facts.** -/
structure SFacts (p : Prog) : Prop where
  low : ∀ (cfg : Config) {l : Lowered}, lowerIR cfg p = .ok l →
    ∃ ws rt, Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      rtFuncs cfg.arch cfg.layout (entry2 p) (setupWords2 p) (setupMask2 p) = .ok rt ∧ l.checked = checked2 p ∧
      l.ir = progOf cfg.layout rt (funcs2 p ws) ∧ l.marks = marksAll2 p ws
  zb : ProgNoS ZBad p
  main : p.any (·.name == "main") = true
  mainD : ∀ d ∈ p, d.name = "main" → ∃ E excl ext, main2 E excl ext (setupOf p) d = true
  rodata : ∀ s, setupOf p = some s → p.any (·.name == "rodata") = true
  setupD : ∀ s, setupOf p = some s → ∀ d ∈ p, d.name = "rodata" → ∃ E excl ext, setup2 E excl ext s d = true
  sv : ∀ (cfg : Config) {l : Lowered}, lowerIR cfg p = .ok l →
    ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k

/-- **`decl2` checks `main` by `main2`.** -/
theorem main2_of_decl2 {E : List String} {s : Option Ty} {x : Bool} {d : Decl} (hn : d.name = "main")
    (h : decl2 E s x d = true) : ∃ E excl ext, main2 E excl ext s d = true := by
  have hpe : isPrintExt d = false := by simp [isPrintExt, hn]
  unfold decl2 at h
  simp only [hpe, Bool.false_eq_true, ↓reduceIte, hn, beq_self_eq_true] at h
  rw [show ("main" == "printL") = false by decide] at h
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨_, _, _, h⟩

/-- **`decl3` checks `main` by `main2`.** -/
theorem main2_of_decl3 {E : List String} {s : Option Ty} {x : Bool} {T : List String} {d : Decl}
    (hn : d.name = "main") (h : decl3 E s x T d = true) : ∃ E excl ext, main2 E excl ext s d = true := by
  have hpe : isPrintExt d = false := by simp [isPrintExt, hn]
  unfold decl3 at h
  simp only [hpe, Bool.false_eq_true, ↓reduceIte, hn, beq_self_eq_true] at h
  rw [show ("main" == "printL") = false by decide] at h
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨_, _, _, h⟩

/-- **`decl2` checks `rodata` by `setup2`** at a setup block. -/
theorem setup2_of_decl2 {E : List String} {s : Ty} {x : Bool} {d : Decl} (hn : d.name = "rodata")
    (h : decl2 E (some s) x d = true) : ∃ E excl ext, setup2 E excl ext s d = true := by
  have hpe : isPrintExt d = false := by simp [isPrintExt, hn]
  have hnl : (x && "rodata" == "printL") = false := by simp
  simp only [decl2, hpe, hn, hnl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  simp only [show ("rodata" == "main") = false by decide, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨_, _, _, h⟩

/-- **`decl3` checks `rodata` by `setup2`** at a setup block. -/
theorem setup2_of_decl3 {E : List String} {s : Ty} {x : Bool} {T : List String} {d : Decl}
    (hn : d.name = "rodata") (h : decl3 E (some s) x T d = true) : ∃ E excl ext, setup2 E excl ext s d = true := by
  have hpe : isPrintExt d = false := by simp [isPrintExt, hn]
  have hnl : (x && "rodata" == "printL") = false := by simp
  simp only [decl3, hpe, hn, hnl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  simp only [show ("rodata" == "main") = false by decide, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨_, _, _, h⟩

/-- **`SFacts` of an `Accepted2` program.** -/
theorem SFacts.ofAcc2 {p : Prog} (hp : Accepted2 p = true) : SFacts p := by
  have hds : decls2 [] (setupOf p) (hasPrint p) p = true := by
    simp only [Accepted2, Bool.and_eq_true] at hp; exact hp.1.1.1.1.1.1.1.2
  have hsp : setupPresent p = true := by
    simp only [Accepted2, Bool.and_eq_true] at hp; exact hp.1.1.1.1.1.1.2
  have hm : p.any (·.name == "main") = true := by
    simp only [Accepted2, Bool.and_eq_true] at hp; exact hp.1.1.1.1.1.1.1.1.2
  refine ⟨fun cfg _ hl => lowerIR_accepted2 cfg hp hl, progNoS_zbad_of_accepted2 hp, hm, ?_, ?_, ?_,
    fun cfg _ hl => setupValWords_of_lowerIR hp hl⟩
  · intro d hd hn
    obtain ⟨E, hE⟩ := decl2_of_decls2 hds d hd
    exact main2_of_decl2 hn hE
  · intro s hs
    simpa [setupPresent, hs] using hsp
  · intro s hs d hd hn
    obtain ⟨E, hE⟩ := decl2_of_decls2 hds d hd
    rw [hs] at hE
    exact setup2_of_decl2 hn hE

/-- **The setup result's word count on an `Accepted3a` program** (as
`setupValWords_of_lowerIR`). -/
theorem setupValWords_of_lowerIR3 {p : Prog} (hp : Accepted3a p = true) {cfg : Config} {l : Lowered}
    (hl : lowerIR cfg p = .ok l) (hrd : ∀ s, setupOf p = some s →
      ∃ dr, p.find? (·.name == "rodata") = some dr ∧ dr.retTy = s) :
    ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k := by
  intro s hs
  obtain ⟨dr, hfr, hrt⟩ := hrd s hs
  unfold lowerIR at hl
  rw [checkedOf_accepted3a hp] at hl
  simp only [bind, Except.bind] at hl
  cases hb : stackBudget cfg (checked2 p) with
  | error e => rw [hb] at hl; cases hl
  | ok b =>
    rw [hb] at hl
    cases hw : lowerWithMarks cfg (checked2 p) with
    | error e => simp only [hw] at hl; cases hl
    | ok x =>
      cases hn : Scc.Obj.valWords dr.retTy with
      | some k => exact ⟨k, hrt ▸ hn⟩
      | none =>
        exfalso
        unfold lowerWithMarks at hw
        simp only [checked2, bind, Except.bind, pure, Except.pure] at hw
        split at hw
        · cases hw
        split at hw
        · cases hw
        rw [spawned_accepted3a hp] at hw
        have harg : (entry2 p).arg = .setupTid := by simp [entry2, hs]
        simp only [List.eraseDups_nil, List.mapM_nil,
          pure, Except.pure, harg, hfr, hn, throw, throwThe,
          MonadExceptOf.throw] at hw
        cases hw

/-- **The setup block `rodata` from `rodata`'s presence and `setup2`.** -/
theorem rodata_of_parts {p : Prog} {s : Ty} (hr : p.any (·.name == "rodata") = true)
    (hD : ∀ d ∈ p, d.name = "rodata" → ∃ E excl ext, setup2 E excl ext s d = true) :
    ∃ dr, p.find? (·.name == "rodata") = some dr ∧ dr.retTy = s := by
  obtain ⟨dr, hfr⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (List.any_eq_true.mp hr) : (p.find? (·.name == "rodata")).isSome)
  have hrn : dr.name = "rodata" := by simpa using List.find?_some hfr
  obtain ⟨_, _, _, hE⟩ := hD dr (List.mem_of_find?_eq_some hfr) hrn
  unfold setup2 at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  exact ⟨dr, hfr, hE.1.1.1.2⟩

/-- **`SFacts` of an `Accepted3a` program.** -/
theorem SFacts.ofAcc3a {p : Prog} (hp : Accepted3a p = true) : SFacts p := by
  obtain ⟨-, hnd, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  have hm : p.any (·.name == "main") = true := by
    simp only [Accepted3a, Bool.and_eq_true] at hp; exact hp.1.1.1.1.1.1.1.1.1.1.2
  have hmD : ∀ d ∈ p, d.name = "main" → ∃ E excl ext, main2 E excl ext (setupOf p) d = true := by
    intro d hd hn
    obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) d hd
    exact main2_of_decl3 hn hE
  have hr : ∀ s, setupOf p = some s → p.any (·.name == "rodata") = true := by
    intro s hs
    simpa [setupPresent, hs] using hsp
  have hsD : ∀ s, setupOf p = some s → ∀ d ∈ p, d.name = "rodata" →
      ∃ E excl ext, setup2 E excl ext s d = true := by
    intro s hs d hd hn
    obtain ⟨E, hE, -, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) d hd
    rw [hs] at hE
    exact setup2_of_decl3 hn hE
  exact ⟨fun cfg _ hl => lowerIR_accepted3a cfg hp hl, progNoS_zbad_of_accepted3a hp, hm, hmD, hr, hsD,
    fun cfg _ hl => setupValWords_of_lowerIR3 hp hl fun s hs => rodata_of_parts (hr s hs) (hsD s hs)⟩

namespace SFacts

variable {p : Prog} (H : SFacts p)
include H

/-- **The setup block `rodata`**, of result `s` (`rodata_of_setupOf`'s twin). -/
theorem rodataD {s : Ty} (hs : setupOf p = some s) :
    ∃ dr, p.find? (·.name == "rodata") = some dr ∧ dr.retTy = s :=
  rodata_of_parts (H.rodata s hs) (H.setupD s hs)

/-- **The setup block's checks** at its declaration: `Unit` argument, result
`s`, simple and not a bare locative. -/
theorem setupSig {s : Ty} (hs : setupOf p = some s) {dr : Decl} (hf : p.find? (·.name == "rodata") = some dr) :
    dr.argTy = .unit ∧ dr.retTy = s ∧ simpleTy s = true ∧ shapeOf s ≠ .loc := by
  have hrn : dr.name = "rodata" := by simpa using List.find?_some hf
  obtain ⟨_, _, _, hE⟩ := H.setupD s hs dr (List.mem_of_find?_eq_some hf) hrn
  unfold setup2 at hE
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hE
  exact ⟨hE.1.1.1.1.2, hE.1.1.1.2, hE.1.2.1, hE.1.2.2⟩

/-- **The setup result is simple** (`simpleTy_of_accepted2`'s twin). -/
theorem simpleTy : ∀ s, setupOf p = some s → simpleTy s = true := fun _ hs =>
  let ⟨_, hf, _⟩ := H.rodataD hs
  (H.setupSig hs hf).2.2.1

/-- **The setup result is not a bare locative** (`hloc_of_accepted2`'s twin). -/
theorem hloc : ∀ s, setupOf p = some s → shapeOf s ≠ .loc := fun _ hs =>
  let ⟨_, hf, _⟩ := H.rodataD hs
  (H.setupSig hs hf).2.2.2

/-- **`main` returns `Int`** (`mainRetInt_of_accepted2`'s twin). -/
theorem mainRetInt {d : Decl} (hfd : p.find? (·.name == "main") = some d) : d.retTy = .int := by
  have hn : d.name = "main" := by simpa using List.find?_some hfd
  obtain ⟨_, _, _, hE⟩ := H.mainD d (List.mem_of_find?_eq_some hfd) hn
  unfold main2 at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  exact hE.1.1.2

/-- **`main` is a compiled block** (`main_compiled2_ofAccepted2`'s twin). -/
theorem mainCompiled : ∃ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d ∧ d.name = "main" := by
  obtain ⟨dm, hf⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (List.any_eq_true.mp H.main) : (p.find? (·.name == "main")).isSome)
  obtain ⟨j, hj, hn⟩ := main_compiled2 hf
  exact ⟨j, dm, hj, hn⟩

/-- **With a setup block, `rodata` is a compiled block**
(`rodata_compiled2_ofSetupOf`'s twin). -/
theorem rodataCompiled {s : Ty} (hs : setupOf p = some s) :
    ∃ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d ∧ d.name = "rodata" :=
  let ⟨_, hf, _⟩ := H.rodataD hs
  let ⟨j, hj, hn⟩ := rodata_compiled2 hf
  ⟨j, _, hj, hn⟩

/-- **No tail of the setup block's walk is a tail call** (`setup2` checks
its body by `body2`; the tail's check by `body2_tail`). -/
theorem rodataNoTail {s : Ty} (hs : setupOf p = some s) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") :
    ∀ f is a ts, ¬ TailAt2 p j (.tail f is a ts) := by
  intro f is a ts ht
  have hdp := (List.mem_filter.1 (List.mem_of_getElem? hd)).1
  obtain ⟨_, _, _, hE⟩ := H.setupD s hs d hdp hn
  unfold setup2 at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨_, _, _, hb'⟩ := body2_tail (ht d hd) hE.2
  simp [body2] at hb'

end SFacts

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.SFacts.ofAcc2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.SFacts.ofAcc2

/-- info: 'Spike.Lib.LowerNode.SFacts.ofAcc3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.SFacts.ofAcc3a

/-- info: 'Spike.Lib.LowerNode.SFacts.setupSig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.SFacts.setupSig

/-- info: 'Spike.Lib.LowerNode.SFacts.mainCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.SFacts.mainCompiled
