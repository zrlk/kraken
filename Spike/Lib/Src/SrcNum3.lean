import Spike.Lib.Src.SrcNum2
import Spike.Lib.Src.SFacts

/-!
**The source's printed cells hold numbers for `Accepted3a` programs**
(`srcNumS_of_accepted3a`): `NumF` from `Accepted3a` (`NumF.ofAcc3a`, by the
`decl3` twins of `block_kind`, `printL_of_ext`, `rodata_find`,
`main_argTy_none`), `GoodBlocks` from `tailsOk3` (`goodBlocks_of3`).
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm A9NoSpawn TermRun Scc.Sem
open Scc.Lower (LitV shapeOf params2 litWalks2 simpleTy Accepted3a decl3 plain3 plainNames setupOf hasPrint)
open Scc.Sem.SrcSem (setupStart)
open Scc.Sem.SrcSem
open Spike.Lib.LowerShape (acc3_parts decl3_of_decls3 decl3_nodup setup_simple3)

/-- **A block of an `Accepted3a` program** is the extern or its loop (and
the program has the extern), or a W block (`block_kind`'s twin). -/
theorem block_kind3 {p : Prog} (hacc : Accepted3a p = true)
    (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true) {d : Decl} (hd : d ∈ p) :
    ((d = Scc.Frontend.printExtD ∨ d = Scc.Frontend.printLoopD) ∧ hasPrint p = true) ∨ BlockW p d := by
  obtain ⟨-, -, hds, hsp, -, -, -, -, hcnt, -⟩ := acc3_parts hacc
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds d hd
  unfold decl3 at hE
  split at hE
  · rename_i hpe
    simp only [Bool.and_eq_true] at hE
    exact Or.inl ⟨Or.inl (Scc.Frontend.declIs_eq hE.1), List.any_eq_true.2 ⟨d, hd, hpe⟩⟩
  · rename_i hpe
    split at hE
    · rename_i hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      exact Or.inl ⟨Or.inr (Scc.Frontend.declIs_eq hE), hx.1⟩
    · rename_i hx
      have notL : hasPrint p = true → d.name ≠ "printL" := fun h1 h2 => hx (by simp [h1, h2])
      have cnt := countsOk2_decl hcnt hd (by simpa using hpe) (fun h => hx (by simp [h.1, h.2]))
      have rsv := reserved_printL (p := p) (setupOf p)
      have pl : ∀ {E' : List String},
          plain3 E' (Scc.Lower.reserved (setupOf p) (hasPrint p)) (hasPrint p) (plainNames p) d = true →
          d.name ≠ "main" → BlockW p d := by
        intro E' h hnm
        simp only [plain3, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨-, -⟩, hr⟩, ha⟩, hb⟩ := h
        exact ⟨⟨_, hb, rsv, fun g hg => by simpa using hg, fun h => absurd h hnm⟩, by rw [ha]; exact ⟨rfl, rfl⟩,
          by rw [hr]; exact ⟨rfl, rfl⟩, notL, cnt⟩
      split at hE
      · simp only [Scc.Lower.main2, Bool.and_eq_true, beq_iff_eq] at hE
        obtain ⟨⟨⟨⟨-, -⟩, hr⟩, ha⟩, hb⟩ := hE
        refine Or.inr ⟨blockW_body2 hb rsv, ?_, by rw [hr]; exact ⟨rfl, rfl⟩, notL, cnt⟩
        cases hs : setupOf p with
        | none => rw [hs] at ha; simp only [beq_iff_eq] at ha; rw [ha]; exact ⟨rfl, rfl⟩
        | some s =>
          rw [hs] at ha; simp only [beq_iff_eq] at ha; rw [ha]
          have hsim := setup_simple3 hds hsp s hs
          exact ⟨by simp [Compat, shapeOf, hset s hs], by simp [simpleTy, hsim]⟩
      · rename_i hnm
        have hnm' : d.name ≠ "main" := fun h => hnm (by simp [h])
        split at hE
        · rename_i s hs
          split at hE
          · simp only [Scc.Lower.setup2, Bool.and_eq_true, beq_iff_eq] at hE
            obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ha⟩, hr⟩, -⟩, hsim⟩, hb⟩ := hE
            refine Or.inr ⟨blockW_body2 (by unfold params2; rw [ha]; exact hb) rsv, by rw [ha]; exact ⟨rfl, rfl⟩,
              by rw [hr]; exact ⟨hset s hs, hsim.1⟩, notL, cnt⟩
          · exact Or.inr (pl hE hnm')
        · exact Or.inr (pl hE hnm')

/-- **The loop by name** is `printLoopD` (`printL_find`'s twin). -/
theorem printL_find3 {p : Prog} (hacc : Accepted3a p = true)
    (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true) (hP : hasPrint p = true) {d : Decl}
    (hf : p.find? (·.name == "printL") = some d) : d = Scc.Frontend.printLoopD := by
  obtain ⟨hd, hname⟩ := find_name hf
  rcases block_kind3 hacc hset hd with ⟨h | h, -⟩ | h
  · subst h; exact absurd hname (by decide)
  · exact h
  · exact absurd hname (h.notL hP)

/-- **The extern's loop by name**, the extern a block (`printL_of_ext`'s
twin; `decl3` asks for the loop before it). -/
theorem printL_of_ext3 {p : Prog} (hacc : Accepted3a p = true)
    (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true) (hd : Scc.Frontend.printExtD ∈ p) :
    p.find? (·.name == "printL") = some Scc.Frontend.printLoopD := by
  obtain ⟨-, hnd, hds, -⟩ := acc3_parts hacc
  obtain ⟨E, hE, -, hEn⟩ := decl3_nodup hds hnd List.nodup_nil (by simp) _ hd
  have hP : hasPrint p = true := List.any_eq_true.2 ⟨_, hd, by decide⟩
  unfold decl3 at hE
  simp only [show Scc.Lower.isPrintExt Scc.Frontend.printExtD = true by decide, ite_true,
    Bool.and_eq_true] at hE
  have hm : "printL" ∈ E := by simpa using hE.2
  rcases hEn _ hm with h | h
  · cases h
  · obtain ⟨d', hd', hn⟩ := List.mem_map.1 h
    cases h : p.find? (·.name == "printL") with
    | none => exact absurd (List.find?_eq_none.1 h d' hd') (by simp [hn])
    | some d'' => rw [printL_find3 hacc hset hP h]

/-- **The setup block** (`rodata_find`'s twin). -/
theorem rodata_find3 {p : Prog} (hacc : Accepted3a p = true)
    (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true) {s : Ty} (hs : setupOf p = some s) :
    ∃ d, p.find? (·.name == "rodata") = some d ∧ d.argTy = .unit ∧ d.retTy = s ∧ BlockW p d := by
  obtain ⟨-, -, hds, hsp, -⟩ := acc3_parts hacc
  have hany : p.any (·.name == "rodata") = true := by
    simpa [Scc.Lower.setupPresent, hs] using hsp
  obtain ⟨d, hf⟩ : ∃ d, p.find? (·.name == "rodata") = some d := by
    cases h : p.find? (·.name == "rodata") with
    | some d => exact ⟨d, rfl⟩
    | none =>
      obtain ⟨d0, hd0, hn0⟩ := List.any_eq_true.1 hany
      exact absurd hn0 (by simpa using List.find?_eq_none.1 h d0 hd0)
  obtain ⟨hd, hname⟩ := find_name hf
  have hBW : BlockW p d := by
    rcases block_kind3 hacc hset hd with ⟨h | h, -⟩ | h
    · subst h; exact absurd hname (by decide)
    · subst h; exact absurd hname (by decide)
    · exact h
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds d hd
  rw [hs] at hE
  obtain ⟨E', excl, ext, h2⟩ := setup2_of_decl3 hname hE
  simp only [Scc.Lower.setup2, Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, ha⟩, hr⟩, -⟩, -⟩, -⟩ := h2
  exact ⟨d, hf, ha, hr, hBW⟩

/-- **Without a setup block, `main` takes `()`** (`main_argTy_none`'s
twin). -/
theorem main_argTy_none3 {p : Prog} (hacc : Accepted3a p = true) (hs : setupOf p = none) {d : Decl}
    (hf : p.find? (·.name == "main") = some d) : d.argTy = .unit := by
  obtain ⟨-, -, hds, -⟩ := acc3_parts hacc
  obtain ⟨hd, hname⟩ := find_name hf
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds d hd
  obtain ⟨E', excl, ext, h2⟩ := main2_of_decl3 hname hE
  rw [hs] at h2
  simp only [Scc.Lower.main2, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2.1.2

/-- **An `Accepted3a` program's facts.** -/
theorem NumF.ofAcc3a {p : Prog} (hacc : Accepted3a p = true)
    (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true) : NumF p :=
  ⟨fun _ hd => block_kind3 hacc hset hd,
    by simp only [Accepted3a, Bool.and_eq_true] at hacc; exact hacc.1.2,
    printL_of_ext3 hacc hset, fun hs => rodata_find3 hacc hset hs, fun hs _ hf => main_argTy_none3 hacc hs hf,
    (acc3_parts hacc).2.1⟩

/-- **The walk's facts at every block of an `Accepted3a` program.** -/
theorem goodBlocks_of3 {p : Prog} (hacc : Accepted3a p = true) (hn : ∀ q ∈ litWalks2 p, numQ q = true) :
    GoodBlocks p :=
  let h := acc3_parts hacc
  goodBlocks_of' hn h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (SFacts.ofAcc3a hacc).hloc

/-- **The printed cells of an `Accepted3a` program hold numbers**
(`srcNumS_of_accepted2`'s twin). -/
theorem srcNumS_of_accepted3a {b : Nat} {P : SrcParams} {p : Prog} (hacc : Accepted3a p = true)
    (hn : ∀ q ∈ litWalks2 p, numQ q = true) (hset : ∀ s, setupOf p = some s → Compat s (shapeOf s) = true)
    {s0 : Ty} (hsetup : setupOf p = some s0)
    (hinit : ∀ c, P.init c → ∃ meW, c = setupStart meW b)
    (hH : P.hooks = SrcHooks.none ∨ SrcOutProto.UsesWc P p) : SrcNumSP P p PrintLd :=
  srcNumS_ofF (NumF.ofAcc3a hacc hset) (goodBlocks_of3 hacc hn) hsetup hinit hH

end Spike.Lib.LowerNode
