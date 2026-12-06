import WeakCore.RSkel
import WeakCore.TermStep

/-!
# RSkelCs — inversions of `cs` and the run-time/static shape lemmas the per-op step reads
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-! ### Inversions -/

theorem cs_eq_ptr {rt a : Ty} (h : cs rt = .ptr .pub a) : ∃ μ ra, rt = .ptr μ ra ∧ cs ra = a := by
  cases rt with
  | ptr μ ra => simp only [cs, Ty.ptr.injEq] at h; exact ⟨μ, ra, rfl, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_loc {rt a : Ty} (h : cs rt = .loc .pub a) : ∃ μ ra, rt = .loc μ ra ∧ cs ra = a := by
  cases rt with
  | loc μ ra => simp only [cs, Ty.loc.injEq] at h; exact ⟨μ, ra, rfl, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_array {rt a : Ty} (h : cs rt = .array (.lit 0) a) : ∃ n ra, rt = .array n ra ∧ cs ra = a := by
  cases rt with
  | array n ra => simp only [cs, Ty.array.injEq] at h; exact ⟨n, ra, rfl, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_mu {rt a : Ty} (h : cs rt = .mu a) : ∃ ra, rt = .mu ra ∧ cs ra = a := by
  cases rt with
  | mu ra => simp only [cs, Ty.mu.injEq] at h; exact ⟨ra, rfl, h⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_refine {rt a : Ty} (h : cs rt = .refine a .tt) : ∃ t ψ, rt = .refine t ψ ∧ cs t = a := by
  cases rt with
  | refine t ψ =>
      refine ⟨t, ψ, rfl, ?_⟩
      simp only [cs] at h
      rcases rf_cases (cs t) with e | ⟨u, e⟩
      · rw [e] at h; cases h
      · cases ht : cs t <;> rw [ht] at h <;> simp_all [rf]
  | _ => simp [cs] at h

theorem cs_eq_fix {rt : Ty} {sg : Bool} {w : Wd} (h : cs rt = .fix sg w) : rt = .fix sg w := by
  cases rt with
  | fix => simpa [cs] using h
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_lanes {rt : Ty} {sg : Bool} {w : Wd} (h : cs rt = .lanes sg w) : rt = .lanes sg w := by
  cases rt with
  | lanes => simpa [cs] using h
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_word {rt : Ty} {P : Proto} (h : cs rt = .word (.lit 0) P) : ∃ r, rt = .word r P := by
  cases rt with
  | word r Q => simp only [cs, Ty.word.injEq, true_and] at h; exact ⟨r, by rw [h]⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

/-! ### Closing commutes with the constructors -/

theorem close_ptr6 (σs : List Ty) (μ : Mode) (u : Ty) : close σs (.ptr μ u) = .ptr μ (close σs u) := rfl
theorem close_loc6 (σs : List Ty) (μ : Mode) (u : Ty) : close σs (.loc μ u) = .loc μ (close σs u) := rfl

/-- An integer type's erasure is `Int`. -/
theorem cs_close_intOf {σs : List Ty} : ∀ {t : Ty} {o : Option Idx}, intOf t = some o → cs (close σs t) = .int
  | .intS _, _, _ => rfl
  | .int, _, _ => rfl
  | .refine t ψ, o, h => by
      simp only [intOf] at h
      show rf (cs (close σs t)) = .int
      rw [cs_close_intOf h]; rfl

/-! ### Cells, buffers, numerics -/

/-- A static reference's run-time binding is a reference whose target has the static target's erasure; a
word cell at run time is a word cell (or a type variable instantiated to one) statically. -/
theorem cell_rt {σs : List Ty} {t rt u : Ty} {μ : Mode} (hc : cellOf t = some (μ, u))
    (h : cs rt = cs (close σs t)) :
    ∃ μ' u', cellOf rt = some (μ', u') ∧ cs u' = cs (close σs u) ∧
      (∀ wr, wordOf rt = some wr → ∃ r', cs (close σs u) = .word (.lit 0) wr.2 ∧ u' = .word r' wr.2) := by
  cases t <;> simp only [cellOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hc <;> obtain ⟨rfl, rfl⟩ := hc
  · obtain ⟨μ', u', rfl, hu⟩ := cs_eq_ptr h
    refine ⟨μ', u', rfl, hu, fun wr hw => ?_⟩
    cases u' <;> simp only [wordOf, reduceCtorEq, Option.some.injEq] at hw
    subst hw; exact ⟨_, hu.symm, rfl⟩
  · obtain ⟨μ', u', rfl, hu⟩ := cs_eq_loc h
    refine ⟨μ', u', rfl, hu, fun wr hw => ?_⟩
    cases u' <;> simp only [wordOf, reduceCtorEq, Option.some.injEq] at hw
    subst hw; exact ⟨_, hu.symm, rfl⟩

/-- A static word reference is a run-time word reference of the same protocol. -/
theorem word_rt {σs : List Ty} {t rt : Ty} {r : Idx} {P : Proto} (hw : wordOf t = some (r, P))
    (h : cs rt = cs (close σs t)) : ∃ r', wordOf rt = some (r', P) := by
  cases t <;> simp only [wordOf] at hw
  all_goals first
    | (rename_i μ u; cases u <;> simp only [wordOf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hw
       obtain ⟨rfl, rfl⟩ := hw)
    | skip
  all_goals first
    | (obtain ⟨μ', u', rfl, hu⟩ := cs_eq_ptr h
       obtain ⟨r', rfl⟩ := cs_eq_word hu; exact ⟨r', rfl⟩)
    | (obtain ⟨μ', u', rfl, hu⟩ := cs_eq_loc h
       obtain ⟨r', rfl⟩ := cs_eq_word hu; exact ⟨r', rfl⟩)
    | simp at hw

theorem buf_rt {σs : List Ty} {t rt u : Ty} {μ : Mode} {n k : Idx} (hb : bufOf t = some (μ, n, u, k))
    (h : cs rt = cs (close σs t)) :
    ∃ μ' u' n' ψ, rt = .refine (.loc μ' (.array n' u')) ψ ∧ bufElem rt = some (μ', u') ∧
      cs u' = cs (close σs u) := by
  unfold bufOf at hb
  split at hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
    obtain ⟨t1, ψ, rfl, h1⟩ := cs_eq_refine (show cs rt = .refine (.loc .pub (.array (.lit 0) (cs (close σs _)))) .tt from h)
    obtain ⟨μ', a1, rfl, h2⟩ := cs_eq_loc h1
    obtain ⟨n', u', rfl, h3⟩ := cs_eq_array h2
    exact ⟨μ', u', n', ψ, rfl, rfl, h3⟩
  · cases hb

theorem fix_rt {σs : List Ty} {t rt : Ty} {q : Bool × Wd} (hq : fixOf t = some q) (h : cs rt = cs (close σs t)) :
    fixOf rt = some q := by
  cases t <;> simp only [fixOf, reduceCtorEq, Option.some.injEq] at hq
  subst hq
  rw [cs_eq_fix h]; rfl

theorem lanes_rt {σs : List Ty} {t rt : Ty} {q : Bool × Wd} (hq : lanesOf t = some q)
    (h : cs rt = cs (close σs t)) : lanesOf rt = some q := by
  cases t <;> simp only [lanesOf, reduceCtorEq, Option.some.injEq] at hq
  subst hq
  rw [cs_eq_lanes h]; rfl

/-- A field path's run-time component has the static component's erasure. -/
theorem comp_rt {σs : List Ty} : ∀ (q : List Nat) {u u' c c' : Ty} {o : Nat}, compTy u q = some c →
    cs u' = cs (close σs u) → compOff u' q = some (c', o) → cs c' = cs (close σs c)
  | [], u, u', c, c', o, h1, h2, h3 => by
      simp only [compTy, Option.some.injEq] at h1
      simp only [compOff, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, -⟩ := h3; subst h1; exact h2
  | i :: q, u, u', c, c', o, h1, h2, h3 => by
      cases u <;> (try simp only [compTy, reduceCtorEq] at h1)
      rename_i a b
      obtain ⟨a', b', rfl, ha, hb⟩ := cs_eq_prod (show cs u' = .prod (cs (close σs a)) (cs (close σs b)) from h2)
      rcases i with _ | _ | i
      · try simp only [compTy] at h1
        try simp only [compOff] at h3
        exact comp_rt q h1 ha h3
      · try simp only [compTy] at h1
        unfold compOff at h3
        cases ha' : accs a' with
        | none => simp [ha'] at h3
        | some us =>
          cases hc : compOff b' q with
          | none => simp [ha', hc] at h3
          | some co =>
            simp only [ha', hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
              Prod.mk.injEq] at h3
            obtain ⟨rfl, -⟩ := h3
            exact comp_rt q h1 hb hc
      · simp [compTy] at h1

/-! ### Unrolling -/

theorem skel_cs : ∀ t : Ty, skel (cs t) = cs t := by
  intro t
  induction t with
  | refine t ψ ih =>
      have hr : ∀ x : Ty, skel (rf x) = rf (skel x) := fun x => by cases x <;> rfl
      simp only [cs]; rw [hr, ih]
  | ptr μ t ih => simp only [cs, skel, ih]; rfl
  | ptrOpt μ t ih => simp only [cs, skel, ih, skelM_csM]
  | loc μ t ih => simp only [cs, skel, ih]; rfl
  | _ => simp_all [cs, skel]

/-- **Run-time unrolling agrees with static unrolling**, on erasures. -/
theorem cs_unfold_mu {σs : List Ty} {s ur : Ty} (h : cs ur = cs (close σs (.mu s))) :
    cs (unfold1 ur) = cs (close σs (unfold1 (.mu s))) := by
  have h' : cs ur = .mu (substS (σs.map cs) 1 (cs s)) := by
    rw [h]; simp only [close, cs_substTs, cs, substS]
  obtain ⟨sr, rfl, hs⟩ := cs_eq_mu h'
  have e1 : unfold1 (.mu sr) = substTs [.mu sr] 0 0 sr := KindSound.substT_eq (.mu sr) sr 0 0
  have e2 : unfold1 (.mu s) = substTs [.mu s] 0 0 s := KindSound.substT_eq (.mu s) s 0 0
  rw [e1, e2]
  simp only [close, cs_substTs, List.map_cons, List.map_nil, cs]
  rw [TermStep.substS_subst1 (σs.map cs) (fun σ hσ => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ; exact skel_cs τ)]
  rw [hs]
  simp [substS]

/-- A word-free type's erasure is not a protocol word. -/
theorem cs_ne_word {t : Ty} (h : Ty.wordFree t = true) (P : Proto) : cs t ≠ .word (.lit 0) P := by
  intro he
  obtain ⟨r, rfl⟩ := cs_eq_word he
  simp [Ty.wordFree, Ty.wordFreeIn] at h

/-- A field's run-time type has the static field's erasure. -/
theorem fld_rt {σs : List Ty} {u ur c1 c2 c1r c2r : Ty} (hsk : cs ur = cs (close σs u))
    (hunf : unfold1 u = .prod c1 c2) (hur : unfold1 ur = .prod c1r c2r) :
    cs c1r = cs (close σs c1) ∧ cs c2r = cs (close σs c2) := by
  have key : cs (unfold1 ur) = cs (close σs (.prod c1 c2)) := by
    rcases TermStep.unfold1_prod_cases hunf with rfl | ⟨s, rfl⟩
    · obtain ⟨a, b, rfl, -, -⟩ := cs_eq_prod (show cs ur = .prod _ _ from hsk)
      simp only [unfold1] at hur ⊢
      exact hsk
    · rw [cs_unfold_mu hsk, hunf]
  rw [hur] at key
  simp only [close, cs_substTs, cs, substS, Ty.prod.injEq] at key
  simp only [close, cs_substTs]
  exact key

end RSkel

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-- A static pair unrolling is a run-time pair unrolling, componentwise erasure-equal. -/
theorem unfold_rt {σs : List Ty} {u ur c1 c2 : Ty} (hsk : cs ur = cs (close σs u)) (hunf : unfold1 u = .prod c1 c2) :
    ∃ c1r c2r, unfold1 ur = .prod c1r c2r ∧ cs c1r = cs (close σs c1) ∧ cs c2r = cs (close σs c2) := by
  have key : cs (unfold1 ur) = cs (close σs (.prod c1 c2)) := by
    rcases TermStep.unfold1_prod_cases hunf with rfl | ⟨s, rfl⟩
    · obtain ⟨a, b, rfl, -, -⟩ := cs_eq_prod (show cs ur = .prod _ _ from hsk)
      simp only [unfold1] at hunf ⊢
      exact hsk
    · rw [cs_unfold_mu hsk, hunf]
  obtain ⟨a, b, e, h1, h2⟩ := cs_eq_prod (show cs (unfold1 ur) = .prod _ _ from key)
  exact ⟨a, b, e, h1, h2⟩

end RSkel
