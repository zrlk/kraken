import WeakCore.TermSound

/-!
# RCoarse — the coarse erasure for the general `callc` rule

`cs` is `skel` with pointer modes and tokens erased as well: what a restricted
body's static type and the run-time type of the same variable agree on, across
`adapt` (own ↦ rgn r on region loads), index instantiation and call
substitution.  It keeps sum/product structure, code signatures and kinds, and
layout (`info`), hence tiers and sum heads.
-/

namespace RCoarse
open CoreLang CoreTerm CoreTyping TermRun TermSound TermClose TermTv

/-- (arrays) The mode `cs` keeps on `Ptr?`: `dev` stays `dev`, every other mode becomes `pub`.  The run-time
`ifnull` tells a device array (`Ptr? dev (Array n τ)`, bound as `Buf dev τ n n`) from a plain cell by the
mode, so the erasure must keep that one bit.  `adapt`, index instantiation and shifting never turn a mode
into or out of `dev`. -/
def csM : Mode → Mode
  | .dev => .dev
  | _ => .pub

@[simp] theorem csM_csM (μ : Mode) : csM (csM μ) = csM μ := by cases μ <;> rfl
@[simp] theorem csM_skelM (μ : Mode) : csM (skelM μ) = csM μ := by cases μ <;> rfl
@[simp] theorem skelM_csM (μ : Mode) : skelM (csM μ) = csM μ := by cases μ <;> rfl
@[simp] theorem csM_shift (c : Nat) (μ : Mode) : csM (μ.shift c) = csM μ := by cases μ <;> rfl
@[simp] theorem csM_instM (us : List Idx) (d : Nat) (μ : Mode) : csM (instM us d μ) = csM μ := by
  cases μ <;> rfl
theorem csM_eq_dev_iff {μ : Mode} : csM μ = .dev ↔ μ = .dev := by cases μ <;> simp [csM]

/-- Coarse erasure: indices, modes (all but `Ptr?`'s `dev`, see `csM`), tokens and refinement predicates
dropped. -/
def cs : Ty → Ty
  | .intS _ => .int
  | .prod a b => .prod (cs a) (cs b)
  | .sum a b => .sum (cs a) (cs b)
  | .code a b k => .code (cs a) (cs b) k
  | .array _ t => .array (.lit 0) (cs t)
  | .ptr _ t => .ptr .pub (cs t)
  | .ptrOpt μ t => .ptrOpt (csM μ) (cs t)
  | .loc _ t => .loc .pub (cs t)
  | .word _ P => .word (.lit 0) P
  | .tok _ _ | .tok2 _ _ _ _ | .tokE _ _ _ | .share _ => .unit
  | .word2 _ P => .word2 (.lit 0) P
  | .epair _ P => .epair (.lit 0) P
  | .cap s _ => .cap s (.lit 0)
  | .opq o => .opq (o.mapI fun _ => .lit 0)   -- (Dev) the device index is erased like every other index
  | .mu t => .mu (cs t)
  | .tex κ t => .tex κ (cs t)
  | .iall t => .iall (cs t)
  | .iex t => .iex (cs t)
  | .refine t _ => rf (cs t)
  | t => t

theorem cs_rf (t : Ty) : cs (rf t) = rf (cs t) := by
  cases t <;> rfl

theorem cs_cs : ∀ t : Ty, cs (cs t) = cs t := by
  intro t; induction t <;> simp_all [cs, cs_rf]

theorem cs_skel : ∀ t : Ty, cs (skel t) = cs t := by
  intro t; induction t <;> simp_all [cs, skel, cs_rf]

theorem cs_etok : ∀ t : Ty, cs (etok t) = cs t := by
  intro t; induction t <;> simp_all [cs, etok]

/-- The bridge from the existing layout invariant (`Lay`'s `etok ∘ skel`). -/
theorem cs_of_eskel {t u : Ty} (h : etok (skel t) = etok (skel u)) : cs t = cs u := by
  rw [← cs_skel t, ← cs_etok (skel t), h, cs_etok, cs_skel]

theorem cs_shiftI : ∀ (t : Ty) (c : Nat), cs (t.shiftI c) = cs t := by
  intro t; induction t <;> intro c <;> simp_all [cs, Ty.shiftI]

theorem cs_shiftIN : ∀ (d : Nat) (t : Ty), cs (shiftIN d t) = cs t
  | 0, _ => rfl
  | d + 1, t => by simp only [shiftIN, cs_shiftI, cs_shiftIN d t]

theorem cs_instT (us : List Idx) : ∀ (t : Ty) (d : Nat), cs (instT us d t) = cs t := by
  intro t; induction t <;> intro d <;> simp_all [cs, instT]

theorem cs_shiftT : ∀ (t : Ty) (c : Nat), cs (t.shiftT c) = (cs t).shiftT c := by
  intro t
  induction t with
  | tvar k => intro c; by_cases h : k ≥ c <;> simp [Ty.shiftT, cs, h]
  | refine t ψ ih => intro c; simp only [Ty.shiftT, cs, ih, shiftT_rf]
  | _ => intro c; simp_all [cs, Ty.shiftT]

theorem cs_shiftTN : ∀ (c : Nat) (t : Ty), cs (shiftTN c t) = shiftTN c (cs t)
  | 0, _ => rfl
  | c + 1, t => by simp only [shiftTN, cs_shiftT, cs_shiftTN c t]

/-- **Erasures of substitutions** do not depend on the index depth. -/
theorem cs_substTs (σs : List Ty) : ∀ (t : Ty) (c d : Nat),
    cs (substTs σs c d t) = substS (σs.map cs) c (cs t) := by
  intro t
  induction t with
  | tvar k =>
      intro c d
      simp only [substTs, cs, substS]
      split
      · rfl
      · rw [List.getElem?_map]
        cases σs[k - c]? with
        | none => simp [cs]
        | some σ => simp [cs_shiftIN, cs_shiftTN]
  | refine t ψ ih => intro c d; simp only [substTs, cs, substS_rf, ih]
  | _ => intro c d; simp_all [substTs, cs, substS]

theorem cs_close_shiftI (σs : List Ty) (t : Ty) (c : Nat) :
    cs (close σs (t.shiftI c)) = cs (close σs t) := by
  simp only [close, cs_substTs, cs_shiftI]

theorem cs_subst_instT (σs : List Ty) (us : List Idx) (t : Ty) (c d d' e : Nat) :
    cs (substTs σs c d (instT us e t)) = cs (substTs σs c d' t) := by
  simp only [cs_substTs, cs_instT]

/-- Region loads re-type own pointers as region pointers; `cs` cannot tell. -/
theorem cs_adapt : ∀ (t : Ty) (r : Idx), cs (adapt r t) = cs t := by
  intro t
  induction t with
  | ptr μ t _ => intro r; cases μ <;> rfl
  | ptrOpt μ t _ => intro r; cases μ <;> rfl
  | loc μ t _ => intro r; cases μ <;> rfl
  | refine t ψ ih => intro r; simp only [adapt, cs, ih]
  | prod a b iha ihb => intro r; simp only [adapt, cs, iha, ihb]
  | sum a b iha ihb => intro r; simp only [adapt, cs, iha, ihb]
  | array i t ih => intro r; simp only [adapt, cs, ih]
  | iex t ih => intro r; simp only [adapt, cs, ih]
  | iall t ih => intro r; simp only [adapt, cs, ih]
  | tex κ t ih => intro r; simp only [adapt, cs, ih]
  | mu t ih => intro r; simp only [adapt, cs, ih]
  | _ => intro r; rfl

/-- Call substitution (row 18), erased: needs the same type-variable bound as
`skel_call`. -/
theorem cs_call (σs ts : List Ty) (us : List Idx) (u : Ty) (hu : TvB ts.length (skel u)) :
    cs (close σs (substTs ts.reverse 0 0 (instT us 0 u))) = cs (close (ts.map (close σs)).reverse u) := by
  rw [← cs_skel, skel_call σs ts us u hu, cs_skel]

theorem info_cs : ∀ (t : Ty) (ρ : Ctx), info ρ (cs t) = info ρ t := by
  intro t
  induction t with
  | prod a b iha ihb => intro ρ; simp only [cs, info, iha, ihb]
  | sum a b iha ihb => intro ρ; simp only [cs, info, iha, ihb]
  | mu t ih => intro ρ; simp only [cs, info, ih]
  | tex κ t ih => intro ρ; simp only [cs, info, ih]
  | iall t ih => intro ρ; simp only [cs, info, ih]
  | iex t ih => intro ρ; simp only [cs, info, ih]
  | refine t ψ ih => intro ρ; simp only [cs, info_rf, info, ih]
  | _ => intro ρ; rfl

theorem tier_cs (t : Ty) : (cs t).tier = t.tier := by simp only [Ty.tier, info_cs]

theorem tier_of_cs {t u : Ty} (h : cs t = cs u) : t.tier = u.tier := by
  rw [← tier_cs t, h, tier_cs]

theorem sumHead_cs : ∀ t : Ty, sumHead (cs t) = sumHead t := by
  intro t; induction t <;> simp_all [cs, sumHead, sumHead_rf]

theorem sumHead_of_cs {t u : Ty} (h : cs t = cs u) : sumHead t = sumHead u := by
  rw [← sumHead_cs t, h, sumHead_cs]

/-! ### Inversions (run-time type from an erased static one) -/

theorem cs_eq_code {rt a b : Ty} {k : CodeKind} (h : cs rt = .code a b k) :
    ∃ ra rb, rt = .code ra rb k ∧ cs ra = a ∧ cs rb = b := by
  cases rt with
  | code ra rb kr => simp only [cs, Ty.code.injEq] at h; obtain ⟨h1, h2, rfl⟩ := h; exact ⟨ra, rb, rfl, h1, h2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_sum {rt a b : Ty} (h : cs rt = .sum a b) :
    ∃ ra rb, rt = .sum ra rb ∧ cs ra = a ∧ cs rb = b := by
  cases rt with
  | sum ra rb => simp only [cs, Ty.sum.injEq] at h; exact ⟨ra, rb, rfl, h.1, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_prod {rt a b : Ty} (h : cs rt = .prod a b) :
    ∃ ra rb, rt = .prod ra rb ∧ cs ra = a ∧ cs rb = b := by
  cases rt with
  | prod ra rb => simp only [cs, Ty.prod.injEq] at h; exact ⟨ra, rb, rfl, h.1, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

/-- Code/sum inversion through a matching pair: equal erasures of a code type
give code types with the same kind. -/
theorem cs_code_code {rt a b : Ty} {k : CodeKind} (h : cs rt = cs (.code a b k)) :
    ∃ ra rb, rt = .code ra rb k ∧ cs ra = cs a ∧ cs rb = cs b :=
  cs_eq_code (by simpa [cs] using h)

theorem cs_sum_sum {rt a b : Ty} (h : cs rt = cs (.sum a b)) :
    ∃ ra rb, rt = .sum ra rb ∧ cs ra = cs a ∧ cs rb = cs b :=
  cs_eq_sum (by simpa [cs] using h)

end RCoarse

#print axioms RCoarse.cs_substTs
#print axioms RCoarse.cs_adapt
#print axioms RCoarse.cs_call
#print axioms RCoarse.cs_eq_code
#print axioms RCoarse.tier_of_cs
#print axioms RCoarse.cs_of_eskel
