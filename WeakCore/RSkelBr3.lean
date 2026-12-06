import WeakCore.RSkelBr2

/-!
# RSkelBr3 — `ifnull`, `case`, `region`, `openPub` keep `St`
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

variable {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {tbl : Tbl}

theorem cs_eq_ptrOpt {rt a : Ty} {m : Mode} (h : cs rt = .ptrOpt m a) :
    ∃ μ ra, rt = .ptrOpt μ ra ∧ csM μ = m ∧ cs ra = a := by
  cases rt with
  | ptrOpt μ ra => simp only [cs, Ty.ptrOpt.injEq] at h; exact ⟨μ, ra, rfl, h.1, h.2⟩
  | refine t ψ => rcases rf_cases (cs t) with e | ⟨u, e⟩ <;> simp [cs, e] at h
  | _ => simp [cs] at h

theorem cs_eq_sum6 {rt a b : Ty} (h : cs rt = .sum a b) : ∃ ra rb, rt = .sum ra rb ∧ cs ra = a ∧ cs rb = b :=
  cs_eq_sum h

/-- (arrays) A static target whose closure erases to an array is an array: a type variable is closed by a
frame argument, and `KindsL` says no frame argument is an array (`accs` is `none` only at arrays and
variables). -/
theorem close_array_head {σs : List Ty} {u x : Ty} (hk : KindsL σs) (h : cs (close σs u) = .array (.lit 0) x) :
    ∃ n τ, u = .array n τ := by
  cases u with
  | array n τ => exact ⟨n, τ, rfl⟩
  | tvar k =>
      exfalso
      cases hs : σs[k]? with
      | none => simp [close, substTs, hs, cs] at h
      | some σ =>
          simp [close, substTs, hs, shiftIN, shiftTN] at h
          obtain ⟨n, τ, rfl, -⟩ := cs_eq_array h
          exact hk _ (List.mem_of_getElem? hs) (by simp [accs])
  | refine t ψ =>
      exfalso
      simp only [close, substTs, cs] at h
      rcases rf_cases (cs (substTs σs 0 0 t)) with e | ⟨v, e⟩ <;> simp [e] at h
  | _ => simp [close, substTs, cs] at h

theorem st_ifnull {a : At} {e₁ : Expr} {y : String} {e₂ : Expr} (ht : th.term = .ifnull a e₁ y e₂)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hS1 := skc_sim hS (sim_use hu)
  have hK1 := kt_sim hK (sim_use hu)
  have hk1 := (use_inv hu).2.2
  cases t with
  | ptrOpt μ0 u0 =>
    try dsimp only at hc
    split at hc
    · -- (arrays) the checker's device-array arm: `y : Buf dev τ n n`.  The run-time type is then a device
      -- array too (`cs` keeps `dev`, and an array erases only to an array), so `tstep` takes its array arm.
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨l1, h1, c2, hb, l2, h2, rfl⟩ := hc
      obtain ⟨μ', u', rfl, hm, hu'⟩ := cs_eq_ptrOpt (show cs ra = .ptrOpt .dev _ from hca)
      obtain rfl := csM_eq_dev_iff.mp hm
      obtain ⟨n', τ', rfl, hτ⟩ := cs_eq_array (show cs u' = .array (.lit 0) _ from hu')
      simp only [tstep, ht, he] at hr
      rcases wa with _ | ⟨w, _ | ⟨w2, ws2⟩⟩
      · simp at hr
      · simp only at hr
        split at hr
        · simp only [List.mem_singleton] at hr; subst hr
          exact ⟨c1, l1, h1, fun z hz => hl z (by simp [hz]), hS1, hK1, hk1 ▸ hk, hk1 ▸ hlen⟩
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨c2, l2, h2, fun z hz => hl z (by simp [hz]),
            skc_bind hS1 hb (rt := .refine (.loc .dev (.array n' τ')) (.ini n'))
              (show rf (Ty.loc .pub (Ty.array (.lit 0) (cs τ'))) = rf (Ty.loc .pub (Ty.array (.lit 0) _)) by
                rw [hτ]; try rfl),
            kt_bind hK1 hb (hl _ (by simp)), ?_, ?_⟩
          · first | (rw [ke_bind hb, hk1]; exact hk) | rw [ke_bind hb, hk1]
          · first | (rw [ke_bind hb, hk1]; exact hlen) | rw [ke_bind hb, hk1]
        · simp at hr
      · simp at hr
    · -- the checker's plain arm (not a device array statically)
      rename_i hnd
      split at hc
      · first | simp at hc | simp [throw, throwThe, MonadExceptOf.throw] at hc
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨l1, h1, c2, hb, l2, h2, rfl⟩ := hc
      obtain ⟨μ', u', rfl, hm, hu'⟩ := cs_eq_ptrOpt (show cs ra = .ptrOpt (csM μ0) _ from hca)
      simp only [tstep, ht, he] at hr
      rcases wa with _ | ⟨w, _ | ⟨w2, ws2⟩⟩
      · simp at hr
      · simp only at hr
        split at hr
        · simp only [List.mem_singleton] at hr; subst hr
          exact ⟨c1, l1, h1, fun z hz => hl z (by simp [hz]), hS1, hK1, hk1 ▸ hk, hk1 ▸ hlen⟩
        · split at hr
          · -- a run-time device array under a static plain arm: the static mode is `dev` (`csM`), and the
            -- static target closes to an array, so it is an array (`close_array_head`, by `KindsL`).
            exfalso
            have hμ0 : μ0 = .dev := csM_eq_dev_iff.mp hm.symm
            obtain ⟨n0, τ0, rfl⟩ := close_array_head (σs := th.σs) (u := u0) (show KindsL th.σs from hk.2.2) hu'.symm
            subst hμ0
            first | exact hnd _ _ rfl rfl | exact hnd rfl _ _ rfl | simp_all
          · simp only [List.mem_singleton] at hr; subst hr
            refine ⟨c2, l2, h2, fun z hz => hl z (by simp [hz]), skc_bind hS1 hb (rt := .ptr μ' u')
              (show Ty.ptr .pub (cs u') = Ty.ptr .pub _ by rw [hu']),
              kt_bind hK1 hb (hl _ (by simp)), ?_, ?_⟩
            · first | (rw [ke_bind hb, hk1]; exact hk) | rw [ke_bind hb, hk1]
            · first | (rw [ke_bind hb, hk1]; exact hlen) | rw [ke_bind hb, hk1]
        · simp at hr
      · simp at hr
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_case {a : At} {x : String} {e₁ : Expr} {y : String} {e₂ : Expr} (ht : th.term = .case a x e₁ y e₂)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hS1 := skc_sim hS (sim_use hu)
  have hK1 := kt_sim hK (sim_use hu)
  have hk1 := (use_inv hu).2.2
  cases t with
  | sum u0 v0 =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
    obtain ⟨c2, hb1, l1, h1, c3, hb2, l2, h2, rfl⟩ := hc
    obtain ⟨ru, rw', rfl, hu1, hu2⟩ := cs_eq_sum6 (show cs ra = .sum _ _ from hca)
    simp only [tstep, ht, he, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨⟨s1, j, pp⟩, -, ⟨s2, q⟩, -, rfl⟩ := hr
    dsimp only [withS]
    split
    · refine ⟨c2, l1, h1, fun z hz => hl z (by simp [hz]), skc_bind hS1 hb1 hu1, kt_bind hK1 hb1 (hl _ (by simp)),
        ?_, ?_⟩
      · rw [ke_bind hb1, hk1]; exact hk
      · rw [ke_bind hb1, hk1]; exact hlen
    · refine ⟨c3, l2, h2, fun z hz => hl z (by simp [hz]), skc_bind hS1 hb2 hu2, kt_bind hK1 hb2 (hl _ (by simp)),
        ?_, ?_⟩
      · rw [ke_bind hb2, hk1]; exact hk
      · rw [ke_bind hb2, hk1]; exact hlen
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_openPub {a : At} {rn pn cn : String} {e : Expr} (ht : th.term = .openPub a rn pn cn e)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hS1 := skc_sim (skc_sim hS (sim_use hu)) (sim_push c1 rn)
  have hK1 := kt_sim (kt_sim hK (sim_use hu)) (sim_push c1 rn)
  have hk1 := (use_inv hu).2.2
  cases t with
  | ptr μ0 u0 =>
    cases μ0 with
    | pub =>
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨c2, hb1, c3, hb2, l', h', rfl⟩ := hc
      obtain ⟨μ', u', rfl, hu'⟩ := cs_eq_ptr (show cs ra = .ptr .pub _ from hca)
      simp only [tstep, ht, he, List.mem_singleton] at hr; subst hr
      dsimp only
      refine ⟨c3, l', h', fun z hz => hl z (by simp [hz]),
        skc_bind (skc_bind hS1 hb1 (rt := .ptr (.rgn (.lit 0)) u')
          (show Ty.ptr .pub (cs u') = Ty.ptr .pub _ by rw [hu']; exact congrArg (Ty.ptr .pub) (cs_close_shiftI th.σs _ 0).symm)) hb2 rfl,
        kt_bind (kt_bind hK1 hb1 (hl _ (by simp))) hb2 (hl _ (by simp)), ?_, ?_⟩
      · rw [ke_bind hb2, ke_bind hb1]; show KindsOK c1.ke _; rw [hk1]; exact hk
      · rw [ke_bind hb2, ke_bind hb1]; show c1.ke.length ≤ _; rw [hk1]; exact hlen
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_region {a : At} {rn pn tn : String} {e : Expr} (ht : th.term = .region a rn pn tn e)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hS1 := skc_sim (skc_sim hS (sim_use hu)) (sim_push c1 rn)
  have hK1 := kt_sim (kt_sim hK (sim_use hu)) (sim_push c1 rn)
  have hk1 := (use_inv hu).2.2
  split at hc
  · subst_vars
    split at hc
    · simp [throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨c2, hb1, c3, hb2, l', h', rfl⟩ := hc
      obtain ⟨μ', u', rfl, hu'⟩ := cs_eq_ptr (show cs ra = .ptr .pub _ from hca)
      simp only [tstep, ht, he, List.mem_singleton] at hr; subst hr
      dsimp only
      refine ⟨c3, l', h', fun z hz => hl z (by simp [hz]),
        skc_bind (skc_bind hS1 hb1 (rt := .ptr (.rgn (.lit 0)) u')
          (show Ty.ptr .pub (cs u') = Ty.ptr .pub _ by rw [hu']; exact congrArg (Ty.ptr .pub) (cs_close_shiftI th.σs _ 0).symm)) hb2 rfl,
        kt_bind (kt_bind hK1 hb1 (hl _ (by simp))) hb2 (hl _ (by simp)), ?_, ?_⟩
      · rw [ke_bind hb2, ke_bind hb1]; show KindsOK c1.ke _; rw [hk1]; exact hk
      · rw [ke_bind hb2, ke_bind hb1]; show c1.ke.length ≤ _; rw [hk1]; exact hlen
  · subst_vars
    split at hc
    · simp [throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨c2, hb1, c3, hb2, l', h', rfl⟩ := hc
      obtain ⟨t1, ψ, rfl, h1⟩ := cs_eq_refine (show cs ra = .refine _ .tt from hca)
      obtain ⟨μ', u', rfl, hu'⟩ := cs_eq_loc h1
      simp only [tstep, ht, he, List.mem_singleton] at hr; subst hr
      dsimp only
      refine ⟨c3, l', h', fun z hz => hl z (by simp [hz]),
        skc_bind (skc_bind hS1 hb1 (rt := .refine (.loc (.rgn (.lit 0)) u') ψ)
          (show rf (Ty.loc .pub (cs u')) = rf (Ty.loc .pub _) by rw [hu']; exact congrArg (fun z => rf (Ty.loc .pub z)) (cs_close_shiftI th.σs _ 0).symm)) hb2 rfl,
        kt_bind (kt_bind hK1 hb1 (hl _ (by simp))) hb2 (hl _ (by simp)), ?_, ?_⟩
      · rw [ke_bind hb2, ke_bind hb1]; show KindsOK c1.ke _; rw [hk1]; exact hk
      · rw [ke_bind hb2, ke_bind hb1]; show c1.ke.length ≤ _; rw [hk1]; exact hlen
  · simp [throw, throwThe, MonadExceptOf.throw] at hc

end RSkel
