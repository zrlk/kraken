import WeakCore.RSkelSt

/-!
# RSkelChild — child steps (`split`, `unpack`, `unpackT`, `region`, `openPub`, `case`, `ifnull`, `parity`, `ifeq`)
keep the static segment state `St`.
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

variable {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {tbl : Tbl}

theorem sub_tbl {l l' : Tbl} {tbl : Tbl} (h : ∀ z ∈ l, z ∈ tbl) (hs : ∀ z ∈ l', z ∈ l) : ∀ z ∈ l', z ∈ tbl :=
  fun z hz => h z (hs z hz)

theorem cs_prod_inj {σs : List Ty} {ra u0 v0 : Ty} (h : cs ra = cs (close σs (.prod u0 v0))) :
    ∃ a b, ra = .prod a b ∧ cs a = cs (close σs u0) ∧ cs b = cs (close σs v0) :=
  cs_eq_prod h

theorem st_split {a : At} {x y : String} {e : Expr} (ht : th.term = .split a x y e)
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
  | prod u0 v0 =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
    obtain ⟨c2, hb1, c3, hb2, l', hc', rfl⟩ := hc
    obtain ⟨ra1, ra2, rfl, h1, h2⟩ := cs_prod_inj hca
    simp only [tstep, ht, he] at hr
    split at hr
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨c3, l', hc', sub_tbl hl (fun z hz => by simp [hz]), ?_, ?_, ?_, ?_⟩
      · exact skc_bind (skc_bind hS1 hb1 h1) hb2 h2
      · exact kt_bind (kt_bind hK1 hb1 (hl _ (by simp))) hb2 (hl _ (by simp))
      · rw [ke_bind hb2, ke_bind hb1, hk1]; exact hk
      · rw [ke_bind hb2, ke_bind hb1, hk1]; exact hlen
    · simp at hr
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_unpack {a : At} {i x : String} {e : Expr} (ht : th.term = .unpack a i x e)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hS1 := skc_sim (skc_sim hS (sim_use hu)) (sim_push c1 i)
  have hK1 := kt_sim (kt_sim hK (sim_use hu)) (sim_push c1 i)
  have hk1 := (use_inv hu).2.2
  cases t with
  | iex b0 =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
    obtain ⟨c2, hb1, l', hc', rfl⟩ := hc
    cases ra with
    | iex b =>
      have h1 : cs b = cs (close th.σs b0) := by
        simp only [cs, close, cs_substTs, substS, Ty.iex.injEq] at hca ⊢; exact hca
      simp only [tstep, ht, he, List.mem_singleton] at hr; subst hr
      refine ⟨c2, l', hc', sub_tbl hl (fun z hz => by simp [hz]), skc_bind hS1 hb1 h1,
        kt_bind hK1 hb1 (hl _ (by simp)), ?_, ?_⟩
      · rw [ke_bind hb1]; show KindsOK c1.ke th.σs; rw [hk1]; exact hk
      · rw [ke_bind hb1]; show c1.ke.length ≤ _; rw [hk1]; exact hlen
    | refine t ψ =>
      exfalso; simp only [cs, close, substTs] at hca
      rcases rf_cases (cs t) with e | ⟨_, e⟩ <;> rw [e] at hca <;> simp [cs] at hca
    | _ => simp [cs, close, substTs] at hca
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_unpackT {a : At} {α x : String} {e : Expr} (ht : th.term = .unpackT a α x e)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨t, c1⟩, hu, hc⟩ := hc
  obtain ⟨ra, wa, he, hca⟩ := use_ag hS hu
  have hk1 := (use_inv hu).2.2
  cases t with
  | tex κ b0 =>
    simp only at hc
    split at hc
    · simp [throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨c2, hb1, l', hc', rfl⟩ := hc
      cases ra with
      | tex κ' b =>
        have h1 : cs b = cs (substTs th.σs 1 0 b0) := by
          simp only [cs, close, cs_substTs, substS, Ty.tex.injEq] at hca ⊢; exact hca.2
        simp only [tstep, ht, he, List.mem_singleton] at hr; subst hr
        refine ⟨c2, l', hc', sub_tbl hl (fun z hz => by simp [hz]),
          skc_bind (skc_pushT (skc_sim hS (sim_use hu)) κ) hb1 (cs_unpackT h1),
          kt_bind (kt_pushT (kt_sim hK (sim_use hu)) κ) hb1 (hl _ (by simp)), ?_, ?_⟩
        · rw [ke_bind hb1]; show KindsOK (some κ :: c1.ke) (.unit :: th.σs); rw [hk1]; exact KindsOK_pushT κ hk
        · rw [ke_bind hb1]; show (some κ :: c1.ke).length ≤ (Ty.unit :: th.σs).length; rw [hk1]
          simp only [List.length_cons]; omega
      | refine t ψ =>
        exfalso; simp only [cs, close, substTs] at hca
        rcases rf_cases (cs t) with e | ⟨_, e⟩ <;> rw [e] at hca <;> simp [cs] at hca
      | _ => simp [cs, close, substTs] at hca
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at hc

theorem st_parity {a : At} {k : String} {e₁ e₂ : Expr} (ht : th.term = .parity a k e₁ e₂)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨i, -, hc⟩ := hc
  split at hc
  · rename_i v _
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
    obtain ⟨_, rfl, l1, h1, l2, h2, rfl⟩ := hc
    have hsim : ∀ f, Sim cx { cx.push k with facts := f } := fun f => sim_trans (sim_push cx k) (sim_of_eq rfl rfl)
    simp only [tstep, ht] at hr
    split at hr
    · split at hr
      · rename_i n _
        simp only [List.mem_singleton] at hr; subst hr
        show St p tbl th.σs (if n % 2 == 0 then e₁ else e₂) th.env
        cases hpar : (n % 2 == 0)
        · simp only [Bool.false_eq_true, ite_false]
          exact ⟨_, _, h2, sub_tbl hl (fun z hz => by simp [hz]), skc_sim hS (hsim _), kt_sim hK (hsim _), hk, hlen⟩
        · simp only [ite_true]
          exact ⟨_, _, h1, sub_tbl hl (fun z hz => by simp [hz]), skc_sim hS (hsim _), kt_sim hK (hsim _), hk, hlen⟩
      · simp at hr
    · simp at hr
  · simp [throw, throwThe, MonadExceptOf.throw] at hc

end RSkel
