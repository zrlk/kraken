import WeakCore.RSkelBr

/-!
# RSkelBr2 — the branch steps keep `St`: `cas`, `casp`, `ifeq`, `ifnull`, `case`, `region`, `openPub`
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

variable {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {tbl : Tbl}

theorem brOK_mk {p : Prog} {cx c : Cx} {tbl l : Tbl} {e : Expr} (hc : checkBinders p c e = .ok l) (hs : Sim cx c)
    (hke : c.ke = cx.ke) (hl : ∀ z ∈ l, z ∈ tbl) : BrOK p cx tbl e := ⟨c, l, hc, hs, hke, hl⟩

theorem sim_noCx (cx : Cx) (ni nj : Lin) : Sim cx (noCx cx ni nj) ∧ (noCx cx ni nj).ke = cx.ke := by
  have hz : ∀ u, Sim cx (nzCx cx u) ∧ (nzCx cx u).ke = cx.ke := fun u =>
    ⟨sim_trans (sim_push cx "_nz") (sim_of_eq rfl rfl), rfl⟩
  unfold noCx
  split
  · split
    · exact hz _
    · exact ⟨sim_refl _, rfl⟩
  · split
    · split
      · exact hz _
      · exact ⟨sim_refl _, rfl⟩
    · exact ⟨sim_refl _, rfl⟩

set_option hygiene false in
macro "bro" : tactic => `(tactic| (
  subst_vars
  exact ⟨_, _, by assumption, by first | exact sim_refl _ | exact sim_of_eq rfl rfl | exact (sim_noCx _ _ _).1,
    by first | rfl | exact (sim_noCx _ _ _).2, fun z hz => hl z (by simp [hz])⟩))

set_option maxHeartbeats 1000000 in
theorem ifeq_inv {cx : Cx} {l : Tbl} {a b : At} {yes no : Expr}
    (h : checkBinders p cx (.ifeq a b yes no) = .ok l) (hl : ∀ z ∈ l, z ∈ tbl) :
    BrOK p cx tbl yes ∧ BrOK p cx tbl no := by
  simp only [checkBinders] at h
  split at h
  · dst
    exact ⟨by bro, by bro⟩
  · dst
    all_goals (try (split at h <;> dst))
    all_goals (try (simp only [bind_ok_iff] at h; dst))
    all_goals (try (split at h <;> dst))
    all_goals (try (simp only [bind_ok_iff] at h; dst))
    all_goals (try (split at h <;> dst))
    all_goals (try (simp only [bind_ok_iff] at h; dst))
    all_goals (try (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    all_goals exact ⟨by bro, by bro⟩

/-- The common tail: the run-time successor of a two-way branch is one of the two children. -/
theorem st_br2 {σs : List Ty} {env : Env} {cx : Cx} {e1 e2 : Expr} (h1 : BrOK p cx tbl e1) (h2 : BrOK p cx tbl e2)
    (hS : SkC cx σs env) (hK : KT cx tbl) (hk : KindsOK cx.ke σs) (hlen : cx.ke.length ≤ σs.length) (c : Bool) :
    St p tbl σs (if c = true then e1 else e2) env := by
  cases c
  · exact st_of_brOK h2 hS hK hk hlen
  · exact st_of_brOK h1 hS hK hk hlen

theorem st_ifeq {a b : At} {yes no : Expr} (ht : th.term = .ifeq a b yes no)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  obtain ⟨h1, h2⟩ := ifeq_inv hc hl
  simp only [tstep, ht] at hr
  split at hr
  · split at hr
    · rename_i n m _ _
      simp only [List.mem_singleton] at hr; subst hr
      exact st_br2 h1 h2 hS hK hk hlen (n == m)
    · rename_i a1 _ b1 _ _ _
      simp only [List.mem_singleton] at hr; subst hr
      exact st_br2 h1 h2 hS hK hk hlen (a1.label == b1.label)
    · simp at hr
  · simp at hr

/-- `iflt`: the successor is a branch with `x` bound to `a`'s word, at the branch's checker context. -/
theorem st_iflt {a b : At} {x : String} {lt ge : Expr} (ht : th.term = .iflt a b x lt ge)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨ta, hpa, hc⟩ := hc
  split at hc
  · simp at hc
  · rename_i hio
    cases e : intOf ta with
    | none => simp [e] at hio
    | some o =>
    simp only [bind_ok_iff] at hc
    obtain ⟨j, -, hc⟩ := hc
    split at hc
    · simp at hc
    · rename_i v k _
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hc
      obtain ⟨cl, hb1, l1, h1, cg, hb2, l2, h2, rfl⟩ := hc
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hpa
      have hcs : cs ra = cs (close th.σs (.intS (.var 0))) :=
        hca.trans ((cs_close_intOf e).trans (cs_close_intOf (t := .intS (.var 0)) rfl).symm)
      have hsl : Sim cx (ltCx cx x v k) :=
        sim_trans (sim_trans (sim_push cx (x ++ "_d")) (sim_push _ x)) (sim_of_eq rfl rfl)
      have hsg : Sim cx (geCx? cx x j) := by
        cases hn : cx.norm j with
        | none => simp only [geCx?, hn]; exact sim_push cx x
        | some nj =>
          simp only [geCx?, hn]
          exact sim_trans (sim_trans (sim_push cx (x ++ "»e")) (sim_push _ x)) (sim_of_eq rfl rfl)
      have hkeg : (geCx? cx x j).ke = cx.ke := by
        cases hn : cx.norm j <;> simp only [geCx?, hn] <;> rfl
      simp only [tstep, ht] at hr
      split at hr
      · rename_i t w _ y hea heb
        rw [he] at hea
        simp only [Option.some.injEq, Prod.mk.injEq] at hea
        obtain ⟨rfl, rfl⟩ := hea
        split at hr
        · rename_i n m _ _
          simp only [List.mem_singleton] at hr; subst hr
          show St p tbl th.σs (if n < m then lt else ge) ((x, ra, [w]) :: th.env)
          split
          · refine ⟨cl, l1, h1, sub_tbl hl (fun z hz => by simp [hz]), skc_bind (skc_sim hS hsl) hb1 hcs,
              kt_bind (kt_sim hK hsl) hb1 (hl _ (by simp)), ?_, ?_⟩
            · rw [ke_bind hb1]; exact hk
            · rw [ke_bind hb1]; exact hlen
          · refine ⟨cg, l2, h2, sub_tbl hl (fun z hz => by simp [hz]), skc_bind (skc_sim hS hsg) hb2 hcs,
              kt_bind (kt_sim hK hsg) hb2 (hl _ (by simp)), ?_, ?_⟩
            · rw [ke_bind hb2, hkeg]; exact hk
            · rw [ke_bind hb2, hkeg]; exact hlen
        · simp at hr
      · simp at hr

theorem st_cas {acq rel : Bool} {w e v : At} {t : String} {ok fail : Expr} (ht : th.term = .cas acq rel w e v t ok fail)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  obtain ⟨h1, h2⟩ := cas_inv hc hl
  simp only [tstep, ht] at hr
  split at hr
  · split at hr
    · simp only [List.mem_map] at hr
      obtain ⟨_, -, rfl⟩ := hr
      dsimp only [withS]
      split
      · exact st_of_brB h1 hS hK hk hlen
      · exact st_of_brOK h2 hS hK hk hlen
    · simp at hr
  · simp at hr

theorem st_casp {acq rel : Bool} {w e0 e1 v0 v1 : At} {t : String} {ok fail : Expr}
    (ht : th.term = .casp acq rel w e0 e1 v0 v1 t ok fail)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨cx, l, hc, hl, hS, hK, hk, hlen⟩ := hS
  rw [ht] at hc
  obtain ⟨h1, h2⟩ := casp_inv hc hl
  simp only [tstep, ht] at hr
  split at hr
  · split at hr
    · simp only [List.mem_map] at hr
      obtain ⟨_, -, rfl⟩ := hr
      dsimp only [withS]
      split
      · exact st_of_brB h1 hS hK hk hlen
      · exact st_of_brOK h2 hS hK hk hlen
    · simp at hr
  · simp at hr

end RSkel
