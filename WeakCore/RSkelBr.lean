import WeakCore.RSkelChild

/-!
# RSkelBr — branch forms (`cas`, `casp`, `ifeq`, `ifnull`, `case`, `region`, `openPub`): the checker's child contexts
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-- A child checked in a `Sim` frame of `cx`, with no new binding. -/
def BrOK (p : Prog) (cx : Cx) (tbl : Tbl) (e : Expr) : Prop :=
  ∃ c l, checkBinders p c e = .ok l ∧ Sim cx c ∧ c.ke = cx.ke ∧ ∀ z ∈ l, z ∈ tbl

/-- A child checked after binding `t` (in a `Sim` frame of `cx`) at a type whose erasure is `Unit`. -/
def BrB (p : Prog) (cx : Cx) (tbl : Tbl) (t : String) (e : Expr) : Prop :=
  ∃ c0 T c1 c2 l, Sim cx c0 ∧ c0.ke = cx.ke ∧ c0.bind t T = .ok c1 ∧ c2.vars = c1.vars ∧ c2.torn = c1.torn ∧
    c2.ke = c1.ke ∧ checkBinders p c2 e = .ok l ∧ (∀ z ∈ l, z ∈ tbl) ∧ (t, T) ∈ tbl ∧ ∀ σs, cs (close σs T) = .unit

theorem st_of_brOK {p : Prog} {cx : Cx} {tbl : Tbl} {σs : List Ty} {env : Env} {e : Expr} (h : BrOK p cx tbl e)
    (hS : SkC cx σs env) (hK : KT cx tbl) (hk : KindsOK cx.ke σs) (hlen : cx.ke.length ≤ σs.length) :
    St p tbl σs e env := by
  obtain ⟨c, l, hc, hs, hke, hl⟩ := h
  exact ⟨c, l, hc, hl, skc_sim hS hs, kt_sim hK hs, hke ▸ hk, hke ▸ hlen⟩

theorem st_of_brB {p : Prog} {cx : Cx} {tbl : Tbl} {σs : List Ty} {env : Env} {t : String} {e : Expr}
    (h : BrB p cx tbl t e) (hS : SkC cx σs env) (hK : KT cx tbl) (hk : KindsOK cx.ke σs)
    (hlen : cx.ke.length ≤ σs.length) : St p tbl σs e ((t, .unit, []) :: env) := by
  obtain ⟨c0, T, c1, c2, l, hs, hke, hb, hv, htn, hke2, hc, hl, hT, hu⟩ := h
  have hS1 := skc_bind (ws := []) (skc_sim hS hs) hb (rt := .unit) (hu σs).symm
  have hK1 := kt_bind (kt_sim hK hs) hb hT
  refine ⟨c2, l, hc, hl, skc_sim hS1 (sim_of_eq hv htn), kt_sim hK1 (sim_of_eq hv htn), ?_, ?_⟩
  · rw [hke2, ke_bind hb, hke]; exact hk
  · rw [hke2, ke_bind hb, hke]; exact hlen

theorem lendCx_inv {cx c' : Cx} {acq rel : Bool} {r : Idx} {mo : Option Int} {t : String}
    (h : lendCx cx acq rel r mo t = .ok c') :
    ∃ c0 T, Sim cx c0 ∧ c0.ke = cx.ke ∧ c0.bind t T = .ok c' ∧ ∀ σs, cs (close σs T) = .unit := by
  unfold lendCx at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · split at h
    · exact ⟨cx, _, sim_refl _, rfl, h, fun _ => rfl⟩
    · split at h
      · split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · exact ⟨cx, _, sim_refl _, rfl, h, fun _ => rfl⟩
      · split at h
        · split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp only [bind_ok_iff] at h
              obtain ⟨⟨t1, c1⟩, hu, hb⟩ := h
              exact ⟨c1, _, sim_use hu, (use_inv hu).2.2, hb, fun _ => rfl⟩
        · simp [throw, throwThe, MonadExceptOf.throw] at h

end RSkel

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : M α} {x : α} (h : (if c then a else b) = .ok x) :
    a = .ok x ∨ b = .ok x := by
  by_cases hc : c
  · exact .inl (by rw [if_pos hc] at h; exact h)
  · exact .inr (by rw [if_neg hc] at h; exact h)

set_option hygiene false in
/-- Peel the checker's `do` block in `h` down to its continuations (side conditions are dropped; a `throw`
continuation is refuted). -/
macro "dst" : tactic => `(tactic| repeat (first
  | (obtain ⟨_, hmid, h⟩ := h; try simp only [throw_ok_iff, pure, Except.pure, Except.ok.injEq] at hmid)
  | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  | split at h
  | (revert h; split <;> intro h)
  | (simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h)))

theorem mem_l {l : Tbl} {tbl : Tbl} (hl : ∀ z ∈ l, z ∈ tbl) {z : String × Ty} (h : z ∈ l) : z ∈ tbl := hl z h

theorem bindersOf_bind {c0 c1 : Cx} {t : String} {T : Ty} (hb : c0.bind t T = .ok c1) : bindersOf c1 t = [(t, T)] := by
  rw [(bind_inv hb).1]; simp [bindersOf]

theorem ite_vars {c : Cx} (b : Bool) (r : Idx) :
    (if b = true then { c with unsealed := r :: c.unsealed } else c).vars = c.vars ∧
    (if b = true then { c with unsealed := r :: c.unsealed } else c).torn = c.torn ∧
    (if b = true then { c with unsealed := r :: c.unsealed } else c).ke = c.ke := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩


theorem brB_take {p : Prog} {cx c1 : Cx} {tbl l : Tbl} {t : String} {T : Ty} {b : Bool} {r : Idx} {ok : Expr}
    (hb : cx.bind t T = .ok c1)
    (hc : checkBinders p (if b = true then { c1 with unsealed := r :: c1.unsealed } else c1) ok = .ok l)
    (hl : ∀ z ∈ l, z ∈ tbl) (hT : (t, T) ∈ tbl) (hu : ∀ σs, cs (close σs T) = .unit) : BrB p cx tbl t ok :=
  ⟨cx, T, c1, (if b = true then { c1 with unsealed := r :: c1.unsealed } else c1), l, sim_refl _, rfl, hb, (ite_vars b r).1, (ite_vars b r).2.1, (ite_vars b r).2.2, hc, hl, hT, hu⟩

theorem brB_uns {p : Prog} {cx c1 : Cx} {tbl l : Tbl} {t : String} {T : Ty} {r : Idx} {ok : Expr}
    (hb : cx.bind t T = .ok c1) (hc : checkBinders p { c1 with unsealed := r :: c1.unsealed } ok = .ok l)
    (hl : ∀ z ∈ l, z ∈ tbl) (hT : (t, T) ∈ tbl) (hu : ∀ σs, cs (close σs T) = .unit) : BrB p cx tbl t ok :=
  ⟨cx, T, c1, { c1 with unsealed := r :: c1.unsealed }, l, sim_refl _, rfl, hb, rfl, rfl, rfl, hc, hl, hT, hu⟩

set_option hygiene false in
/-- Close a `cas`/`casp` leaf: success binds `t` (after `use`, plainly, or through `lendCx`), failure in a frame. -/
macro "brc" : tactic => `(tactic| (subst_vars; first
  | exact ⟨⟨_, _, _, _, _, sim_use ‹cx.use _ = _›, (use_inv ‹cx.use _ = _›).2.2, ‹_›, rfl, rfl, rfl,
        ‹checkBinders p _ ok = _›, fun z hz => hl z (by simp [hz]), hl _ (by simp), fun _ => rfl⟩,
      ⟨_, _, ‹checkBinders p _ fail = _›, sim_use ‹cx.use _ = _›, (use_inv ‹cx.use _ = _›).2.2,
        fun z hz => hl z (by simp [hz])⟩⟩
  | exact ⟨⟨cx, _, _, _, _, sim_refl _, rfl, ‹cx.bind t _ = _›, rfl, rfl, rfl, ‹checkBinders p _ ok = _›,
        fun z hz => hl z (by simp [hz]), hl _ (by simp), fun _ => rfl⟩,
      ⟨cx, _, ‹checkBinders p cx fail = _›, sim_refl _, rfl, fun z hz => hl z (by simp [hz])⟩⟩
  | exact ⟨⟨cx, _, _, _, _, sim_refl _, rfl, ‹cx.bind t _ = _›, (ite_vars _ _).1, (ite_vars _ _).2.1,
        (ite_vars _ _).2.2, ‹checkBinders p _ ok = _›, fun z hz => hl z (by simp [hz]), hl _ (by simp), fun _ => rfl⟩,
      ⟨cx, _, ‹checkBinders p cx fail = _›, sim_refl _, rfl, fun z hz => hl z (by simp [hz])⟩⟩
  | exact ⟨brB_uns ‹cx.bind t _ = _› ‹checkBinders p _ ok = _› (fun z hz => hl z (by simp [hz])) (hl _ (by simp))
        (fun _ => rfl), ⟨cx, _, ‹checkBinders p cx fail = _›, sim_refl _, rfl, fun z hz => hl z (by simp [hz])⟩⟩
  | exact ⟨brB_take ‹cx.bind t _ = _› ‹checkBinders p _ ok = _› (fun z hz => hl z (by simp [hz])) (hl _ (by simp))
        (fun _ => rfl), ⟨cx, _, ‹checkBinders p cx fail = _›, sim_refl _, rfl, fun z hz => hl z (by simp [hz])⟩⟩
  | (obtain ⟨c0, T, hs, hke, hb, hu⟩ := lendCx_inv ‹lendCx _ _ _ _ _ _ = _›
     exact ⟨⟨c0, T, _, _, _, hs, hke, hb, rfl, rfl, rfl, ‹checkBinders p _ ok = _›,
        fun z hz => hl z (by simp [hz]), hl _ (by simp [bindersOf_bind hb]), hu⟩,
      ⟨cx, _, ‹checkBinders p cx fail = _›, sim_refl _, rfl, fun z hz => hl z (by simp [hz])⟩⟩)))

set_option maxHeartbeats 1000000 in
theorem cas_inv {p : Prog} {cx : Cx} {tbl l : Tbl} {acq rel : Bool} {w e v : At} {t : String} {ok fail : Expr}
    (h : checkBinders p cx (.cas acq rel w e v t ok fail) = .ok l) (hl : ∀ z ∈ l, z ∈ tbl) :
    BrB p cx tbl t ok ∧ BrOK p cx tbl fail := by
  simp only [checkBinders, bind_ok_iff] at h
  obtain ⟨tw, -, h⟩ := h
  split at h
  · dst
    all_goals brc
  · rename_i r P _
    cases hep : P.epoch <;> simp only [hep, ite_true, ite_false, Bool.false_eq_true] at h
    · cases hg : P.ghost <;> simp only [hg, ite_true, ite_false, Bool.false_eq_true] at h
      · dst
        all_goals (try (split at h <;> dst))
        all_goals (try (split at h <;> dst))
        all_goals (try (split at h <;> dst))
        all_goals (try (simp only [bind_ok_iff] at h; dst))
        all_goals brc
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · dst
      all_goals brc

set_option maxHeartbeats 1000000 in
theorem casp_inv {p : Prog} {cx : Cx} {tbl l : Tbl} {acq rel : Bool} {w e0 e1 v0 v1 : At} {t : String}
    {ok fail : Expr} (h : checkBinders p cx (.casp acq rel w e0 e1 v0 v1 t ok fail) = .ok l) (hl : ∀ z ∈ l, z ∈ tbl) :
    BrB p cx tbl t ok ∧ BrOK p cx tbl fail := by
  simp only [checkBinders, bind_ok_iff] at h
  obtain ⟨tw, -, h⟩ := h
  dst
  all_goals (try (split at h <;> dst))
  all_goals (try (simp only [bind_ok_iff] at h; dst))
  all_goals (try (split at h <;> dst))
  all_goals (try (simp only [bind_ok_iff] at h; dst))
  all_goals (try (split at h <;> dst))
  all_goals (try (simp only [bind_ok_iff] at h; dst))
  all_goals (try (split at h <;> dst))
  all_goals (try (simp only [bind_ok_iff] at h; dst))
  all_goals (try (split at h <;> dst))
  all_goals (try (simp only [bind_ok_iff] at h; dst))
  all_goals brc

end RSkel
