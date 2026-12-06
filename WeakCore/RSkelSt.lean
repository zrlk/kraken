import WeakCore.RSkelOp

/-!
# RSkelSt — the static segment state `St` and the binder-introducing `Expr` steps

`St p tbl σs e env`: some checker context accepts `e` with binders in `tbl`, agrees with `env` (`SkC`), has the
table's code kinds (`KT`) and well-kinded type arguments (`KindsOK`).
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-- The static state of a segment. -/
def St (p : Prog) (tbl : Tbl) (σs : List Ty) (e : Expr) (env : Env) : Prop :=
  ∃ cx l, checkBinders p cx e = .ok l ∧ (∀ z ∈ l, z ∈ tbl) ∧ SkC cx σs env ∧ KT cx tbl ∧
    KindsOK cx.ke σs ∧ cx.ke.length ≤ σs.length

theorem skc_bind {cx c : Cx} {σs : List Ty} {env : Env} {y : String} {T rt : Ty} {ws : List Word}
    (hS : SkC cx σs env) (hb : cx.bind y T = .ok c) (hcs : cs rt = cs (close σs T)) :
    SkC c σs ((y, rt, ws) :: env) :=
  skc_opRes (opRes_bind (sim_refl _) hb hcs) hS

theorem kt_bind {cx c : Cx} {tbl : Tbl} {y : String} {T : Ty} (hK : KT cx tbl) (hb : cx.bind y T = .ok c)
    (hm : (y, T) ∈ tbl) : KT c tbl := by
  obtain ⟨rfl, -, -⟩ := bind_inv hb
  intro z U b hz
  rcases List.mem_cons.1 hz with he | hz
  · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨U, hm, rfl⟩
  · exact hK z U b hz

theorem ke_bind {cx c : Cx} {y : String} {T : Ty} (hb : cx.bind y T = .ok c) : c.ke = cx.ke := by
  rw [(bind_inv hb).1]

theorem skc_pushT {cx : Cx} {σs : List Ty} {env : Env} (hS : SkC cx σs env) (κ : Kind) :
    SkC (cx.pushT κ) (.unit :: σs) env := by
  have e : ∀ T : Ty, close (.unit :: σs) (T.shiftT 0) = close σs T := fun T => substTs_cons_shiftT .unit σs T 0 0
  refine ⟨fun y T b hm => ?_, fun tn hm => ?_⟩
  · simp only [Cx.pushT, List.mem_map] at hm
    obtain ⟨⟨y', u, b'⟩, h0, he⟩ := hm
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rt, ws, h1, h2⟩ := hS.vars _ u b' h0
    exact ⟨rt, ws, h1, by rw [e]; exact h2⟩
  · simp only [Cx.pushT, List.mem_map] at hm
    obtain ⟨tn0, h0, rfl⟩ := hm
    rcases hS.torn tn0 h0 with ⟨rt, ws, h1, h2⟩ | ⟨P, hP⟩
    · exact .inl ⟨rt, ws, h1, by simp only [e]; exact h2⟩
    · exact .inr ⟨P, by simp only [e]; exact hP⟩

theorem kt_pushT {cx : Cx} {tbl : Tbl} (hK : KT cx tbl) (κ : Kind) : KT (cx.pushT κ) tbl := by
  intro y T b hm
  simp only [Cx.pushT, List.mem_map] at hm
  obtain ⟨⟨y', u, b'⟩, h0, he⟩ := hm
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨U, hU, e⟩ := hK _ u b' h0
  exact ⟨U, hU, (codeK_shiftT u 0).trans e⟩

/-- The run-time binding of an unpacked type existential (its variable `Unit`) has the erasure of the static body
closed at `Unit :: σs`. -/
theorem cs_unpackT {σs : List Ty} {b b0 : Ty} (h : cs b = cs (substTs σs 1 0 b0)) :
    cs (Ty.substT 0 .unit b) = cs (close (.unit :: σs) b0) := by
  have e1 : Ty.substT 0 .unit b = substTs [.unit] 0 0 b := KindSound.substT_eq .unit b 0 0
  have e2 : close (.unit :: σs) b0 = substTs [.unit] 0 0 (substTs σs 1 0 b0) := by
    rw [← KindSound.substT_eq .unit _ 0 0]; exact (substT_substTs_unit σs b0 0 0).symm
  rw [e1, e2, cs_substTs, cs_substTs, h]

end RSkel
