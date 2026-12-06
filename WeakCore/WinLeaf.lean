import WeakCore.WinAlign
/-! # WinLeaf — (Win) what a start leaf is: its handle relation, its shape in the type, its words


This is a new module next to WinAlign. It edits no existing def and adds 0 printed texts.

It is the one lemma that both the window-start witness (`hA`, `hR` in WinStartBoard) and the per-byte ownership form need.

Basis:
- `LeafOf` (WinAlign :32–51). Its `.tex`/`.mu` arms descend at `η.push0 s`. `push0 = ins 0 s = insR` (TermSound :807–810)
  changes only rels/urels/rrs/urrs/wit. So devOf/devLo/nDev/wal are unchanged, and `OpqR_env` (TermSound :1668) transports
  `OpqR` back to the original `η`, as `VRR_walSet` (WinAlign :56) already does.
- The proof skeleton is `VRR_walSet`'s case split, which builds today.
- The conclusion is stated at the original `η`. An `∃ η'` is not needed, because `OpqR_env`
  closes the gap.
-/
namespace WinLeaf
open CoreLang CoreTerm TermRun TermSound TermStartD WinAlign

/-- The handle shapes a type holds, modulo indices (`mapI (fun _ => .lit 0)`), in the positions `LeafOf` can reach. -/
def opqsOf : Ty → List Opq
  | .opq o => [o.mapI (fun _ => .lit 0)]
  | .refine t _ | .iex t | .tex _ t | .mu t | .iall t => opqsOf t
  | .prod a b | .sum a b => opqsOf a ++ opqsOf b
  | _ => []

/-- No sum on the paths `LeafOf` follows. Below a sum, leaf words come from a decoded payload, not from a sub-list. -/
def sumFree : Ty → Bool
  | .sum _ _ => false
  | .refine t _ | .iex t | .tex _ t | .mu t | .iall t => sumFree t
  | .prod a b => sumFree a && sumFree b
  | _ => true

/-- **A leaf's handle relation and shape.** An opaque leaf of a value satisfies the handle relation at the value's own
environment, and its shape occurs in the type. -/
theorem leafOf_opqR (t : Ty) : ∀ (ρ : Nat → Nat) (η : TEnv) (rt : Shp) (ws : List Word) (R : Res)
    (ρ' : Nat → Nat) (o : Opq) (ws' : List Word) (f : Bool),
    LeafOf ρ η t rt ws R ρ' o ws' f → VRR ρ η t rt ws R →
    OpqR ρ' η o ws' ∧ o.mapI (fun _ => .lit 0) ∈ opqsOf t := by
  induction t <;> intro ρ η rt ws R ρ' o ws' f hl h <;> simp only [LeafOf] at hl   -- closes the `False` arms
  case opq o0 =>
    obtain ⟨rfl, rfl, rfl, -⟩ := hl
    simp only [VRR, VR] at h
    exact ⟨h.1, by simp [opqsOf]⟩
  case refine t ψ ih =>
    simp only [VRR] at h
    exact ih ρ η rt ws R ρ' o ws' f hl h.1
  case iex b ih =>
    obtain ⟨n, rb, w, -, h1, hl⟩ := hl
    exact ih (vcons w ρ) η rb ws R ρ' o ws' f hl h1
  case prod a b iha ihb =>
    obtain ⟨ra, rb, Ra, Rb, n, -, -, -, -, ha, hb, hl | ⟨-, -, hl⟩ | hl⟩ := hl
    · obtain ⟨h1, h2⟩ := iha ρ η ra _ Ra ρ' o ws' f hl ha
      exact ⟨h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := iha ρ η ra _ Ra ρ' o ws' false hl ha
      exact ⟨h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := ihb ρ η rb _ Rb ρ' o ws' f hl hb
      exact ⟨h1, List.mem_append_right _ h2⟩
  case sum a b iha ihb =>
    obtain ⟨n, Ra, Rb, j, p, -, -, ⟨-, q, -, hv, hl⟩ | ⟨-, q, -, hv, hl⟩⟩ := hl
    · obtain ⟨h1, h2⟩ := iha ρ η _ q R ρ' o ws' f hl hv
      exact ⟨h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := ihb ρ η _ q R ρ' o ws' f hl hv
      exact ⟨h1, List.mem_append_right _ h2⟩
  case tex κ b ih =>
    obtain ⟨n, rb, s, -, -, -, h1, hl⟩ := hl
    obtain ⟨h2, h3⟩ := ih ρ (η.push0 s) rb ws R ρ' o ws' f hl h1
    exact ⟨(OpqR_env rfl rfl rfl o ws').1 h2, h3⟩
  case mu b ih =>
    simp only [VRR] at h
    obtain ⟨h2, h3⟩ := ih ρ _ rt ws R ρ' o ws' f hl h
    exact ⟨(OpqR_env rfl rfl rfl o ws').1 h2, h3⟩
  case iall b ih =>
    obtain ⟨n, hl⟩ := hl
    simp only [VRR] at h
    exact ih (vcons n ρ) η rt ws R ρ' o ws' f hl (h n)

/-- **A leaf's words are a contiguous part of the value's words**, on sum-free types. -/
theorem leafOf_infix (t : Ty) : ∀ (ρ : Nat → Nat) (η : TEnv) (rt : Shp) (ws : List Word) (R : Res)
    (ρ' : Nat → Nat) (o : Opq) (ws' : List Word) (f : Bool),
    sumFree t = true → LeafOf ρ η t rt ws R ρ' o ws' f → ws' <:+: ws := by
  induction t <;> intro ρ η rt ws R ρ' o ws' f hs hl <;> simp only [LeafOf] at hl
  case opq o0 => obtain ⟨-, -, rfl, -⟩ := hl; exact List.infix_refl _
  case refine t ψ ih => exact ih ρ η rt ws R ρ' o ws' f hs hl
  case iex b ih => obtain ⟨n, rb, w, -, -, hl⟩ := hl; exact ih _ η rb ws R ρ' o ws' f hs hl
  case prod a b iha ihb =>
    simp only [sumFree, Bool.and_eq_true] at hs
    obtain ⟨ra, rb, Ra, Rb, n, -, -, -, -, -, -, hl | ⟨-, -, hl⟩ | hl⟩ := hl
    · exact (iha _ _ _ _ _ _ _ _ _ hs.1 hl).trans (List.take_prefix n ws).isInfix   --
    · exact (iha _ _ _ _ _ _ _ _ _ hs.1 hl).trans (List.take_prefix n ws).isInfix
    · exact (ihb _ _ _ _ _ _ _ _ _ hs.2 hl).trans (List.drop_suffix n ws).isInfix
  case sum => simp [sumFree] at hs
  case tex κ b ih => obtain ⟨n, rb, s, -, -, -, -, hl⟩ := hl; exact ih _ _ rb ws R ρ' o ws' f hs hl
  case mu b ih => exact ih _ _ rt ws R ρ' o ws' f hs hl
  case iall b ih => obtain ⟨n, hl⟩ := hl; exact ih _ η rt ws R ρ' o ws' f hs hl

/-! ## At a start -/

/-- The start value is a value (from `BoardArgOK`'s second clause; `η0` unfolds to that clause's environment). -/
theorem startLeaf {p : Prog} {b : Board} (hv : ∀ i, VRR (fun _ => 0) (η0 p b i) b.argTy (shp b.argTy) b.args .zero)
    {i : Nat} {ρ : Nat → Nat} {o : Opq} {ws : List Word} {f : Bool} (hl : StartLeafAt p b i ρ o ws f) :
    OpqR ρ (η0 p b i) o ws ∧ o.mapI (fun _ => .lit 0) ∈ opqsOf b.argTy ∧ (sumFree b.argTy = true → ws <:+: b.args) :=
  ⟨(leafOf_opqR _ _ _ _ _ _ _ _ _ _ hl (hv i)).1, (leafOf_opqR _ _ _ _ _ _ _ _ _ _ hl (hv i)).2,
    fun hs => leafOf_infix _ _ _ _ _ _ _ _ _ _ hs hl⟩

/-- **A start window lies in one device**: every byte of a start window is a
register that the board assigns to one device label. -/
theorem startWin_dev {p : Prog} {b : Board}
    (hv : ∀ i, VRR (fun _ => 0) (η0 p b i) b.argTy (shp b.argTy) b.args .zero)
    {b0 len al : Nat} {mw : Wd} {f : Bool} (hw : StartWin p b b0 len al mw f) :
    ∃ v, ∀ k < len, b.devOf (b0 + k) = some v := by
  obtain ⟨i, ρ, d, l, wr, ws, hl, hb0, rfl⟩ := hw
  rcases hl with hl | hl
  all_goals
    obtain ⟨hO, -, -⟩ := startLeaf hv hl
    simp only [OpqR] at hO
    obtain ⟨b1, hb1, hd, -⟩ := hO
    rw [hb0] at hb1
    simp only [List.cons.injEq, WeakMem.Val.num.injEq, and_true] at hb1   --
    subst hb1
    exact ⟨CoreTyping.ev ρ d, hd⟩   -- `(η0 p b i).devOf` unfolds to `b.devOf` (Cut/Eg0 field projections, rfl)

/-- `hv` from either start's facts (`BoardArgOK`'s second clause is literally `∀ i, VRR … (η0 p b i) …`). -/
theorem hv_of_arg {p : Prog} {b : Board} (h : BoardArgOK p b) :
    ∀ i, VRR (fun _ => 0) (η0 p b i) b.argTy (shp b.argTy) b.args .zero := h.2.1

end WinLeaf

/-! ## Appendix — how the start conditions `hR`/`hA` close with it (a sketch; not part of this module)

```lean
def winOrDev : Opq → Bool | .winD .. | .dev _ => true | _ => false
def alOK : Opq → Bool | .winD _ _ al _ _ => al == 3 || al == 12 | _ => true
theorem shapes : ∀ x ∈ WinLeaf.opqsOf A_W, winOrDev x = true ∧ alOK x = true := by decide
theorem hv : ∀ i, VRR (fun _ => 0) (η0 winProg winBoard i) A_W (shp A_W) args .zero := WinLeaf.hv_of_arg z_arg

theorem hR : StartRegOut winProg winBoard := by
  intro r ⟨i, ρ, o, ws, f, hl, hreg⟩ m _
  have hm := (WinLeaf.startLeaf hv hl).2.1
  rcases hreg with ⟨d, w, acc, rfl | rfl, -⟩ | ⟨d, n, w, acc, st, tk, -, -, rfl, -⟩ <;>
    exact absurd (shapes _ hm).1 (by simp [winOrDev, Opq.mapI])

theorem hA : StartWinAl winProg winBoard := by
  intro b0 len al mw f ⟨i, ρ, d, l, wr, ws, hl, hb0, hlen⟩
  rcases hl with hl | hl
  · obtain ⟨hO, hm, hI⟩ := WinLeaf.startLeaf hv hl
    -- (1) al ∈ {3, 12}: from (shapes _ hm).2.
    -- (2) b0 ∈ {0, 16, 4096}: ws = [w] (from hb0), [w] <:+: args (hI (by decide)), so w ∈ args, and simp on args.
    --     The device word is `.loc`, so it is excluded by hb0.
    -- (3) b0 = 0 or 4096: right disjunct, 2^al ∣ b0 by decide over al ∈ {3, 12}.
    --     b0 = 16: OpqR gives devOf (16 + k) = some _ for k < len. devOf 16 = none (decide), so len = 0: left disjunct.
    sorry
  · exact absurd (shapes _ (WinLeaf.startLeaf hv hl).2.1).1 (by simp [winOrDev, Opq.mapI])   -- no swin in pkgTy
```
LeafOf pins ws' to the leaf's own words, so in fact b0 ∈ {0, 4096}. Going through infix alone also admits 16, and
case (3) handles it, so the sketch does not depend on that finer fact. Estimated size [G]: module ≈110 lines (above); hR ≈10; hA ≈40–70.
-/
