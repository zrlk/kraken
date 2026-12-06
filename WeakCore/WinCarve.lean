import WeakCore.TermSound
/-! # WinCarve: (Win) each carve operation keeps its outputs inside its input, and a split's two parts disjoint

Source lines cited below:
Admits TermRun :1510–1512, splitPt :1490; sig CoreTerm :794/:796; `ok` :817.


Our message on handler binding, device registers and rings reads: "The carve operations keep their outputs disjoint, and we will prove that of each operation;
that any two handle values name disjoint ranges is planned as a later theorem." Kraken accepted the global no-overlap
as checker-enforced and put it on their trusted list.
These lemmas are the
per-operation half and nothing more.

Every lemma reads only `ExtName.Admits` (TermRun :1510–1512), the result words of a carve given its argument words. They
are run semantics with no invariant. A window's words are (base, length); the split point of a run-time split is
`splitPt` (:1490).

- `winSplitD` (run-time offset): the head is `[b, b+s)` and the tail is `[b+s, b+A)`, with `s ≤ A`. The two are
  adjacent, hence disjoint, and together they are exactly the input `[b, b+A)`.
- `winSplit` (static offset `o`): the tail's base is `b + o`, so the head `[b, b+o)` and the tail are adjacent. The
  offset is within the window by the split's type, not by a Bool test: `ExtName.sig` (CoreTerm :794–795) types the
  input as `WinD[d, o + r, …] × Int[o]` and the outputs as `WinD[d, o, …] × WinD[d, r, splitAl al o, …]`.
  So the head has length `o` and the tail length `r`, and together they make the input's `o + r`.
- `winReg`: the register's word is the window's base. The typing arm requires `n.ok`, and
  `ExtName.ok` (CoreTerm :817) gives `w/8 ≤ n`. With the input type `WinD[d, n]` (sig :796), the register's bytes lie inside the
  window: `winReg_inside`. There is one output, so no disjointness claim.
- **The quoted fact itself** is `winSplitD_carve` (run-time split, words) and `winSplit_partition` (static split,
  typed: the offset word is the head's length `ev ρ o`, by `VR` on `Int[o]`).

New module. It edits no def.

The three `*_disjoint_cover` / `winReg_within` theorems state the quoted fact
literally and are rooted; the five lemmas above are unrooted helpers.
-/
namespace WinCarve
open CoreLang CoreTerm TermRun

theorem splitPt_le (A o k : Nat) : splitPt A o k ≤ A := by
  unfold splitPt; split <;> omega

/-- **Run-time split.** The four result words are head base `b`, head length `s`, tail base `b + s` and tail
length `A - s`, with `s ≤ A`. So the two parts are adjacent and disjoint, and together they are exactly `[b, b + A)`. -/
theorem winSplitD_carve {d n : Idx} {al : Nat} {wr : Bool} {mw : Wd} {k i : Nat} {b A o : Word} {tr : List Event}
    {rs : List Word} (h : ExtName.Admits (.winSplitD d n al wr mw k) i [b, A, o] tr rs) :
    ∃ s, s ≤ wordNum A ∧
      rs = [cst (.num (wordNum b)), cst (.num s), cst (.num (wordNum b + s)), cst (.num (wordNum A - s))] ∧
      (wordNum b + s) + (wordNum A - s) = wordNum b + wordNum A := by
  refine ⟨splitPt (wordNum A) (wordNum o) k, splitPt_le _ _ _, ?_, ?_⟩
  · simpa [ExtName.Admits] using h   -- the equation lemma of `Admits` at this arm
  · have := splitPt_le (wordNum A) (wordNum o) k; omega

/-- **Static split.** The tail's base word is the head's base plus the static offset `o`, so the head `[b, b+o)`
and the tail (from `b + o`) are adjacent and disjoint. The lengths `o` and `r` (input `o + r`) come from the types
(CoreTerm :794–795). -/
theorem winSplit_carve {d n m : Idx} {al : Nat} {wr : Bool} {mw : Wd} {i : Nat} {b o : Word} {tr : List Event}
    {rs : List Word} (h : ExtName.Admits (.winSplit d n m al wr mw) i [b, o] tr rs) :   -- arity: CoreTerm :749
    rs = [cst (.num (wordNum b)), cst (.num (wordNum b + wordNum o))] := by
  simpa [ExtName.Admits] using h

/-- **Register carve.** The register's word is the window's base word. -/
theorem winReg_carve {d : Idx} {n al : Nat} {wr : Bool} {mw w : Wd} {acc : RegAcc} {i : Nat} {b : Word}
    {tr : List Event} {rs : List Word} (h : ExtName.Admits (.winReg d n al wr mw w acc) i [b] tr rs) :   -- arity: CoreTerm :750
    rs = [cst (.num (wordNum b))] := by
  simpa [ExtName.Admits] using h

open TermSound in
/-- Copy of TermTyped's private `extArg_win2` (TermTyped :751). `winSplit`'s argument `WinD[d,l] × Int[o]` is two words.
The second word is the offset `ev ρ o`. -/
theorem arg_win2 {ρ : Nat → Nat} {η : TEnv} {d l o : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {ws : List Word} (h : VR ρ η (.prod (.opq (.winD d l al wr mw)) (.intS o)) sh ws) (hwc : sh.wc ≠ none) :
    ∃ w1 w2, ws = [w1, w2] ∧ OpqR ρ η (.winD d l al wr mw) [w1] ∧ w2.val = .num (CoreTyping.ev ρ o) := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some k =>
    obtain ⟨-, h1, h2⟩ := h k hra
    obtain ⟨v, hv, -⟩ := OpqR_single h1
    rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, ws⟩⟩⟩ <;> rcases k with _ | _ | k <;>
      (try simp [VR] at hv h2) <;>
      (try exact ⟨w1, w2, rfl, by simpa [VR] using h1, by simpa [VR] using h2⟩)

open TermSound in
/-- **Static split, typed.** Take a well-typed `winSplit` argument: a window `WinD[d, o + r]` at
base `b` and the offset `Int[o]`. Its result words are the head base `b` and the tail base `b + ev ρ o`. The head
`[b, b + ev ρ o)` (type `WinD[d, o]`) and the tail `[b + ev ρ o, b + ev ρ o + ev ρ r)` (type `WinD[d, r]`) are
adjacent, hence disjoint, and together they are exactly the input `[b, b + ev ρ (o + r))`. -/
theorem winSplit_partition {ρ : Nat → Nat} {η : TEnv} {d o r : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {i : Nat} {ws : List Word} {tr : List Event} {rs : List Word}
    (hv : VR ρ η (.prod (.opq (.winD d (.add o r) al wr mw)) (.intS o)) sh ws) (hwc : sh.wc ≠ none)
    (h : ExtName.Admits (.winSplit d o r al wr mw) i ws tr rs) :
    ∃ b, (∃ w1 w2, ws = [w1, w2] ∧ w1.val = .num b) ∧
      rs = [cst (.num b), cst (.num (b + CoreTyping.ev ρ o))] ∧
      (b + CoreTyping.ev ρ o) + CoreTyping.ev ρ r = b + CoreTyping.ev ρ (.add o r) := by
  obtain ⟨w1, w2, rfl, hO, h2⟩ := arg_win2 hv hwc
  obtain ⟨b, hb, -, -⟩ := hO
  have hb' : w1.val = .num b := by simpa using hb   -- `[w1].map (·.val) = [.num b]` → `w1.val = .num b`
  refine ⟨b, ⟨w1, w2, rfl, hb'⟩, ?_, ?_⟩
  · have e1 : wordNum w1 = b := by simp [wordNum, hb']
    have e2 : wordNum w2 = CoreTyping.ev ρ o := by simp [wordNum, h2]
    rw [← e1, ← e2]; simpa [ExtName.Admits] using h
  · simp [CoreTyping.ev]; omega

/-- **Register carve, containment.** For an admissible `winReg` (the typing arm requires `n.ok`), the
register's bytes `[b, b + w/8)` lie inside the window `[b, b + n)` of its input type `WinD[d, n]` (sig :796). -/
theorem winReg_inside {d : Idx} {n al : Nat} {wr : Bool} {mw w : Wd} {acc : RegAcc}
    (hok : (ExtName.winReg d n al wr mw w acc).ok = true) (b : Nat) : b + Wd.bits w / 8 ≤ b + n := by
  simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

/-! ## The quoted fact, literally

Each conclusion names the two output ranges by the result words, then states them **disjoint** (no byte in both) and
**covering** the input window (head starts at its base, tail starts where the head ends, tail ends at its end). The
input window is the TYPED one (`VR` at the extern's argument type), so "the window it splits" is `[b, b + ev ρ a)` /
`[b, b + ev ρ (o.add r))`, not a bare argument word. Ranges are `Nat` (no wrap). Global no-overlap of handle values is
NOT stated here (checker-enforced, Kraken's trusted list). -/

open TermSound in
/-- Copy of TermTyped's private `extArg_win3` (TermTyped :730): `winSplitD`'s argument `(WinD[d,a] × Int[a]) × U64`. -/
theorem arg_win3 {ρ : Nat → Nat} {η : TEnv} {d a : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {ws : List Word} (h : VR ρ η (.prod (.prod (.opq (.winD d a al wr mw)) (.intS a)) (.fix false .w64)) sh ws)
    (hwc : sh.wc ≠ none) :
    ∃ w1 w2 w3, ws = [w1, w2, w3] ∧ OpqR ρ η (.winD d a al wr mw) [w1] ∧ w2.val = .num (CoreTyping.ev ρ a) := by
  obtain ⟨ra, rb, rfl, h⟩ := h
  cases hra : ra.wc with
  | none => simp [Shp.wc, hra] at hwc
  | some k =>
    obtain ⟨-, h1, h3⟩ := h k hra
    obtain ⟨ra1, ra2, rfl, h1⟩ := h1
    cases hr1 : ra1.wc with
    | none => simp [Shp.wc, hr1] at hra
    | some k1 =>
      obtain ⟨-, h11, h12⟩ := h1 k1 hr1
      obtain ⟨v, hv, -⟩ := OpqR_single h11
      rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
        rcases k with _ | _ | _ | _ | k <;> rcases k1 with _ | _ | _ | k1 <;>
        (try simp [VR] at hv h12 h3) <;>
        (try exact ⟨w1, w2, w3, rfl, by simpa [VR] using h11, by simpa [VR] using h12⟩)

open TermSound in
/-- **Run-time split: its two parts are disjoint and together cover the window it splits.** For a
well-typed `winSplitD` argument (window `WinD[d, a]` at base `b`, its length `Int[a]`, an offset word), the four result
words are head base `hb`, head length `hl`, tail base `tb`, tail length `tl`; no byte lies in both `[hb, hb + hl)` and
`[tb, tb + tl)`; and `hb = b`, `hb + hl = tb`, `tb + tl = b + ev ρ a`. -/
theorem winSplitD_disjoint_cover {ρ : Nat → Nat} {η : TEnv} {d a : Idx} {al : Nat} {wr : Bool} {mw : Wd} {k : Nat}
    {sh : Shp} {i : Nat} {ws : List Word} {tr : List Event} {rs : List Word}
    (hv : VR ρ η (.prod (.prod (.opq (.winD d a al wr mw)) (.intS a)) (.fix false .w64)) sh ws) (hwc : sh.wc ≠ none)
    (h : ExtName.Admits (.winSplitD d a al wr mw k) i ws tr rs) :
    ∃ b hb hl tb tl, (∃ w1 w2 w3, ws = [w1, w2, w3] ∧ w1.val = .num b) ∧
      rs = [cst (.num hb), cst (.num hl), cst (.num tb), cst (.num tl)] ∧
      (∀ x, ¬ (hb ≤ x ∧ x < hb + hl ∧ tb ≤ x ∧ x < tb + tl)) ∧
      hb = b ∧ hb + hl = tb ∧ tb + tl = b + CoreTyping.ev ρ a := by
  obtain ⟨w1, w2, w3, rfl, hO, h2⟩ := arg_win3 hv hwc
  obtain ⟨b, hb, -, -⟩ := hO
  have hb' : w1.val = .num b := by simpa using hb   -- as in winSplit_partition
  have e1 : wordNum w1 = b := by simp [wordNum, hb']
  have e2 : wordNum w2 = CoreTyping.ev ρ a := by simp [wordNum, h2]
  have hs := splitPt_le (CoreTyping.ev ρ a) (wordNum w3) k
  refine ⟨b, b, splitPt (CoreTyping.ev ρ a) (wordNum w3) k, b + splitPt (CoreTyping.ev ρ a) (wordNum w3) k,
    CoreTyping.ev ρ a - splitPt (CoreTyping.ev ρ a) (wordNum w3) k, ⟨w1, w2, w3, rfl, hb'⟩, ?_, ?_, rfl, rfl, ?_⟩
  · rw [← e1, ← e2]; simpa [ExtName.Admits] using h   -- the Admits arm at [b, A, o]
  · intro x hx; omega
  · omega

open TermSound in
/-- **Static split: its two parts are disjoint and together cover the window it splits.** The
extern's signature types the head `WinD[d, o]` and the tail `WinD[d, r]` (first conjunct, by `rfl`); for a well-typed
argument (window `WinD[d, o + r]` at base `b`, offset `Int[o]`) the result words are the head base `hb` and the tail
base `tb`; no byte lies in both `[hb, hb + ev ρ o)` and `[tb, tb + ev ρ r)`; and `hb = b`, `hb + ev ρ o = tb`,
`tb + ev ρ r = b + ev ρ (o.add r)`. -/
theorem winSplit_disjoint_cover {ρ : Nat → Nat} {η : TEnv} {d o r : Idx} {al : Nat} {wr : Bool} {mw : Wd} {sh : Shp}
    {i : Nat} {ws : List Word} {tr : List Event} {rs : List Word}
    (hv : VR ρ η (.prod (.opq (.winD d (.add o r) al wr mw)) (.intS o)) sh ws) (hwc : sh.wc ≠ none)
    (h : ExtName.Admits (.winSplit d o r al wr mw) i ws tr rs) :
    ExtName.sig (.winSplit d o r al wr mw) = (.prod (.opq (.winD d (.add o r) al wr mw)) (.intS o),
      .prod (.opq (.winD d o al wr mw)) (.opq (.winD d r (splitAl al o) wr mw))) ∧
    ∃ b hb tb, (∃ w1 w2, ws = [w1, w2] ∧ w1.val = .num b) ∧ rs = [cst (.num hb), cst (.num tb)] ∧
      (∀ x, ¬ (hb ≤ x ∧ x < hb + CoreTyping.ev ρ o ∧ tb ≤ x ∧ x < tb + CoreTyping.ev ρ r)) ∧
      hb = b ∧ hb + CoreTyping.ev ρ o = tb ∧ tb + CoreTyping.ev ρ r = b + CoreTyping.ev ρ (.add o r) := by
  refine ⟨rfl, ?_⟩   -- `ExtName.sig` reduces by `rfl` at this arm
  obtain ⟨b, hw, hrs, -⟩ := winSplit_partition hv hwc h
  refine ⟨b, b, b + CoreTyping.ev ρ o, hw, hrs, ?_, rfl, rfl, ?_⟩
  · intro x hx; omega
  · show _ = b + (CoreTyping.ev ρ o + CoreTyping.ev ρ r); omega   -- `ev ρ (.add o r)` unfolds to the sum (CoreTyping :65)

open TermSound in
/-- **Register carve: the register lies within its window.** For a well-typed `winReg` argument (window
`WinD[d, n]` at base `b`) and an admissible `winReg` (`ok`), the result word is a register `r` with `r = b`,
`r + w/8 ≤ b + n`, every one of its `w/8` bytes is a byte of device `d` (the board's map), and `r` is aligned for `w`
(`RegAl`). -/
theorem winReg_within {ρ : Nat → Nat} {η : TEnv} {d : Idx} {n al : Nat} {wr : Bool} {mw w : Wd} {acc : RegAcc}
    {sh : Shp} {i : Nat} {ws : List Word} {tr : List Event} {rs : List Word}
    (hv : VR ρ η (.opq (.winD d (.lit n) al wr mw)) sh ws)
    (hok : (ExtName.winReg d n al wr mw w acc).ok = true)
    (h : ExtName.Admits (.winReg d n al wr mw w acc) i ws tr rs) :
    ∃ b r, (∃ w1, ws = [w1] ∧ w1.val = .num b) ∧ rs = [cst (.num r)] ∧ r = b ∧ r + Wd.bits w / 8 ≤ b + n ∧
      (∀ j < Wd.bits w / 8, η.devOf (r + j) = some (CoreTyping.ev ρ d)) ∧ RegAl η w r := by
  obtain ⟨b, hb, hdev, hal⟩ : OpqR ρ η (.winD d (.lit n) al wr mw) ws := hv   -- VR at `.opq` is OpqR (TermSound :1729)
  simp only [ExtName.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok   -- shape of `ok` :817
  obtain ⟨h1, h2, h3, h4, -⟩ := hok
  rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;> simp at hb   --
  have e1 : wordNum w1 = b := by simp [wordNum, hb]
  refine ⟨b, b, ⟨w1, rfl, hb⟩, ?_, rfl, by omega, fun j hj => hdev j (by simp [CoreTyping.ev]; omega), ?_⟩
  · rw [← e1]; simpa [ExtName.Admits] using h
  · exact RegAl_of_win (by simpa [CoreTyping.ev] using hal) (by omega) h4 h3   -- `ev ρ (.lit n) = n` in WinAl

#print axioms winSplit_partition
#print axioms winReg_inside
#print axioms winSplitD_carve
#print axioms winSplit_carve
#print axioms winReg_carve
#print axioms winSplitD_disjoint_cover
#print axioms winSplit_disjoint_cover
#print axioms winReg_within

end WinCarve
