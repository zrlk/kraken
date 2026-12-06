import WeakCore.WinOwn52
/-! # WinComplete: (Win) the completion items that need no run invariant

The ownership of indexed register accesses at a window start is `WinTokensP.mmioD_own_deviceP`.


New module. It edits no def and prints in 0 texts: the window-read bound is proved, not rooted.

- `StartWinLt` + `winRead_ltP'` / `winReadS_ltP'`. The second sentence of T-W3 ("for each window, base plus
  length is less than 2^64") is stated as a start Prop. It replaces the withdrawn-kind checked condition
  `WinWords.StartDevLtB` (our message on your reply about windows).
  - The bound is per read: every byte a passing read touches is below 2^64.
  - The all-values `winWordsLt` form is not re-proved and not offered.
  - Proved, not rooted.
- The 57-word guard: the generated package of one PCI function is 57 words (our message on your reply about windows). It is counted
  with `wc`, the word count that `Lay` reads.
-/
namespace WinComplete
open CoreLang CoreTerm CoreTyping TermRun TermSound TermMem TermStep TermCut TermSys TermMain TermExtStep
  TermStartD TermStartDI TermStartP DevOwn WinAlign WinOwn52
open WeakMem (Arch)

/-! ## The per-read bound on the second sentence of T-W3 -/

/-- **Start condition (T-W3, second sentence)**: every start window ends below `2^64`. A premise on the start
argument that the runtime vouches for under T-W3 (our message on your reply about windows; final per our message on empty windows). Nothing evaluates it at boot. -/
def StartWinLt (p : Prog) (b : Board) : Prop :=
  ∀ b0 len al mw f, StartWin p b b0 len al mw f → b0 + len < 2 ^ 64

theorem bytes_pos (w : Wd) : 0 < Wd.bits w / 8 := by cases w <;> decide

/-- **(Win) A passing window read stays below `2^64`, at a window start.** If the read passes (`winOk`),
every byte it touches is below `2^64`. The premises are the agreed trust texts T-W3 (`StartWinAl`, `StartWinLt`) and
T-W2 (`StartRegOut`). No checked map-byte bound is used. -/
theorem winRead_ltP' {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : StartWinAl p bp.b) (hR : StartRegOut p bp.b) (hT : StartWinLt p bp.b) (hk : k.storeDepRts = true)
    {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat}
    {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, -, hb⟩ := winRead_own52P B hA hR hk hr hth hterm hev
  refine ⟨bw, Aw, ow, hw, fun o ho hok => ?_⟩
  have h8 := bytes_pos w
  obtain ⟨-, b0, len, al', mw', f, hS, -, hlt, -⟩ := hb o ho hok (Wd.bits w / 8 - 1) (by omega)
  have := hT b0 len al' mw' f hS
  omega

/-- **(Win) Shared window reads, at a window start.** As `winRead_ltP'`, for `winReadS`. -/
theorem winReadS_ltP' {p : Prog} {k : Promises.Knobs} {arch : Arch} {bp : BoardP} (B : BoardOKP p bp)
    (hA : StartWinAl p bp.b) (hR : StartRegOut p bp.b) (hT : StartWinLt p bp.b) (hk : k.storeDepRts = true)
    {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat}
    {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadS d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, -, hb⟩ := winReadS_own52P B hA hR hk hr hth hterm hev
  refine ⟨bw, Aw, ow, hw, fun o ho hok => ?_⟩
  have h8 := bytes_pos w
  obtain ⟨-, b0, len, al', mw', f, hS, -, hlt, -⟩ := hb o ho hok (Wd.bits w / 8 - 1) (by omega)
  have := hT b0 len al' mw' f hS
  omega

/-! ## The generated package is 57 words -/

-- one PCI function: the device handle (1) + 6 BARs × 3 pieces × (base, length, offset) (54) + config window (2)
#guard TermSound.wc TermStartP.fnPkgTy = some 57
#guard TermSound.wc (TermStartP.pkgTy 1) = some 57
#guard TermSound.wc (TermStartP.pkgTy 2) = some 114

#print axioms winRead_ltP'
#print axioms winReadS_ltP'

end WinComplete
