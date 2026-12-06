import WeakCore.WinOwn
import WeakCore.DevBoard
/-! # WinWords: window words stay below 2^64 (no ghost)

A window value's base word `x` and length `len = ev ρ l` have `x + len < 2^64`, or the window is empty. No trust
hypothesis: the start check `StartDevLtB b` (every register byte the board's map names is below `2^64 - 1`) is a
decidable check on the board, a hypothesis of these theorems only (not a field of `BoardOK`; no program is refused).
The reason: `OpqR`'s `winD`/`swin` arms make every byte `x + k` with `k < len` a register of the start's map
(`TermSound.OpqR`), and every run keeps the witness environment's map equal to the board's (`DevOwn.SysInvOD`).

Disclosed limits: (a) the check fails for a board naming the register byte `2^64 - 1` (such a board gets no claim);
(b) an empty window (`len = 0`) gets no bound on its base word (a spawn-start constant may be one); an empty window
emits no read event (`winOk_zero`) and its splits stay empty (`splitPt_zero`). -/
namespace WinWords
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermSpawn TermExtStep TermSpawnStep TermStartD TermStartDI DevOwn
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- (Win) The start check: every register byte the board's map names is below `2^64 - 1`. -/
def StartDevLtB (b : Board) : Bool := b.regs.all (fun r => r.1 + 1 < 2 ^ 64)

theorem lookup_mem : ∀ {xs : List (Nat × Nat)} {r l : Nat}, xs.lookup r = some l → (r, l) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (a, v) :: xs, r, l, h => by
    cases e : (r == a) with
    | true =>
      have ha : r = a := beq_iff_eq.1 e
      subst ha
      simp only [List.lookup, e, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    | false =>
      simp only [List.lookup, e] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem devOf_lt {b : Board} (h : StartDevLtB b = true) {r l : Nat} (hr : b.devOf r = some l) : r + 1 < 2 ^ 64 := by
  have hm := lookup_mem hr
  have := List.all_eq_true.1 h _ hm
  simpa using this

/-- Bytes of one device below a checked board's top: the range is empty or ends below `2^64`. -/
theorem win_lt {b : Board} (h : StartDevLtB b = true) {x len l : Nat} (hr : ∀ k < len, b.devOf (x + k) = some l) :
    len = 0 ∨ x + len < 2 ^ 64 := by
  cases len with
  | zero => exact Or.inl rfl
  | succ n =>
    have := devOf_lt h (hr n (Nat.lt_succ_self n))
    exact Or.inr (by omega)

/-- A window handle typed at an environment with the board's map: one number word `x`, empty or `x + len < 2^64`. -/
theorem opqR_win_lt {b : Board} (h : StartDevLtB b = true) {ρ : Nat → Nat} {η : TEnv} (hd : η.devOf = b.devOf)
    {d l : Idx} {al : Nat} {wr : Bool} {mw : Wd} {ws : List Word}
    (hw : OpqR ρ η (.winD d l al wr mw) ws ∨ OpqR ρ η (.swin d l al wr mw) ws) :
    ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) := by
  rcases hw with ⟨x, hx, hr, -⟩ | ⟨x, hx, hr, -⟩ <;>
    exact ⟨x, hx, win_lt h (fun k hk => hd ▸ hr k hk)⟩

/-- An empty window's read never passes its check: no read event. -/
theorem winOk_zero (w : Wd) (o : Nat) : winOk w 0 o = false := by
  have : 1 ≤ Wd.bits w / 8 := by cases w <;> decide
  simp only [winOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inl (by omega)

/-- An empty window's run-time split point is 0: both pieces stay empty. -/
theorem splitPt_zero (o k : Nat) : splitPt 0 o k = 0 := by
  unfold splitPt; split <;> omega

/-- The run invariant's witness at every reachable configuration of an initial-shape start, with the window bound. -/
theorem winWordsLt_of_init {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg} {b : Board}
    (O : ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (hs : TermInit.InitShapeD p c0 b.devOf) (hL : StartDevLtB b = true) {c : Cfg}
    (hr : StepsE p k arch c0 c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ Eg.devOf = b.devOf ∧
      ∀ (i : Nat) (S : AllocLabel → Prop) (ρ : Nat → Nat) (d l : Idx) (al : Nat) (wr : Bool) (mw : Wd) (ws : List Word),
        (OpqR ρ (Cut Eg i S) (.winD d l al wr mw) ws ∨ OpqR ρ (Cut Eg i S) (.swin d l al wr mw) ws) →
        ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -, -, hd, -⟩ :=
    od_run (Init := Init) O hk (A9SpawnFinal.startOKX_of_initOK (initOK_of hs trivial)) (od_init hs) hr
  exact ⟨Eg, Tot, HP, HS, cr, db, hN, hd, fun i S ρ d l al wr mw ws hw => opqR_win_lt hL hd hw⟩

/-- **(Win) Window words stay below 2^64, at a device start.** Let the board pass the start check `StartDevLtB b`
(every register byte its map names is below `2^64 - 1`). At every configuration reachable from `startD p b`, the run
invariant `SysInvN` holds with a witness environment `Eg` whose register map is the board's, and every window handle
(`WinD[d, l]` or `SWin[d, l]`) that a thread's view of `Eg` (`Cut Eg i S`, where the invariant types every thread's
values, frames and the memory) types is one number word `x` with `x + len < 2^64`, where `len = ev ρ l` is its length,
or the window is empty (`len = 0`, a window with no read event: `winOk_zero`).
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winWordsLt {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOK p b)
    (hk : k.storeDepRts = true) (hL : StartDevLtB b = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ Eg.devOf = b.devOf ∧
      ∀ (i : Nat) (S : AllocLabel → Prop) (ρ : Nat → Nat) (d l : Idx) (al : Nat) (wr : Bool) (mw : Wd) (ws : List Word),
        (OpqR ρ (Cut Eg i S) (.winD d l al wr mw) ws ∨ OpqR ρ (Cut Eg i S) (.swin d l al wr mw) ws) →
        ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) :=
  winWordsLt_of_init (oblX_board B) hk (initShape_startD B) hL hr

/-- **(Win) Window words stay below 2^64, at a `spawnI` device start.** As `winWordsLt`, from `startDI p b` under
`BoardOKI`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winWordsLtI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOKI p b)
    (hk : k.storeDepRts = true) (hL : StartDevLtB b = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧ Eg.devOf = b.devOf ∧
      ∀ (i : Nat) (S : AllocLabel → Prop) (ρ : Nat → Nat) (d l : Idx) (al : Nat) (wr : Bool) (mw : Wd) (ws : List Word),
        (OpqR ρ (Cut Eg i S) (.winD d l al wr mw) ws ∨ OpqR ρ (Cut Eg i S) (.swin d l al wr mw) ws) →
        ∃ x, ws.map (·.val) = [.num x] ∧ (ev ρ l = 0 ∨ x + ev ρ l < 2 ^ 64) :=
  winWordsLt_of_init (oblX_boardI B) hk (initShape_startDI B) hL hr

/-- **(Win) Event form, at a device start.** Under `StartDevLtB b`, at every configuration reachable from `startD p b`, a
thread about to run a checked window read `winReadAtD` evaluates an argument `[x, A, o]` with `A = 0 ∨ x + A < 2^64`;
when the read passes its check (`winOk w A o`, the only case with a read event, at `x + o`), `x + o + w/8 ≤ x + A < 2^64`:
the event's bytes are below `2^64`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_lt {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOK p b)
    (hk : k.storeDepRts = true) (hL : StartDevLtB b = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (Aw = 0 ∨ bw + Aw < 2 ^ 64) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, hd, -⟩ := WinOwn.winRead_own_device (Init := Init) B hk hr hth hterm hev
  have hlt := win_lt hL hd
  refine ⟨bw, Aw, ow, hw, hlt, fun o _ hok => ?_⟩
  have hok' := hok
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hlt with h0 | h1
  · subst h0; rw [winOk_zero] at hok; exact absurd hok (by decide)
  · omega

/-- **(Win) Event form, at a `spawnI` device start.** As `winRead_lt`, from `startDI p b` under `BoardOKI`.
**After `noWinArg`:** covers no window program; see `TermStartP` for the window-start form. -/
theorem winRead_ltI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board} (B : BoardOKI p b)
    (hk : k.storeDepRts = true) (hL : StartDevLtB b = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c)
    {i : Nat} {th : TTh} {x : String} {d a : Idx} {al : Nat} {wr : Bool} {mw w : Wd} {racc : RegAcc} {mo : Mo} {u : At} {e : Expr}
    {rt : Ty} {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.winReadAtD d a al wr mw w racc mo) u) e) (hev : evalAt th.env u = some (rt, ws)) :
    ∃ bw Aw ow, ws.map (·.val) = [.num bw, .num Aw, ow] ∧ (Aw = 0 ∨ bw + Aw < 2 ^ 64) ∧
      ∀ o, ow = .num o → winOk w Aw o = true → bw + o + Wd.bits w / 8 < 2 ^ 64 := by
  obtain ⟨l, bw, Aw, ow, hw, hd, -⟩ := WinOwn.winRead_own_deviceI (Init := Init) B hk hr hth hterm hev
  have hlt := win_lt hL hd
  refine ⟨bw, Aw, ow, hw, hlt, fun o _ hok => ?_⟩
  have hok' := hok
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hlt with h0 | h1
  · subst h0; rw [winOk_zero] at hok; exact absurd hok (by decide)
  · omega

end WinWords

-- The start check on the boards in the tree (no board is refused).
#guard WinWords.StartDevLtB DevBoard.devBoard
#guard WinWords.StartDevLtB DmaRing.ringBoard
#guard WinWords.StartDevLtB { dev := "", devTy := .unit, argTy := .unit, args := [], regs := [(2 ^ 64 - 2, 3)] }
-- Disclosed: a board naming the register byte 2^64 - 1 fails the check.
#guard !WinWords.StartDevLtB { dev := "", devTy := .unit, argTy := .unit, args := [], regs := [(2 ^ 64 - 1, 3)] }

#print axioms WinWords.winWordsLt
#print axioms WinWords.winWordsLtI
#print axioms WinWords.winRead_lt
#print axioms WinWords.winRead_ltI
#print axioms WinWords.winOk_zero
#print axioms WinWords.splitPt_zero
