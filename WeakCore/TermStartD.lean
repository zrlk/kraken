import WeakCore.TermScopeW
import WeakCore.TermStartW
import WeakCore.ExtArmZ
/-! # TermStartD: the device start and slot-ownership (token) race freedom at it

* `slotP`: the slot protocol of an N-slot DMA ring.
* `boardTerm`/`Board`/`startD`: the device-start wrapper (platform glue, not program code; see the trusted device assumption below).
* `BoardOK`: the decidable program-side facts of a device start (the spawned function is a `device` decl).
* `initShape_startD`, `runScope_startD`: the start is an `InitShape`/`RunScope` start.
* `token_unique_net_board`, `token_unique_final_board`, `machine_tokens_main_board`, `reachable_typed_board`: the
  `ExtArmZ` finals at a device start.

What is proved is **slot-ownership (token) race freedom**: no region token is held by two threads' frames. The DMA
data cells of a device program are public cells and are NOT protected by these theorems; data-level DRF is deferred
(it needs region references to cross to the device thread).
Trusted device assumption (outside the theorems): the real device touches only what the code of the device's threads
touches, where the device's threads are the device thread and every thread descended from it by spawns.
-/

namespace TermStartD
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn
open WeakMem (Arch Ts)

/-- The slot protocol of an N-slot DMA ring, one word per slot:
`0 ↦ r` free (the word holds the slot's region; the CPU takes it by `cas 0 1`), `1 ↦ ∅` CPU-owned (the CPU fills the
slot, then hands it over by `store rel 1 → 2`), `2 ↦ r` ready (the device takes it by `cas acq 2 3`), `3 ↦ ∅`
device-owned (the device serves the slot, then completes it by `store rel 3 → 0`). Both held states declare the
recovery target `0` (`recover(1->0, 3->0)`): no term makes that move; it fixes what a trusted reclaim step, if one is
added later, may write. The slot's region is an ownership token for the protocol: it guards no buffer unless the program puts one in it.
Source: `<0!, 1, 2!, 3 ; 0->1, 1->2, 2->3, 3->0 ; recover(1->0, 3->0)>`. -/
def slotP : Proto := ⟨[⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 2, true⟩, ⟨0, 3, false⟩],
  [(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 0, 0)], false, [], [], [], false, false, false, false, false, [(1, 0), (3, 0)]⟩

/-- **The device-start wrapper's body.** Thread 0 calls the CPU decl `setup` on its start argument `a`; `setup`
returns the CPU's and the device's arguments `(ca, da)`; thread 0 spawns the device decl `dev` on `da` at the checked
type `T` (the platform attaching the device to the regions `setup` chose; a trusted assumption), then calls the CPU decl
`main` on `(ca, d)`, `d` the device thread's id, and exits as `wrapTerm` does. This is the only spawn of a device decl
outside device decls: no CPU decl spawns, calls or tail-calls a device decl or takes one as a value. That is a boundary the lowering
enforces, and no theorem here uses it. A device decl may itself spawn threads, running device or CPU decls, and call CPU decls; the trusted device assumption counts
the device thread and every thread descended from it by spawns as part of the device. The wrapper is not a decl: `checkDecl`'s kind rules do not apply to it; `check`/`checkW` do. -/
def boardTerm (dev : String) (T : Ty) (rt : Option Ty) : Expr :=
  .let_ "s" (.call "setup" [] (.var "a")) <|
  .split (.var "s") "ca" "da" <|
  .let_ "d" (.tcall .spawn dev [] (.var "da") T) <|
  .let_ "m" (.pair (.var "ca") (.var "d")) <|
  .let_ "r" (.call "main" [] (.var "m")) (exitTail rt)

/-- A device start: the device decl, its argument type, and thread 0's start argument (its type and words:
register handles and other number words); the start's device labels `[devLo, devLo + nDev)` and register→device
map `regs` (none by default). -/
structure Board where
  dev : String
  devTy : Ty
  argTy : Ty
  args : List Word
  devLo : Nat := 0
  nDev : Nat := 0
  regs : List (Nat × Nat) := []

/-- The start's register→device map. -/
def Board.devOf (b : Board) (r : Nat) : Option Nat := b.regs.lookup r

/-- The wrapper thread of a device start. -/
def boardTh (p : Prog) (b : Board) : TTh :=
  { term := boardTerm b.dev b.devTy (mainRet p), env := [("a", b.argTy, b.args)] }

/-- The wrapper's checking context: `a : argTy`, returning `Unit`. -/
def bcx (b : Board) : Cx := { vars := [("a", b.argTy, true)], ret := .unit }

/-- **The device start**: the wrapper thread alone, empty memory, empty trace. -/
def startD (p : Prog) (b : Board) : Cfg :=
  -- lbase = max p.length (devLo + nDev); with `devCode` the device range sits above the code labels.
  { mem := #[], ths := #[boardTh p b], devLo := b.devLo, nDev := b.nDev, lbase := max p.length (b.devLo + b.nDev) }

/-- (Dev) How many device handles `Dev[var k]` a type holds (code types excluded: no handle lives there). -/
def devCount (k : Nat) : Ty → Nat
  | .opq (.dev (.var j)) => if j = k then 1 else 0
  | .prod a b | .sum a b => devCount k a + devCount k b
  | .array _ t | .ptr _ t | .ptrOpt _ t | .loc _ t | .mu t | .tex _ t | .refine t _ => devCount k t
  | .iall t | .iex t => devCount (k + 1) t
  | _ => 0

/-- (Dev) Index variable `k` occurs only as the whole index of a `Dev`/`Reg`/`Blk` handle. -/
def onlyDevPos (k : Nat) : Ty → Bool
  | .opq (.dev d) | .opq (.regD d _ _) | .opq (.blkD d _ _ _ _ _) | .opq (.sreg d _ _) => d == .var k || !d.mentions k
  -- (Win) a window's device index is a whole-index position; its length (`Opq.idx2`) may not
  -- mention the package's device variable (it is a literal or bound by the piece's own `∃n`).
  | .opq (.winD d l _ _ _) | .opq (.swin d l _ _ _) => (d == .var k || !d.mentions k) && !l.mentions k
  | .prod a b | .sum a b => onlyDevPos k a && onlyDevPos k b
  | .array i t => !i.mentions k && onlyDevPos k t
  | .ptr μ t | .ptrOpt μ t | .loc μ t => !μ.mentions k && onlyDevPos k t
  | .mu t | .tex _ t => onlyDevPos k t
  | .refine t ψ => !ψ.mentions k && onlyDevPos k t
  | .iall t | .iex t => onlyDevPos (k + 1) t
  | t => !t.idxMentions k

/-- (Dev) The shape part of the start condition, checkable at compile time: every device index is a variable bound
by a package `∃d. …` whose body holds exactly one device handle `Dev[d]` and uses `d` only as the whole index of its
`Dev`/`Reg`/`Blk` handles; no `Bus` handle in a start carries an index. `bs` records, per enclosing index binder,
whether it is such a package. Packages may share one device handle's WORD (several functions of one IOMMU unit): the
condition is on types only, and device handles stay copyable. -/
def pkgOK : List Bool → Ty → Bool
  | bs, .opq o => match o, o.idx with
    | .busD _, _ => false
    | _, none => true
    | _, some (.var j) => bs.getD j false
    | _, some _ => false
  | bs, .prod a b | bs, .sum a b => pkgOK bs a && pkgOK bs b
  | bs, .code a b _ => pkgOK (bs.map fun _ => false) a && pkgOK (bs.map fun _ => false) b
  | bs, .array _ t | bs, .ptr _ t | bs, .ptrOpt _ t | bs, .loc _ t | bs, .mu t | bs, .tex _ t | bs, .refine t _ =>
      pkgOK bs t
  | bs, .iall t => pkgOK (false :: bs) t
  | bs, .iex t => pkgOK ((devCount 0 t == 1 && onlyDevPos 0 t) :: bs) t
  | _, _ => true

/-- (Dev) The start condition's shape part at a start argument type. Defined and tested (the `#guard`s at the end of
this file); not a field of `BoardOK`/`BoardOKI`: no theorem needs it yet. -/
def DevPkgOK (t : Ty) : Bool := pkgOK [] t

/-- (windows) The handle kinds that are not windows: false on a window, a shared window and a shared register.
NO catch-all: a new `Opq` constructor fails to build here until it is decided. -/
def noWinO : Opq → Bool
  | .winD .. | .swin .. | .sreg .. => false
  | .reg .. | .blk .. | .bus | .irq | .dev _ | .regD .. | .blkD .. | .busD _ => true
  | .line _ => true   -- (Bind, C1) `line (l : Idx)`: an index payload only, so no window type
  | .lent .. => true   -- (Lend) a lent buffer's token is not a window

/-- (windows) No window, shared window or shared register anywhere in `t`, at every position (binders, μ bodies,
sums, references, code argument and result). NO catch-all over `Ty`. -/
def noWin : Ty → Bool
  | .unit | .void | .int | .intS _ | .fix .. | .lanes .. | .share _ | .cap .. | .word .. | .tok .. | .word2 ..
  | .tok2 .. | .epair .. | .tokE .. | .tvar _ | .tid => true
  | .opq o => noWinO o
  | .prod a b | .sum a b | .code a b _ => noWin a && noWin b
  | .array _ t | .ptr _ t | .ptrOpt _ t | .loc _ t | .mu t | .iall t | .iex t | .tex _ t | .refine t _ => noWin t

/-- The start words are numbers, code references (the location word of a label below `p.length`, S2) or device
handles, the location word of a label of the board's device range, and form a resource-free value of `argTy`, laid
out as `argTy`. -/
def BoardArgOK (p : Prog) (b : Board) : Prop :=
  (∀ w ∈ b.args, (∃ m, w = cst (.num m)) ∨ (∃ i, i < p.length ∧ w = cst (.loc ⟨i, 0⟩ 0)) ∨
    ∃ l, b.devLo ≤ l ∧ l < b.devLo + b.nDev ∧ w = cst (.loc ⟨l, 0⟩ 0)) ∧
  (∀ i, VRR (fun _ => 0) (Cut (Eg0 p b.devLo b.nDev b.devOf) i S0) b.argTy (shp b.argTy) b.args .zero) ∧ Lay [] b.argTy b.argTy b.args

/-- (Dev) With no device labels the start words are numbers or code references (the pre-device first clause of
`BoardArgOK`). -/
theorem boardArgWords_of_nDev {p : Prog} {b : Board} (h0 : b.nDev = 0) :
    (∀ w ∈ b.args, (∃ m, w = cst (.num m)) ∨ (∃ i, i < p.length ∧ w = cst (.loc ⟨i, 0⟩ 0)) ∨
      ∃ l, b.devLo ≤ l ∧ l < b.devLo + b.nDev ∧ w = cst (.loc ⟨l, 0⟩ 0)) ↔
      ∀ w ∈ b.args, (∃ m, w = cst (.num m)) ∨ ∃ i, i < p.length ∧ w = cst (.loc ⟨i, 0⟩ 0) := by
  constructor
  · intro h w hw
    rcases h w hw with h | h | ⟨l, h1, h2, -⟩
    · exact .inl h
    · exact .inr h
    · rw [h0, Nat.add_zero] at h2; exact absurd h1 (Nat.not_le.2 h2)
  · intro h w hw; exact (h w hw).elim .inl fun h => .inr (.inl h)

/-- **The program-side facts of a device start**, each decidable for a concrete program except `arg`. The
spawned function must be a `device` decl (`devKind`); `setup` and `main` may be of any kind. -/
structure BoardOK (p : Prog) (b : Board) : Prop where
  checked : checkProg p = .ok ()
  scope : ProgScopeOKW p = true
  devKind : ((p.find? (·.name == b.dev)).map (·.kind == .device)).getD false = true
  wrap : check p (bcx b) (boardTerm b.dev b.devTy (mainRet p)) = .ok ()
  wrapW : checkW p (bcx b) (boardTerm b.dev b.devTy (mainRet p)) = .ok ()
  wrapScope : allOK (boardTerm b.dev b.devTy (mainRet p)) = true
  argDrf : drf b.argTy = true
  argTv : (TermClose.tb 0 b.argTy && TermTv.mg b.argTy && wrapOK b.argTy) = true
  arg : BoardArgOK p b
  /-- (Dev) every register names a device label of the start's range. -/
  regsIn : ∀ r v, b.devOf r = some v → b.devLo ≤ v ∧ v < b.devLo + b.nDev
  /-- (Dev) no register is listed twice. -/
  regsNodup : (b.regs.map Prod.fst).Nodup
  /-- (Dev) the device labels lie above the code labels: no code value is also a device reference. -/
  devCode : b.nDev = 0 ∨ p.length ≤ b.devLo
  /-- no window type in the argument type; a `tex` witness stays opaque (unpack
  gives a tvar). Window programs start at the window start (`TermStartP`). -/
  noWinArg : noWin b.argTy = true

theorem startD_get {p : Prog} {b : Board} {i : Nat} {th : TTh} (h : (startD p b).ths[i]? = some th) :
    i = 0 ∧ th = boardTh p b := by
  simp only [startD] at h
  rcases i with _ | i
  · simp at h; exact ⟨rfl, h.symm⟩
  · simp at h

theorem bcx_tvOK {b : Board} (h : (TermClose.tb 0 b.argTy && TermTv.mg b.argTy && wrapOK b.argTy) = true) :
    TermTv.TvOK (bcx b) := by
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [bcx, h.1.1, h.1.2, Cx.opaqueOK] <;> decide

/-- The exit tail, at no hidden positions: no refused allocation, and no tainted call. -/
theorem scan_exitTail_clean (ann : Op → Option Ty) (tg : List Ty) (rt : Option Ty) :
    (scan ann tg [] (exitTail rt)).1 = [] ∧ ∀ c ∈ (scan ann tg [] (exitTail rt)).2, c.2 = [] := by
  rcases rt with _ | t
  · simp only [exitTail, scan, both, opCalls]; constructor
    · split <;> simp [hits]
    · simp
  · simp only [exitTail]
    (repeat' split) <;> simp only [scan, both, opCalls] <;> refine ⟨?_, by simp⟩ <;> (repeat' split) <;> simp_all [hits]

/-- The wrapper term, at no hidden positions: no refused allocation, and no tainted call. -/
theorem scan_board_clean (ann : Op → Option Ty) (tg : List Ty) (dev : String) (T : Ty) (rt : Option Ty) :
    (scan ann tg [] (boardTerm dev T rt)).1 = [] ∧ ∀ c ∈ (scan ann tg [] (boardTerm dev T rt)).2, c.2 = [] := by
  obtain ⟨h1, h2⟩ := scan_exitTail_clean ann tg rt
  simp only [boardTerm, scan, both, opCalls]
  refine ⟨?_, ?_⟩
  · rw [h1]; (repeat' split) <;> simp_all [hits]
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, taintOf_nil] at hc
    repeat' (rcases hc with hc | hc)
    all_goals first | rfl | exact h2 _ hc | (subst hc; rfl)

/-- The wrapper term has the entry frame's opened-type-package clause, at no type arguments. -/
theorem dyFr_board (ann : Op → Option Ty) (tg : List Ty) (p : Prog) (η : TEnv) (b : Board) :
    DyFr p ann tg η [] (boardTerm b.dev b.devTy (mainRet p)) := by
  obtain ⟨h1, h2⟩ := scan_board_clean ann tg b.dev b.devTy (mainRet p)
  exact dyFr_init p ann tg η _ [] (fun _ _ h => by simp at h) ⟨h1, fun c hc hne => absurd (h2 c hc) hne⟩

/-- (G′) The entry frame at any start-window ghost under which the start value is a value. -/
theorem entryOK_boardG {p : Prog} {b : Board} {i : Nat} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOK p b)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p b.devLo b.nDev b.devOf gw) i S0) b.argTy (shp b.argTy) b.args .zero) :
    EntryOK p i (boardTh p b) b.devLo b.nDev b.devOf gw := by
  have hv := hv i
  exact ⟨fun _ => 0, bcx b, ⟨check_sound p _ _ B.wrap, B.wrapW, fun v hm => by
      simp only [bcx, List.mem_singleton] at hm; subst hm; have h3 := B.argTv; simp only [Bool.and_eq_true] at h3; exact h3.2,
      fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩, bcx_tvOK B.argTv,
    ⟨TermSpawn.finv_entry (fun _ _ => trivial) rfl rfl hv B.arg.2.2, fun _ _ _ _ _ _ => rfl,
    heldOK_entry rfl hv⟩, dyFr_board annNew (progTgts p) p _ b⟩

/-- **The wrapper's entry frame** at a device start. -/
theorem entryOK_board {p : Prog} {b : Board} {i : Nat} (B : BoardOK p b) :
    EntryOK p i (boardTh p b) b.devLo b.nDev b.devOf :=
  entryOK_boardG B B.arg.2.1

/-- (G′) `InitShape` at a device start, at any start-window ghost under which the start value is a value. -/
theorem initShape_startDG {p : Prog} {b : Board} {gw : Option (Nat → Nat → Bool → Prop)} (B : BoardOK p b)
    (hv : ∀ i, VRR (fun _ => 0) (Cut (Eg0 p b.devLo b.nDev b.devOf gw) i S0) b.argTy (shp b.argTy) b.args .zero) :
    InitShapeD p (startD p b) b.devOf gw where
  mem := rfl
  pairs := rfl
  bf := rfl
  thr := fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    exact ⟨rfl, rfl, rfl, entryOK_boardG B hv⟩
  vs0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun e he w hw => ?_⟩
    simp only [boardTh, List.mem_singleton] at he
    subst he
    rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, -, rfl⟩ | ⟨l, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩
  envNoLoc := fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    intro e he w hw a g
    simp only [boardTh, List.mem_singleton] at he
    subst he
    intro hv
    rcases B.arg.1 w hw with ⟨m, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨l, h1, h2, rfl⟩
    · simp [cst, Promises.TVal.mk0] at hv
    · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; exact .inl hj
    · simp only [cst, Promises.TVal.mk0, WeakMem.Val.loc.injEq] at hv
      obtain ⟨rfl, -⟩ := hv; exact .inr ⟨h1, h2⟩
  tid0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    rfl
  tys0 := fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    rfl
  codeBase := Nat.le_max_left _ _
  devIn := B.regsIn
  devBase := B.devCode.imp id fun h => ⟨h, Nat.le_max_right _ _⟩

/-- **`InitShape` at a device start.** -/
theorem initShape_startD {p : Prog} {b : Board} (B : BoardOK p b) :
    InitShapeD p (startD p b) b.devOf :=
  initShape_startDG B B.arg.2.1

/-- **`RunScope` at a device start.** -/
theorem runScope_startD {p : Prog} {b : Board} (B : BoardOK p b) : RunScope (startD p b) :=
  runDRF_init fun i th hth => by
    obtain ⟨-, rfl⟩ := startD_get hth
    have hσ : AllDrf (boardTh p b).σs := fun σ (hσ : σ ∈ ([] : List Ty)) => by cases hσ
    refine ⟨B.wrapScope, hσ, fun e he => ?_, rfl⟩
    simp only [boardTh, List.mem_singleton] at he
    subst he
    exact B.argDrf

/-- A device start's run relation besides `Step`: a spawn (no thread maximum) or an extern step. -/
abbrev SpD (p : Prog) (k : Promises.Knobs) (arch : Arch) : Cfg → Cfg → Prop :=
  fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c'

/-- A device start is an `InitOK` start. -/
theorem initOK_startD {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b) : InitOK p k arch Init (fun _ => True) (startD p b) :=
  initOK_of (initShape_startD B) trivial

/-- **The obligations at a device start**. -/
theorem oblX_board {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b) :
    ObligationsFX p k arch (SpD p k arch) Init (fun _ => True) (startD p b) :=
  ⟨(TermSound.typed_dy_of_checked B.checked).1, (TermSound.typed_dy_of_checked B.checked).2, B.scope,
    runScope_startD B⟩

/-- **Slot-ownership (token) race freedom at a device start** (`token_unique_net_em0` at `startD`): along every
run of a checked device program from its device start, at every reachable configuration, no region token is held by
two threads' frames unless a promise owes it; in particular no slot word's region is held by the device thread and a
CPU thread at once. This is race freedom of the slot OWNERSHIP protocol, not of memory: the DMA data cells are public
cells, unprotected by this theorem, and data-level DRF is deferred. Trusted device assumption (outside the theorem): the
real device touches only what the code of the device's threads touches (the device thread and every thread
descended from it by spawns). -/
theorem token_unique_net_board {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      FrameTie p k arch c Eg Tot ∧ SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_net_em0 (oblX_board (Init := Init) B) hk (initOK_startD (Init := Init) B) hr

/-- **Slot-ownership (token) race freedom at a device start, gross form** at promise-free configurations: no
region token is held by two threads' frames. Not data-level: the DMA data cells are public cells, unprotected by this
theorem; data-level DRF is deferred. The trusted device assumption is as in `token_unique_net_board`. -/
theorem token_unique_final_board {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c) (hn : AllNoProm c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot ∧ ∀ i j n, i < c.ths.size → j < c.ths.size →
      1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_final_em0 (oblX_board (Init := Init) B) hk (initOK_startD (Init := Init) B) hr hn

/-- **`machine_tokens_main_em0` at a device start**: the system invariant, the net key bounds, the gross bounds
and region-token uniqueness at promise-free configurations, and every thread typed at its cut with `MemInv`. The token
bounds are slot-ownership (token) race freedom; the DMA data cells are public cells, unprotected; data-level DRF is
deferred. The trusted device assumption is as in `token_unique_net_board`. -/
theorem machine_tokens_main_board {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      (∀ key, ExclKey key → KeyNet c Tot HP HS cr db key) ∧
      (AllNoProm c → SysInvW p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
        ∀ i j n, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j) ∧
      ∀ i th, c.ths[i]? = some th → ∃ S ρ η cx Rf Rs, CE η = Cut Eg i S ∧ EnvOK p η ∧ Typed p cx th.term ∧
        FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf ∧ Rf + Rs = Tot i ∧
        MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th) :=
  ExtArmZ.machine_tokens_main_em0 (oblX_board (Init := Init) B) hk (initOK_startD (Init := Init) B) hr

/-- **Every thread of a device start is well typed** along every run, at ONE global environment
(`FrameTie`); the device thread included. This makes no race-freedom claim: the DMA data cells are public cells,
unprotected; data-level DRF is deferred. -/
theorem reachable_typed_board {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot :=
  ExtArmZ.reachable_typed_em0 (oblX_board (Init := Init) B) hk (initOK_startD (Init := Init) B) hr

end TermStartD
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))) = true
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro))))) = false
#guard TermStartD.DevPkgOK (.prod (.opq (.dev (.lit 3))) (.opq (.regD (.lit 3) .w32 .ro))) = false
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.intS (.var 0)))) = false
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.opq (.busD (.var 0))))) = false
#guard TermStartD.DevPkgOK (.prod (.iex (.opq (.dev (.var 0)))) (.iex (.opq (.dev (.var 0))))) = true
#guard TermStartD.DevPkgOK (.iex (.opq (.regD (.var 0) .w32 .ro))) = false
-- (Win) window packages: the length bound by the piece's own ∃n; a length naming d; no Dev; a literal device.
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.iex (.prod (.opq (.winD (.var 1) (.var 0) 3 false .w64)) (.intS (.var 0)))))) = true
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.var 0) 3 false .w64)))) = false
#guard TermStartD.DevPkgOK (.iex (.opq (.winD (.var 0) (.lit 16) 3 false .w64))) = false
#guard TermStartD.DevPkgOK (.opq (.winD (.lit 3) (.lit 16) 3 false .w64)) = false
#guard TermStartD.DevPkgOK (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 16) 3 false .w64)))) = true
