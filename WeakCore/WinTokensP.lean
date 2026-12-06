import WeakCore.TermStartP
/-! # WinTokensP — (Win) the four token/typing theorems at the window start


New module. It edits no def. Its 5 theorems are window-start finals (CheckPremises).

The window start `startDP p bp` is `startDI p bp.b`, the `spawnI` device start (TermStartP :64). `BoardOKP` lists
`BoardOKI`'s fields without `noWinArg`, plus `pkg` and `pkgDev`. These four theorems mirror exactly the four frozen
`TermStartDI.*_boardI` texts. Each is one line over the same `ExtArmZ.*_em0` root that its `boardI` twin
uses, with `oblX_boardP` and `initOK_of (initShape_startDP B) trivial` in place of `oblX_boardI` and `initOK_startDI`.
The hypotheses are `BoardOKP` and `storeDepRts` only: no `StartWinAl`, no `StartRegOut`.

A window program must start through the `spawnI` device start to use these.

`mmioD_own_deviceP` is `DevOwn.mmioD_own_deviceI` over `BoardOKP`/`startDP`: ownership of every
indexed register access at a window start, from `DevOwn.mmioD_own_device_of_init` with `oblX_boardP` and
`initShape_startDP` (as `TermStartP.winRead_own_deviceP`).
-/
namespace WinTokensP
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartDI TermStartP
open WeakMem (Arch Ts)

/-- **Slot-ownership (token) race freedom at a window start.** As `TermStartDI.token_unique_net_boardI`, over
`BoardOKP`/`startDP`. Not data-level: the DMA data cells are public cells, unprotected by this theorem; data-level
DRF is deferred. The trusted device assumption is as in `token_unique_net_boardI`. -/
theorem token_unique_net_boardP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      FrameTie p k arch c Eg Tot ∧ SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_net_em0 (oblX_boardP (Init := Init) B) hk (initOK_of (initShape_startDP B) trivial) hr

/-- **Slot-ownership (token) race freedom at a window start, gross form** at promise-free configurations. As
`TermStartDI.token_unique_final_boardI`, over `BoardOKP`/`startDP`. -/
theorem token_unique_final_boardP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) (hn : AllNoProm c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot ∧ ∀ i j n, i < c.ths.size → j < c.ths.size →
      1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  ExtArmZ.token_unique_final_em0 (oblX_boardP (Init := Init) B) hk (initOK_of (initShape_startDP B) trivial) hr hn

/-- **`machine_tokens_main_em0` at a window start.** As `TermStartDI.machine_tokens_main_boardI`, over
`BoardOKP`/`startDP`: the system invariant, the net key bounds, the gross bounds and region-token uniqueness at
promise-free configurations, and every thread typed at its cut with `MemInv`. -/
theorem machine_tokens_main_boardP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) :
    ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
      SysInvN p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      (∀ key, ExclKey key → KeyNet c Tot HP HS cr db key) ∧
      (AllNoProm c → SysInvW p k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
        ∀ i j n, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j) ∧
      ∀ i th, c.ths[i]? = some th → ∃ S ρ η cx Rf Rs, CE η = Cut Eg i S ∧ EnvOK p η ∧ Typed p cx th.term ∧
        FInvR ρ η th.σs (ResumeR p th.stack Rs) cx th.env Rf ∧ Rf + Rs = Tot i ∧
        MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th) :=
  ExtArmZ.machine_tokens_main_em0 (oblX_boardP (Init := Init) B) hk (initOK_of (initShape_startDP B) trivial) hr

/-- **Every thread of a window start is well typed** along every run, at ONE global environment (`FrameTie`). As
`TermStartDI.reachable_typed_boardI`, over `BoardOKP`/`startDP`. This makes no race-freedom claim. -/
theorem reachable_typed_boardP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), FrameTie p k arch c Eg Tot :=
  ExtArmZ.reachable_typed_em0 (oblX_boardP (Init := Init) B) hk (initOK_of (initShape_startDP B) trivial) hr

/-- **Device ownership at an indexed register access, at a window start.** As `DevOwn.mmioD_own_deviceI`, over
`BoardOKP`/`startDP`: every device-indexed access names a register the board maps to the accessed device. -/
theorem mmioD_own_deviceP {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bp : BoardP}
    (B : BoardOKP p bp) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDP p bp) c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bp.b.devOf r = some l :=
  DevOwn.mmioD_own_device_of_init (Init := Init) (oblX_boardP B) hk (initShape_startDP B) hr hth hterm hn hev

end WinTokensP
#print axioms WinTokensP.token_unique_net_boardP
#print axioms WinTokensP.token_unique_final_boardP
#print axioms WinTokensP.machine_tokens_main_boardP
#print axioms WinTokensP.reachable_typed_boardP
#print axioms WinTokensP.mmioD_own_deviceP
