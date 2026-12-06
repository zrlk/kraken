import WeakCore.DmaRing
import WeakCore.TermStartDI
/-! # DmaRingI: the two-slot DMA ring at the `spawnI` device start

The twin of `DmaRing.dma_ring_tokens_unique_net` over `TermStartDI.startDI`/`BoardOKI` (the device thread started by
`spawnI`).  Same program, same `Board`; `DmaRing` is unchanged.
-/
namespace DmaRingI
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD TermStartDI DmaRing
open WeakMem (Arch)

/-- **Slot-ownership (token) race freedom of the two-slot DMA ring, `spawnI` device start**: as
`DmaRing.dma_ring_tokens_unique_net`, from the device start by `spawnI`. -/
theorem dma_ring_tokens_unique_netI {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res}
    (B : BoardOKI ring ringBoard)
    (hk : k.storeDepRts = true) {c : Cfg} (hr : TermExtStep.StepsE ring k arch (startDI ring ringBoard) c) :
    ∃ (Eg : TermCut.GEnv) (Tot HP : Nat → TermSound.Res) (HS : TermSound.Res) (cr db : Nat → WeakMem.Ts → TermSound.Res),
      TermMain.FrameTie ring k arch c Eg Tot ∧ TermMain.SysInvN ring k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, TermMain.Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  token_unique_net_boardI B hk hr

/-! ## Non-vacuity evidence: every decidable `BoardOKI` field holds for the ring's `spawnI` device start, by evaluation.
`ring` is the output of the (partial) parser, so the kernel cannot reduce these; `#guard` evaluates them (compiled
code), as `DmaRing`'s `#eval` rows do for `BoardOK`.  `arg` is proved (`DmaRing.ring_argOK`). -/
#guard accepts (checkProg ring)
#guard ProgScopeOKW ring
#guard ((ring.find? (·.name == ringBoard.dev)).map (·.kind == .device)).getD false
#guard accepts (check ring (bcx ringBoard) (boardTermI ringBoard.dev ringBoard.devTy (mainRet ring)))
#guard accepts (checkW ring (bcx ringBoard) (boardTermI ringBoard.dev ringBoard.devTy (mainRet ring)))
#guard allOK (boardTermI ringBoard.dev ringBoard.devTy (mainRet ring))
#guard drf ringBoard.argTy
#guard (TermClose.tb 0 ringBoard.argTy && TermTv.mg ringBoard.argTy && wrapOK ringBoard.argTy)
#check (ring_argOK : BoardArgOK ring ringBoard)

end DmaRingI
#print axioms DmaRingI.dma_ring_tokens_unique_netI
