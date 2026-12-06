import WeakCore.DmaRingZ2
namespace DmaRingIL
open CoreLang CoreTerm TermRun TermSound TermCut TermStartD TermStartDI DmaRingLit
open WeakMem (Arch)

/-- **Slot-ownership (token) race freedom of the two-slot DMA ring, `spawnI` device start, no program premise**: as
`DmaRingI.dma_ring_tokens_unique_netI`, for `ringLit`/`ringBoardLit`, the ring written out as a literal program, whose
`BoardOKI` is a kernel-checked theorem (`DmaRingZ2.ringLit_boardOKI`). That `ringLit` is the parsed `DmaRing.ring` is
checked by compiled evaluation (`#guard`, `DmaRingLit`), not proved; `ringBoardLit`'s `dev`/`argTy`/`args` equal
`ringBoard`'s by `rfl` (`DmaRingLitB`), its `devTy` by `#guard`. Slot ownership only: data-level DRF is deferred. -/
theorem dma_ring_tokens_unique_netI_lit {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res}
    (hk : k.storeDepRts = true) {c : Cfg}
    (hr : TermExtStep.StepsE ringLit k arch (startDI ringLit ringBoardLit) c) :
    ∃ (Eg : TermCut.GEnv) (Tot HP : Nat → TermSound.Res) (HS : TermSound.Res) (cr db : Nat → WeakMem.Ts → TermSound.Res),
      TermMain.FrameTie ringLit k arch c Eg Tot ∧ TermMain.SysInvN ringLit k arch Init (fun _ => True) c Eg Tot HP HS cr db ∧
      ∀ n, TermMain.Debt c db (.rg n) = 0 →
      ∀ i j, i < c.ths.size → j < c.ths.size → 1 ≤ Tot i (.rg n) → 1 ≤ Tot j (.rg n) → i = j :=
  token_unique_net_boardI (Init := Init) DmaRingZ2.ringLit_boardOKI hk hr

end DmaRingIL
#print axioms DmaRingIL.dma_ring_tokens_unique_netI_lit

