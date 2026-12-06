import WeakCore.DmaRingLit
/-! The literal board agrees with the shipped `ringBoard` on dev/argTy/args (kernel `rfl`); devTy stays on `#guard`. -/
namespace DmaRingLitB
open DmaRingLit
theorem lit_dev : ringBoardLit.dev = DmaRing.ringBoard.dev := rfl
theorem lit_argTy : ringBoardLit.argTy = DmaRing.ringBoard.argTy := rfl
theorem lit_args : ringBoardLit.args = DmaRing.ringBoard.args := rfl
end DmaRingLitB
#print axioms DmaRingLitB.lit_args
