module

public import KrakenSDM.Encode

/-!
# Which instructions have an encoding

Kraken's syntax admits instructions no assembler accepts (two memory operands, an index register
`rsp`, `ah` next to `r8`), because a program that assembles cannot contain them. The theorems hold
for such an instruction vacuously. This file says, in Kraken's own terms, which instructions an
assembler accepts (`Instr.isEncodable`), separately from which ones `KrakenSDM` covers so far
(`Instr.inScope`). `Proofs/Encodable.lean` proves that the encoder produces an encoding exactly
when both hold, so neither the encoder nor this file can silently drop an instruction.

Constants: any constant is in scope, whatever its spelling (literal, label, `.`, sums).
`isEncodable i val` checks the value `val` gives it, which is what the assembler and linker write
into the instruction, against the slot's range; an unresolved label (`val c = none`) has no
encoding.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- `r` can only be named with a REX prefix: `spl`, `bpl`, `sil`, `dil`, and `r8`..`r15` at any
width. -/
def _root_.Reg.needsRex {w} : Reg w → Bool
  | .low r .W8 => 4 ≤ r.num
  | .low r _ => 8 ≤ r.num
  | _ => false

/-- `ah`, `bh`, `ch` and `dh`, which cannot be named in an instruction with a REX prefix. -/
def _root_.Reg.isHigh {w} : Reg w → Bool
  | .low _ _ => false
  | _ => true

/-- The memory operands in scope: a base register, with or without an index, or `rip` without one.
(Absolute addresses, with no base, are valid but not yet covered.) -/
def _root_.AddrExpr.inScope (m : AddrExpr) : Bool :=
  match m.base, m.idx with
  | some (.reg _), _ | some .rip, none => true
  | _, _ => false

/-- An assembler accepts the memory operand: the index is not `rsp`, and the displacement's value
fits in 32 bits (for `rip`, its value is already relative to the end of the instruction). -/
def _root_.AddrExpr.ok (val : Val) (m : AddrExpr) : Bool :=
  m.idx.all (·.reg != .rsp) && (match val m.disp with | some d => fitsSigned 32 d.toInt | none => false)

/-- The memory operand names `r8`..`r15` as base or index, which takes a REX prefix. -/
def _root_.AddrExpr.needsRex (m : AddrExpr) : Bool :=
  (match m.base with | some (.reg b) => 8 ≤ b.num | _ => false) || m.idx.any (8 ≤ ·.reg.num)

def _root_.RegOrMem.inScope {w} : RegOrMem w → Bool | .reg _ => true | .mem m => m.inScope
def _root_.RegOrMem.ok {w} (val : Val) : RegOrMem w → Bool | .reg _ => true | .mem m => m.ok val
def _root_.RegOrMem.needsRex {w} : RegOrMem w → Bool | .reg r => r.needsRex | .mem m => m.needsRex
def _root_.RegOrMem.isHigh {w} : RegOrMem w → Bool | .reg r => r.isHigh | .mem _ => false

def _root_.RelRegOrMem.inScope : RelRegOrMem → Bool | .mem m => m.inScope | _ => true
/-- A relative target is a 32-bit offset from the end of the instruction. -/
def _root_.RelRegOrMem.ok (val : Val) : RelRegOrMem → Bool
  | .rel c => match val c with | some d => fitsSigned 32 d.toInt | none => false
  | .reg _ => true
  | .mem m => m.ok val

def _root_.AvxRegOrMem.inScope {w} : AvxRegOrMem w → Bool | .avx _ => true | .mem m => m.inScope

/-- The REX rule: an instruction naming `ah`..`dh` cannot have a REX prefix, which a 64-bit
operand size or any operand that `needsRex` requires. -/
def rexOk (w : Width) (needsRex isHigh : Bool) : Bool := !(isHigh && (w == .W64 || needsRex))

/-- An immediate value an assembler accepts for an operation of width `w`: at 64 bits a
sign-extended 32-bit value; otherwise anything that fits in `w` bits, read as signed or unsigned. -/
def immOk (w : Width) : Option Int64 → Bool
  | some v =>
    if w == .W64 then fitsSigned 32 v.toInt else -(2 ^ (w.bits - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ w.bits
  | none => false

/-- The instructions the encoder handles: the spike instructions at 64-bit address size, with memory
operands as above. These are encoded and run by the differential test; only those in
`Instr.proved` (`Coverage.lean`) have theorems. -/
def _root_.Instr.inScope : Instr → Bool
  | .regular .W64 _ (.add dst src) | .regular .W64 _ (.sub dst src) | .regular .W64 _ (.adc dst src)
  | .regular .W64 _ (.sbb dst src) | .regular .W64 _ (.and dst src) | .regular .W64 _ (.or dst src)
  | .regular .W64 _ (.xor dst src) | .regular .W64 _ (.cmp dst src) =>
    dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.mul src) | .regular .W64 _ (.inc src) | .regular .W64 _ (.dec src)
  | .regular .W64 _ (.neg src) | .regular .W64 _ (.not src) => src.inScope
  | .regular .W64 _ (.test a b) => a.inScope && (match b with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.shld dst _ _) => dst.inScope
  | .regular .W64 _ (.jcc _ _) => true
  | .regular .W64 _ (.mov dst src) => dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)
  | .regular .W64 _ (.movsx dst src) | .regular .W64 _ (.movzx dst src) => dst.inScope && src.inScope
  | .regular .W64 _ (.lea _ m) => m.inScope
  | .regular .W64 _ (.cmovcc _ _ src) => src.inScope
  | .regular .W64 _ (.setcc _ dst) => dst.inScope
  | .regular .W64 _ (.bswap _) | .regular .W64 _ .cld | .regular .W64 _ .std => true
  | .regular .W64 _ (.push src) => match src with | .regOrMem s => s.inScope | .imm _ => true
  | .regular .W64 _ (.pop dst) => dst.inScope
  | .regular .W64 _ (.jmp t) | .regular .W64 _ (.call t) => t.inScope
  | .regular .W64 _ .ret => true
  | .avx .W64 _ (.paddd dst src) => dst.inScope && src.inScope
  | _ => false

/-- An assembler accepts `i`, with its constants valued by `val`. A `jcc` target is the constant
`relTo l`, the label's offset from the end of the instruction. Meaningful for instructions in
scope. -/
def _root_.Instr.isEncodable (i : Instr) (val : Val) : Bool :=
  match i with
  | .regular .W64 w (.add dst (.regOrMem src)) | .regular .W64 w (.sub dst (.regOrMem src))
  | .regular .W64 w (.adc dst (.regOrMem src)) | .regular .W64 w (.sbb dst (.regOrMem src))
  | .regular .W64 w (.and dst (.regOrMem src)) | .regular .W64 w (.or dst (.regOrMem src))
  | .regular .W64 w (.xor dst (.regOrMem src)) | .regular .W64 w (.cmp dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.add dst (.imm c)) | .regular .W64 w (.sub dst (.imm c))
  | .regular .W64 w (.adc dst (.imm c)) | .regular .W64 w (.sbb dst (.imm c))
  | .regular .W64 w (.and dst (.imm c)) | .regular .W64 w (.or dst (.imm c))
  | .regular .W64 w (.xor dst (.imm c)) | .regular .W64 w (.cmp dst (.imm c)) =>
    immOk w (val c) && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W64 w (.mul src) | .regular .W64 w (.inc src) | .regular .W64 w (.dec src)
  | .regular .W64 w (.neg src) | .regular .W64 w (.not src) => src.ok val && rexOk w src.needsRex src.isHigh
  | .regular .W64 w (.test a (.regOrMem b)) =>
    !(isMem a && isMem b) && a.ok val && b.ok val && rexOk w (a.needsRex || b.needsRex) (a.isHigh || b.isHigh)
  | .regular .W64 w (.test a (.imm c)) => immOk w (val c) && a.ok val && rexOk w a.needsRex a.isHigh
  | .regular .W64 w (.shld dst src count) =>
    -- `shld` has no 8-bit form; its count is `cl` or an 8-bit immediate.
    w != .W8 && dst.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh) &&
      (match count with
        | .cl => true
        | .imm8 c => match val c with | some v => -128 ≤ v.toInt ∧ v.toInt < 256 | none => false)
  | .regular .W64 _ (.jcc _ l) => match val (relTo l) with | some d => fitsSigned 32 d.toInt | none => false
  | .regular .W64 w (.mov dst (.regOrMem src)) =>
    !(isMem dst && isMem src) && dst.ok val && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  -- Into a register, a 64-bit `mov` takes any 64-bit value (`movabs`).
  | .regular .W64 w (.mov dst (.imm c)) =>
    (if w == .W64 && !isMem dst then (val c).isSome else immOk w (val c)) && dst.ok val &&
      rexOk w dst.needsRex dst.isHigh
  -- `movsx` and `movzx` widen from 8 or 16 bits into a register, and `movsx` also from 32 to 64
  -- bits (`movslq`). From a register to one of the same width, 16 bits for both and 32 bits for
  -- `movsx`, they copy (`66 0F BF`, `66 0F B7`, `63`); the memory forms exist too, but the assembler
  -- rejects Kraken's spelling of them (`movsww`, `movsll`).
  | .regular .W64 w (.movsx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && (w' != .W32 || w == .W64) ||
      ((w' == .W16 && w == .W16 || w' == .W32 && w == .W32) && !isMem src)) &&
      src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.movzx (w' := w') dst src) =>
    !isMem dst && (w'.bits < w.bits && w' != .W32 || (w' == .W16 && w == .W16 && !isMem src)) && src.ok val &&
      rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.lea dst m) => w != .W8 && m.ok val && rexOk w (dst.needsRex || m.needsRex) dst.isHigh
  | .regular .W64 w (.cmovcc _ dst src) =>
    w != .W8 && src.ok val && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)
  | .regular .W64 w (.setcc _ dst) => w == .W8 && dst.ok val && rexOk w dst.needsRex dst.isHigh
  | .regular .W64 w (.bswap dst) => (w == .W32 || w == .W64) && rexOk w dst.needsRex dst.isHigh
  | .regular .W64 _ .cld | .regular .W64 _ .std => true
  | .regular .W64 w (.push (.regOrMem src)) | .regular .W64 w (.pop src) => (w == .W64 || w == .W16) && src.ok val
  | .regular .W64 w (.push (.imm c)) => (w == .W64 || w == .W16) && immOk w (val c)
  | .regular .W64 _ (.jmp t) | .regular .W64 _ (.call t) => t.ok val
  | .regular .W64 _ .ret => true
  -- SSE2 `paddd` has one form, `xmm, xmm/m128`, and reaches `xmm0`..`xmm15` only.
  | .avx .W64 .W128 (.paddd (.avx (.xmm d)) src) =>
    d.num < 16 && (match src with | .avx (.xmm s) => s.num < 16 | .mem m => m.ok val)
  | _ => false

end KrakenSDM.Spec
