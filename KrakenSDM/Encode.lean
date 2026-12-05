module

public import KrakenSDM.Generated.Code
public import Kraken.X64.Semantics

/-!
# From a Kraken instruction to a spec form

`encode` gives, for a Kraken instruction in scope, one machine encoding of it: the bytes, the spec
form that decodes them, and the decoder outputs that form receives. This is the executable
counterpart of `Matches` in the statement file, and it is what the differential test uses to run
the same instruction on both sides.

It returns `none` for instructions that have no encoding, such as an index register `rsp` or a
high-byte register next to one that needs a REX prefix. Kraken's syntax admits these because an
assembler would reject them; the soundness theorem holds for them vacuously, and the
differential test counts them separately.

Constants (immediates, displacements, branch targets) may name labels, so their bytes depend on
where the program is placed. The encoder takes an evaluator `val : Val` giving each constant's
value, and writes values, never spellings; the statement passes Kraken's own evaluation at the
instruction's address (`ConstExpr.value`).

Structure: each instruction has a list of `Row`s, one per encoding, in the style of the SDM's
opcode tables: the spec form, the operand width, and where each operand goes (`Place`:
`ModRM.reg`, `ModRM.r/m`, `+r`, immediate). The opcode bytes, `/digit`, mandatory prefix and the
operand size the decoder reports come from the form's encoding string (`formRow`), not from the
row. Operands are encoded once, by `Place.apply`, for every instruction; a new instruction adds
rows, not code. `encodings i` is every encoding, and
`encode i choice` picks one, so that a test exercises them all.

Scope: the spike instructions, 64-bit address size, memory operands with a base register or
`rip`.
-/

@[expose] public section

namespace KrakenSDM.Spec

def _root_.Reg64.num : Reg64 → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def _root_.Reg64.all : Array Reg64 :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def _root_.RegMm.all : Array RegMm :=
  #[.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
    .mm15, .mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23, .mm24, .mm25, .mm26, .mm27,
    .mm28, .mm29, .mm30, .mm31]

/-- A vector register's number: `mm0`..`mm31` are declared in order. -/
def _root_.RegMm.num (r : RegMm) : Nat := r.ctorIdx

/-- A register's number, whether it needs a REX prefix, and whether it forbids one. -/
def regNum {w} : Reg w → Nat × Bool × Bool
  | .low r .W8 => (r.num, 4 ≤ r.num ∧ r.num < 8, false)
  | .low r _ => (r.num, false, false)
  | .ah => (4, false, true) | .ch => (5, false, true) | .dh => (6, false, true)
  | .bh => (7, false, true)

def leBytes (n v : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (v >>> (8 * i))

def fitsSigned (bits : Nat) (v : Int) : Bool := -(2 ^ (bits - 1) : Int) ≤ v ∧ v < 2 ^ (bits - 1)

/-- The value of each constant in an instruction, or `none` where it has none (an unresolved
label). -/
abbrev Val := ConstExpr → Option Int64

/-- The parts of an encoding. -/
structure Fields where
  osz : Bool := false
  rexW : Bool := false
  rexR : Nat := 0
  rexX : Nat := 0
  rexB : Nat := 0
  needRex : Bool := false
  noRex : Bool := false
  opcode : List UInt8
  /-- `mod`, `reg` and `r/m`, each without its REX extension. -/
  modrm : Option (Nat × Nat × Nat) := none
  /-- SIB byte and displacement. -/
  tail : List UInt8 := []
  imm : List UInt8 := []

def Fields.rex? (f : Fields) : Option (Option UInt8) :=
  let used := f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex
  if used && f.noRex then none
  else some (if used then some (UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB))
    else none)

/-- An encoded instruction: its bytes, the form that decodes them, and that form's inputs except
the address (`ipOffset` is where the bytes after the opcode and ModRM byte begin). -/
structure Enc where
  bytes : List UInt8
  form : FormName
  ipOffset : Nat
  fields : Fields
  operandSize : Int

def Fields.finish (f : Fields) (form : FormName) (operandSize : Int) : Option Enc := do
  let rex ← f.rex?
  let head := (if f.osz then [0x66] else []) ++ rex.toList ++ f.opcode ++
    (f.modrm.map fun (m, r, rm) => UInt8.ofNat (64 * m + 8 * r + rm)).toList
  return { bytes := head ++ f.tail ++ f.imm, form, ipOffset := head.length, fields := f, operandSize }

def scaleBits : Width → Nat | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3

/-- The `mod` field and displacement bytes for base register number `nb` and displacement `d`:
the shortest that holds `d` (none if it is zero, except for `rbp`/`r13`, whose `mod = 0` slot means
something else), or with `wide` always 32 bits. -/
def dispFields (nb : Nat) (wide : Bool) (d : Int) : Nat × List UInt8 :=
  if wide = false ∧ d = 0 ∧ nb % 8 ≠ 5 then (0, [])
  else if wide = false ∧ fitsSigned 8 d then (1, leBytes 1 (d % 256).toNat)
  else (2, leBytes 4 (d % 2 ^ 32).toNat)

/-- A memory operand in `ModRM.r/m`: (mod, r/m, REX.B, REX.X, SIB and displacement bytes), with
the displacement's value from `val`. A `rip` base takes a 32-bit displacement relative to the end
of the instruction, which is what Kraken's `rip`-relative displacement already is.

With a base register, `dispFields`. An assembler uses the 32-bit form (`wide`) whenever the
displacement names a label, since the value is only known to the linker. -/
def memFields (val : Val) (wide : Bool) (m : AddrExpr) : Option (Nat × Nat × Nat × Nat × List UInt8) := do
  let d := (← val m.disp).toInt
  guard (fitsSigned 32 d)
  match m.base, m.idx with
  | some .rip, none => some (0, 5, 0, 0, leBytes 4 (d % 2 ^ 32).toNat)
  | some (.reg b), idx =>
    let nb := b.num
    let (mod, disp) := dispFields nb wide d
    match idx with
    | none =>
      if nb % 8 = 4 then some (mod, 4, nb / 8, 0, [UInt8.ofNat (0x20 + nb % 8)] ++ disp)
      else some (mod, nb % 8, nb / 8, 0, disp)
    | some ⟨i, sc⟩ =>
      guard (i != .rsp)
      let ni := i.num
      some (mod, 4, nb / 8, ni / 8, [UInt8.ofNat (64 * scaleBits sc + 8 * (ni % 8) + nb % 8)] ++ disp)
  | _, _ => none

def isMem {w} : RegOrMem w → Bool | .mem _ => true | .reg _ => false

/-- An immediate operand for an instruction of width `w`, if an assembler accepts it: its bytes in
the short (sign-extended 8-bit) encoding, if there is one, and in the full one. -/
def immFields (w : Width) (v : Int64) : Option (Option (List UInt8) × List UInt8) := do
  let x := v.toInt
  if w == .W64 then guard (fitsSigned 32 x) else guard (-(2 ^ (w.bits - 1) : Int) ≤ x ∧ x < 2 ^ w.bits)
  let t : BitVec w.bits := v.toBitVec.truncate _
  let short := if (t.truncate 8).signExtend w.bits == t then some (leBytes 1 t.toNat) else none
  let full := leBytes (min w.bytes 4) t.toNat
  return (if w == .W8 then some full else short, full)

/-- Where one operand goes in an encoding: the SDM's "Op/En" column, one operand at a time. -/
inductive Place
  /-- A register in `ModRM.reg` (and `REX.R`). -/
  | reg (n : Nat) (needRex noRex : Bool)
  /-- A register in `ModRM.r/m` (and `REX.B`), with `mod = 3`. -/
  | rmReg (n : Nat) (needRex noRex : Bool)
  /-- A memory operand in `ModRM.r/m`, with SIB byte and displacement as needed. -/
  | rmMem (m : AddrExpr)
  /-- A register in the low three bits of the opcode byte (and `REX.B`), the SDM's `+r`. -/
  | opReg (n : Nat) (needRex noRex : Bool)
  /-- An opcode extension in `ModRM.reg` (the SDM's `/digit`). -/
  | digit (n : Nat)
  /-- Immediate or relative-displacement bytes, after everything else. -/
  | imm (bytes : List UInt8)

/-- A general-purpose register, in `ModRM.reg`. -/
def Place.ofReg {w} (r : Reg w) : Place := let (n, need, no) := regNum r; .reg n need no

/-- A general-purpose register, in the opcode byte (`+r`). -/
def Place.ofOpReg {w} (r : Reg w) : Place := let (n, need, no) := regNum r; .opReg n need no

/-- A register or memory operand, in `ModRM.r/m`. -/
def Place.ofRm {w} : RegOrMem w → Place
  | .reg r => let (n, need, no) := regNum r; .rmReg n need no
  | .mem m => .rmMem m

/-- `op` with the low three bits of its last byte set to `n % 8`. -/
def setLow (op : List UInt8) (n : Nat) : List UInt8 :=
  op.dropLast ++ [UInt8.ofNat ((op.getLast?.getD 0).toNat / 8 * 8 + n % 8)]

/-- Add an operand to the fields. Fails if the operand cannot be encoded (`memFields`). -/
def Place.apply (val : Val) (wide : Bool) (f : Fields) : Place → Option Fields
  | .reg n need no =>
    let (mod, _, rm) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (mod, n % 8, rm), rexR := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .rmReg n need no =>
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (3, r, n % 8), rexB := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .rmMem m => do
    let (mod, rm, b, x, tail) ← memFields val wide m
    let (_, r, _) := f.modrm.getD (0, 0, 0)
    return { f with modrm := some (mod, r, rm), rexB := b, rexX := x, tail }
  | .opReg n need no =>
    some { f with opcode := setLow f.opcode n, rexB := n / 8, needRex := f.needRex || need,
                  noRex := f.noRex || no }
  | .digit n =>
    let (mod, _, rm) := f.modrm.getD (0, 0, 0)
    some { f with modrm := some (mod, n, rm) }
  | .imm bytes => some { f with imm := bytes }

/-- One encoding of an instruction: prefixes and opcode, where each operand goes, the spec form
that decodes the result, and the operand size the decoder reports. -/
structure Row where
  base : Fields
  places : List Place
  form : FormName
  operandSize : Int

def Row.encode (val : Val) (wide : Bool) (r : Row) : Option Enc := do
  let f ← r.places.foldlM (Place.apply val wide) r.base
  f.finish r.form r.operandSize

/-- The escape bytes before the opcode byte in opcode map `m`: none for the one-byte map, `0F` for
the two-byte map, and `none` for maps out of scope. -/
def escOf : Instruction_Map → Option (List UInt8)
  | .Map_Legacy_0 => some []
  | .Map_Legacy_1 => some [0x0F]
  | _ => none

/-- A form's opcode bytes, from its encoding string: its map's escape bytes, then its opcode byte
(for a `+r` opcode, with the register bits clear). -/
def FormName.opcodeBytes (f : FormName) : List UInt8 :=
  (escOf f.encoding.map).getD [] ++ [UInt8.ofNat f.encoding.opcode]

/-- A form's `/digit`, from its encoding string, as a place: an opcode extension in `ModRM.reg`. -/
def FormName.digits (f : FormName) : List Place :=
  match f.encoding.modrm with
  | some (some n) => [.digit n]
  | _ => []

/-- The operand size `decodeForm` computes for a form from the prefixes' size `os`. -/
def FormEncoding.sizeFor (enc : FormEncoding) (os : Int) : Int :=
  enc.operandSize.getD (if enc.default64 && os == 32 then 64 else os)

/-- The row of form `form` with operands at `places`, with an operand-size prefix if `osz` and
`REX.W` if `rexW`. Everything else comes from the form's encoding string: the opcode bytes, the
`/digit`, a mandatory `66`, and the operand size the decoder reports. -/
def formRow (form : FormName) (osz rexW : Bool) (places : List Place) : Row :=
  let osz := osz || form.encoding.mandatoryPrefix == some 0x66
  { base := { opcode := form.opcodeBytes, osz, rexW }, places := form.digits ++ places, form,
    operandSize := form.encoding.sizeFor (if rexW then 64 else if osz then 16 else 32) }

/-- The row of form `form` at operand width `w`: operand-size prefix for 16 bits, `REX.W` for 64. -/
def row (w : Width) (form : FormName) (places : List Place) : Row :=
  formRow form (w == .W16) (w == .W64) places

/-- The row of form `form`, whose operand size defaults to 64 bits (`push`, `pop`, `call`, `jmp`,
`ret`), at operand width `w`: operand-size prefix for 16 bits, and no `REX.W`, which assemblers
omit. -/
def row64 (w : Width) (form : FormName) (places : List Place) : Row :=
  formRow form (w == .W16) false places

/-- The row of a form whose operand size the prefixes do not select (`setcc`, relative branches,
`cld`, `std`, `paddd`): no operand-size prefix and no `REX.W`. -/
def row0 (form : FormName) (places : List Place) : Row :=
  formRow form false false places

/-- The forms of a two-operand ALU operation (`add`, `sub`, `adc`, `sbb`, `and`, `or`, `xor`, `cmp`), in
the order of `aluRows`. -/
structure AluOp where
  rr8_00 : FormName
  rr8_02 : FormName
  rrv_01 : FormName
  rrv_03 : FormName
  mr8 : FormName
  mrv : FormName
  rm8 : FormName
  rmv : FormName
  ri8 : FormName
  mi8 : FormName
  rivb : FormName
  mivb : FormName
  rivz : FormName
  mivz : FormName
  al : FormName
  ax : FormName

def AluOp.add : AluOp :=
  ⟨.ADD_GPR8_GPR8_00, .ADD_GPR8_GPR8_02, .ADD_GPRv_GPRv_01, .ADD_GPRv_GPRv_03, .ADD_MEMb_GPR8,
    .ADD_MEMv_GPRv, .ADD_GPR8_MEMb, .ADD_GPRv_MEMv, .ADD_GPR8_IMMb_80r0, .ADD_MEMb_IMMb_80r0, .ADD_GPRv_IMMb,
    .ADD_MEMv_IMMb, .ADD_GPRv_IMMz, .ADD_MEMv_IMMz, .ADD_AL_IMMb, .ADD_OrAX_IMMz⟩

def AluOp.sub : AluOp :=
  ⟨.SUB_GPR8_GPR8_28, .SUB_GPR8_GPR8_2A, .SUB_GPRv_GPRv_29, .SUB_GPRv_GPRv_2B, .SUB_MEMb_GPR8,
    .SUB_MEMv_GPRv, .SUB_GPR8_MEMb, .SUB_GPRv_MEMv, .SUB_GPR8_IMMb_80r5, .SUB_MEMb_IMMb_80r5, .SUB_GPRv_IMMb,
    .SUB_MEMv_IMMb, .SUB_GPRv_IMMz, .SUB_MEMv_IMMz, .SUB_AL_IMMb, .SUB_OrAX_IMMz⟩

def AluOp.adc : AluOp :=
  ⟨.ADC_GPR8_GPR8_10, .ADC_GPR8_GPR8_12, .ADC_GPRv_GPRv_11, .ADC_GPRv_GPRv_13, .ADC_MEMb_GPR8,
    .ADC_MEMv_GPRv, .ADC_GPR8_MEMb, .ADC_GPRv_MEMv, .ADC_GPR8_IMMb_80r2, .ADC_MEMb_IMMb_80r2, .ADC_GPRv_IMMb,
    .ADC_MEMv_IMMb, .ADC_GPRv_IMMz, .ADC_MEMv_IMMz, .ADC_AL_IMMb, .ADC_OrAX_IMMz⟩

def AluOp.sbb : AluOp :=
  ⟨.SBB_GPR8_GPR8_18, .SBB_GPR8_GPR8_1A, .SBB_GPRv_GPRv_19, .SBB_GPRv_GPRv_1B, .SBB_MEMb_GPR8,
    .SBB_MEMv_GPRv, .SBB_GPR8_MEMb, .SBB_GPRv_MEMv, .SBB_GPR8_IMMb_80r3, .SBB_MEMb_IMMb_80r3, .SBB_GPRv_IMMb,
    .SBB_MEMv_IMMb, .SBB_GPRv_IMMz, .SBB_MEMv_IMMz, .SBB_AL_IMMb, .SBB_OrAX_IMMz⟩

def AluOp.and : AluOp :=
  ⟨.AND_GPR8_GPR8_20, .AND_GPR8_GPR8_22, .AND_GPRv_GPRv_21, .AND_GPRv_GPRv_23, .AND_MEMb_GPR8,
    .AND_MEMv_GPRv, .AND_GPR8_MEMb, .AND_GPRv_MEMv, .AND_GPR8_IMMb_80r4, .AND_MEMb_IMMb_80r4, .AND_GPRv_IMMb,
    .AND_MEMv_IMMb, .AND_GPRv_IMMz, .AND_MEMv_IMMz, .AND_AL_IMMb, .AND_OrAX_IMMz⟩

def AluOp.or : AluOp :=
  ⟨.OR_GPR8_GPR8_08, .OR_GPR8_GPR8_0A, .OR_GPRv_GPRv_09, .OR_GPRv_GPRv_0B, .OR_MEMb_GPR8,
    .OR_MEMv_GPRv, .OR_GPR8_MEMb, .OR_GPRv_MEMv, .OR_GPR8_IMMb_80r1, .OR_MEMb_IMMb_80r1, .OR_GPRv_IMMb,
    .OR_MEMv_IMMb, .OR_GPRv_IMMz, .OR_MEMv_IMMz, .OR_AL_IMMb, .OR_OrAX_IMMz⟩

def AluOp.xor : AluOp :=
  ⟨.XOR_GPR8_GPR8_30, .XOR_GPR8_GPR8_32, .XOR_GPRv_GPRv_31, .XOR_GPRv_GPRv_33, .XOR_MEMb_GPR8,
    .XOR_MEMv_GPRv, .XOR_GPR8_MEMb, .XOR_GPRv_MEMv, .XOR_GPR8_IMMb_80r6, .XOR_MEMb_IMMb_80r6, .XOR_GPRv_IMMb,
    .XOR_MEMv_IMMb, .XOR_GPRv_IMMz, .XOR_MEMv_IMMz, .XOR_AL_IMMb, .XOR_OrAX_IMMz⟩

def AluOp.cmp : AluOp :=
  ⟨.CMP_GPR8_GPR8_38, .CMP_GPR8_GPR8_3A, .CMP_GPRv_GPRv_39, .CMP_GPRv_GPRv_3B, .CMP_MEMb_GPR8,
    .CMP_MEMv_GPRv, .CMP_GPR8_MEMb, .CMP_GPRv_MEMv, .CMP_GPR8_IMMb_80r7, .CMP_MEMb_IMMb_80r7, .CMP_GPRv_IMMb,
    .CMP_MEMv_IMMb, .CMP_GPRv_IMMz, .CMP_MEMv_IMMz, .CMP_AL_IMMb, .CMP_OrAX_IMMz⟩

/-- The rows for a two-operand ALU operation `op dst, src`. -/
def aluRows (op : AluOp) (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : List Row :=
  let b := w == .W8
  match dst, src with
  | .reg d, .regOrMem (.reg s) =>
    [row w (if b then op.rr8_00 else op.rrv_01) [.ofReg s, .ofRm (.reg d)],
     row w (if b then op.rr8_02 else op.rrv_03) [.ofReg d, .ofRm (.reg s)]]
  | .mem m, .regOrMem (.reg s) => [row w (if b then op.mr8 else op.mrv) [.ofReg s, .rmMem m]]
  | .reg d, .regOrMem (.mem m) => [row w (if b then op.rm8 else op.rmv) [.ofReg d, .rmMem m]]
  | .mem _, .regOrMem (.mem _) => []
  | dst, .imm c =>
    match (val c).bind (immFields w) with
    | none => []
    | some (short, full) =>
      let mem := isMem dst
      let generic := if b then
          [row w (if mem then op.mi8 else op.ri8) [.ofRm dst, .imm full]]
        else
          (short.toList.map fun s => row w (if mem then op.mivb else op.rivb) [.ofRm dst, .imm s]) ++
          [row w (if mem then op.mivz else op.rivz) [.ofRm dst, .imm full]]
      let acc := match dst with
        | .reg (.low .rax _) => [row w (if b then op.al else op.ax) [.imm full]]
        | _ => []
      generic ++ acc

/-- The rows for `mul src`. -/
def mulRows (w : Width) (src : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem src with
    | true, false => .MUL_GPR8 | true, true => .MUL_MEMb
    | false, false => .MUL_GPRv | false, true => .MUL_MEMv) [.ofRm src]]

/-- A one-operand operation on `ModRM.r/m` (`inc`, `dec`, `neg`, `not`): its four forms. -/
structure UnOp where
  r8 : FormName
  m8 : FormName
  rv : FormName
  mv : FormName

def UnOp.inc : UnOp := ⟨.INC_GPR8, .INC_MEMb, .INC_GPRv_FFr0, .INC_MEMv⟩
def UnOp.dec : UnOp := ⟨.DEC_GPR8, .DEC_MEMb, .DEC_GPRv_FFr1, .DEC_MEMv⟩
def UnOp.neg : UnOp := ⟨.NEG_GPR8, .NEG_MEMb, .NEG_GPRv, .NEG_MEMv⟩
def UnOp.not : UnOp := ⟨.NOT_GPR8, .NOT_MEMb, .NOT_GPRv, .NOT_MEMv⟩

/-- The row for a one-operand operation on `dst`. -/
def unRows (op : UnOp) (w : Width) (dst : RegOrMem w) : List Row :=
  [row w (match w == .W8, isMem dst with
    | true, false => op.r8 | true, true => op.m8 | false, false => op.rv | false, true => op.mv) [.ofRm dst]]

/-- The rows for `test a, b`. `TEST` has only `84`/`85 /r` with `a` in `ModRM.r/m`; with `a` a
register and `b` memory, the operands swap, which an AND that writes nothing allows. The `F6 /1`
and `F7 /1` forms are aliases assemblers do not emit. -/
def testRows (val : Val) (w : Width) (a : RegOrMem w) (b : Operand w) : List Row :=
  let w8 := w == .W8
  let rr (r : Reg w) (o : RegOrMem w) :=
    [row w (match w8, isMem o with
        | true, false => .TEST_GPR8_GPR8 | true, true => .TEST_MEMb_GPR8
        | false, false => .TEST_GPRv_GPRv | false, true => .TEST_MEMv_GPRv) [.ofReg r, .ofRm o]]
  match a, b with
  | o, .regOrMem (.reg r) => rr r o
  | .reg r, .regOrMem (.mem m) => rr r (.mem m)
  | .mem _, .regOrMem (.mem _) => []
  | o, .imm c =>
    match (val c).bind (immFields w) with
    | none => []
    | some (_, full) =>
      [row w (match w8, isMem o with
          | true, false => .TEST_GPR8_IMMb_F6r0 | true, true => .TEST_MEMb_IMMb_F6r0
          | false, false => .TEST_GPRv_IMMz_F7r0 | false, true => .TEST_MEMv_IMMz_F7r0) [.ofRm o, .imm full]] ++
      match o with
      | .reg (.low .rax _) => [row w (if w8 then .TEST_AL_IMMb else .TEST_OrAX_IMMz) [.imm full]]
      | _ => []

/-- The rows for `shld dst, src, count`. -/
def shldRows (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) : List Row :=
  if w == .W8 then [] else
  let mem := isMem dst
  match count with
  | .cl => [row w (if mem then .SHLD_MEMv_GPRv_CL else .SHLD_GPRv_GPRv_CL) [.ofReg src, .ofRm dst]]
  | .imm8 c =>
    match val c with
    | some v =>
      if -128 ≤ v.toInt ∧ v.toInt < 256 then
        [row w (if mem then .SHLD_MEMv_GPRv_IMMb else .SHLD_GPRv_GPRv_IMMb)
          [.ofReg src, .ofRm dst, .imm (leBytes 1 (v.toInt % 256).toNat)]]
      else []
    | none => []

/-- The rows for `paddd dst, src`: SSE2 `66 0F FE /r`, for `xmm0`..`xmm15` (the AVX forms are out
of scope). The `66` prefix is the form's mandatory prefix; the spec's decoder still counts it as an
operand-size prefix, so it reports operand size 16 (PADDD does not read it). -/
def padddRows : (aw : AvxWidth) → AvxDst aw → AvxRegOrMem aw → List Row
  | .W128, .avx (.xmm d), src =>
    let (s, form) : Option Place × FormName := match src with
      | .avx (.xmm s) => (if s.num < 16 then some (.rmReg s.num false false) else none, .PADDD_XMMdq_XMMdq)
      | .mem m => (some (.rmMem m), .PADDD_XMMdq_MEMdq)
    if d.num < 16 then s.toList.map fun s => row0 form [.reg d.num false false, s] else []
  | _, _, _ => []

def _root_.CondCode.nibble : CondCode → Nat
  | .o => 0 | .no => 1 | .c => 2 | .nc => 3 | .z => 4 | .nz => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

def _root_.CondCode.formStem : CondCode → String
  | .o => "JO" | .no => "JNO" | .c => "JB" | .nc => "JNB" | .z => "JZ" | .nz => "JNZ"
  | .be => "JBE" | .a => "JNBE" | .s => "JS" | .ns => "JNS" | .p => "JP" | .np => "JNP"
  | .l => "JL" | .ge => "JNL" | .le => "JLE" | .g => "JNLE"

/-- The condition in the spec's `CMOVcc` and `SETcc` form names. -/
def _root_.CondCode.stem : CondCode → String
  | .o => "O" | .no => "NO" | .c => "B" | .nc => "NB" | .z => "Z" | .nz => "NZ"
  | .be => "BE" | .a => "NBE" | .s => "S" | .ns => "NS" | .p => "P" | .np => "NP"
  | .l => "L" | .ge => "NL" | .le => "LE" | .g => "NLE"

/-- The rows for `mov dst, src`: `88`/`89 /r` with the source in `ModRM.reg`, `8A`/`8B /r` with
the destination there, and for an immediate `C6`/`C7 /0` (at 64 bits a sign-extended 32-bit
value) and, into a register, `B0+r`/`B8+r` (at 64 bits a full 64-bit value). -/
def movRows (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : List Row :=
  let b := w == .W8
  match dst, src with
  | .reg d, .regOrMem (.reg s) =>
    [row w (if b then .MOV_GPR8_GPR8_88 else .MOV_GPRv_GPRv_89) [.ofReg s, .ofRm (.reg d)],
     row w (if b then .MOV_GPR8_GPR8_8A else .MOV_GPRv_GPRv_8B) [.ofReg d, .ofRm (.reg s)]]
  | .mem m, .regOrMem (.reg s) => [row w (if b then .MOV_MEMb_GPR8_1 else .MOV_MEMv_GPRv_1) [.ofReg s, .rmMem m]]
  | .reg d, .regOrMem (.mem m) => [row w (if b then .MOV_GPR8_MEMb_1 else .MOV_GPRv_MEMv_1) [.ofReg d, .rmMem m]]
  | .mem _, .regOrMem (.mem _) => []
  | dst, .imm c =>
    match val c with
    | none => []
    | some v =>
      let generic := match immFields w v with
        | none => []
        | some (_, full) =>
          [row w (match b, isMem dst with
            | true, false => .MOV_GPR8_IMMb_C6r0 | true, true => .MOV_MEMb_IMMb_1
            | false, false => .MOV_GPRv_IMMz | false, true => .MOV_MEMv_IMMz_1) [.ofRm dst, .imm full]]
      let short := match dst with
        | .reg d =>
          let imm := if w == .W64 then some (leBytes 8 v.toBitVec.toNat) else (immFields w v).map (·.2)
          imm.toList.map fun bs => row w (if b then .MOV_GPR8_IMMb_B0 else .MOV_GPRv_IMMv) [.ofOpReg d, .imm bs]
        | .mem _ => []
      generic ++ short

/-- The rows for `movsx dst, src` (`sx`) or `movzx dst, src`, from width `w'` to `w`: `0F BE`/`0F BF`
(`0F B6`/`0F B7`) /r, and `63 /r` for `movsx` from 32 bits. The spec splits a 16-bit memory
source by operand size, and the form must be the one whose operand size the prefixes select. -/
def movxRows (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') : List Row :=
  match dst with
  | .mem _ => []
  | .reg d =>
    let mem := isMem src
    let form : Option FormName := match sx, w', w, mem with
      | true, .W8, .W16, false | true, .W8, .W32, false | true, .W8, .W64, false => some .MOVSX_GPRv_GPR8
      | true, .W8, .W16, true | true, .W8, .W32, true | true, .W8, .W64, true => some .MOVSX_GPRv_MEMb_1
      | true, .W16, .W16, false | true, .W16, .W32, false | true, .W16, .W64, false => some .MOVSX_GPRv_GPR16
      | true, .W16, .W32, true => some .MOVSX_GPR32_MEMw_0
      | true, .W16, .W64, true => some .MOVSX_GPR64_MEMw_0
      | true, .W32, .W32, false | true, .W32, .W64, false => some .MOVSXD_GPRv_GPRz
      | true, .W32, .W64, true => some .MOVSXD_GPR64_MEMd_0
      | false, .W8, .W16, false | false, .W8, .W32, false | false, .W8, .W64, false => some .MOVZX_GPRv_GPR8
      | false, .W8, .W16, true | false, .W8, .W32, true | false, .W8, .W64, true => some .MOVZX_GPRv_MEMb_1
      | false, .W16, .W16, false | false, .W16, .W32, false | false, .W16, .W64, false => some .MOVZX_GPRv_GPR16
      | false, .W16, .W32, true => some .MOVZX_GPR32_MEMw_0
      | false, .W16, .W64, true => some .MOVZX_GPR64_MEMw_0
      | _, _, _, _ => none
    form.toList.map fun f => row w f [.ofReg d, .ofRm src]

/-- The row for `lea dst, m`: `8D /r`, at 16 bits or more. -/
def leaRows (w : Width) (dst : Reg w) (m : AddrExpr) : List Row :=
  if w == .W8 then [] else [row w .LEA_GPRv_AGEN [.ofReg dst, .rmMem m]]

/-- The row for `cmovcc dst, src`: `0F 40+cc /r`, at 16 bits or more. -/
def cmovRows (cc : CondCode) (w : Width) (dst : Reg w) (src : RegOrMem w) : List Row :=
  if w == .W8 then [] else
  (FormName.ofName? s!"CMOV{cc.stem}_GPRv_{if isMem src then "MEMv" else "GPRv"}").toList.map fun form =>
    row w form [.ofReg dst, .ofRm src]

/-- The row for `setcc dst`: `0F 90+cc`, at 8 bits. The form has no `/digit`; `ModRM.reg` is 0, as
assemblers emit it. -/
def setRows (cc : CondCode) (w : Width) (dst : Dst w) : List Row :=
  if w != .W8 then [] else
  (FormName.ofName? s!"SET{cc.stem}_{if isMem dst then "MEMb" else "GPR8"}").toList.map fun form =>
    row0 form [.digit 0, .ofRm dst]

/-- The row for `bswap dst`: `0F C8+r`, at 32 or 64 bits. -/
def bswapRows (w : Width) (dst : Reg w) : List Row :=
  if w == .W32 || w == .W64 then [row w .BSWAP_GPRv [.ofOpReg dst]] else []

/-- The rows for `jcc cc label`, where `rel` is the label's offset from the end of the instruction:
`rel8` if it fits, and `rel32`. -/
def jccRows (cc : CondCode) (rel : Option Int64) : List Row :=
  match rel with
  | none => []
  | some rel =>
    let disp := rel.toInt
    let short := if fitsSigned 8 disp then
        (FormName.ofName? s!"{cc.formStem}_RELBRb_0").toList.map fun form =>
          row0 form [.imm (leBytes 1 (disp % 256).toNat)]
      else []
    let near := if fitsSigned 32 disp then
        (FormName.ofName? s!"{cc.formStem}_RELBRd_0").toList.map fun form =>
          row0 form [.imm (leBytes 4 (disp % 2 ^ 32).toNat)]
      else []
    short ++ near

/-- The rows for `push src`, at 64 or 16 bits: `50+r` and `FF /6` for a register, `FF /6` for
memory, and `6A ib` (if the value fits) and `68 iz` for an immediate (at 64 bits a sign-extended
32-bit value). The forms default to operand size 64, so `row` gives them no `REX.W`. -/
def pushRows (val : Val) (w : Width) (src : Operand w) : List Row :=
  if !(w == .W64 || w == .W16) then [] else
  match src with
  | .regOrMem (.reg r) => [row64 w .PUSH_GPRv_50_0 [.ofOpReg r], row64 w .PUSH_GPRv_FFr6 [.ofRm (.reg r)]]
  | .regOrMem (.mem m) => [row64 w .PUSH_MEMv [.rmMem m]]
  | .imm c =>
    match (val c).bind (immFields w) with
    | none => []
    | some (short, full) =>
      short.toList.map (fun bs => row64 w .PUSH_IMMb [.imm bs]) ++ [row64 w .PUSH_IMMz [.imm full]]

/-- The rows for `pop dst`, at 64 or 16 bits: `58+r` and `8F /0` for a register, `8F /0` for
memory. -/
def popRows (w : Width) (dst : Dst w) : List Row :=
  if !(w == .W64 || w == .W16) then [] else
  match dst with
  | .reg r => [row64 w .POP_GPRv_58_0 [.ofOpReg r], row64 w .POP_GPRv_8F [.ofRm (.reg r)]]
  | .mem m => [row64 w .POP_MEMv [.rmMem m]]

/-- The rows for `jmp t` (`call` with `call`): a relative target `rel` (an offset from the end of
the instruction) as `EB cb` if it fits (not for `call`) and `E9 cd` (`E8 cd`); a register or memory
operand as `FF /4` (`FF /2`). -/
def branchRows (val : Val) (call : Bool) (t : RelRegOrMem) : List Row :=
  match t with
  | .rel c =>
    match val c with
    | none => []
    | some rel =>
      let disp := rel.toInt
      (if !call && fitsSigned 8 disp then [row0 .JMP_RELBRb_1 [.imm (leBytes 1 (disp % 256).toNat)]] else []) ++
      (if fitsSigned 32 disp then
        [row0 (if call then .CALL_NEAR_RELBRd else .JMP_RELBRd) [.imm (leBytes 4 (disp % 2 ^ 32).toNat)]]
       else [])
  | .reg r => [row64 .W64 (if call then .CALL_NEAR_GPRv else .JMP_GPRv) [.ofRm (.reg r)]]
  | .mem m => [row64 .W64 (if call then .CALL_NEAR_MEMv else .JMP_MEMv) [.rmMem m]]

/-- The offset of label `l` from the end of the instruction, as a constant. -/
def relTo (l : Label) : ConstExpr := .sub (.label l) .after_current_instruction

/-- The ways the encoder knows to encode `i`, with constants valued by `val`. Empty for
instructions out of scope or with no encoding. -/
def rows (i : Instr) (val : Val) : List Row :=
  match i with
  | .regular .W64 w (.add dst src) => aluRows .add val w dst src
  | .regular .W64 w (.sub dst src) => aluRows .sub val w dst src
  | .regular .W64 w (.adc dst src) => aluRows .adc val w dst src
  | .regular .W64 w (.sbb dst src) => aluRows .sbb val w dst src
  | .regular .W64 w (.and dst src) => aluRows .and val w dst src
  | .regular .W64 w (.or dst src) => aluRows .or val w dst src
  | .regular .W64 w (.xor dst src) => aluRows .xor val w dst src
  | .regular .W64 w (.cmp a b) => aluRows .cmp val w a b
  | .regular .W64 w (.inc d) => unRows .inc w d
  | .regular .W64 w (.dec d) => unRows .dec w d
  | .regular .W64 w (.neg d) => unRows .neg w d
  | .regular .W64 w (.not d) => unRows .not w d
  | .regular .W64 w (.test a b) => testRows val w a b
  | .regular .W64 w (.mul src) => mulRows w src
  | .regular .W64 w (.mov dst src) => movRows val w dst src
  | .regular .W64 w (.movsx (w' := w') dst src) => movxRows true w w' dst src
  | .regular .W64 w (.movzx (w' := w') dst src) => movxRows false w w' dst src
  | .regular .W64 w (.lea dst m) => leaRows w dst m
  | .regular .W64 w (.cmovcc cc dst src) => cmovRows cc w dst src
  | .regular .W64 w (.setcc cc dst) => setRows cc w dst
  | .regular .W64 w (.bswap dst) => bswapRows w dst
  | .regular .W64 _ .cld => [row0 .CLD []]
  | .regular .W64 _ .std => [row0 .STD []]
  | .regular .W64 w (.shld dst src count) => shldRows val w dst src count
  | .regular .W64 _ (.jcc cc l) => jccRows cc (val (relTo l))
  | .regular .W64 w (.push src) => pushRows val w src
  | .regular .W64 w (.pop dst) => popRows w dst
  | .regular .W64 _ (.jmp t) => branchRows val false t
  | .regular .W64 _ (.call t) => branchRows val true t
  | .regular .W64 _ .ret => [row64 .W64 .RET_NEAR []]
  | .avx .W64 aw (.paddd dst src) => padddRows aw dst src
  | _ => []

/-- A row's encodings: with the shortest displacement, and with a 32-bit one if that differs. -/
def Row.encodings (val : Val) (r : Row) : List Enc :=
  match r.encode val false, r.encode val true with
  | some a, some b => if a.bytes == b.bytes then [a] else [a, b]
  | a, b => a.toList ++ b.toList

/-- Every encoding of `i` the encoder knows. -/
def encodings (i : Instr) (val : Val) : List Enc := (rows i val).flatMap (Row.encodings val)

/-- One encoding of `i`, if it is in scope and encodable: `choice` picks among `encodings`. -/
def encode (i : Instr) (choice : Nat) (val : Val) : Option Enc :=
  let es := encodings i val
  es[choice % es.length]?

theorem mem_of_encode {i : Instr} {choice : Nat} {val : Val} {e : Enc}
    (h : encode i choice val = some e) : e ∈ encodings i val :=
  List.mem_of_getElem? h

/-- Every encoding comes from a row of `i`, with the shortest or a 32-bit displacement. -/
theorem mem_encodings {i : Instr} {val : Val} {e : Enc} (h : e ∈ encodings i val) :
    ∃ r ∈ rows i val, ∃ wide, r.encode val wide = some e := by
  simp only [encodings, List.mem_flatMap] at h
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, ?_⟩
  simp only [Row.encodings] at he
  cases h0 : r.encode val false <;> cases h1 : r.encode val true <;> simp only [h0, h1] at he
  · simp at he
  · exact ⟨true, by simp at he; simp [he, h1]⟩
  · exact ⟨false, by simp at he; simp [he, h0]⟩
  · split at he
    · exact ⟨false, by simp at he; simp [he, h0]⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨false, h0⟩
      · exact ⟨true, by simp at he; simp [he, h1]⟩

end KrakenSDM.Spec
