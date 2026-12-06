import Scc.Be.Term
import Scc.IR.StackMap
import Kraken.X64.Syntax

/-!
# Keyed forms of the checker's inputs (untrusted)

The kernel compares strings slowly (each literal is unfolded and UTF-8 encoded), and the IR
and Kraken's syntax name registers, labels and symbols by strings.  The checker therefore
works on keyed copies: `KFunc` is an IR function with every register, label and symbol
replaced by its key (`Scc.Be.key`; labels by the key of their machine spelling
`.L<fn>.<label>`), and `KD` a directive with its label, or its jump or call target, keyed.
`prep` makes them, one key per occurrence; a certificate can state the keyed literals and
check `prep … = …` once, in a declaration of its own.
-/

namespace Scc.Be

/-- The machine spelling of IR label `l` of function `fn`. -/
def mkLabel (fn l : String) : String := ".L" ++ fn ++ "." ++ l

inductive KOp where
  | reg (r : Nat)
  | imm (v : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive KInst where
  | mov (d : Nat) (s : KOp)
  | bin (op : IR.BinOp) (d : Nat) (a b : KOp)
  | un (op : IR.UnOp) (d : Nat) (a : KOp)
  | ext (sg : Bool) (w : Nat) (d : Nat) (a : KOp)
  | setc (c : IR.Cond) (d : Nat) (a b : KOp)
  | select (c : IR.Cond) (d : Nat) (a b t f : KOp)
  | addChk (d : Nat) (a b : KOp)
  | subSat (d : Nat) (a b : KOp)
  | la (d : Nat) (s : Nat)
  | getTp (d : Nat)
  | load (w : Nat) (d : Nat) (base : Nat) (disp : Int)
  | store (w : Nat) (base : Nat) (disp : Int) (v : KOp)
  | rmw (op : Nat) (d : Nat) (base : Nat) (disp : Int) (v : KOp)
  | fence (f : Nat)
  | call (ds : List Nat) (f : Nat) (args : List KOp)
  | syscall (d : Nat) (nr : Nat) (args : List KOp)
  /-- Out of the checker's domain. -/
  | other (what : String)
  deriving DecidableEq, Repr, Inhabited

inductive KTerm where
  | ret (vs : List KOp)
  | jmp (l : Nat)
  | br (c : IR.Cond) (a b : KOp) (t f : Nat)
  | tail (f : Nat) (args : List KOp)
  | unreachable
  | other (what : String)
  deriving DecidableEq, Repr, Inhabited

structure KBlock where
  label : Nat
  insts : List KInst
  term : KTerm
  deriving DecidableEq, Repr, Inhabited

structure KFunc where
  name : Nat
  params : List Nat
  blocks : List KBlock
  /-- `heapRegs ++ stackRegs`. -/
  refRegs : List Nat
  devRegs : List Nat
  deriving DecidableEq, Repr, Inhabited

def kop : IR.Operand → KOp
  | .reg r => .reg (key r)
  | .imm v => .imm v.toNat

def wbits : IR.Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64

def kinst : IR.Inst → List KInst
  | .mov d s => [.mov (key d) (kop s)]
  | .bin op d a b => [.bin op (key d) (kop a) (kop b)]
  | .un op d a => [.un op (key d) (kop a)]
  | .ext sg w d a => [.ext sg (wbits w) (key d) (kop a)]
  | .setc c d a b => [.setc c (key d) (kop a) (kop b)]
  | .select c d a b t f => [.select c (key d) (kop a) (kop b) (kop t) (kop f)]
  | .addChk d a b => [.addChk (key d) (kop a) (kop b)]
  | .subSat d a b => [.subSat (key d) (kop a) (kop b)]
  | .la d s => [.la (key d) (key s)]
  | .getTp d => [.getTp (key d)]
  | .load _ w d a => [.load (wbits w) (key d) (key a.base) a.disp]
  | .store _ w a v => [.store (wbits w) (key a.base) a.disp (kop v)]
  | .rmw op d a v => [.rmw (match op with | .xchg => 0 | .add => 1) (key d) (key a.base) a.disp (kop v)]
  | .cas .. => [.other "cas"]
  | .fence f => [.fence (match f with | .ld => 0 | .st => 1 | .full => 2)]
  | .call ds f args => [.call (ds.map key) (key f) (args.map kop)]
  | .syscall d nr args _ => [.syscall (key d) nr.nrX64 (args.map kop)]
  | .clone .. => [.other "clone"]
  | .slotAddr .. => [.other "slotAddr"]
  | .site .. => [.other "site"]
  | .comment _ => []

def kterm (fn : String) : IR.Term → KTerm
  | .ret vs => .ret (vs.map kop)
  | .jmp l => .jmp (key (mkLabel fn l))
  | .br c a b t f => .br c (kop a) (kop b) (key (mkLabel fn t)) (key (mkLabel fn f))
  | .tail f args => .tail (key f) (args.map kop)
  | .unreachable => .unreachable
  | .switchTo .. => .other "switchTo"

/-- The keyed blocks of function `fn`. -/
def keyInsts (is : List IR.Inst) : List KInst := is.flatMap kinst

theorem keyInsts_append (a b : List IR.Inst) : keyInsts (a ++ b) = keyInsts a ++ keyInsts b :=
  List.flatMap_append ..

def keyBlock (fn : String) (b : IR.Block) : KBlock :=
  { label := key (mkLabel fn b.label), insts := keyInsts b.insts, term := kterm fn b.term }

def keyBlocks (fn : String) (bs : List IR.Block) : List KBlock := bs.map (keyBlock fn)

theorem keyBlocks_append (fn : String) (a b : List IR.Block) :
    keyBlocks fn (a ++ b) = keyBlocks fn a ++ keyBlocks fn b :=
  List.map_append ..

def kfunc (f : IR.Func) : KFunc :=
  { name := key f.name, params := f.params.map key, blocks := keyBlocks f.name f.blocks,
    refRegs := (f.heapRegs ++ f.stackRegs).map key, devRegs := f.devRegs.map key }

def kopUses : KOp → List Nat
  | .reg r => [r]
  | .imm _ => []

def kUses : KInst → List Nat
  | .mov _ s => kopUses s
  | .bin _ _ a b | .setc _ _ a b | .addChk _ a b | .subSat _ a b => kopUses a ++ kopUses b
  | .un _ _ a | .ext _ _ _ a => kopUses a
  | .select _ _ a b t f => kopUses a ++ kopUses b ++ kopUses t ++ kopUses f
  | .la .. | .getTp _ | .fence _ | .other _ => []
  | .load _ _ b _ => [b]
  | .store _ b _ v | .rmw _ _ b _ v => b :: kopUses v
  | .call _ _ args | .syscall _ _ args => args.flatMap kopUses

def kDefs : KInst → List Nat
  | .mov d _ | .bin _ d _ _ | .un _ d _ | .ext _ _ d _ | .setc _ d _ _ | .select _ d _ _ _ _
  | .addChk d _ _ | .subSat d _ _ | .la d _ | .getTp d | .load _ d _ _ | .rmw _ d _ _ _
  | .syscall d _ _ => [d]
  | .call ds _ _ => ds
  | .store .. | .fence _ | .other _ => []

/-- A directive with its label (`lbl`) or its jump or call target keyed (`tgt`, 0 when it has
none). -/
inductive KD where
  | lbl (k : Nat)
  | ins (i : Instr) (tgt : Nat)
  | data
  deriving DecidableEq, Repr, Inhabited

def relTarget : RelRegOrMem → Option String
  | .rel (.sub (.label l) .after_current_instruction) => some l
  | _ => none

def kd : Directive → KD
  | .label l => .lbl (key l)
  | .byteArray _ => .data
  | .instr i =>
    let t := match i with
      | .regular _ _ (.jcc _ l) => key l
      | .regular _ _ (.jmp t) => ((relTarget t).map key).getD 0
      | .regular _ _ (.call t) => ((relTarget t).map key).getD 0
      | _ => 0
    .ins i t

end Scc.Be
