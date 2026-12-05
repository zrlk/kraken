module

public import KrakenSDM.Encodable
public import Lean
public meta import Lean

/-!
# What is covered

Two statements of coverage, both in Kraken's terms:

- `opCoverage`: every constructor of Kraken's `Operation` and `AvxOperation`, with how far
  `KrakenSDM` covers it. The build checks that the table lists exactly the constructors, in order,
  so a constructor added to Kraken breaks the build until it is classified here.
- `Instr.proved`: the instructions with a `MatchesSDM` and `Placeable` theorem. One theorem,
  `proved_matches` (`Proofs/Coverage.lean`), gives both for every such instruction, so this
  definition is the whole of what the proofs claim to cover.
-/

open Lean Elab Command

/-- `check_coverage t for I` fails unless the names in table `t` are exactly the constructors of
inductive `I`, in declaration order. -/
elab "check_coverage " t:ident " for " i:ident : command => do
  let iN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let tN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo ii) := (← getEnv).find? iN | throwError "{iN} is not an inductive type"
  let names ← liftTermElabM do
    let e ← Meta.reduce (mkConst tN) (skipTypes := false)
    let some (_, es) := e.listLit? | throwError "{tN} does not reduce to a list literal"
    es.mapM fun p => do
      let p ← Meta.whnf p
      let args := p.getAppArgs
      unless args.size == 4 do throwError "an entry of {tN} is not a pair"
      -- A name literal `` `mov `` is `Name.str Name.anonymous "mov"`.
      let lit := args[2]!.find? fun e => e.isStringLit
      let some (.lit (.strVal s)) := lit | throwError "an entry of {tN} does not start with a name literal"
      let n := Name.mkSimple s
      return n
  let ctors := ii.ctors.map (·.componentsRev.head!)
  unless names == ctors do
    throwError "{tN} lists {names}, but {iN} has constructors {ctors}"

@[expose] public section

namespace KrakenSDM.Spec

/-- How far `KrakenSDM` covers a Kraken constructor. -/
inductive Coverage
  /-- Some shapes have `MatchesSDM`; `Instr.proved` says which. -/
  | proved
  /-- Encoded and run by the differential test, with no proof. -/
  | tested
  /-- Not yet encoded: neither tested nor proved. -/
  | unmapped
  /-- The spec has no form for it at the pinned commit. -/
  | noSpec
  deriving DecidableEq, Repr

/-- Each constructor of Kraken's `Operation`, in declaration order, with its coverage. -/
def opCoverage : List (Name × Coverage) :=
  [(`mov, .tested), (`movsx, .tested), (`movzx, .tested), (`push, .tested), (`pop, .proved),
   (`setcc, .tested), (`cmovcc, .tested), (`movs, .unmapped), (`stos, .unmapped), (`lea, .tested),
   (`add, .proved), (`adc, .proved), (`adcx, .unmapped), (`adox, .unmapped), (`inc, .tested),
   (`dec, .tested), (`neg, .tested), (`sub, .proved), (`sbb, .proved), (`cmp, .tested),
   (`mul, .proved), (`mulx, .unmapped), (`imul1, .unmapped), (`imul, .unmapped), (`test, .tested),
   (`and, .proved), (`not, .tested), (`or, .proved), (`xor, .proved), (`shl, .unmapped),
   (`shr, .unmapped), (`sar, .unmapped), (`shld, .tested), (`shrd, .unmapped), (`rol, .unmapped),
   (`ror, .unmapped), (`rcl, .unmapped), (`rcr, .unmapped), (`bswap, .tested), (`cld, .tested),
   (`std, .tested), (`jcc, .proved), (`jmp, .tested), (`call, .tested), (`ret, .tested),
   -- No `NOP` file at the pin; `nopalign` is padding to an alignment, not an instruction.
   (`nop, .noSpec), (`nopalign, .noSpec)]

/-- Each constructor of Kraken's `AvxOperation`, in declaration order, with its coverage. -/
def avxCoverage : List (Name × Coverage) :=
  [(`movups, .unmapped), (`vmovups, .unmapped), (`movaps, .unmapped), (`subps, .unmapped),
   (`addps, .unmapped), (`movdqu, .unmapped), (`movdqa, .unmapped), (`paddd, .tested),
   (`pshufb, .unmapped), (`pshufd, .unmapped), (`palignr, .unmapped), (`pblendw, .unmapped),
   (`vmovdqu, .unmapped), (`vmovIn, .unmapped), (`vmovOut, .unmapped), (`vmovq, .unmapped),
   -- No `VZEROUPPER` or `VPROR` file at the pin.
   (`vzeroupper, .noSpec), (`sha256rnds2, .unmapped), (`sha256msg1, .unmapped), (`sha256msg2, .unmapped),
   (`vmovdqu32, .unmapped), (`vmovdqa32, .unmapped), (`vpaddd, .unmapped), (`vprord, .noSpec),
   (`vpsrld, .unmapped), (`vpternlogd, .unmapped)]

check_coverage opCoverage for Operation
check_coverage avxCoverage for AvxOperation

/-- An instruction's entry in the coverage table. -/
def _root_.Instr.coverage : Instr → Coverage
  | .regular _ _ op => ((opCoverage[op.ctorIdx]?).map (·.2)).getD .unmapped
  | .avx _ _ op => ((avxCoverage[op.ctorIdx]?).map (·.2)).getD .unmapped

/-- The operand shapes proved for the two-operand ALU operations: a register destination and a
register, memory or immediate source, or a memory destination and a register or immediate source;
every memory operand in scope (`AddrExpr.inScope`). -/
def aluShape {w} : Dst w → Operand w → Bool
  | .reg _, .regOrMem (.reg _) => true
  | .reg _, .regOrMem (.mem m) => m.inScope
  | .mem m, .regOrMem (.reg _) => m.inScope
  | .reg _, .imm _ => true
  | .mem m, .imm _ => m.inScope
  | .mem _, .regOrMem (.mem _) => false

/-- The instructions with a `MatchesSDM` and `Placeable` theorem (`proved_matches`), at 64-bit
address size:

- `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` at every width, in the shapes `aluShape`
  admits, with any constant, including labels, as the immediate;
- `pop` into a register or memory, at 64 and 16 bits;
- `mul` at 64 bits with a register source;
- `jcc` to any label. -/
def _root_.Instr.proved : Instr → Bool
  | .regular .W64 _ (.add dst src) | .regular .W64 _ (.adc dst src) | .regular .W64 _ (.sub dst src)
  | .regular .W64 _ (.sbb dst src) | .regular .W64 _ (.and dst src) | .regular .W64 _ (.or dst src)
  | .regular .W64 _ (.xor dst src) => aluShape dst src
  | .regular .W64 .W64 (.pop (.reg _)) | .regular .W64 .W16 (.pop (.reg _)) => true
  | .regular .W64 .W64 (.pop (.mem m)) | .regular .W64 .W16 (.pop (.mem m)) => m.inScope
  | .regular .W64 .W64 (.mul (.reg _)) => true
  | .regular .W64 _ (.jcc _ _) => true
  | _ => false

end KrakenSDM.Spec
