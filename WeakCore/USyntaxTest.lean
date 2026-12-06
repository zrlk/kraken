/-
# USyntaxTest — pinned behaviour of the UnElab parser (`USyntax`)

The EM0 prelude and `em0.u` parse, elaborate in the stated order (one
counter per block, left to right, innermost first), and the elaboration is accepted by the
core checker; the refused forms are refused with their messages; spans, `--print-elab`, scenarios, `.i`
signatures, and resynchronisation after errors.
-/
import WeakCore.USyntax
import WeakCore.SceRun
import WeakCore.CoreTyping
import WeakCore.TermRun
import WeakCore.FlatHashMap
import WeakCore.HashMapLF
import WeakCore.RWLock
import WeakCore.Typestate
import WeakCore.Caps
import WeakCore.Freeze
import WeakCore.SubWord
import WeakCore.BufSmoke
import WeakCore.Q1Probe
import WeakCore.WinShareTest
import WeakCore.WinRaccTest
import WeakCore.WinStartBoard
import WeakCore.WinShareBoard
open CoreLang CoreTerm Syntax UnElab USyntax

namespace USyntaxTest

/-- The EM0 prelude (`EM0Prelude.u`), verbatim. -/
def preludeU : String := "
def spin(n : Int) : Void = tail spin(n)
def exit(n : Int) : Void =
  let _ = exitEv n
  tail spin(n)
def emit8(a : LanesU8 * U64 * Int) : U64 =
  let (w, cnt, j) = a
  if (fcmp eq cnt (cvt U64 0)) = 1 then ret cnt
  else
    let _ = emit (lane w j)
    let cnt1 = fop sub cnt (cvt U64 1)
    if j = 7 then ret cnt1 else tail emit8(w, cnt1, j + 1)
def printL{i, d}(a : {Loc pub Array[i+1+d] LanesU8 | ini >= i+1+d} * Int[i] * Int[d] * U64) : U64 =
  let (s, iv, dv, cnt) = a
  let cnt1 = emit8(load (s[iv]), cnt, 0)
  if dv = 0 then ret cnt1
  else
    let un = nameI (dv - 1)
    let jn = nameI (iv + 1)
    tail printL{jn, un}(s, jn, un, cnt1)
def print{m}(a : ({Loc pub Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  let ((s, mv), n) = a
  let cnt = cvt U64 n
  if mv = 0 then ret ()
  else
    let kn = nameI (mv - 1)
    let z = nameI 0
    let _ = printL{z, kn}(s, z, kn, cnt)
    ret ()
"

/-- The EM0 program `em0.u`, verbatim. -/
def em0U : String := "\nimport EM0Prelude
def hello(u : Unit) : exists q. ({Loc pub Array[q] LanesU8 | ini >= q} * Int[q]) * Int =
  let m = nameI 2
  let b = newBuf[LanesU8] m
  let _ = xchg b[0] (asLanes U8 8583909746840200520)
  let _ = xchg b[1] (asLanes U8 44634501743)
  ret (pack ((publish b, m), 13) at m : exists a. ({Loc pub Array[a] LanesU8 | ini >= a} * Int[a]) * Int)
def worker(a : ((exists q. ({Loc pub Array[q] LanesU8 | ini >= q} * Int[q]) * Int) * Ptr pub Int) * ThreadId) : Unit =
  let ((sl0, c), j) = a
  let <q, sl> = unpack sl0
  let _ = print{q}(sl)
  let _ = store rel c 1
  let _ = unpark j
  ret ()
def waitLoop(c : Ptr pub Int) : Int =
  if (load acq c) = 1 then ret 0 else
    let _ = park ()
    tail waitLoop(c)
def main(u : Unit) : Int =
  let sl = hello(())
  let c = publish (new[Int] (zero[Int]))
  let me = current ()
  let t = spawn worker ((sl, c), me) : ((exists q. ({Loc pub Array[q] LanesU8 | ini >= q} * Int[q]) * Int) * Ptr pub Int) * ThreadId
  tail waitLoop(c)
"

def preludeR : Except Err UParsed := parseUnit preludeU
def preludeP : Prog := match preludeR with | .ok r => elabProg r.unit.decls | .error _ => []
/-- `em0.u` against the prelude's signatures (as `sce` reads an import). -/
def em0R : Except Err UParsed := parseUnit em0U { lib := preludeP.reverse }
def em0P : Prog := match em0R with | .ok r => elabProg r.unit.decls | .error _ => []

#guard preludeR matches .ok _
#guard em0R matches .ok _
#guard (match em0R with | .ok r => r.unit.imports | .error _ => []) == ["EM0Prelude"]
#guard preludeP.map (·.name) == ["spin", "exit", "emit8", "printL", "print"]
#guard em0P.map (·.name) == ["hello", "worker", "waitLoop", "main"]
-- The elaboration is accepted by the core checker (the whole program, as `sce` emits it).
#guard accepts (checkProg (preludeP ++ em0P))
-- And it survives the core printer and parser (what Kraken's `scc` reads).
#guard match parseProg (showProg (preludeP ++ em0P)) with
  | .ok p => p.length == 9 && (p.zip (preludeP ++ em0P)).all fun (a, b) => sameDecl a b
  | .error _ => false

/-- The elaboration of one block, as `.w` text (no positions). -/
def blockW (p : Prog) (n : String) : String :=
  match p.find? (·.name == n) with
  | some d => showDecl d
  | none => "?"

-- emit8: one counter, the hidden pair first, innermost first.
#guard blockW preludeP "emit8" == "def emit8(a : LanesU8 * U64 * Int) : U64 =
  let (w, «%0») = a
  let (cnt, j) = «%0»
  let «%1» = cvt U64 0
  let «%2» = fcmp eq cnt «%1»
  if «%2» = 1 then
    ret cnt
  else
    let «%3» = lane w j
    let «%4» = emit «%3»
    let «%5» = cvt U64 1
    let cnt1 = fop sub cnt «%5»
    if j = 7 then
      ret cnt1
    else
      let «%6» = j + 1
      let «%7» = (cnt1, «%6»)
      let «%8» = (w, «%7»)
      tail emit8(«%8»)"
-- printL: `%2 = s[iv]`, `%3 = load %2`, `%4 = (cnt, 0)`, `%5 = (%3, %4)`, then the index names by lets.
#guard blockW preludeP "printL" == "def printL{i, d}(a : {Loc pub Array[i + 1 + d] LanesU8 | ini >= i + 1 + d} * Int[i] * Int[d] * U64) : U64 =
  let (s, «%0») = a
  let (iv, «%1») = «%0»
  let (dv, cnt) = «%1»
  let «%2» = s[iv]
  let «%3» = load «%2»
  let «%4» = (cnt, 0)
  let «%5» = («%3», «%4»)
  let cnt1 = emit8(«%5»)
  if dv = 0 then
    ret cnt1
  else
    let «%6» = dv - 1
    let un = nameI «%6»
    let «%7» = iv + 1
    let jn = nameI «%7»
    let «%8» = (un, cnt1)
    let «%9» = (jn, «%8»)
    let «%10» = (s, «%9»)
    tail printL{jn, un}(«%10»)"
-- hello: the pack's type is resolved after its operands (index `m` bound by the let, `q`/`a` by the types).
#guard blockW em0P "hello" == "def hello(u : Unit) : exists a. ({Loc pub Array[a] LanesU8 | ini >= a} * Int[a]) * Int =
  let m = nameI 2
  let b = newBuf[LanesU8] m
  let «%0» = asLanes U8 8583909746840200520
  let «%1» = xchg b[0] «%0»
  let «%2» = asLanes U8 44634501743
  let «%3» = xchg b[1] «%2»
  let «%4» = publish b
  let «%5» = («%4», m)
  let «%6» = («%5», 13)
  let «%7» = pack «%6» at m : exists a. ({Loc pub Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  ret «%7»"
#guard blockW em0P "main" == "def main(u : Unit) : Int =
  let sl = hello(())
  let «%0» = zero[Int]
  let «%1» = new[Int] «%0»
  let c = publish «%1»
  let me = current ()
  let «%2» = (sl, c)
  let «%3» = («%2», me)
  let t = spawn worker «%3» : ((exists a. ({Loc pub Array[a] LanesU8 | ini >= a} * Int[a]) * Int) * Ptr pub Int) * ThreadId
  tail waitLoop(c)"
#guard blockW em0P "waitLoop" == "def waitLoop(c : Ptr pub Int) : Int =
  let «%0» = load acq c
  if «%0» = 1 then
    ret 0
  else
    let «%1» = park ()
    tail waitLoop(c)"

/-! ## Refused forms -/

def errOf (s : String) : String :=
  match parseUnit s with
  | .ok _ => "accepted"
  | .error e => s!"{e.line}:{e.col}: {e.msg}"

def refused (s msg : String) : Bool := ((errOf s).splitOn msg).length > 1

#guard refused "def f(x : Int) : Int = let y = if x = 1 then ret 0 else ret 1" msgJoin
#guard refused "def f(x : Int) : Int = let y = case x of inl a => ret 0 inr b => ret 1" msgJoin
#guard refused "def f(x : Int) : Int = let y = «%1» ret y" msgReserved
#guard refused "def f(x : Int) : Int = let «%1» = x ret x" msgReserved
#guard refused "def f(x : Int) : Int = let y = x + x + x ret y" msgChain
#guard refused "def f(m : Ptr pub (Int * Int)) : Int = let y = load fld 0 m ret y" msgParen
#guard refused "def f(c : Ptr pub Int) : Unit = let _ = store rel c f(1) ret ()" msgParen
#guard refused "def f(x : Int + Int) : Int = case x of inl _ => ret 0 inr b => ret 1" msgUnderscore
#guard refused "def f(x : Int) : Int = ret _" msgUnderscore
#guard refused "def f(x : Int) : Int = ret x + 1" msgParenT
#guard refused "def f(x : Int) : Int = if x + 1 = 2 then ret 0 else ret 1" msgParenT
-- Error positions are the source's.
#guard errOf "def f(x : Int) : Int =\n  let y = x + x + x\n  ret y" == s!"2:17: {msgChain}"
-- Accepted: a call bare as a term-form operand, a pattern-let right-hand side, a call argument; a call
-- parenthesised as an operand; whitespace is not significant.
#guard errOf "def g(x : Int) : Int = ret x
def f(c : Ptr pub Int) : Int =
  let _ = store rel c (g (1))
  let (a, b) = (g(1), g (2))
  let y = g(a) + 1
  let z = b[g(y)]
  if g(a) = 1 then ret g(b) else ret (g(b))" == "accepted"
-- `live`, `scenario`, `import` are keywords only at the top level, before an item (rule 8).
#guard errOf "def f(live : Int) : Int = let scenario = live let import = scenario ret import" == "accepted"

/-! ## Top level: `live`, `scenario`, `.i`, resynchronisation -/

def scen : String := "
scenario S = { setup = init(()) ; threads = [worker(0), worker(1)] ; promises = 0 ; depth = 300 ; crash = 1 ; live = 0 }
live[S] def worker(a : Int) : Unit = ret ()
live def push(a : Int) : Unit = ret ()
def init(u : Unit) : Unit = ret ()
"
#guard match parseUnit scen with
  | .ok r => (match r.unit.items with
      | [.scenario s, .decl d1 (some (some "S")), .decl d2 (some none), .decl d3 none] =>
          s.name == "S" && s.setup.1 == "init" && s.threads.map (·.1) == ["worker", "worker"] &&
          s.promises == some 0 && s.depth == some 300 && s.crash == some 1 && s.live == 0 &&
          d1.name == "worker" && d2.name == "push" && d3.name == "init"
      | _ => false) && r.itemAt == [(2, 1), (3, 1), (4, 1), (5, 1)]
  | .error _ => false

-- An interface: signatures without bodies.
#guard match parseUnit "import EM0Prelude\ntype P = Int * Int\ndef f[α : *]{r}(x : Ptr[r] α) : P\nlive def g(u : Unit) : Unit" {} true with
  | .ok r => r.unit.imports == ["EM0Prelude"] &&
      (match r.unit.items with
       | [.type "P" _, .sig f none, .sig g (some none)] => f.name == "f" && f.idx == ["r"] && f.tparams.length == 1 && g.name == "g"
       | _ => false)
  | .error _ => false

-- Parsing resumes at the next item: two errors, the good blocks kept.
#guard let r := parseUnitAll "def a(x : Int) : Int = ret x\ndef b(x : Int) : Int = let y = x + x + x ret y\ndef c(x : Int) : Int = ret x\ndef d(x : Int) : Int = let = 1\ndef e(x : Int) : Int = ret x"
  r.errs.map (·.line) == [2, 4] && r.unit.decls.map (·.name) == ["a", "c", "e"]

/-! ## Spans and `--print-elab` -/

#guard match preludeR with
  | .ok r => (spanAt r.spans.toList "emit8" [0, 0]).map (fun s => (s.line, s.col, s.eline, s.ecol, s.what)) ==
      some (8, 19, 8, 30, "%1")   -- `cvt U64 0` inside `if (fcmp eq cnt (cvt U64 0)) = 1`
  | .error _ => false

#guard printElab "def f(m : Ptr pub (Int * Int)) : Int =\n  let y = load acq (fld 0 m)\n  ret y" matches
  .ok "def f(m : Ptr pub (Int * Int)) : Int =\n  let «%0» = fld 0 m  -- 2:20\n  let y = load acq «%0»  -- 2:11\n  ret y  -- 3:3"

/-! ## (M1) The TEXTS T2 extern surface in UnElab: tuple arguments are operands -/

def m1U : String := "
def pk(u : Unit) : Unit =
  let x = park ()
  ret x
def upk(t : ThreadId) : Unit =
  let x = unpark t
  ret x
def mr(r : Reg[32, rw]) : Reg[32, rw] * U32 =
  let x = mmioRead[32, rw, acq] r
  ret x
def ra(b : Blk[16, 32, rw, stride 8; 0 3]) : Reg[32, rw] * Blk[16, 32, rw, stride 8; 1 0 3] =
  let x = regAt[1 of Blk[16, 32, rw, stride 8; 0 3]] b
  ret x
device def dr(d : Reg[32, wo]) : Reg[32, wo] * U64 * U32 =
  let x = devRecv[32] d
  ret x
device def dc(u : Unit) : U32 =
  let x = devChoice[32] ()
  ret x
device def di(l : Irq) : Unit =
  let x = devIrq l
  ret x
device def dout(v : U64) : Unit =
  let x = devOut[64] v
  ret x
def mw(a : Reg[32, rw] * U32) : Reg[32, rw] =
  let (r, v) = a
  let x = mmioWrite[32, rw, rel] (r, v)
  ret x
device def dw(a : Reg[32, ro] * U32) : Unit =
  let (s, v) = a
  let x = devWrite[32] (s, v)
  ret x
"

def m1UR : Except Err UParsed := parseUnit m1U
def m1UP : Prog := match m1UR with | .ok r => elabProg r.unit.decls | .error _ => []

#guard m1UR matches .ok _
#guard m1UP.length == 10
#guard accepts (checkProg m1UP)
#guard match parseUnit "def rb(b : Blk[16, 32, rw, stride 8; 0 3]) : Reg[32, rw] * Blk[16, 32, rw, stride 8; 3 0 3] =\n  let x = regAt[3 of Blk[16, 32, rw, stride 8; 0 3]] b\n  ret x" with
  | .ok r => match checkProg (elabProg r.unit.decls) with
    | .ok _ => false
    | .error e => (e.splitOn "inadmissible extern").length > 1
  | .error _ => false

-- `{swap r}` in a `.u` signature reaches the core `Decl` (`swapIdx`); `swap` is a keyword here too
#guard match parseUnit "def f{swap r, i}(x : Int) : Int = ret x" with
  | .ok r => (elabProg r.unit.decls).map (·.swapIdx) == [["r"]] | .error _ => false
#guard (parseUnit "def f(swap : Int) : Int = ret swap") matches .error _

-- `spawnI` and `isTy` in `.u`: operands for atoms; the elaboration survives the core printer and parser
def spiU : String := "
def kid0(a : Int) : Unit = ret ()
def kid{r}(a : Int) : Unit = ret ()
def kidT[α : *]{r}(a : α) : Unit = ret ()
def par{i}(n : Int) : Int =
  let t0 = spawnI kid0(n) : Int
  let t1 = spawnI kid{i}(n + 1) : Int
  let t2 = spawnI kidT[Ptr[i] Int]{i}(n) : Ptr[i] Int
  let t3 = spawnI kidT[Int](0) : Int
  let b = isTy[Int] n
  let c = isTy[Ptr[i] Int] (n + 1)
  ret b
"
def spiUP : Prog := match parseUnit spiU with | .ok r => elabProg r.unit.decls | .error _ => []
#guard (parseUnit spiU) matches .ok _
#guard spiUP.length == 4
#guard match parseProg (showProg spiUP) with
  | .ok p => p.length == 4 && (p.zip spiUP).all fun (a, b) => sameDecl a b
  | .error _ => false
#guard ((blockW spiUP "par").splitOn "spawnI kidT[Ptr[i] Int]{i}(n) : Ptr[i] Int").length == 2
#guard ((blockW spiUP "par").splitOn "isTy[Int] n").length == 2
#guard (parseUnit "def f(isTy : Int) : Int = ret isTy") matches .error _

/-! ## Number literals, shadowing, constants, `store b[i] v`, `*` by a number -/

def toksOf (s : String) : List Tk := match ulex s with
  | .ok (ts, _) => ts.toList.map (·.tk)
  | .error _ => []
def lexErr (s : String) : String := match ulex s with
  | .ok _ => "ok"
  | .error e => s!"{e.line}:{e.col}: {e.msg}"
/-- The elaborated program as `.w` text (no check), or the first error. -/
def elabW (s : String) (env : Env := {}) : String := match parseProgE s env with
  | .ok p => showProg p
  | .error e => s!"error {e.line}:{e.col}: {e.msg}"
def acceptsU (s : String) : Bool := match parseProgE s with
  | .ok p => accepts (checkProg p)
  | .error _ => false
def hexW : String := "hexadecimal"
def nW : String := "n"

-- T1a: one `.num` per literal; a decimal followed by a letter lexes as before (`2k`)
#guard toksOf "0x6745_2301 0XFF 0b1010 1_000_000 2k" ==
  [.num 1732584193, .num 255, .num 10, .num 1000000, .num 2, .id "k", .eof]
#guard match ulex "0x6745_2301 x" with
  | .ok (_, ends) => ends[0]? == some (1, 12)
  | .error _ => false
-- T1b: the same core program as the decimal
#guard elabW "def f(u : Unit) : U32 =\n  let x = cvt U32 0x6745_2301\n  ret x" ==
  elabW "def f(u : Unit) : U32 =\n  let x = cvt U32 1732584193\n  ret x"
#guard !((elabW "def f(u : Unit) : U32 =\n  let x = cvt U32 0x6745_2301\n  ret x").startsWith "error")
-- T1c: the four lexer errors, with positions
#guard lexErr "let x = 0x" == s!"1:9: {msgHexDigits}"
#guard lexErr "0b2" == s!"1:1: {msgBinDigits}"
#guard lexErr "0x1G" == s!"1:4: {msgNotDigit 'G' hexW}"
#guard lexErr "0xFF_ " == s!"1:1: {msgUnderscoreNum}"
#guard lexErr "0x_1" == s!"1:1: {msgUnderscoreNum}"
-- T1d: printed core is decimal
#guard printElab "def f(u : Unit) : Int =\n  let x = 0x10\n  ret x" matches
  .ok "def f(u : Unit) : Int =\n  let x = 16  -- 2:11\n  ret x  -- 3:3"
-- T1e: in a type written in a `.u` file too
#guard elabW "def f(x : Int[0x10]) : Int = ret x" == elabW "def f(x : Int[16]) : Int = ret x"

-- T3a: a value name rebound: the new binding is `y'1`; its right-hand side still reads the old `y`
def shU : String := "def f(x : Int) : Int =\n  let y = x + 1\n  let y = y + 1\n  ret y"
#guard elabW shU == "def f(x : Int) : Int =\n  let y = x + 1\n  let y'1 = y + 1\n  ret y'1"
#guard acceptsU shU
-- Kraken's shape: every rebinding of `w` gets the next fresh name
#guard let w := elabW "def put{k}(a : {Loc own Array[k] U32 | ini >= k} * Int) : {Loc own Array[k] U32 | ini >= k} =
  let (b, v) = a
  ret b
def mk(u : Unit) : Int =
  let k = nameI 4
  let w = newBuf[U32] k
  let w = put{k}(w, 1)
  let w = put{k}(w, 2)
  ret 0"
  (w.splitOn "let w = newBuf[U32] k").length == 2 && (w.splitOn "let «%0» = (w, 1)").length == 2 &&
  (w.splitOn "let w'1 = put{k}(«%0»)").length == 2 && (w.splitOn "let «%1» = (w'1, 2)").length == 2 &&
  (w.splitOn "let w'2 = put{k}(«%1»)").length == 2
-- T3b: the same name in two branches is not a rebinding (no `'` anywhere)
#guard !((elabW "def f(x : Int) : Int =\n  if x = 1 then\n    let y = 1\n    ret y\n  else\n    let y = 2\n    ret y").contains '\'')
-- T3c: rebinding an outer name inside one branch renames it in that branch only
#guard let w := elabW "def f(x : Int) : Int =\n  let y = x + 1\n  if x = 1 then\n    let y = 2\n    ret y\n  else\n    ret y"
  (w.splitOn "let y'1 = 2").length == 2 && (w.splitOn "ret y'1").length == 2 && (w.splitOn "ret y\n").length == 1 &&
  w.endsWith "ret y"
-- T3d: a name the user wrote is never generated
#guard elabW "def f(x : Int) : Int =\n  let y = x\n  let y'1 = y\n  let y = y'1\n  ret y" ==
  "def f(x : Int) : Int =\n  let y = x\n  let y'1 = y\n  let y'2 = y'1\n  ret y'2"
-- T3e: an index name is not rebound (E3b), in each direction
#guard refused "def f(x : Int) : Int =\n  let n = nameI 2\n  let n = nameI 3\n  ret n" (msgIdxRebind "n")
#guard refused "def f(x : Int) : Int =\n  let n = 1\n  let n = nameI 2\n  ret n" (msgIdxRebind "n")
#guard refused "def f(x : Int) : Int =\n  let n = nameI 2\n  let n = 1\n  ret n" (msgIdxRebind "n")
#guard errOf "def f(x : Int) : Int =\n  let n = nameI 2\n  let n = nameI 3\n  ret n" == s!"3:7: {msgIdxRebind nW}"
-- T3f: a name twice in one pattern
#guard refused "def f(a : Int * Int) : Int =\n  let (x, x) = a\n  ret x" (msgPatTwice "x")
-- T3g: the checker's message names the generated `p'1`; mapped back it names `p`
#guard match parseUnit "def f(p : Ptr own Int) : Unit =\n  let p = p\n  let q = p\n  let r = p\n  ret ()" with
  | .ok r => match checkProg (elabProg r.unit.decls) with
    | .ok _ => false
    | .error m => (m.splitOn "p'1").length > 1 && ((mapBack r.renAt m).splitOn "p'1").length == 1 &&
        ((mapBack r.renAt m).splitOn "p was already used (affine)").length > 1
  | .error _ => false
-- T3k: `cas … as t` binds `t` in the success branch only; the fail branch means the outer `t`
#guard let w := elabW "def f(a : Int) : Int =\n  let t = a\n  cas a 0 -> 1 as t then\n    ret t\n  else\n    ret t"
  (w.splitOn "as t'1 then").length == 2 && (w.splitOn "ret t'1").length == 2 && w.endsWith "ret t"
-- T3i: a torn read rebound: `validate` validates the newest
#guard ((elabW "def f(c : Ptr pub Int) : Int =\n  let x = load c\n  let x = load c\n  let v = validate x\n  ret 0").splitOn
  "validate x'1").length == 2
-- T3j: with no rebinding nothing is recorded (the identity)
#guard match preludeR, em0R with
  | .ok a, .ok b => a.renAt.isEmpty && b.renAt.isEmpty && a.gen.isEmpty && b.gen.isEmpty
  | _, _ => false

-- T4a/b: a constant is its number in an operand position; hex and an earlier constant as values
#guard elabW "const ST = 688\ndef f(r : Int) : Int =\n  if r = ST then ret 1 else ret 0" ==
  elabW "def f(r : Int) : Int =\n  if r = 688 then ret 1 else ret 0"
#guard elabW "const K = 0x10\nconst K2 = K\ndef f(u : Unit) : Int =\n  let x = K2\n  ret x" ==
  elabW "def f(u : Unit) : Int =\n  let x = 16\n  ret x"
-- T4c: the clash rule
#guard refused "const let = 1" msgConstName
#guard refused "const «x» = 1" msgConstName
#guard refused "const _ = 1" msgConstName
#guard refused "const Ptr = 1" msgConstName
#guard refused "const A = 1\nconst A = 2" (msgConstTwice "A" 1)
#guard refused "def g(x : Int) : Int = ret x\nconst g = 1" (msgConstBlock "g")
#guard refused "type A = Int\nconst A = 1" (msgConstType "A")
#guard refused "def f(A : Int) : Int = ret A\nconst A = 1" (msgConstVar "A" 1)
#guard refused "const A = 1\ndef f(x : Int) : Int =\n  let A = x\n  ret A" (msgConstBound "A" 1)
#guard refused "const A = 1\ndef f(A : Int) : Int = ret A" (msgConstBound "A" 1)
#guard refused "const A = B" msgConstVal
#guard refused "const A = 1\ndef A(x : Int) : Int = ret x" (msgConstItem "A" 1)
#guard refused "const A = 1\ntype A = Int" (msgConstItem "A" 1)
-- T4d: file-local: an importer sees `ST` as an ordinary name
#guard let a := parseUnitAll "const ST = 3\ndef g(x : Int) : Int = ret x"
  match parseUnit "def f(u : Unit) : Int =\n  let y = ST\n  ret y" a.env with
  | .ok r => ((showProg (elabProg r.unit.decls)).splitOn "let y = ST").length == 2
  | .error _ => false
-- T4e: `const` is still a name inside code
#guard errOf "def f(x : Int) : Int =\n  let const = x\n  ret const" == "accepted"
#guard ((elabW "def f(x : Int) : Int =\n  let const = x\n  ret const").splitOn "let const = x").length == 2
-- T4f: in a scenario argument; a `const` item makes no item and no item position
#guard match parseUnit "const N = 2\nscenario S = { setup = init(N) ; threads = [] }\ndef init(n : Int) : Unit = ret ()" with
  | .ok r => (match r.unit.items with
      | [.scenario s, .decl d none] => (match s.setup.2 with | [.lit 2] => true | _ => false) && d.name == "init"
      | _ => false) && r.itemAt == [(2, 1), (3, 1)]
  | .error _ => false
-- T4g: not in a structural number
#guard refused "const N = 0\ndef f(m : Ptr pub (Int * Int)) : Int =\n  let y = load acq (fld N m)\n  ret y" "expected a number"

-- T5a/b/c: `store b[i] v` is `store (b[i]) v`, with `rel`, with `with t`, with a call index
def stU (body : String) : String :=
  "def g(x : Int) : Int = ret x\ndef f(a : {Loc pub Array[4] Int | ini >= 4} * Int * Int) : Unit =\n  let (p, v, t) = a\n  " ++ body ++ "\n  ret ()"
#guard elabW (stU "let _ = store p[1] v") == elabW (stU "let _ = store (p[1]) v")
#guard elabW (stU "let _ = store rel p[1] v") == elabW (stU "let _ = store rel (p[1]) v")
#guard elabW (stU "let _ = store p[1] v with t") == elabW (stU "let _ = store (p[1]) v with t")
#guard elabW (stU "let _ = store p[g(v)] v") == elabW (stU "let _ = store (p[g(v)]) v")
#guard !((elabW (stU "let _ = store p[1] v")).startsWith "error")
-- T5d: a store into a `Loc pub` slot is accepted
#guard acceptsU (stU "let _ = store p[1] v")
-- T5e: on an own buffer `store b[i] v` gives the buffer up, exactly as `store (b[i]) v` does (same refusal)
def ownU (s1 s2 : String) : String :=
  "def f(a : {Loc own Array[4] Int | ini >= 4} * Int) : Unit =\n  let (p, v) = a\n  " ++ s1 ++ "\n  " ++ s2 ++ "\n  ret ()"
def chkErr (s : String) : String := match parseProgE s with
  | .ok p => (match checkProg p with | .ok _ => "accepted" | .error e => e)
  | .error e => s!"parse {e.msg}"
#guard chkErr (ownU "let _ = store p[1] v" "let _ = store p[2] v") ==
  chkErr (ownU "let _ = store (p[1]) v" "let _ = store (p[2]) v")
#guard ((chkErr (ownU "let _ = store p[1] v" "let _ = store p[2] v")).splitOn "already used").length > 1

-- T8a/b/c/d/e: doubling through named fresh lets
def mulU (rhs : String) : String := "def f(t : Int) : Int =\n  let y = " ++ rhs ++ "\n  ret y"
#guard elabW (mulU "t * 4") == "def f(t : Int) : Int =\n  let y'1 = t + t\n  let y = y'1 + y'1\n  ret y"
#guard elabW (mulU "t * 5") == "def f(t : Int) : Int =\n  let y'1 = t + t\n  let y'2 = y'1 + y'1\n  let y = y'2 + t\n  ret y"
#guard elabW (mulU "t * 10") ==
  "def f(t : Int) : Int =\n  let y'1 = t + t\n  let y'2 = y'1 + y'1\n  let y'3 = y'2 + t\n  let y = y'3 + y'3\n  ret y"
#guard elabW (mulU "4 * t") == elabW (mulU "t * 4")
#guard elabW (mulU "t * 2") == "def f(t : Int) : Int =\n  let y = t + t\n  ret y"
#guard elabW (mulU "t * 1") == "def f(t : Int) : Int =\n  let y = t\n  ret y"
#guard elabW (mulU "t * 0") == "def f(t : Int) : Int =\n  let y = 0\n  ret y"
#guard elabW (mulU "3 * 4") == "def f(t : Int) : Int =\n  let y = 12\n  ret y"
#guard elabW "def f(c : Ptr pub Int) : Int =\n  let y = (load c) * 3\n  ret y" ==
  "def f(c : Ptr pub Int) : Int =\n  let y'1 = load c\n  let y'2 = y'1 + y'1\n  let y = y'2 + y'1\n  ret y"
-- T8f: errors
#guard refused "def f(t : Int) : Int =\n  let y = t * t\n  ret y" msgMulLit
#guard refused "def g(x : Int) : Int = ret x\ndef f(t : Int) : Int =\n  let y = g(t * 4)\n  ret y" msgMulLet
#guard refused "def f(t : Int) : Int = ret t * 4" msgMulLet
#guard refused "def f(t : Int) : Int = if t * 2 = 4 then ret 0 else ret 1" msgMulLet
#guard refused "def f(t : Int) : Int =\n  let y = t * 4 + 1\n  ret y" msgChain
#guard refused "def f(t : Int) : Int =\n  let y = t * 2 * 2\n  ret y" msgChain
#guard refused "def f(c : Ptr pub Int) : Int =\n  let y = load c * 2\n  ret y" msgParen
-- T8g: `+` keeps index facts, so `m - n` with `m = n * 4` is provably nonnegative
#guard acceptsU "def f(u : Unit) : Int =\n  let n = nameI 3\n  let m = n * 4\n  let z = m - n\n  ret z"
#guard acceptsU (mulU "t * 10")
-- T8h: by a constant
#guard elabW ("const ST = 3\n" ++ mulU "t * ST") == elabW (mulU "t * 3")
-- T8i: named binders leave the counter: the next temporary is «%0»
#guard elabW "def f(t : Int) : Int =\n  let y = t * 2\n  let z = (y + 1) + 1\n  ret z" ==
  "def f(t : Int) : Int =\n  let y = t + t\n  let «%0» = y + 1\n  let z = «%0» + 1\n  ret z"
-- T8j: `×` is `*`
#guard elabW (mulU "t × 4") == elabW (mulU "t * 4")
-- shadowing through `*`: the temporaries and the new binding are all fresh
#guard elabW "def f(t : Int) : Int =\n  let t = t * 4\n  ret t" ==
  "def f(t : Int) : Int =\n  let t'1 = t + t\n  let t'2 = t'1 + t'1\n  ret t'2"

/-! ## The devNew operations: `devNew`, `mmioReadD`, `mmioWriteD`, `regAtD` in `.u` -/

/-- The `.u` text elaborated, printed, re-parsed by the core parser: the same blocks (`sameDecl`). -/
def coreRT (p : Prog) : Bool := match parseProg (showProg p) with
  | .ok q => q.length == p.length && (p.zip q).all fun (a, b) => sameDecl a b
  | .error _ => false
def progU (s : String) : Prog := match parseProgE s with | .ok p => p | .error _ => []

-- T-D1: `devNew[τ] a`, with an atom (accepted by the checker) and with an operation as the operand (parse, print and
-- round trip only: `fld 0` of a pair is not a well-typed program, it only exercises the re-read of the type)
def devU1 : String := "
def dn{d}(h : Dev[d]) : Ptr? dev U32 =
  let p = devNew[U32] h
  ret p
"
def devU : String := devU1 ++ "
device def dr{d}(h : Dev[d] * Int) : Ptr? dev (U32 * U64) =
  let p = devNew[U32 * U64] (fld 0 h)
  ret p
"
#guard (progU devU).length == 2
#guard coreRT (progU devU)
#guard ((blockW (progU devU) "dn").splitOn "devNew[U32] h").length == 2
#guard ((blockW (progU devU) "dr").splitOn "devNew[U32 * U64] «%0»").length == 2
#guard acceptsU devU1
-- T-D2: `mmioReadD` / `mmioWriteD` on an index parameter: `d` is the block's index; accepted, round trip
def mmioDU : String := "
def rd{d}(a : Dev[d] * Reg[d, 32, rw]) : Reg[d, 32, rw] * U32 =
  let x = mmioReadD[d, 32, rw, plain] a
  ret x
def wr{d}(a : Dev[d] * (Reg[d, 32, rw] * U32)) : Reg[d, 32, rw] =
  let x = mmioWriteD[d, 32, rw, rel] a
  ret x
"
#guard (progU mmioDU).length == 2
#guard coreRT (progU mmioDU)
#guard ((blockW (progU mmioDU) "rd").splitOn "mmioReadD[d, 32, rw, plain] a").length == 2
#guard acceptsU mmioDU
-- T-D3: `regAtD` with an operation as its operand (the bracket is read again after it); parse, print, round trip only
def regDU : String := "
def ra{d}(b : Blk[d, 16, 32, rw, stride 8; 0 3] * Int) : Reg[d, 32, rw] * Blk[d, 16, 32, rw, stride 8; 1 0 3] =
  let x = regAtD[1 of Blk[d, 16, 32, rw, stride 8; 0 3]] (fld 0 b)
  ret x
"
#guard (progU regDU).length == 1
#guard coreRT (progU regDU)
#guard ((blockW (progU regDU) "ra").splitOn "regAtD[1 of Blk[d, 16, 32, rw, stride 8; 0 3]] «%0»").length == 2
#guard refused "def f(b : Int) : Int =\n  let x = regAtD[1 of Int] b\n  ret x" "regAtD: expected a device block type"
-- T-D4: the four words are keywords: not names, and not bare operands
#guard (parseUnit "def f(devNew : Int) : Int = ret devNew") matches .error _
#guard (parseUnit "def f(regAtD : Int) : Int = ret regAtD") matches .error _
#guard refused "def f(h : Int) : Int =\n  let p = load devNew[U32] h\n  ret p" msgParen

/-! ## arrays: `devNew[τ] h n` in `.u` (parse, print and round trip only) -/

def devLHead : String := "def dl{d}(a : Dev[d] * Int) : Ptr? dev U32 =\n  let (h, n) = a\n"
def devL (rhs : String) : String := devLHead ++ "  let p = " ++ rhs ++ "\n  ret p"
-- U-g1: a name as the length: the core text carries it, and the core parser reads it back
#guard (progU (devL "devNew[U32] h n")).length == 1 && coreRT (progU (devL "devNew[U32] h n"))
#guard ((blockW (progU (devL "devNew[U32] h n")) "dl").splitOn "let p = devNew[U32] h n\n").length == 2
-- U-g2: an operation as the length is bound first, after the handle
#guard ((elabW (devL "devNew[U32] h (n + 1)")).splitOn
    "let «%0» = n + 1\n  let p = devNew[U32] h «%0»\n").length == 2 &&
  coreRT (progU (devL "devNew[U32] h (n + 1)"))
-- U-g3: an unparenthesised operation after the length is refused
#guard refused (devL "devNew[U32] h n + 1") msgParen
-- U-g4: a rebound `n` (renamed) is used as the length under its core name
#guard ((elabW (devLHead ++ "  let n = n + 1\n  let p = devNew[U32] h n\n  ret p")).splitOn
    "let p = devNew[U32] h n'1\n").length == 2
-- boundary pins: after `devNew[U32] h`, `,` and `)` end the operation (no length), as today
#guard ((elabW ("def g(x : Ptr? dev U32 * Int) : Int = ret 0\ndef f{d}(h : Dev[d]) : Int =\n" ++
    "  let r = g(devNew[U32] h, 1)\n  ret r")).splitOn "let «%0» = devNew[U32] h\n").length == 2
#guard ((elabW "def f{d}(h : Dev[d]) : Ptr? dev U32 =\n  ret (devNew[U32] h)").splitOn
    "let «%0» = devNew[U32] h\n  ret «%0»").length == 2
#guard ((elabW "def f{d}(h : Dev[d]) : Ptr? dev U32 * Dev[d] =\n  let t = (devNew[U32] h, h)\n  ret t").splitOn
    "let «%0» = devNew[U32] h\n").length == 2
-- boundary pins: a binary operator (or `*`) after the handle is refused as for every operation
#guard ["* 2", "+ 2", "- 2", "& 2", "mod 2", "[0]"].all fun o => refused (devL ("devNew[U32] h " ++ o)) msgParen
-- boundary pin: an operation keyword after the handle is not a length; the term reader refuses it, as today
#guard refused (devL "devNew[U32] h load n") "expected a term"


/-! ## Window drop: `SceSyntax` and the window forms in `.u` source -/

namespace WinDrop

/-- (iii) `n` applied to `a` prints as `s` (index names `[d]`), and `s` reads back to it, under `SceSyntax`. -/
def form (n : ExtName) (s : String) : Bool :=
  SceSyntax.showOp {} { ivs := [some "d"] } (.ext n (.var "a")) == s &&
  match SceSyntax.parseOp s (idx := ["d"]) with
  | .ok op => SceSyntax.sameOp op (.ext n (.var "a"))
  | .error _ => false

#guard form (.winSplit (.var 0) (.lit 8) (.add (.lit 4) (.lit 4)) 3 true .w64) "winSplit[d, 8, 4 + 4, 3, rw, 64] a"
#guard form (.winReg (.var 0) 16 3 false .w64 .w32 .ro) "winReg[d, 16, 3, ro, 64, 32, ro] a"
#guard form (.winSplitD (.var 0) (.lit 16) 12 false .w32 2) "winSplitD[d, 16, 12, ro, 32, 2] a"
#guard form (.winReadAtD (.var 0) (.lit 16) 3 true .w64 .w32 .ro .acq) "winReadAtD[d, 16, 3, rw, 64, 32, ro, acq] a"
#guard form (.winShare (.var 0) (.lit 16) 3 true .w64) "winShare[d, 16, 3, rw, 64] a"
#guard form (.winReadS (.var 0) (.lit 16) 3 true .w64 .w16 .rw .plain) "winReadS[d, 16, 3, rw, 64, 16, rw, plain] a"
#guard form (.regShare (.var 0) .w32 .rw) "regShare[d, 32, rw] a"
#guard form (.mmioRS (.var 0) .w32 .rw .plain) "mmioReadS[d, 32, rw, plain] a"
#guard form (.mmioWS (.var 0) .w8 .wo .rel) "mmioWriteS[d, 8, wo, rel] a"

/-- The window types read back from `showTy`'s form (index names `[d, n]`); the core parser refuses them. -/
def tyForm (t : Ty) (s : String) : Bool :=
  showType t (idx := ["d", "n"]) == s && (SceSyntax.parseTy s (idx := ["d", "n"])).toOption == some t &&
  (match parseTy s (idx := ["d", "n"]) with | .ok _ => false | .error _ => true)

#guard tyForm (.opq (.winD (.var 1) (.var 0) 3 true .w64)) "Win[d, n, align 3, rw, 64]"
#guard tyForm (.opq (.swin (.var 1) (.lit 16) 12 false .w32)) "SWin[d, 16, align 12, ro, 32]"
#guard tyForm (.opq (.sreg (.var 1) .w32 .rw)) "SReg[d, 32, rw]"

/-- (i) Window programs: print → parse gives the same program, and the core parser refuses the printed text. -/
def winDecls : List Decl :=
  [Q1Probe.walkDecl .ro 12, Q1Probe.walkDecl .rw 3, Q1Probe.atLeastDecl, Q1Probe.checkedReadDecl,
   WinShareTest.shareRead true .plain, WinShareTest.reuseAfterShare, WinShareTest.carveShared,
   WinShareTest.regShareRW .rw, WinRaccTest.carveRead]
def winProgs : List Prog := [WinStartBoard.winProg, WinShareBoard.progF, WinShareBoard.progG]

def sceRT (p : Prog) : Bool := match SceSyntax.parseProg (SceSyntax.showProg p) with
  | .ok q => q.length == p.length && (p.zip q).all fun (a, b) => SceSyntax.sameDecl a b
  | .error _ => false
def coreRefuses (p : Prog) : Bool := match parseProg (SceSyntax.showProg p) with | .ok _ => false | .error _ => true

#guard winDecls.all (SceSyntax.roundTrips ·)
#guard winProgs.all sceRT
#guard (winDecls.map ([·]) ++ winProgs).all coreRefuses
-- all nine operations occur in the printed window programs
#guard SceSyntax.winOpNames.all fun n =>
  ((winDecls.map ([·]) ++ winProgs).map SceSyntax.showProg).any fun s => (s.splitOn (n ++ "[")).length > 1

/-- (ii) Window-free programs: `SceSyntax` prints exactly as `Syntax`, and reads its print back.  The library
programs of `SyntaxTest.corpus` (SyntaxTest is run-only, so its list is restated here, without its own `e1Prog`). -/
def plainProgs : List Prog :=
  [mutexLib, seqLib, queueLib .int, polyQueueLib, claimLib .int, pcLib,
   TermSmoke.seqProg ++ TermSmoke.qProg ++ TermSmoke.cProg ++ TermSmoke.bProg,
   BufSmoke.mpGood ++ BufSmoke.mpPlain ++ BufSmoke.mpBad ++ BufSmoke.zProg,
   Typestate.fileLib, Caps.capLib, RWLock.rwLib ++ RWLock.bsemLib,
   HashMap.hmLib ++ HashMap.instLib ++ HashMap.intLib ++ HashMap.rwProg,
   HashMapOwn.ohmLib ++ HashMapOwn.oInstLib, HashMapLF.lfLib ++ HashMapLF.lfProg,
   Freeze.frzLib ++ Freeze.frzCLib, SubWord.swLib, FlatHashMap.ownLib false, FlatHashMap.ownLib true]
#guard plainProgs.all fun p => SceSyntax.showProg p == showProg p
#guard plainProgs.all fun p => p.all (SceSyntax.roundTrips ·)
#guard plainProgs.all sceRT
/-- (ii) also over every `.u` program of this file before the window syntax (each elaborated; the strings that are not programs
elaborate to `[]` and compare trivially), listed by the generator: `preludeU`, `em0U`, `scen`, `m1U`, `spiU`, `hexW`, `nW`, `shU`, `devU1`, `mmioDU`, `regDU`, `devLHead`. -/
def plainU : List Prog := [preludeU, em0U, scen, m1U, spiU, hexW, nW, shU, devU1, mmioDU, regDU, devLHead].map progU
#guard plainU.all fun p => SceSyntax.showProg p == showProg p
#guard plainU.all sceRT
#guard (plainU.filter (!·.isEmpty)).length == 9

/-- `.u` source: the window types and the nine operations, elaborated and accepted by the checker. -/
def winU : String := "
def sr{d}(a : Win[d, 16, align 3, rw, 64] * U64) : Unit =
  let (w, o) = a
  let s = winShare[d, 16, 3, rw, 64] (w, 16)
  let (sw, n) = s
  let r1 = winReadS[d, 16, 3, rw, 64, 32, ro, plain] ((sw, n), o)
  ret ()
def rs{d}(w : Win[d, 8, align 3, rw, 64]) : Unit =
  let r = winReg[d, 8, 3, rw, 64, 32, rw] w
  let sr = regShare[d, 32, rw] r
  let v = mmioReadS[d, 32, rw, plain] sr
  let (sr2, x) = v
  let u = mmioWriteS[d, 32, rw, plain] (sr, x)
  ret ()
def rd{d, a}(x : (Win[d, a, align 3, ro, 64] * Int[a]) * U64) : Unit =
  let r = winReadAtD[d, a, 3, ro, 64, 32, ro, plain] x
  ret ()
def sp{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  let t = winSplit[d, 8, 8, 3, rw, 64] (w, 8)
  ret ()
def sd{d, a}(q : (Win[d, a, align 12, ro, 32] * Int[a]) * U64) : Unit =
  let r = winSplitD[d, a, 12, ro, 32, 2] q
  ret ()
"
#guard (progU winU).length == 5
#guard acceptsU winU
#guard sceRT (progU winU)
#guard SceSyntax.winOpNames.all fun n => ((SceSyntax.showProg (progU winU)).splitOn (n ++ "[")).length > 1

/-- No word is reserved: a window-free program whose block, call and variable are named like window operations
reads and prints under `SceSyntax` exactly as under `Syntax`, and reads back; and the same `.u` source is accepted. -/
def namesW : String := "
def winShare[t](x : Int) : Int = ret x
def regShare{r}(x : Int) : Int =
  let mmioReadS = winShare[Int](x)
  let a = winShare(x)
  let b = regShare{r}(x)
  let y = mmioReadS
  ret y
"
def namesP : Prog := match parseProg namesW with | .ok p => p | .error _ => []
#guard namesP.length == 2
#guard match SceSyntax.parseProg namesW with | .ok q => q.length == 2 && (namesP.zip q).all fun (a, b) => sameDecl a b | .error _ => false
#guard SceSyntax.showProg namesP == showProg namesP
#guard sceRT namesP
#guard (progU namesW).length == 2 && sceRT (progU namesW)
/-- No type name is reserved either: `Win`, `SWin` and `SReg` not followed by `[` (a user type, a type parameter, a
`«…»` name) read under `SceSyntax` exactly as under `Syntax`, print the same, and read back. -/
def tyNamesW : List String :=
  ["type Win = Int\ndef f(x : Win) : Win = ret x",
   "def f[Win](x : Win) : Win = ret x",
   "def g[SReg](x : SReg) : SReg = ret x",
   "type SWin = Int\ndef h(x : SWin) : Int = ret x",
   "type «Win» = Int\ndef k(x : «Win») : Win = ret x"]
def coreP (s : String) : Prog := match parseProg s with | .ok p => p | .error _ => []
#guard tyNamesW.all fun s => !(coreP s).isEmpty
#guard tyNamesW.all fun s => match SceSyntax.parseProg s with
  | .ok q => q.length == (coreP s).length && ((coreP s).zip q).all fun (a, b) => sameDecl a b
  | .error _ => false
#guard tyNamesW.all fun s => SceSyntax.showProg (coreP s) == showProg (coreP s) && sceRT (coreP s)
#guard tyNamesW.all fun s => !(progU s).isEmpty && sceRT (progU s)
-- the window types still read where `[` follows, also beside a type parameter named `Win`
#guard (SceSyntax.parseProg "def f[Win]{d}(x : Win * Win[d, 8, align 3, rw, 64]) : Int = ret 0") matches .ok _
/-- Negative: an unknown type so named is refused by both, with core's error text and position. -/
def unkW : List String := ["def f(x : Win) : Int = ret x", "def f(x : SReg) : Int = ret x", "def f(x : SWin) : Int = ret x"]
#guard unkW.all fun s => match parseProg s, SceSyntax.parseProg s with
  | .error a, .error b => toString a == toString b
  | _, _ => false
/-- The adversarial case: a call whose bracket also reads as a window bracket.  Every window bracket has a bare number
at the top level (a width or `al`), which no type starts with, so the core parser refuses such a call (a call's bracket
holds types): there is no window-free program for the window arm to capture.  `SceSyntax` refuses it as well (the
operand of a window operation is an atom). -/
def advW : String := "def f{d}(x : Int) : Int =\n  let y = regShare[d, 32, rw](x)\n  ret y"
#guard (parseProg advW) matches .error _
#guard (SceSyntax.parseProg advW) matches .error _
#guard (parseProg "def f{d}(x : Int) : Int =\n  let y = winSplit[d, 8, 8, 3, rw, 64](x)\n  ret y") matches .error _

/-! ### End to end: the entry our clients use (`SceFront.elaborate` → `Front.checked?`) and `sce`'s emission -/

def fsW : SceRun.FS := fun f => if f == "w.u" then .ok winU else .error s!"no such file ({f})"
def frontW : SceFront.Front := SceFront.elaborate "w.u" [] fsW
#guard frontW.diags.isEmpty
#guard (frontW.checked?.map (·.prog.length)) == some 5
#guard match frontW.checked? with
  | some c => SceRun.recheck (SceSyntax.showProg c.prog) {} [] c.prog == none
  | none => false
#guard SceRun.run ["w.u"] fsW == { stdout := SceText.header "w.u" ++ "\n" ++ SceSyntax.showProg frontW.prog ++ "\n" }
#guard SceFront.rtCheck frontW.prog
-- the core round trip refuses the same program (the reason `rtCheck` reads through `SceSyntax`)
#guard !(match parseProg (showProg frontW.prog) with | .ok _ => true | .error _ => false)

/-- The core round trip, as `SceFront.rtCheck` was before the window syntax. -/
def coreRtCheck (p : Prog) : Bool := match parseProg (showProg p) with
  | .ok q => q.length == p.length && (p.zip q).all fun (a, b) => sameDecl a b
  | .error _ => false
-- window-free programs: the new `rtCheck` agrees with the core one
#guard (plainProgs ++ plainU).all fun p => SceFront.rtCheck p == coreRtCheck p
#guard plainProgs.all SceFront.rtCheck
/-- Window-free emission is byte-identical: `sce` on each `.u` program of this file (as a one-file tree) prints
exactly the core printer's text, as before the window syntax; `preludeU`, `em0U`, `scen`, `m1U`, `spiU`, `hexW`, `nW`, `shU`, `devU1`, `mmioDU`, `regDU`, `devLHead`. -/
def fsOne (s : String) : SceRun.FS := fun f => if f == "p.u" then .ok s else .error s!"no such file ({f})"
def emitOld (s : String) : String :=
  SceText.header "p.u" ++ "\n" ++ showProg (SceFront.elaborate "p.u" [] (fsOne s)).prog ++ "\n"
def plainUS : List String := [preludeU, em0U, scen, m1U, spiU, hexW, nW, shU, devU1, mmioDU, regDU, devLHead]
#guard plainUS.all fun s => let r := SceRun.run ["p.u"] (fsOne s); r.code != 0 || r.stdout == emitOld s
#guard (plainUS.filter fun s => (SceRun.run ["p.u"] (fsOne s)).code == 0).length == 5

/-! ### `.w` input: read and printed with `SceSyntax` -/

def fsOneW (s : String) : SceRun.FS := fun f => if f == "p.w" then .ok s else .error s!"no such file ({f})"
def winW : String := SceSyntax.showProg frontW.prog ++ "\n"
-- a window `.w` file passes: exit 0, the same text back under the `.w` header, and it re-checks
#guard SceRun.run ["p.w"] (fsOneW winW) == { stdout := SceText.header "p.w" ++ "\n" ++ winW }
#guard SceRun.recheck winW {} [] frontW.prog == none
-- `sce w.u -o o.w`, then `sce o.w`: accepted (what `sce` writes for a window program, its `.w` mode reads)
#guard match (SceRun.run ["w.u", "-o", "o.w"] fsW).write with
  | some (f, s) => f == "o.w" && (SceRun.run ["o.w"] (fun g => if g == "o.w" then .ok s else .error "no such file")).code == 0
  | none => false
/-- Window-free `.w` byte identity: each corpus program and each `.u` emission above, given as a `.w` file in the core
printer's text, is emitted exactly as the core printer prints it (as before the window syntax). -/
def plainW : List String :=
  plainProgs.map (fun p => showProg p ++ "\n") ++
  (plainUS.filter fun s => (SceRun.run ["p.u"] (fsOne s)).code == 0).map fun s =>
    showProg (SceFront.elaborate "p.u" [] (fsOne s)).prog ++ "\n"
#guard plainW.length == 18 + 5
-- each of the 23 texts reads to the same program under `SceSyntax` as under the core parser, so `runW`, whose
-- checks after the parse are unchanged, treats it as before; the 15 that `sce` accepts as one `.w` file are emitted
-- byte for byte as the core printer prints them, and the other 8 (library fragments that are not whole programs)
-- are refused by the checker (exit 2) after a successful parse, as before
#guard plainW.all fun s => match Syntax.parseProg s, SceSyntax.parseProg s with
  | .ok p, .ok q => p.length == q.length && (p.zip q).all fun (a, b) => sameDecl a b
  | _, _ => false
def wOK : List String := plainW.filter fun s => (SceRun.run ["p.w"] (fsOneW s)).code == 0
#guard wOK.length == 15
#guard wOK.all fun s => SceRun.run ["p.w"] (fsOneW s) == { stdout := SceText.header "p.w" ++ "\n" ++ s }
#guard (plainW.filter fun s => (SceRun.run ["p.w"] (fsOneW s)).code == 2).length == 8

end WinDrop

end USyntaxTest
