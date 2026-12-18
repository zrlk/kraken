import Scc.Cert.MapsX64

/-!
# Torn-read windows against the x64 text (`windowsOk`)

The text side of a torn-read window (the table side is `Scc.Cert.Maps.Tables.windowsShape`).
A window is marked by four reserved labels `.Lscc_tw.R.<id>`, `.Lscc_tw.S.<id>`,
`.Lscc_tw.C.<id>`, `.Lscc_tw.F.<id>` (one `<id>` per window, unique in the text) and described by
one restart descriptor `{start := S, commit := C, restart := R, fail := F, kind := .window}` with a
sequence-start map at `R`. `windowsOk` checks every descriptor against the text, rule by rule
(the rule names are those of the window-check design, W1-W6, and W2′):

* **W1 labels.** The four labels exist once each, `R`, `S`, `C` are the descriptor's restart,
  start and commit, `R` is the instruction just before `S`, and every reserved label belongs to a
  descriptor.
* **W2 straight line, one entry.** `[R, C)` is exactly the five instructions below, the last a
  `jne` to `F`; `F` is outside `[R, C)` and is not `C`; no jump or call anywhere in the text
  targets an address in `[S, C)`, so `S` is reached only by falling through from `R` (map keys
  inside `[S, C)` are refused by `windowsShape`).
* **W2′ parity at C.** The instruction at `C` is `testq $1, P` (64-bit register `P`, immediate 1:
  the one accepted form) and the next is `jne F`; nothing jumps to `C` or to that `jne`, and no map
  is keyed at either. An odd observed word (a writer mid-write) leaves by `F` before `D` is used, so
  between `C` and the branch `D` may be torn and is in no map.
* **W3 whitelist.** In order: `movq W, P` (the observation), `movq 8f(B), D` (the word load),
  `movq W, Q` (the re-read), `cmpq` of `P` and `Q`, `jne F`. Nothing else: a store, `push`,
  `call`, a locked instruction, `test`, any arithmetic or register move is refused because it is
  not in this list.
* **W3′ idempotence of the rewind.** `P`, `D`, `Q` are not `%rsp` or `%rbp` and are not an
  address register of `W` or `B`; only they (and the flags, by the `cmp`) are written in the
  range, by the shape. The flags are dead at `R`: the range's `cmp` writes them before its `jne`
  reads them, and every path out of the range passes that `cmp`, so no flags value from before
  `R` is read after it (discharged by the shape; no separate check).
* **W4 operands.** The observation and the re-read have the identical memory operand; the word
  load is `[B + 8f]` (base register only, displacement a multiple of 8) where `B` is a heap root
  of the sequence-start map at `R`; the protocol word `W`'s displacement is a multiple of 8 too
  (the 8-byte observation and re-read are aligned: a misaligned shared access is not
  single-copy atomic); `P`, `D`, `Q` are pairwise distinct; the `cmp` compares
  exactly `P` and `Q`; nothing in the range reads `D` (by the shape).
* **W5 maps.** (a) The sequence-start map at `R` lists `B` as a heap root and names none of
  `P`, `D`, `Q`. (a′) `W` is `[Wb + disp]` (a base register, no index, not `%rip`-relative) and
  `Wb` is a heap root of that map too: the word is a field of a heap cell (base in the
  register, offset in the displacement), so a thread rewound to `R` across a relocation
  re-reads it through a relocated base. The check ties the operand to a listed heap root; that
  the root really is one is the map's truth (`MapsCompute`), as for `B`. (b) None of `P`, `D`, `Q` is live at `F`: on every path from `F` it is written
  before it is read (a conservative scan: an instruction it cannot classify counts as a read of
  every register, a call reads the argument registers and writes the caller-saved ones, a `ret`
  reads the result registers). (c) No map keyed at `F` names `P`, `D` or `Q` (a map at `C` is refused by W2′).
* **W6 retry poll.** No path from `F` reaches `R` without passing a call with a call map at its
  return address (the only safe point scc emits); unresolved flow (an indirect jump) counts as a
  path.

What this proves is the shape of each window in the text: that it is the straight-line
observation, word load, re-read and compare that the binman model's torn read describes, with
the rewind restartable at `R`. That a runtime meeting these shapes meets the model's obligation
R-TB is argued, not proved.

Untrusted, like `MapsCompute`: a failed check fails a certificate, it never makes one unsound.
-/

namespace Scc.Cert.MapsX64
open Scc.Cert.Maps
open Scc.Emit.X64 (argRegs retRegs)

/-! ## Registers -/

/-- The 64-bit register of a register operand of width 64, else `none`. -/
def reg64? {w : _root_.Width} : _root_.Reg w → Option Reg64
  | .low r _ => if w == .W64 then some r else none
  | _ => none

/-- The 64-bit register a register operand of any width is part of. -/
def regOf {w : _root_.Width} : _root_.Reg w → Reg64
  | .low r _ => r
  | .ah => .rax | .bh => .rbx | .ch => .rcx | .dh => .rdx

/-- The address registers of a memory operand. -/
def addrRegs (a : AddrExpr) : List Reg64 :=
  (match a.base with | some (.reg r) => [r] | _ => []) ++
  (match a.idx with | some x => [x.reg] | none => [])

/-- The registers a register-or-memory operand reads. -/
def rmRegs {w : _root_.Width} : RegOrMem w → List Reg64
  | .reg r => [regOf r]
  | .mem a => addrRegs a

/-- The registers an operand reads. -/
def opndRegs {w : _root_.Width} : _root_.Operand w → List Reg64
  | .regOrMem rm => rmRegs rm
  | .imm _ => []

/-- A destination's reads and writes: a memory destination reads its address registers; a
64- or 32-bit register is written whole; a narrower one is merged (read and written). -/
def dstRW {w : _root_.Width} : RegOrMem w → List Reg64 × List Reg64
  | .mem a => (addrRegs a, [])
  | .reg r => if w == .W64 || w == .W32 then ([], [regOf r]) else ([regOf r], [regOf r])

/-- The caller-saved registers of the System V convention (a call writes them). -/
def callerSaved : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- A read-modify-write of `d` with source registers `s`. -/
def rmw {w : _root_.Width} (d : RegOrMem w) (s : List Reg64) : List Reg64 × List Reg64 :=
  let (r, wr) := dstRW d
  (r ++ wr ++ s, wr)

/-- **The registers an operation reads and writes** (conservative), or `none` if it is not
classified (the scan then treats it as a read of every register). -/
def opRW {w : _root_.Width} : Operation w → Option (List Reg64 × List Reg64)
  | .mov d s => let (r, wr) := dstRW d; some (r ++ opndRegs s, wr)
  | .movsx d s => let (r, wr) := dstRW d; some (r ++ rmRegs s, wr)
  | .movzx d s => let (r, wr) := dstRW d; some (r ++ rmRegs s, wr)
  | .lea d a => some (addrRegs a, [regOf d])
  | .add d s => some (rmw d (opndRegs s))
  | .sub d s => some (rmw d (opndRegs s))
  | .and d s => some (rmw d (opndRegs s))
  | .or d s => some (rmw d (opndRegs s))
  | .xor d s => match d, s with
    | .reg r, .regOrMem (.reg r') => if r == r' then some ([], [regOf r]) else some (rmw d (opndRegs s))
    | _, _ => some (rmw d (opndRegs s))
  | .cmp a b => some (rmRegs a ++ opndRegs b, [])
  | .test a b => some (rmRegs a ++ opndRegs b, [])
  | .inc d => some (rmw d [])
  | .dec d => some (rmw d [])
  | .neg d => some (rmw d [])
  | .not d => some (rmw d [])
  | .shl d c => some (rmw d (match c with | .cl => [.rcx] | _ => []))
  | .shr d c => some (rmw d (match c with | .cl => [.rcx] | _ => []))
  | .sar d c => some (rmw d (match c with | .cl => [.rcx] | _ => []))
  | .push s => some (opndRegs s ++ [.rsp], [.rsp])
  | .pop d => let (r, wr) := dstRW d; some (r ++ [.rsp], wr ++ [.rsp])
  | .call t => some (argRegs ++ [.rsp] ++ (match t with | .reg r => [regOf r] | .mem a => addrRegs a | _ => []),
      callerSaved)
  | .ret => some (retRegs ++ [.rsp], [])
  | .jcc _ _ => some ([], [])
  | .jmp (.rel _) => some ([], [])
  | .ud2 => some ([], [])
  | .nop _ => some ([], [])
  | _ => none

/-- `opRW` of a directive (a label reads and writes nothing). -/
def dirRW : Directive → Option (List Reg64 × List Reg64)
  | .instr (.regular _ _ op) => opRW op
  | .label _ => some ([], [])
  | _ => none

/-! ## Control flow on the text -/

/-- **The successors of instruction `k`** (of `n`) with directive `d`, by `lix` (a label's
instruction index): `none` if control leaves to a place the text does not name (a jump through
a register or memory, or to a label not in the text). -/
def succsOf (lix : String → Option Nat) (n k : Nat) (d : Directive) : Option (List Nat) :=
  let nxt := if k + 1 < n then [k + 1] else []
  match d with
  | .instr (.regular _ _ op) => match op with
    | .jmp t => match relLabel t with
      | some l => (lix l).map ([·])
      | none => none
    | .jcc _ l => (lix l).map (· :: nxt)
    | .ret => some []
    | .ud2 => some []
    | _ => some nxt
  | _ => some nxt

/-- Whether `d` is a call. -/
def isCall : Directive → Bool
  | .instr (.regular _ _ (.call _)) => true
  | _ => false

/-- **Register `x` may be live at the instructions in `work`** (a scan with `fuel` steps; out of
fuel counts as live): some path reads `x` before writing it, or reaches an unclassified
instruction or a place the text does not name. -/
def liveScan (ds : Array (Nat × Directive)) (lix : String → Option Nat) (x : Reg64) :
    Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | fuel + 1, k :: ws, seen =>
    if seen.contains k then liveScan ds lix x fuel ws seen
    else match ds[k]? with
      | none => liveScan ds lix x fuel ws (k :: seen)
      | some (_, d) => match dirRW d with
        | none => true
        | some (rs, wr) =>
          if rs.contains x then true
          else if wr.contains x then liveScan ds lix x fuel ws (k :: seen)
          else match succsOf lix ds.size k d with
            | none => true
            | some ss => liveScan ds lix x fuel (ss ++ ws) (k :: seen)

/-- **Instruction `r` is reachable from `work` without passing a call** (a scan with `fuel`
steps; out of fuel counts as reachable). Only a call whose return address carries a call map
(`callMapped`) ends a path (a safe point). Unresolved flow (an indirect jump, or leaving the
text's named places) counts as reachable. -/
def reachNoCall (ds : Array (Nat × Directive)) (lix : String → Option Nat)
    (callMapped : Nat → Bool) (r : Nat) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | fuel + 1, k :: ws, seen =>
    if k == r then true
    else if seen.contains k then reachNoCall ds lix callMapped r fuel ws seen
    else match ds[k]? with
      | none => true
      | some (_, d) =>
        let retMapped := match ds[k+1]? with
          | some (a, _) => callMapped a
          | none => false
        if isCall d && retMapped then reachNoCall ds lix callMapped r fuel ws (k :: seen)
        else match succsOf lix ds.size k d with
          | none => true
          | some ss => reachNoCall ds lix callMapped r fuel (ss ++ ws) (k :: seen)

/-! ## The window's instructions -/

/-- A window instruction, classified. -/
inductive WIns where
  /-- `movq a, d`: a 64-bit load into a register. -/
  | load (d : Reg64) (a : AddrExpr)
  /-- `cmpq` of two 64-bit registers. -/
  | cmp (a b : Reg64)
  /-- `jne l`. -/
  | jne (l : String)
  | other

/-- The window class of an operation. -/
def wInsOp {w : _root_.Width} : Operation w → WIns
  | .mov (.reg d) (.regOrMem (.mem a)) => match reg64? d with
    | some r => .load r a
    | none => .other
  | .cmp (.reg a) (.regOrMem (.reg b)) => match reg64? a, reg64? b with
    | some x, some y => .cmp x y
    | _, _ => .other
  | .jcc .nz l => .jne l
  | _ => .other

/-- `testq $1, r` (64-bit register, immediate 1): the parity test of `r` (W2′). -/
def parityReg? {w : _root_.Width} : Operation w → Option Reg64
  | .test (.reg r) (.imm (.int64 k)) => if k == 1 then reg64? r else none
  | _ => none

/-- The window class of a directive. -/
def wIns : Directive → WIns
  | .instr (.regular .W64 _ op) => wInsOp op
  | _ => .other

/-- The jump or call target label of a directive. -/
def targetOf : Directive → Option String
  | .instr (.regular _ _ (.jmp t)) => relLabel t
  | .instr (.regular _ _ (.call t)) => relLabel t
  | .instr (.regular _ _ (.jcc _ l)) => some l
  | _ => none

/-- Whether a root list names register `r` (with any tag). -/
def namesReg (rs : List (Loc × Tag)) (r : Reg64) : Bool :=
  rs.any fun (l, _) => l == .reg (regNum r)

/-- **One window against the text** (see the module docstring): `ds` the text's instructions
with their addresses, `labels` its labels with their addresses, `t` the tables. -/
def windowOk (ds : Array (Nat × Directive)) (labels : List (Nat × String)) (t : Tables) (q : Rseq) :
    Except String Unit := do
  let addrOf (l : String) : Option Nat := (labels.find? (·.2 == l)).map (·.1)
  let lix (l : String) : Option Nat := (addrOf l).bind fun a => ds.findIdx? (·.1 == a)
  let some id := labels.findSome? (fun (a, l) =>
      if a == q.restart then (twLabel? l).bind fun (c, id) => if c == 82 then some id else none
      else none)
    | throw s!"window at {q.restart}: W1: no label .Lscc_tw.R.<id> at its restart point"
  let w := s!"window {id}"
  unless addrOf (twName "S" id) == some q.start && addrOf (twName "C" id) == some q.commit do
    throw s!"{w}: W1: its S and C labels are not at the descriptor's start and commit"
  let some fa := addrOf (twName "F" id) | throw s!"{w}: W1: no label {twName "F" id}"
  unless fa == q.fail do throw s!"{w}: W1: the descriptor's fail point is not F"
  let some iR := ds.findIdx? (·.1 == q.restart) | throw s!"{w}: W1: no instruction at R"
  unless (ds[iR + 1]?).map (·.1) == some q.start do
    throw s!"{w}: W1: R is not the instruction just before S"
  unless (ds[iR + 5]?).map (·.1) == some q.commit do
    throw s!"{w}: W3: the range [R, C) is not five instructions"
  let cls (j : Nat) : WIns := match ds[iR + j]? with | some (_, d) => wIns d | none => .other
  let (p, wa, d, ba, qq, wa', x, y, l) ← match cls 0, cls 1, cls 2, cls 3, cls 4 with
    | .load p wa, .load d ba, .load qq wa', .cmp x y, .jne l => pure (p, wa, d, ba, qq, wa', x, y, l)
    | _, _, _, _, _ =>
      throw s!"{w}: W3: the range is not exactly the observation, the word load, the re-read, cmp and jne"
  unless l == twName "F" id do throw s!"{w}: W2: the range's jne is not to F"
  if q.restart ≤ fa && fa < q.commit then throw s!"{w}: W2: F is inside [R, C)"
  if fa == q.commit then throw s!"{w}: W2: F is C"
  unless wa == wa' do throw s!"{w}: W4: the re-read's operand differs from the observation's"
  let b : Reg64 ← match ba.base, ba.idx, ba.disp with
    | some (.reg b), none, .int64 o =>
      if o.toInt % 8 == 0 then pure b
      else throw s!"{w}: W4: the word load's displacement is not a multiple of 8"
    | _, _, _ => throw s!"{w}: W4: the word load is not [B + 8f]"
  unless p != d && p != qq && d != qq do throw s!"{w}: W4: P, D and Q are not distinct"
  if [p, d, qq].any (fun r => r == .rsp || r == .rbp) then throw s!"{w}: W3′: P, D or Q is %rsp or %rbp"
  if (addrRegs wa ++ [b]).any (fun r => r == p || r == d || r == qq) then
    throw s!"{w}: W3′: P, D or Q is an address register of the range"
  unless (x == qq && y == p) || (x == p && y == qq) do throw s!"{w}: W4: the cmp is not of P and Q"
  let pc := match ds[iR + 5]? with
    | some (_, .instr (.regular _ _ op)) => parityReg? op
    | _ => none
  unless pc == some p do throw s!"{w}: W2′: the instruction at C is not testq $1, P"
  let some (pj, _) := ds[iR + 6]? | throw s!"{w}: W2′: no jne F after the parity test"
  unless (match cls 6 with | .jne l' => l' == twName "F" id | _ => false) do
    throw s!"{w}: W2′: the parity test is not followed by jne F"
  if t.maps.any (fun m => m.pt.addr == q.commit || m.pt.addr == pj) then
    throw s!"{w}: W2′: a map is keyed at C or at the parity branch"
  for (a, dir) in ds.toList do
    if let some tl := targetOf dir then
      if let some ta := addrOf tl then
        if (q.start ≤ ta && ta ≤ q.commit) || ta == pj then
          throw s!"{w}: W2: the instruction at {a} jumps into [S, C] or to the parity branch (to {ta})"
  let some sm := t.maps.find? (fun m => m.pt.kind == .seqStart && m.pt.addr == q.restart)
    | throw s!"{w}: W5a: no sequence-start map at R"
  unless sm.roots.contains (.reg (regNum b), .heap) do
    throw s!"{w}: W4/W5a: the word load's base B is not a heap root of the sequence-start map at R"
  let wbase : Reg64 ← match wa.base, wa.idx with
    | some (.reg r), none => pure r
    | _, _ => throw s!"{w}: W5a′: W's operand is not [Wb + disp] (no base register, an index register, or %rip-relative)"
  let wAligned : Bool := match wa.disp with
    | .int64 o => o.toInt % 8 == 0
    | _ => false
  unless wAligned do throw s!"{w}: W4: the protocol word's displacement is not a multiple of 8"
  unless sm.roots.contains (.reg (regNum wbase), .heap) do
    throw s!"{w}: W5a′: W's base register is not a heap root of the sequence-start map at R"
  if [p, d, qq].any (namesReg sm.roots) then
    throw s!"{w}: W5a: the sequence-start map at R names P, D or Q"
  for m in t.maps do
    if m.pt.addr == fa && [p, d, qq].any (namesReg m.roots) then
      throw s!"{w}: W5c: the map at F names P, D or Q"
  let some iF := lix (twName "F" id) | throw s!"{w}: W1: no instruction at F"
  let fuel := 2 * ds.size + 2
  for r in [p, d, qq] do
    if liveScan ds lix r fuel [iF] [] then throw s!"{w}: W5b: a register of the window is live at F"
  let callMapped := fun a => t.maps.any (fun m => m.pt.kind == .call && m.pt.addr == a)
  if reachNoCall ds lix callMapped iR fuel [iF] [] then throw s!"{w}: W6: a path from F reaches R without a mapped call"

/-- **The torn-read windows of the text** (see the module docstring): every reserved label
belongs to a descriptor and occurs once, and every descriptor's window is well-formed
(`windowOk`). Nothing to check when the tables have no descriptor and the text no reserved
label (every text scc emits today). -/
def windowsOk (ds : List (Nat × Directive)) (labels : List (Nat × String)) (t : Tables) :
    Except String Unit := do
  let tw := labels.filterMap fun (_, l) => (twLabel? l).map fun (c, id) => (l, c, id)
  for (l, _, id) in tw do
    unless (tw.filter (·.1 == l)).length == 1 do throw s!"W1: the label {l} occurs more than once"
    let ra := (labels.find? (·.2 == twName "R" id)).map (·.1)
    unless t.rseq.any (fun q => some q.restart == ra) do
      throw s!"W1: the label {l} belongs to no restart descriptor"
  let arr := ds.toArray
  t.rseq.forM (windowOk arr labels t)

end Scc.Cert.MapsX64
