import Scc.Cert.MapsA64

/-!
# Torn-read windows against the AArch64 text (`windowsOk`)

The AArch64 mirror of `Scc.Cert.MapsWinX64` (see its docstring for the labels, the descriptor and
the rules W1-W6 and W2′; the table side is `Scc.Cert.Maps.Tables.windowsShape`). The range `[R, C)` is, in
order:

* the observation `ldr P, [W]` (or `ldar`/`ldapr P, [Wb]`),
* `dmb ishld` (optional, here),
* the word load `ldr D, [B, #8f]` (or `ldar`/`ldapr D, [B]`, f = 0),
* `dmb ishld` (optional, here),
* the re-read `ldr Q, [W]` (the observation's operand),
* `cmp Q, P` (`subs xzr, Q, P`, either order, no shift),
* `b.ne F`,

and the instruction at `C` is `tbnz P, #0, F` (W2′: the parity test, the one accepted form), with
no map keyed at `C` and no jump to `C`.

**Load order (AArch64 only; x64 is TSO).** The loads must be ordered as the model's torn read
requires: the observation is `ldar`/`ldapr`, or a plain `ldr` followed by the first
`dmb ishld` (in the Arm memory model an acquire read, AcquirePC included, is
Barrier-ordered-before every program-order-later effect); and the word load is
`ldar`/`ldapr`, or is followed by the second `dmb ishld` before the re-read (the DMB LD clause:
a read before a DMB LD is ordered before every read after it). Plain loads with no such fence
are an unordered seqlock read and are refused (`a64_plain_obs`, `a64_no_dmb`). The lowering's
form is `ldar P; ldr D; dmb ishld; ldr Q`.

**W's base.** `W` is `[Wb, #imm]` (plain offset) or `[Wb]` (`ldar`/`ldapr`), its offset is a
multiple of 8 (W4: the 8-byte observation and re-read are aligned, since a misaligned shared
access is not single-copy atomic), and `Wb` is a heap root of the sequence-start map at `R`, as
`B` is: the word is a field of a heap cell (base in the register, offset in the operand), so a
thread rewound to `R` across a relocation re-reads it through a relocated base. The check ties the operand to a listed heap root; that
the root really is one is the map's truth (`MapsCompute`), as for `B`.

Loads use the plain offset form only: a pre- or post-index (writeback) operand or a register
offset is not in the list, so W3 refuses it; no other instruction is in the list. `P`, `D`, `Q`
are 64-bit, pairwise distinct, not `x29`, `x30` or an address register of the range (W3′, W4).
The liveness scan (the window's registers dead at `F`) is conservative: an
instruction it does not classify counts as a read of every register, `bl` reads `x0`-`x7` and
writes `x0`-`x18` and `x30`, `ret` reads `x0`-`x7`.

What this proves is the shape of each window in the text; that a runtime meeting these shapes
meets the model's obligation R-TB is argued, not proved.

Untrusted, like `MapsCompute`: a failed check fails a certificate, it never makes one unsound.
-/

namespace Scc.Cert.MapsA64
open Scc.Cert.Maps
open Scc.Emit.A64 (xregNum)

/-! ## Registers (by ISA number; `sp` is 31, `xzr` none) -/

/-- The number of a register-or-zero operand (`none` for `xzr`). -/
def zrNum {w : RegWidth} : RegOrZr w → Option Nat
  | .low (.reg r) _ => some (xregNum r)
  | .low .XZR _ => none

/-- The number of a register-or-sp operand (`sp` is 31). -/
def spNum {w : RegWidth} : RegOrSp w → Nat
  | .low (.reg r) _ => xregNum r
  | .low .SP _ => 31

/-- The number of a 64-bit register operand (`none` for `xzr` or a 32-bit view). -/
def zr64 {w : RegWidth} (r : RegOrZr w) : Option Nat :=
  if w == .W64 then zrNum r else none

/-- The register numbers of an extended-register-or-immediate operand. -/
def eoiRegs : ExtOrImmReg → List Nat
  | .ext e => (zrNum e.reg.reg).toList
  | .imm _ => []

/-- The address registers of an address operand. -/
def addrNums (a : AddrExpr) : List Nat :=
  spNum a.base :: (match a.off with | .reg m => (zrNum m.reg.reg).toList | .imm _ => [])

/-- The registers a writeback address operand writes. -/
def addrWb (a : AddrExpr) : List Nat :=
  match a.off with
  | .imm { index := some _, .. } => [spNum a.base]
  | _ => []

/-- The registers `bl` writes: `x0`-`x18` and `x30`. -/
def blWrites : List Nat := List.range 19 ++ [30]

/-- **The registers an operation reads and writes** (conservative), or `none` if it is not
classified. -/
def opRW {w : RegWidth} : Operation w → Option (List Nat × List Nat)
  | .LDR d (.addr a) => some (addrNums a, (zrNum d).toList ++ addrWb a)
  | .LDR d (.lit _) => some ([], (zrNum d).toList)
  | .LDUR d a => some ([spNum a.base], (zrNum d).toList)
  | .STR s a => some ((zrNum s).toList ++ addrNums a, addrWb a)
  | .STUR s a => some ((zrNum s).toList ++ [spNum a.base], [])
  | .LDAR _ _ _ d b => some ([spNum b], (zrNum d).toList)
  | .ORR_s d s1 s2 => some ((zrNum s1).toList ++ (zrNum s2.reg).toList, (zrNum d).toList)
  | .ADD_s d s1 s2 => some ((zrNum s1).toList ++ (zrNum s2.reg).toList, (zrNum d).toList)
  | .SUB_s d s1 s2 => some ((zrNum s1).toList ++ (zrNum s2.reg).toList, (zrNum d).toList)
  | .SUBS_s d s1 s2 => some ((zrNum s1).toList ++ (zrNum s2.reg).toList, (zrNum d).toList)
  | .ADD_e d s o => some (spNum s :: eoiRegs o, [spNum d])
  | .SUB_e d s o => some (spNum s :: eoiRegs o, [spNum d])
  | .SUBS_e d s o => some (spNum s :: eoiRegs o, (zrNum d).toList)
  | .MOVZ d _ _ => some ([], (zrNum d).toList)
  | .MOVN d _ _ => some ([], (zrNum d).toList)
  | .MOVK d _ _ => some ((zrNum d).toList, (zrNum d).toList)
  | .BL _ => some ((List.range 8) ++ [31], blWrites)
  | .RET r => some ((List.range 8) ++ (zrNum r).toList, [])
  | .B _ => some ([], [])
  | .B_cond _ _ => some ([], [])
  | .CBZ r _ => some ((zrNum r).toList, [])
  | .CBNZ r _ => some ((zrNum r).toList, [])
  | .DMB _ => some ([], [])
  | .NOP => some ([], [])
  | _ => none

/-- `opRW` of a directive. -/
def dirRW : Directive → Option (List Nat × List Nat)
  | .instr ⟨_, op⟩ => opRW op
  | .label _ => some ([], [])
  | _ => none

/-! ## Control flow on the text -/

/-- The successors of instruction `k` (of `n`); `none` if control leaves to a place the text
does not name. -/
def succsOf (lix : String → Option Nat) (n k : Nat) (d : Directive) : Option (List Nat) :=
  let nxt := if k + 1 < n then [k + 1] else []
  let cond (t : ConstExpr) : Option (List Nat) := match t with
    | .label l => (lix l).map (· :: nxt)
    | _ => none
  match d with
  | .instr ⟨_, op⟩ => match op with
    | .B (.label l) => (lix l).map ([·])
    | .B _ => none
    | .B_cond _ t => cond t
    | .CBZ _ t => cond t
    | .CBNZ _ t => cond t
    | .TBZ _ _ t => cond t
    | .TBNZ _ _ t => cond t
    | .RET _ => some []
    | .BR _ => none
    | _ => some nxt
  | _ => some nxt

/-- Whether `d` is a call. -/
def isCall : Directive → Bool
  | .instr ⟨_, .BL _⟩ => true
  | .instr ⟨_, .BLR _⟩ => true
  | _ => false

/-- **Register `x` may be live at `work`** (see `Scc.Cert.MapsX64.liveScan`). -/
def liveScan (ds : Array (Nat × Directive)) (lix : String → Option Nat) (x : Nat) :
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

/-- **Instruction `r` is reachable from `work` without passing a call** (see
`Scc.Cert.MapsX64.reachNoCall`). -/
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

/-- A window instruction, classified: a 64-bit load into register `d` from base `b` at
constant offset `o` (plain offset form, or `ldar`/`ldapr` with `acq`), `dmb ishld`, a register
compare, `b.ne`. -/
inductive WIns where
  | load (d b : Nat) (o : Int) (acq : Bool)
  | dmbLd
  | cmp (a b : Nat)
  | bne (l : String)
  | other

/-- The window class of an operation. -/
def wInsOp {w : RegWidth} : Operation w → WIns
  | .LDR d (.addr ⟨b, .imm { imm := c, index := none }⟩) =>
    match zr64 d, constInt c with
    | some r, some o => .load r (spNum b) o false
    | _, _ => .other
  | .LDAR k false .W64 d b => match zr64 d with
    | some r => .load r (spNum b) 0 k.isAcquire
    | none => .other
  | .DMB .ld => .dmbLd
  | .SUBS_s (.low .XZR _) a ⟨b, amt, .LSL⟩ =>
    match zr64 a, zr64 b with
    | some x, some y => if amt.toInt == 0 then .cmp x y else .other
    | _, _ => .other
  | .B_cond .NE (.label l) => .bne l
  | _ => .other

/-- `tbnz r, #0, l` (64-bit `r`): the parity test of `r` and its target (W2′). -/
def parityTbnz? {w : RegWidth} : Operation w → Option (Nat × String)
  | .TBNZ r 0 (.label l) => (zr64 r).map (·, l)
  | _ => none

/-- The window class of a directive. -/
def wIns : Directive → WIns
  | .instr ⟨_, op⟩ => wInsOp op
  | _ => .other

/-- The branch or call target label of a directive. -/
def targetOf : Directive → Option String
  | .instr ⟨_, op⟩ => match op with
    | .B (.label l) | .BL (.label l) | .B_cond _ (.label l) => some l
    | .CBZ _ (.label l) | .CBNZ _ (.label l) => some l
    | .TBZ _ _ (.label l) | .TBNZ _ _ (.label l) => some l
    | _ => none
  | _ => none

/-- Whether a root list names register number `r`. -/
def namesReg (rs : List (Loc × Tag)) (r : Nat) : Bool :=
  rs.any fun (l, _) => l == .reg r

/-- **One window against the text** (see the module docstring). -/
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
  let cls (j : Nat) : WIns := match ds[iR + j]? with | some (_, d) => wIns d | none => .other
  -- the optional `dmb ishld` after the observation (f1) and after the word load (f2)
  let f1 := match cls 1 with | .dmbLd => 1 | _ => 0
  let f2 := match cls (2 + f1) with | .dmbLd => 1 | _ => 0
  let fence := f1 + f2
  unless (ds[iR + 5 + fence]?).map (·.1) == some q.commit do
    throw s!"{w}: W3: the range [R, C) is not the window's {5 + fence} instructions"
  let shape := "W3: the range is not exactly the observation, [dmb ishld,] the word load, [dmb ishld,] the re-read, cmp and b.ne"
  let (p, wb, wo, pAcq, d, b, bo, dAcq) ← match cls 0, cls (1 + f1) with
    | .load p wb wo pa, .load d b bo da => pure (p, wb, wo, pa, d, b, bo, da)
    | _, _ => throw s!"{w}: {shape}"
  let (qq, wb', wo', x, y, l) ← match cls (2 + fence), cls (3 + fence), cls (4 + fence) with
    | .load qq wb' wo' _, .cmp x y, .bne l => pure (qq, wb', wo', x, y, l)
    | _, _, _ => throw s!"{w}: {shape}"
  unless l == twName "F" id do throw s!"{w}: W2: the range's b.ne is not to F"
  if q.restart ≤ fa && fa < q.commit then throw s!"{w}: W2: F is inside [R, C)"
  if fa == q.commit then throw s!"{w}: W2: F is C"
  unless wb == wb' && wo == wo' do throw s!"{w}: W4: the re-read's operand differs from the observation's"
  unless bo % 8 == 0 do throw s!"{w}: W4: the word load's offset is not a multiple of 8"
  unless wo % 8 == 0 do throw s!"{w}: W4: the protocol word's displacement is not a multiple of 8"
  unless p != d && p != qq && d != qq do throw s!"{w}: W4: P, D and Q are not distinct"
  if [p, d, qq].any (fun r => r == 29 || r == 30 || r == 31) then throw s!"{w}: W3′: P, D or Q is x29, x30 or sp"
  if [wb, b].any (fun r => r == p || r == d || r == qq) then
    throw s!"{w}: W3′: P, D or Q is an address register of the range"
  unless (x == qq && y == p) || (x == p && y == qq) do throw s!"{w}: W4: the cmp is not of P and Q"
  unless pAcq || f1 == 1 do
    throw s!"{w}: W4o: the observation is a plain ldr with no dmb ishld after it"
  unless dAcq || f2 == 1 do
    throw s!"{w}: W4o: the word load is a plain ldr with no dmb ishld before the re-read"
  let pc := match ds[iR + 5 + fence]? with
    | some (_, .instr ⟨_, op⟩) => parityTbnz? op
    | _ => none
  unless pc == some (p, twName "F" id) do throw s!"{w}: W2′: the instruction at C is not tbnz P, #0, F"
  if t.maps.any (·.pt.addr == q.commit) then throw s!"{w}: W2′: a map is keyed at C"
  for (a, dir) in ds.toList do
    if let some tl := targetOf dir then
      if let some ta := addrOf tl then
        if q.start ≤ ta && ta ≤ q.commit then
          throw s!"{w}: W2: the instruction at {a} jumps into [S, C] (to {ta})"
  let some sm := t.maps.find? (fun m => m.pt.kind == .seqStart && m.pt.addr == q.restart)
    | throw s!"{w}: W5a: no sequence-start map at R"
  unless sm.roots.contains (.reg b, .heap) do
    throw s!"{w}: W4/W5a: the word load's base B is not a heap root of the sequence-start map at R"
  unless sm.roots.contains (.reg wb, .heap) do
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

/-- **The torn-read windows of the text** (see `Scc.Cert.MapsX64.windowsOk`). -/
def windowsOk (ds : List (Nat × Directive)) (labels : List (Nat × String)) (t : Tables) :
    Except String Unit := do
  let tw := labels.filterMap fun (_, l) => (twLabel? l).map fun (c, id) => (l, c, id)
  for (l, _, id) in tw do
    unless (tw.filter (·.1 == l)).length == 1 do throw s!"W1: the label {l} occurs more than once"
    let ra := (labels.find? (·.2 == twName "R" id)).map (·.1)
    unless t.rseq.any (fun q => some q.restart == ra) do
      throw s!"W1: the label {l} belongs to no restart descriptor"
  t.rseq.forM (windowOk ds.toArray labels t)

end Scc.Cert.MapsA64
