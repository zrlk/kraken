import Scc.Cert.MapsRtA64
import Scc.Cert.MapsWinA64
import Scc.Cert.MapsRtConstA64

/-!
# scc's check of the tables on AArch64 (untrusted)

The AArch64 twin of `Scc.Cert.MapsCheckX64`. Before it writes a text, scc puts
the tables together from the constant routines' constants `consts? cfg` resolved on the text
(else `rtTablesOf`) and the non-constant functions' tables on two text ranges (`computeSplit`),
merges them in address order (`mergeTables`), and refuses (`checkTables` fails, so the CLI exits
with status 2) unless the result equals the full text's tables (`computeA64`) and is
`Tables.g2Ok` (`Tables.g1Ok` without torn-read windows), with every window well-formed against
the text (`windowsOk`, `Scc.Cert.MapsWinA64`). A wrong constant or a wrong split therefore causes a refusal, never a wrong
table. It also refuses a call whose read result's tag in the caller differs from the callee's
result tag (`checkResultTags`), and tables whose frame state (`RootMap.frameless`) disagrees
with the text's prologues and epilogues (`frameCheck`), and a text where morestack's ret label,
whose map the serialiser appends, is not on a `ret` after the frame's release above every map
(`msRetCheck`). (Every AArch64 instruction is 4 bytes.)
-/

namespace Scc.Cert.MapsA64
open Maps

/-- **Two parts' tables merged** in address order, as `compute` merges its functions' tables
(stable, so the order of a block entry and a call map at one address is kept). -/
def mergeTables (a b : Tables) : Tables :=
  { maps := sortStable (fun x y => decide (x.pt.addr ≤ y.pt.addr)) (a.maps ++ b.maps),
    succs := sortStable (fun x y => decide (x.addr ≤ y.addr)) (a.succs ++ b.succs) }

/-- **Result-tag agreement** at every call `ds ← g(..)` from `f` of a program function `g` that
has a `ret`. Its results' tags are those of the operands of its first `ret` (as `resultTags`;
`tagsOf` checks that its `ret`s agree), a list `hts` with one entry per result register, in
order. The rule, per position `i`:

* `ds` and `hts` must have the same length (else refusal);
* if `f` reads `ds[i]` (anywhere in its body), `f`'s tag of `ds[i]` must equal `hts[i]`, in both
  directions (a tag `f` lacks is a missing root; a tag `g` lacks roots a non-pointer);
* if `f` never reads `ds[i]` (an unused result), position `i` is not compared, so a heap result
  that the caller drops is not a refusal.

Calls of routines that are not program functions are not compared. The tags are trusted from
the IR; this catches a callee and a caller that disagree, as the allocator once (result
untagged, destination heap) and `scc_rt_main` once (`rodata`'s result heap, destination
untagged) did. -/
def checkResultTags (p : IR.Program) : Except String Unit :=
  p.funcs.forM fun f => do
    let reads := f.blocks.flatMap fun b =>
      b.insts.flatMap IR.StackMap.instUses ++ IR.StackMap.termUses b.term
    f.blocks.forM fun b => b.insts.forM fun
      | .call ds g _ => match p.funcs.find? (·.name == g) with
        | none => pure ()
        | some h => do
          let hts := (h.blocks.findSome? fun b => match b.term with
            | .ret vs => some (vs.map fun | .reg v => tagOf h v | .imm _ => none)
            | _ => none).getD []
          unless hts.isEmpty || ds.length == hts.length do
            throw s!"tables: {f.name}'s call of {g}: {ds.length} destinations for {hts.length} results"
          (ds.zip hts).forM fun (d, ht) =>
            unless !reads.contains d || tagOf f d == ht do
              throw s!"tables: {f.name}'s call of {g}: result {d}'s tag differs from {g}'s"
      | _ => pure ()

/-! ## The frame state -/

/-- The instructions of the text with their addresses, counted as `itemsOf` counts them (from
address `a`, `.p2align` included), up to the first section switch. -/
def insDirs : List Scc.Emit.A64.Item → Nat → List (Nat × Directive)
  | [], _ => []
  | .raw s :: rest, a =>
    if endsText s then [] else match p2alignOf? s with
      | some k => insDirs rest ((a + 2 ^ k - 1) / 2 ^ k * 2 ^ k)
      | none => insDirs rest a
  | .d (.label _) :: rest, a => insDirs rest a
  | .d d :: rest, a => (a, d) :: insDirs rest (a + 4)
  | .comment _ :: rest, a => insDirs rest a

/-- The end of the frame's allocation beyond the immediate range, `k` the value of `x16` so far
(`x16After`): more of the `movz`/`movk x16` run, then `add sp, sp, x16, uxtx` (the allocation) or
`add x9, sp, x16, uxtx` (the stack check) with `x16 < 0`. -/
def allocEnd (k : Nat) : List Directive → Bool
  | [] => false
  | d :: rest => match d with
    | .instr ⟨_, .ADD_e dd s o@(.ext _)⟩ =>
      isSp s && (isSp dd || spReg dd == some .X9) && (addend (some k) o).any (· < 0)
    | _ => match x16After (some k) d with
      | some k' => allocEnd k' rest
      | none => false

/-- The prologue's first instructions, `ds` the text's directives from the map's address on: the
frame's allocation `sub sp, sp, #F`, the stack check's `sub x9, sp, #F`, or (a frame beyond the
immediate range, `addImm`) a `movz`/`movk x16` run of a negative constant that ends in
`add sp|x9, sp, x16, uxtx` (`allocEnd`). A `movz x16` that starts any other run (a far slot's
`ldr`/`str [sp, x16, uxtx]`, a slot's address, a compare) is no allocation. -/
def isFrameAlloc : List Directive → Bool
  | [] => false
  | d :: rest => match d with
    | .instr ⟨_, .SUB_e dd s (.imm _)⟩ => isSp s && (isSp dd || spReg dd == some .X9)
    | _ => match x16After none d with
      | some k => allocEnd k rest
      | none => false

/-- The epilogue's last instruction before `ret`: the frame's release `add sp, sp, ..`. -/
def isFrameFree : Directive → Bool
  | .instr ⟨_, .ADD_e d s _⟩ => isSp d && isSp s
  | _ => false

/-- `ret`. -/
def isRet : Directive → Bool
  | .instr ⟨_, .RET _⟩ => true
  | _ => false

/-- **The frame state against the text** (`RootMap.frameless`): a map is frameless exactly if it
is a `ret`'s or the block entry at an IR function's symbol; every such function has that map; a
frameless block entry is on the frame's allocation (`isFrameAlloc`: the frame record is not set
up yet), a `ret`'s map on a `ret` right after the frame's release (`isFrameFree`: it is torn
down), and no other map is on an allocation. The tables are built that way (`fnMapsW`); this
guards the rule against the emitted text. -/
def frameCheck (p : IR.Program) (its : List Scc.Emit.A64.Item) (items : List Item) (t : Tables) :
    Except String Unit := do
  let ds := insDirs its 0
  let at? (a : Nat) : Option Directive := ds.lookup a
  -- `before?` scans the text from the start on each call (quadratic in the text over all ret
  -- maps); fine at fixture sizes, an index would make it linear.
  let before? (a : Nat) : Option Directive := ((ds.takeWhile (·.1 != a)).getLast?).map (·.2)
  -- the text's directives from address `a` on (empty when no instruction is at `a`), for
  -- `isFrameAlloc`, which reads the whole `movz`/`movk x16` run; linear, as `at?` is
  let textFrom (a : Nat) : List Directive := (ds.dropWhile (·.1 != a)).map (·.2)
  let entries ← p.funcs.mapM fun f => match labelAddr items f.name with
    | some a => pure a
    | none => throw s!"tables: no label {f.name}"
  for (f, a) in p.funcs.zip entries do
    unless t.maps.any (fun m => m.pt.kind == .blockEntry && m.pt.addr == a && m.frameless) do
      throw s!"tables: {f.name}'s entry {a} has no frameless block entry"
  for m in t.maps do
    let a := m.pt.addr
    let want := m.pt.kind == .ret || (m.pt.kind == .blockEntry && entries.contains a)
    unless m.frameless == want do throw s!"tables: the map at {a} is {if want then "not " else ""}frameless"
    if m.frameless then
      if m.pt.kind == .ret then
        unless (at? a).any isRet && (before? a).any isFrameFree do
          throw s!"tables: the frameless ret map at {a} is not on add sp, sp, ..; ret"
      else unless isFrameAlloc (textFrom a) do
        throw s!"tables: the frameless block entry at {a} is not on the frame's allocation"
    else if isFrameAlloc (textFrom a) then
      throw s!"tables: the map at {a} is on the frame's allocation but not frameless"

/-- **Morestack's `ret` against the text and the tables**: the serialiser appends a rootless
frameless `ret` map at morestack's ret label after the tables' maps (`Scc.Cert.Maps.msRetEntry`),
so the label must be in the text, on a `ret` right after the frame's release (`isFrameFree`: the
trampoline's frame is torn down, as at every frameless `ret` map), and every map of the tables
must be below it (the appended entry keeps the maps sorted). -/
def msRetCheck (its : List Scc.Emit.A64.Item) (items : List Item) (t : Tables) :
    Except String Unit := do
  let some a := labelAddr items IR.StackMap.msRetLabel
    | throw s!"tables: no label {IR.StackMap.msRetLabel} (morestack's ret)"
  let ds := insDirs its 0
  unless (ds.lookup a).any isRet && (((ds.takeWhile (·.1 != a)).getLast?).map (·.2)).any isFrameFree do
    throw s!"tables: morestack's ret label at {a} is not on add sp, sp, ..; ret"
  for m in t.maps do
    unless m.pt.addr < a do
      throw s!"tables: the map at {m.pt.addr} is not below morestack's ret label at {a}"

/-- **The check with constants `c`**: the constant routines' tables (`c` resolved on the text,
else `rtTablesOf`) merged with `computeSplit`'s equal `computeA64`'s tables, which are
`g2Ok`, their windows are well-formed (`windowsOk`), their frame state agrees with the text (`frameCheck`), morestack's ret label is
above every map on a frameless `ret` (`msRetCheck`), the certificate's checker
accepts them with scc's liveness witnesses (`checkW`, `witness`), and the program's result tags
agree (`checkResultTags`). -/
def checkTablesWith (c : Option RTables) (p : IR.Program) (its : List Scc.Emit.A64.Item)
    (ms : List (String × List Int × List Int)) : Except String Unit := do
  let items ← itemsOf its
  let rt ← match c.bind (·.resolve endL items) with
    | some t => pure t
    | none => rtTablesOf p its
  let user ← computeSplit p its ms
  let full ← computeA64 p its
  unless mergeTables rt user == full do
    throw "tables: the constant routines' and the split tables differ from the text's"
  unless full.g2Ok do throw "tables: not of the format's shape"
  windowsOk (insDirs its 0) (items.filterMap fun | .label a l => some (a, l) | _ => none) full
  frameCheck p its items full
  msRetCheck its items full
  -- the certificate's checker accepts these tables with scc's liveness witnesses (the
  -- reference liveness is a post-fixpoint: its iteration converged)
  let (items', fns) ← fnTagsA64 p its
  unless checkW fns items' (witness fns items') full do
    throw "tables: the liveness witnesses are no post-fixpoint, or their tables differ"
  checkResultTags p

/-- **The check scc runs** for configuration `cfg` (see the module docstring). -/
def checkTables (cfg : Config) (p : IR.Program) (its : List Scc.Emit.A64.Item)
    (ms : List (String × List Int × List Int)) : Except String Unit :=
  checkTablesWith (Scc.Cert.MapsRtA64.consts? cfg) p its ms

end Scc.Cert.MapsA64
