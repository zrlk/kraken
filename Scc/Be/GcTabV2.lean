import Scc.Cert.MapsEmitX64
import Scc.Lower.SpecX64

/-!
# Version 2 GC tables for the quality back end (x86-64; untrusted)

`scc-be-x64 --be-level 5` keeps heap references in callee-saved registers (`%rbx`,
`%r12`–`%r15`) across calls. The tables `Scc.Cert.MapsX64` computes from the text are slot-only,
so they cannot describe these roots. This module writes **maps format version 2** (with
register roots; the layout a version-2 reader of the runtime, `runtime/efi/stub/gctab_x64.h`, reads)
from the computed tables plus what the emitter records (`Info`):

```
scc_gc_maps:  .quad 2, N, R
              N × { .quad L_pt - T, kindWord, nRoots, firstRoot, nDerived = 0, nSaves }
              R × word         -- per entry: its nRoots root words, then its nSaves save words
scc_gc_succs ... scc_gc_desc   -- as format 1 (Scc.Cert.Maps.tableItems), desc.version included
```

A save word `64·off + n` says that the frame's prologue saved callee-saved register `n` (root
numbering, `Scc.Cert.MapsX64.regNum`) in the slot at `off` from `%rbp`.

**What changes against the computed tables** (`adjust`), per entry:

* at a label of an allocated function where the prologue's saves are in effect
  (`LabelInfo.saved`), and the entry is not frameless: the callee-saved registers that hold
  live heap references there become heap register roots, and the function's save words are
  added. This covers body block entries and call entries, but not the grow stub's call, which
  comes before the saves.

A function's entry, its stack check and its grow stub's return entry are kept as computed: all
three list every tagged parameter by signature (`StackMap.checkMap`, `MapsX64.paramTags`), so
they agree (no stale root after a grow, no stack parameter missing at the entry).

A non-frameless entry inside an allocated function whose address has no label the emitter
recorded is an error: its saves would be missing. Derived pairs are not emitted
(`nDerived = 0`). Untrusted: tested by the reader's round trip and the runtime's verifier.
-/

namespace Scc.Be.GcTabV2

open Scc.Cert.Maps
open Scc.Cert.MapsX64 (regNum)

/-- What the quality emitter records about one label of an allocated function `fn`: the
callee-saved registers (root numbering) that hold its live heap references there, and whether
the prologue's saves are in effect there. -/
structure LabelInfo where
  fn : String
  regs : List Nat := []
  saved : Bool := true
  deriving Repr, Inhabited

/-- The emitter's record for the version 2 tables: its labels, and each allocated function's
save words (register in root numbering, offset from `%rbp`). -/
structure Info where
  labels : List (String × LabelInfo) := []
  saves : List (String × List (Nat × Int)) := []
  deriving Repr, Inhabited

instance : Append Info := ⟨fun a b => { labels := a.labels ++ b.labels, saves := a.saves ++ b.saves }⟩

/-- The maps' version word in format 2. -/
def mapsVersion2 : Nat := 2

/-- A save word: register `n` (root numbering) saved at offset `off` from the frame pointer. -/
def saveWord (n : Nat) (off : Int) : Int := 64 * off + n

#guard saveWord 3 (-16) == -1021 && saveWord 15 (-8) == -497

/-- **The items of the version 2 tables**: `saves` has one list of save words per map of `t`.
The successors, restart and descriptor parts are format 1's (`tableItems`, which also checks
the labels and refuses what format 1 refuses). -/
def tableItemsV2 (t : Tables) (saves : List (List Int)) (labelOf : Nat → Option String)
    (d : DescLabels) (isLabel : String → Bool) : Except String (List DItem) := do
  unless saves.length == t.maps.length do throw "gc tables v2: one save list per map"
  let v1 ← tableItems t labelOf d isLabel
  let tail := v1.dropWhile (· != .label succsSym)
  let key (l : String) : DItem := .quadDiff l (some d.textStart)
  let ms := t.maps.zip saves
  let (fs, r) := firsts (ms.map fun (m, s) => m.roots.length + s.length)
  let ents ← (ms.zip fs).mapM fun ((m, s), first) => do
    let some l := labelOf m.pt.addr | throw s!"gc tables v2: no label at address {m.pt.addr}"
    pure [key l, .quad m.kindWord, .quad m.roots.length, .quad first, .quad 0, .quad s.length]
  let msE : List DItem := match d.msRet with
    | some l => [key l, .quad msRetKindWord, .quad 0, .quad 0, .quad 0, .quad 0]
    | none => []
  let words := ms.flatMap fun (m, s) =>
    m.roots.map (fun x => Kraken.DataImage.Item.quad (encRoot x)) ++ s.map .quad
  pure ([.align 8, .label mapsSym, .quad mapsVersion2, .quad (t.maps.length + msE.length / 6),
    .quad r] ++ ents.flatten ++ msE ++ words ++ tail)

/-- **One map adjusted** (see the module docstring): `infos` the emitter's records of the labels
at its address, `owner` the allocated function whose code holds it (if any). The map and its
save words. -/
def adjust (info : Info) (infos : List LabelInfo) (owner : Option String)
    (m : RootMap) : Except String (RootMap × List Int) := do
  if m.frameless then return (m, [])
  match infos, owner with
  | [], some f => throw s!"gc tables v2: an entry at {m.pt.addr} in {f} has no recorded label"
  | [], none => return (m, [])
  | i :: _, _ =>
    unless infos.all (·.saved == i.saved) && infos.all (·.fn == i.fn) do
      throw s!"gc tables v2: labels at {m.pt.addr} disagree on the saves"
    let regs := (infos.flatMap (·.regs)).eraseDups.filter fun n =>
      !m.roots.any (·.1 == .reg n)
    let saves := if i.saved then ((info.saves.lookup i.fn).getD []).map fun (n, o) => saveWord n o
      else []
    pure ({ m with roots := m.roots ++ regs.map (fun n => (.reg n, .heap)) }, saves)

/-- **The version 2 tables' stage** for the items `its` of program `p` and the emitter's record
`info`: as `Scc.Cert.MapsX64.emitTables`, with the maps adjusted (`adjust`) and serialised in
format 2 (`tableItemsV2`). -/
def emitTables (p : IR.Program) (its : List Scc.Emit.X64.Item) (info : Info) :
    Except String (List Scc.Emit.X64.Item × List DItem) := do
  if p.growth.isNone then throw "gc tables: no Program.growth (no scc_stackmap to take call maps from)"
  let sizes := Scc.Cert.MapsX64.unitSizes its
  let items ← Scc.Cert.MapsX64.itemsOf its sizes
  let t ← Scc.Cert.MapsX64.computeX64 p its sizes
  let lm := labelMap items
  let infoOf : Std.HashMap String LabelInfo := Std.HashMap.ofList info.labels
  let infosAt (a : Nat) : List LabelInfo :=
    lm.filterMap fun (a', l) => if a' == a then infoOf.get? l else none
  -- the allocated functions' address ranges
  let ranges := info.saves.filterMap fun (f, _) =>
    match labelAddr items f, labelAddr items (Scc.Cert.MapsX64.endL f) with
    | some lo, some hi => some (f, lo, hi)
    | _, _ => none
  let ownerOf (a : Nat) : Option String :=
    (ranges.find? fun (_, lo, hi) => lo ≤ a && a < hi).map (·.1)
  let adj ← t.maps.mapM fun m => adjust info (infosAt m.pt.addr) (ownerOf m.pt.addr) m
  let tbl ← tableItemsV2 { t with maps := adj.map (·.1) } (adj.map (·.2)) (labelIn lm) {}
    (fun g => (labelAddr items g).isSome)
  pure (.dir ".section .rodata" :: tbl.map Scc.Cert.MapsX64.dataItem, tbl)

/-- An emission `e` with the version 2 tables (`emitTables`) in place of its tables, and the
data that holds them, as `Scc.Lower.X64.KabiUnit.unitE` recomputes them. -/
def withTables (e : Scc.Lower.X64.Emitted) (info : Info) : Scc.Lower.X64.Emitted :=
  let tables := emitTables e.low.ir e.items info
  { e with
    secs := Scc.Emit.Data.Secs.ofProgram e.low.ir.data
      (if e.low.ir.growth.isSome then some e.safepoints else none) (Scc.Lower.X64.tblOf tables),
    tables }

end Scc.Be.GcTabV2
