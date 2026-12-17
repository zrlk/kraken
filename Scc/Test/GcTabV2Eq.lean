import Scc.Be.GcTabV2

/-!
# The version 2 writer agrees with the serialiser when no register is saved (untrusted test)

Uniform tables: scc's serialiser `Scc.Cert.Maps.tableItems` (MapsSer) writes maps
format version 2 with `nSaves = 0` in every entry. The quality back end's writer
`Scc.Be.GcTabV2.tableItemsV2` writes the same format with save words. Pinned here: given an
empty save list for every map, the two writers give the **same items**, byte for byte, so the
back end's tables equal scc's wherever it saves no register. Checked by the kernel (`decide`),
on fixed tables: frameless entries, block and call entries with slot and register roots of both
tags, a `ret`, morestack's `ret` entry present or absent, tail successors, and a label lookup
that fails (both writers then refuse).
-/

namespace Scc.Test.GcTabV2Eq

open Scc.Cert.Maps
open Scc.Be.GcTabV2

/-- The label of a text address in the examples. -/
def lab : Nat → Option String
  | 0 => some "f"
  | 8 => some ".L1"
  | 16 => some ".L2"
  | 24 => some ".L3"
  | 40 => some "g"
  | _ => none

/-- Two functions: `f` (entry, a block, a call with roots, a `ret`) and `g` (entry). -/
def t1 : Tables where
  maps := [
    { pt := ⟨.blockEntry, 0⟩, roots := [(.slot 16, .heap)], frameless := true },
    { pt := ⟨.blockEntry, 8⟩, roots := [(.slot (-8), .heap), (.slot (-16), .stack)] },
    { pt := ⟨.call, 16⟩, roots := [(.slot (-8), .heap), (.reg 3, .heap)] },
    { pt := ⟨.blockEntry, 16⟩, roots := [(.slot (-8), .heap)] },
    { pt := ⟨.ret, 24⟩, roots := [], frameless := true },
    { pt := ⟨.blockEntry, 40⟩, roots := [], frameless := true } ]
  succs := [ ⟨0, [8], []⟩, ⟨8, [16], []⟩, ⟨16, [24], ["g"]⟩, ⟨40, [], []⟩ ]

/-- The same text with no maps at all (only successors). -/
def t0 : Tables where
  maps := []
  succs := [ ⟨0, [], []⟩ ]

/-- A map at an address with no label: both writers refuse. -/
def tBad : Tables where
  maps := [ { pt := ⟨.blockEntry, 4⟩, roots := [] } ]
  succs := []

/-- The descriptor labels without morestack (no `ret` entry). -/
def dNoMs : Scc.Cert.Maps.DescLabels := { msStart := none, msRet := none }

/-- Every name is a label of the text. -/
def anyLabel (_ : String) : Bool := true

/-- No register saved anywhere: one empty save list per map. -/
def noSaves (t : Tables) : List (List Int) := t.maps.map fun _ => []

/-- The two writers' results, compared as optional item lists (an error is `none`). -/
def same (t : Tables) (d : Scc.Cert.Maps.DescLabels) : Bool :=
  (tableItemsV2 t (noSaves t) lab d anyLabel).toOption == (tableItems t lab d anyLabel).toOption

theorem same_t1 : same t1 {} = true := by decide
theorem same_t1_noMs : same t1 dNoMs = true := by decide
theorem same_t0 : same t0 {} = true := by decide
theorem same_t0_noMs : same t0 dNoMs = true := by decide

/-- The comparison is not vacuous: the writers succeed on `t1`, and its maps header says format 2
with 7 entries (6 maps and morestack's `ret`) and 6 root words. -/
theorem t1_ok : ((tableItems t1 lab {} anyLabel).toOption.map (·.take 5)) =
    some [.align 8, .label mapsSym, .quad 2, .quad 7, .quad 6] := by decide

/-- Both writers refuse a map without a label (so `same` is not true merely because both fail
elsewhere). -/
theorem bad_both_refuse : (tableItems tBad lab {} anyLabel).toOption = none ∧
    (tableItemsV2 tBad (noSaves tBad) lab {} anyLabel).toOption = none := by decide

/-- A save word does change the bytes: one save on `t1`'s call map gives other items. -/
theorem save_differs : ((tableItemsV2 t1 [[], [], [saveWord 3 (-24)], [], [], []] lab {} anyLabel).toOption ==
    (tableItems t1 lab {} anyLabel).toOption) = false := by decide

end Scc.Test.GcTabV2Eq
