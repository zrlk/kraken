/-
**The stack need table along a tail call** (A64): a tail call pops the
caller's frame, so the callee runs at the caller's entry stack pointer;
the table's tail edge (`needOk1`: a tail callee with a row needs at most
the caller's need) carries the caller's room and limit room to the callee.

- `needOk1_tail`: the tail edge's bound from `needOk1`;
- `mem_tailCallees_func2`: a closed form's tail terminator is a tail callee
  of its `func2` (`callees`);
- `LimRoomA.tail`: the caller's limit room is the tail callee's;
- `NeedRoomA.tailOf`, `LimRoomA.tailOf`: both from `needOk1` at a tail callee.
-/
import Spike.Lib.LowerA64.LimRoom
import Spike.Lib.LowerA64.ProgC3
import Spike.Lib.LowerTailTerm

namespace Spike.Lib.LowerA64

open Scc.Cert.NeedA64 (row?)

/-- **A tail callee with a row needs at most the caller's need**
(`needOk1`'s tail edges). -/
theorem needOk1_tail {tbl : List Scc.Cert.NeedA64.Row} {name : String} {frame : Nat} {f : Scc.IR.Func}
    (h : Scc.Cert.Code1A64.needOk1 tbl name frame f = true) {g : String}
    (hg : g ∈ (Scc.Cert.Code1A64.callees f).2) {ag : String} {fg ng : Nat} (hr : row? tbl g = some (ag, fg, ng)) :
    ∀ af ff nf, row? tbl name = some (af, ff, nf) → ng ≤ nf := by
  intro af ff nf hn
  unfold Scc.Cert.Code1A64.needOk1 at h
  rw [hn] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 g hg
  rw [hr] at this
  simpa using this

/-- **A tail callee's limit room is the caller's** (the same entry stack
pointer): the caller `f`'s, the callee `g` with a row whose need is at
most `f`'s. -/
theorem LimRoomA.tail {tbl : List Scc.Cert.NeedA64.Row} {f g : String} {G : Kraken.Promising.Val → Prop} {sp : Nat}
    (h : LimRoomA tbl f G sp) {ag : String} {fg ng : Nat} (hg : row? tbl g = some (ag, fg, ng))
    (hle : ∀ af ff nf, row? tbl f = some (af, ff, nf) → ng ≤ nf) : LimRoomA tbl g G sp := by
  obtain ⟨a, ff, n, hr, hv⟩ := h
  have := hle a ff n hr
  exact ⟨ag, fg, ng, hg, fun v hv' => by have := hv v hv'; omega⟩

/-- **The caller's room is a tail callee's** from `needOk1`. -/
theorem NeedRoomA.tailOf {tbl : List Scc.Cert.NeedA64.Row} {name g : String} {frame : Nat} {f : Scc.IR.Func}
    (hn : Scc.Cert.Code1A64.needOk1 tbl name frame f = true) (hg : g ∈ (Scc.Cert.Code1A64.callees f).2)
    (hrow : (row? tbl g).isSome = true) {s : Nat} {lo : Int} (h : NeedRoomA tbl name s lo) : NeedRoomA tbl g s lo := by
  obtain ⟨⟨ag, fg, ng⟩, hr⟩ := Option.isSome_iff_exists.mp hrow
  exact h.tail hr (needOk1_tail hn hg hr)

/-- **The caller's limit room is a tail callee's** from `needOk1`. -/
theorem LimRoomA.tailOf {tbl : List Scc.Cert.NeedA64.Row} {name g : String} {frame : Nat} {f : Scc.IR.Func}
    (hn : Scc.Cert.Code1A64.needOk1 tbl name frame f = true) (hg : g ∈ (Scc.Cert.Code1A64.callees f).2)
    (hrow : (row? tbl g).isSome = true) {G : Kraken.Promising.Val → Prop} {sp : Nat} (h : LimRoomA tbl name G sp) :
    LimRoomA tbl g G sp := by
  obtain ⟨⟨ag, fg, ng⟩, hr⟩ := Option.isSome_iff_exists.mp hrow
  exact h.tail hr (needOk1_tail hn hg hr)

/-- **A closed form's tail terminator is a tail callee of its `func2`**
(`callees`). -/
theorem mem_tailCallees_func2 {name : Scc.IR.Sym} {ps sc hq : List Scc.IR.Reg} {r : Spike.Lib.LowerShape.Res2}
    {g : Scc.IR.Sym} {ws : List Scc.IR.Operand} (h : Scc.IR.Term.tail g ws ∈ Spike.Lib.LowerShape.allTerms r) :
    g ∈ (Scc.Cert.Code1A64.callees (Spike.Lib.LowerShape.func2 name ps sc hq r)).2 := by
  simp only [Spike.Lib.LowerShape.allTerms, List.mem_cons, List.mem_map] at h
  simp only [Scc.Cert.Code1A64.callees, Spike.Lib.LowerShape.func2, List.mem_filterMap]
  rcases h with h | ⟨b, hb, h⟩
  · exact ⟨⟨"entry", r.insts, r.term⟩, List.mem_cons_self .., by simp [← h]⟩
  · exact ⟨b, List.mem_cons_of_mem _ hb, by simp [h]⟩

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.NeedRoomA.tailOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.NeedRoomA.tailOf

/-- info: 'Spike.Lib.LowerA64.LimRoomA.tailOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.LimRoomA.tailOf

/-- info: 'Spike.Lib.LowerA64.mem_tailCallees_func2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.mem_tailCallees_func2
