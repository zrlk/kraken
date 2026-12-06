/-
**The AArch64 16-byte pair rows at an undeclared address, under the opt-in
pair flag.** With `Decls.pairUndeclOne` set, an `X`-register pair access at a
16-aligned address whose 16 bytes no declaration touches
(`pairUndeclOneAt ds a`) is one access of the footprint `⟨a, 16⟩`.

- `pairIsOneLoc_of_pairUndeclOneAt`, `caspIsOneLoc_of_pairUndeclOneAt`,
  `aligned_of_pairUndeclOneAt`, `agreesAt16_of_pairUndeclOneAt` discharge the
  hypotheses (`h16`, `hone`, `hag`) of the FEAT_LSE2 rows that otherwise need
  a declared 16-byte location: `exec_ldp_lse2`, `exec_stp_lse2`,
  `exec_casp16` (`Lower/EventsA64.lean`) and `instrSemInf_ldp_lse2`,
  `instrSemInf_stp_lse2`, `instrSemInf_casp16` (`Lower/EventsA64Pair.lean`).
  The examples at the end apply each row under the flag.
- `agreesAt_of_pairUndeclOneAt`: inside such a granule every access of
  positive width resolves to its own footprint. In particular an 8-byte
  access to either half is the location `⟨a, 8⟩` or `⟨a + 8, 8⟩`, distinct
  from `⟨a, 16⟩` (`agreesAt_lo_of_pairUndeclOneAt`,
  `agreesAt_hi_of_pairUndeclOneAt`): the flag adds no mixed-size semantics,
  so a client must keep every granule at one footprint over a whole run.
- `pairUndeclOneAt_flagOnly`: with the flag and no declarations, the
  condition is alignment alone.
-/
import Kraken.Promising.Lower.EventsA64Pair

namespace Kraken.Promising.AArch64

open Kraken Kraken.Promising

variable {ds : Decls} {a : BitVec 64}

/-- The pair flag's condition, unfolded. -/
theorem pairUndeclOneAt_iff :
    pairUndeclOneAt ds a = true ↔ ds.pairUndeclOne = true ∧ ds.unsizedDefault = false ∧ a % 16 = 0 ∧
      ∀ l ∈ ds.locs, Decls.overlaps l.addr (max l.bytes 1) a 16 = false := by
  simp [pairUndeclOneAt, and_assoc]

/-- With the flag and no declarations, the condition is 16-byte alignment. -/
theorem pairUndeclOneAt_flagOnly : pairUndeclOneAt { pairUndeclOne := true } a = (a % 16 == 0) := by
  simp [pairUndeclOneAt]

theorem aligned_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : a % 16#64 = 0#64 :=
  (pairUndeclOneAt_iff.mp h).2.2.1

theorem pairIsOneLoc_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : pairIsOneLoc ds a .W64 = true := by
  simp [pairIsOneLoc, h]

theorem caspIsOneLoc_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : caspIsOneLoc ds a = true := by
  simp [caspIsOneLoc, h]

/-- Inside a granule the flag applies to, an access of `n > 0` bytes at `b`
resolves to its own footprint `⟨b, n⟩`. -/
theorem agreesAt_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hlo : a.toNat ≤ b.toNat) (hhi : b.toNat + n ≤ a.toNat + 16) : ds.AgreesAt b n := by
  obtain ⟨-, hu, -, hall⟩ := pairUndeclOneAt_iff.mp h
  have hfree : ∀ l ∈ ds.locs, ¬(l.addr.toNat < a.toNat + 16 ∧ a.toNat < l.addr.toNat + max l.bytes 1) := by
    intro l hl
    simpa [Decls.overlaps] using hall l hl
  have h1 : ds.locs.find? (·.addr == b) = none := by
    refine List.find?_eq_none.mpr fun l hl hb => hfree l hl ?_
    simp only [beq_iff_eq] at hb
    subst hb
    omega
  have h2 : ds.locs.find? (fun l => l.bytes != 0 && Decls.overlaps l.addr l.bytes b n) = none := by
    refine List.find?_eq_none.mpr fun l hl hb => hfree l hl ?_
    simp only [Decls.overlaps, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  unfold Decls.AgreesAt Decls.resolve
  simp only [h1, h2, hu, Bool.false_eq_true, ite_false]

theorem agreesAt16_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : ds.AgreesAt a 16 :=
  agreesAt_of_pairUndeclOneAt h (by decide) (Nat.le_refl _) (Nat.le_refl _)

/-- The low half of the granule, accessed alone, is the location `⟨a, 8⟩`. -/
theorem agreesAt_lo_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : ds.AgreesAt a 8 :=
  agreesAt_of_pairUndeclOneAt h (by decide) (Nat.le_refl _) (by omega)

/-- The high half of the granule, accessed alone, is the location `⟨a + 8, 8⟩`
(no wrap-around: `a` is 16-aligned). -/
theorem agreesAt_hi_of_pairUndeclOneAt (h : pairUndeclOneAt ds a = true) : ds.AgreesAt (a + 8#64) 8 := by
  have ha := aligned_of_pairUndeclOneAt h
  have hlt := a.isLt
  have hm : a.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat ha
    simpa [BitVec.toNat_umod] using this
  have hb : (a + 8#64).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> omega
  exact agreesAt_of_pairUndeclOneAt h (by decide) (by omega) (by omega)

end Kraken.Promising.AArch64

namespace Kraken.Promising.Lower.A64

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Kraken.Promising.Live Kraken.Promising.Live.Inf

/-! ## The FEAT_LSE2 rows under the flag -/

section Exec

variable {st : State} {sz : Nat}

example {dst1 dst2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .LDP dst1 dst2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hp : pairUndeclOneAt st.decls a = true)
    (hdm1 : Mem.loadInt st.st.1.dmem a 8 = none) (hdm2 : Mem.loadInt st.st.1.dmem (a + 8#64) 8 = none) :=
  exec_ldp_lse2 hc ha (aligned_of_pairUndeclOneAt hp) (pairIsOneLoc_of_pairUndeclOneAt hp) hdm1 hdm2

example {src1 src2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .STP src1 src2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hp : pairUndeclOneAt st.decls a = true)
    (hdm1 : Mem.loadInt st.st.1.dmem a 8 = none) (hdm2 : Mem.loadInt st.st.1.dmem (a + 8#64) 8 = none) :=
  exec_stp_lse2 hc ha (aligned_of_pairUndeclOneAt hp) (pairIsOneLoc_of_pairUndeclOneAt hp) hdm1 hdm2

example {rs1 rs2 rt1 rt2 : RegOrZr .W64} {n : XReg} {k : RmwKind}
    (hc : CellAt st (.instr ⟨.W64, .CASP k rs1 rs2 rt1 rt2 (.low (.reg n) .W64)⟩) sz)
    (hdm1 : Mem.loadInt st.st.1.dmem (st.st.1.regs.getXReg n).toBitVec 8 = none)
    (hdm2 : Mem.loadInt st.st.1.dmem ((st.st.1.regs.getXReg n).toBitVec + 8#64) 8 = none)
    (hp : pairUndeclOneAt st.decls (st.st.1.regs.getXReg n).toBitVec = true) :=
  exec_casp16 hc hdm1 hdm2 (aligned_of_pairUndeclOneAt hp) (caspIsOneLoc_of_pairUndeclOneAt hp)

end Exec

section Machine

variable (A : Arch) (tid : Nat) {c c' : Config isaLSE2} {t : Thread isaLSE2}
  (ht : c.threads[tid]? = some t) {sz : Nat}

example {dst1 dst2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt (stOf t) (.instr ⟨.W64, .LDP dst1 dst2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 (((stOf t).st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hp : pairUndeclOneAt (stOf t).decls a = true)
    (hdm1 : Mem.loadInt (stOf t).st.1.dmem a 8 = none)
    (hdm2 : Mem.loadInt (stOf t).st.1.dmem (a + 8#64) 8 = none) :=
  instrSemInf_ldp_lse2 (c' := c') A tid ht hc ha (aligned_of_pairUndeclOneAt hp)
    (pairIsOneLoc_of_pairUndeclOneAt hp) hdm1 hdm2 (agreesAt16_of_pairUndeclOneAt hp)

example {src1 src2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt (stOf t) (.instr ⟨.W64, .STP src1 src2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 (((stOf t).st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hp : pairUndeclOneAt (stOf t).decls a = true)
    (hdm1 : Mem.loadInt (stOf t).st.1.dmem a 8 = none)
    (hdm2 : Mem.loadInt (stOf t).st.1.dmem (a + 8#64) 8 = none) :=
  instrSemInf_stp_lse2 (c' := c') A tid ht hc ha (aligned_of_pairUndeclOneAt hp)
    (pairIsOneLoc_of_pairUndeclOneAt hp) hdm1 hdm2 (agreesAt16_of_pairUndeclOneAt hp)

example {rs1 rs2 rt1 rt2 : RegOrZr .W64} {n : XReg} {k : RmwKind}
    (hc : CellAt (stOf t) (.instr ⟨.W64, .CASP k rs1 rs2 rt1 rt2 (.low (.reg n) .W64)⟩) sz)
    (hdm1 : Mem.loadInt (stOf t).st.1.dmem ((stOf t).st.1.regs.getXReg n).toBitVec 8 = none)
    (hdm2 : Mem.loadInt (stOf t).st.1.dmem (((stOf t).st.1.regs.getXReg n).toBitVec + 8#64) 8 = none)
    (hp : pairUndeclOneAt (stOf t).decls ((stOf t).st.1.regs.getXReg n).toBitVec = true) :=
  instrSemInf_casp16 (c' := c') A tid ht hc hdm1 hdm2 (aligned_of_pairUndeclOneAt hp)
    (caspIsOneLoc_of_pairUndeclOneAt hp) (agreesAt16_of_pairUndeclOneAt hp)

end Machine

end Kraken.Promising.Lower.A64
