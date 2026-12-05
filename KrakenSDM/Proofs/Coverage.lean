module

public import KrakenSDM.Coverage
public import KrakenSDM.Proofs.Add
public import KrakenSDM.Proofs.AddImm
public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.Pop

/-!
# Everything `Instr.proved` admits is proved

`proved_matches`: the per-shape theorems, assembled into one statement over `Instr.proved`
(`Coverage.lean`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- At a width other than 8 bits, every register is a `low` register. -/
theorem Reg.eq_low {w} (r : Reg w) (hw : Wide w) : ∃ b, r = .low b w := by
  cases r with
  | low b _ => exact ⟨b, rfl⟩
  | _ => exact absurd hw id

theorem Wide.of_ne {w : Width} (h : w ≠ .W8) : Wide w := by cases w <;> first | trivial | exact absurd rfl h

/-- Every shape `aluShape` admits is proved, for any `Alu` operation. -/
theorem alu_proved (A : Alu) (w : Width) (dst : Dst w) (src : Operand w) (h : aluShape dst src) :
    MatchesSDM (.regular .W64 w (A.kop dst src)) ∧ Placeable (.regular .W64 w (A.kop dst src)) := by
  by_cases h8 : w = .W8
  · subst h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · exact ⟨alu_rr8_matches A d s, alu_rr_placeable A _ d s⟩
    · exact ⟨alu_rm8_matches A d s, alu_rm_placeable A _ d s⟩
    · exact ⟨alu_ri8_matches A d c, alu_ri8_placeable A d c⟩
    · exact ⟨alu_mr8_matches A m s, alu_mr_placeable A _ m s⟩
    · exact absurd h (by simp)
    · exact ⟨alu_mi_matches A _ m c, alu_mi_placeable A _ m c⟩
  · have hw := Wide.of_ne h8
    rcases dst with d | m <;> rcases src with (s | s) | c <;> simp only [aluShape] at h
    · have hp := alu_rr_placeable A w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨alu_rr_matches A w hw d s, hp⟩
    · have hp := alu_rm_placeable A w d s
      obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨alu_rm_matches A w hw d s, hp⟩
    · obtain ⟨d, rfl⟩ := Reg.eq_low d hw
      exact ⟨alu_ri_matches A w hw d c, alu_ri_placeable A w hw d c⟩
    · have hp := alu_mr_placeable A w m s
      obtain ⟨s, rfl⟩ := Reg.eq_low s hw
      exact ⟨alu_mr_matches A w hw m s, hp⟩
    · exact absurd h (by simp)
    · exact ⟨alu_mi_matches A w m c, alu_mi_placeable A w m c⟩

/-- Everything `Instr.proved` admits has `MatchesSDM` and `Placeable`. -/
theorem proved_matches (i : Instr) (h : i.proved) : MatchesSDM i ∧ Placeable i := by
  unfold Instr.proved at h
  split at h
  · exact alu_proved .add _ _ _ h
  · exact alu_proved .adc _ _ _ h
  · exact alu_proved .sub _ _ _ h
  · exact alu_proved .sbb _ _ _ h
  · exact alu_proved .and _ _ _ h
  · exact alu_proved .or _ _ _ h
  · exact alu_proved .xor _ _ _ h
  · rename_i r
    obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨pop_r_matches _ d, pop_r_placeable _ d⟩
  · rename_i r
    obtain ⟨d, rfl⟩ := Reg.eq_low r trivial
    exact ⟨pop_r_matches _ d, pop_r_placeable _ d⟩
  · exact ⟨pop_m_matches _ _, pop_m_placeable _ (.inl rfl) _⟩
  · exact ⟨pop_m_matches _ _, pop_m_placeable _ (.inr rfl) _⟩
  · rename_i r
    obtain ⟨s, rfl⟩ := Reg.eq_low r trivial
    exact ⟨mul_r64_matches s, mul_r64_placeable s⟩
  · exact ⟨jcc_matches _ _ _, jcc_placeable _ _ _⟩
  · exact absurd h (by simp)

end KrakenSDM.Spec
