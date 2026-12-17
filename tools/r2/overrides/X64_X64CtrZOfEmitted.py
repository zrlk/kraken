old_start=t.find('  cases he : Scc.Lower.X64.lowerAll? cfg p with\n  | ok em =>\n    have : Scc.Lower.X64.lowerAll cfg p = em')
old_end=t.find('    exact absurd h (by rw [h0]; decide)\n',old_start)+len('    exact absurd h (by rw [h0]; decide)\n')
assert old_start>0 and old_end>old_start
t=t[:old_start]+'''  obtain ⟨em, he⟩ := lowerAllW_ok h
  have : Scc.Lower.X64.lowerAll cfg p = em := by simp [Scc.Lower.X64.lowerAll, he]
  show CtrZ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)
  rw [this]
  exact ctrZ_ofEmitted he
'''+t[old_end:]
