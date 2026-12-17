import re as _re
mo=_re.search(r'  cases he : Scc\.Lower\.A64\.lowerAll\? cfg p with\n  \| ok em =>\n(.*?)\n  \| error _ =>\n(?:    .*\n)+?    exact absurd h \(by rw \[h0\]; decide\)\n', t, _re.S)
if mo:
    t=t[:mo.start()]+'''  obtain ⟨em, he⟩ := lowerAllW_ok h
  have : Scc.Lower.A64.lowerAll cfg p = em := by simp [Scc.Lower.A64.lowerAll, he]
  show CtrZ (Scc.Cert.PlaceOK.A64.Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))
  rw [this]
  exact ctrZ_ofEmitted he
'''+t[mo.end():]
else:
    print('A64 CtrZ override did not match', file=sys.stderr)
