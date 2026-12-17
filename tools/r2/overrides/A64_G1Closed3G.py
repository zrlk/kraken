old='''    {E : Entry} (hE : E.Ok (lay2 Λ p)) : In2AW h E := by
  have htg := tgOkB2_accepted3a hp h
'''
new='''    (htg : tgOkB2 (Scc.Cert.PlaceOK.Out.prog (Scc.Cert.PlaceOK.A64.Out.ofEmitted (lowerAllW cfg p pr))) = true)
    {E : Entry} (hE : E.Ok (lay2 Λ p)) : In2AW h E := by
'''
assert old in t, 'A64 G1Closed3G override did not match'
t=t.replace(old,new)
