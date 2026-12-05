module

public import KrakenSDM.Proofs.Coverage

/-!
# Axioms

The build fails if the top-level theorem depends on anything beyond Lean's standard axioms: no
`sorry`, no `native_decide`, no new axiom. `proved_matches` assembles every per-instruction theorem,
so this covers them all.
-/

/--
info: 'KrakenSDM.Spec.proved_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KrakenSDM.Spec.proved_matches
