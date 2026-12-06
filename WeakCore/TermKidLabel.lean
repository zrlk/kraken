import WeakCore.TermSys
/-!
# TermKidLabel — the kids' labels after the barrier spawn

After `spawnS` (`lbase := cs.lbase + cs.n * th.nalloc`, kid stripe `L := kids.length`), kid `q`'s [`n` is the retired constant 1: no bound on threads or labels]
label `j` is `freshLabel (b + N*na) L q j`.  With `m := q + L*j` it equals
`freshLabel b N (m % N) (na + m / N)`: thread `0`'s label at an index `≥ na` when `m % N = 0`, else a
label of the unborn stripe `m % N ∈ (0, N)`. [`n` is the retired constant 1: no bound on threads or labels]
-/
namespace TermSys
open CoreLang CoreTerm TermRun TermMem TermCut
open WeakMem (AllocLabel)

/-- **Generic kid-label transfer** (by decomposition, `TermRun.kidLabel_of2`): any label property holding on
thread `0`'s labels from `na` on and on every other index holds on every kid label (kid base: thread `0`'s next label). -/
theorem kidLabel_of {P : AllocLabel → Prop} {b N na : Nat}
    (h0 : ∀ k, na ≤ k → P (freshLabel b N 0 k))
    (hU : ∀ r s, 0 < r → P (freshLabel b N r s)) (L q j : Nat) :
    P (freshLabel (freshLabel b N 0 na) L q j) := by
  rw [freshLabel_zero_next]
  exact kidLabel_of2 h0 hU L q j

/-- **Kid freshness**: every kid label is globally fresh (thread `0`'s `fresh` + every unborn index). -/
theorem kidFresh {Eg : GEnv} {cs : Cfg} {th : TTh} (_hnp : th.promises = [])
    (h0 : ∀ k, th.nalloc ≤ k → GFreshL Eg cs th (freshLabel cs.lbase cs.n 0 k))
    (hU : ∀ r s, 0 < r → Eg.sto (freshLabel cs.lbase cs.n r s) = none ∧
      Eg.box (freshLabel cs.lbase cs.n r s) = none ∧ Eg.ini (freshLabel cs.lbase cs.n r s) = 0 ∧
      Eg.pfr (freshLabel cs.lbase cs.n r s) = none ∧
      ∀ (t : Nat) (m : WeakMem.Msg), cs.mem[t]? = some m → m.loc.label ≠ freshLabel cs.lbase cs.n r s)
    (L q j : Nat) :
    GFreshL Eg cs th (freshLabel (freshLabel cs.lbase cs.n 0 th.nalloc) L q j) :=
  kidLabel_of (P := GFreshL Eg cs th) h0
    (fun r s h1 =>
      have ⟨a1, a2, a3, a4, a5⟩ := hU r s h1
      ⟨a1, a2, a3, a4, fun t m hm hl => absurd hl (a5 t m hm)⟩) L q j

end TermSys

#print axioms TermSys.kidLabel_of
#print axioms TermSys.kidFresh
