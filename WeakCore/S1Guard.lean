import WeakCore.S4Handler
import WeakCore.S4Inv
/-! # S1Guard: non-vacuity of the `callc` definitions after the code-value change.
A machine-produced code word (the `fnptr` step) and the `callc` step it feeds satisfy `CallsDecl`, `EntryTerm` and the ghost
`GhostStep.callc`. The proofs read the definitions' shape from the step itself (`split` on `tstep`; `assumption`), so they
hold for the code word whatever its form; a definition that disagrees with the step (e.g. still `.num`) fails here
(negative control `S1GuardNeg.lean`). -/
namespace S1Guard
open CoreLang CoreTerm TermRun TermSound HandlerS4
open WeakMem (Arch)

def k0 : Promises.Knobs := Promises.Knobs.all
def arch0 : Arch := default
/-- The callee. -/
def hD : Decl :=
  { name := "h", idx := [], arg := "k", argTy := .int, retTy := .int, body := .ret (.var "k"),
    kind := .restricted 1 2 false none }
/-- `main` takes a code value of `h` and calls through it. -/
def mD : Decl :=
  { name := "main", idx := [], arg := "a", argTy := .unit, retTy := .int,
    body := .let_ "f" (.fnptr "h") (.let_ "x" (.callc (.var "f") (.lit 0)) (.ret (.var "x"))) }
def pG : Prog := [hD, mD]
/-- One thread at `main`'s body. The code word is produced by the machine's `fnptr` step (never written here). -/
def c0 : Cfg := { mem := #[], ths := #[{ term := mD.body, env := [("a", .unit, [])] }], lbase := pG.length }
def c1 : Cfg := ((threadSteps pG k0 arch0 c0 0).head?).getD c0
def c2 : Cfg := ((threadSteps pG k0 arch0 c1 0).head?).getD c1

theorem len0 : (threadSteps pG k0 arch0 c0 0).length = 1 := by decide +kernel
theorem len1 : (threadSteps pG k0 arch0 c1 0).length = 1 := by decide +kernel
theorem term1 : (c1.ths[0]?).map (·.term) = some (.let_ "x" (.callc (.var "f") (.lit 0)) (.ret (.var "x"))) := by
  decide +kernel
theorem term2 : (c2.ths[0]?).map (·.term) = some hD.body := by decide +kernel
/-- The `callc` move enters a frame. -/
theorem depth : depthAt c2 0 = depthAt c1 0 + 1 := by decide +kernel

theorem step1 : c2 ∈ threadSteps pG k0 arch0 c1 0 := by
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp len1
  have hc : c2 = y := by simp [c2, hy]
  rw [hc, hy]; exact List.mem_singleton_self y

/-- **The step decides the definitions.** At a `callc` term, every `tstep` result enters a declaration `d` of `p` that
`CallsDecl` / `EntryTerm` name, the ghost moves by `GhostStep.callc`, and the entered body is that of `p`'s first
declaration named `d.name`. -/
theorem callc_facts {p : Prog} {g : G} {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) (hg : g.p = p)
    {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {x : String} {fa a : At} {e : Expr}
    (ht : th.term = .let_ x (.callc fa a) e) (gs : List (String × Frame)) (fn : String)
    {r : WeakMem.Memory × List WeakMem.Ts × TTh} (hr : r ∈ tstep g mem pairs th) :
    ∃ d d2 fr, d ∈ p ∧ d2 ∈ p ∧ d2.name = d.name ∧ r.2.2.term = d2.body ∧ CallsDecl p c i d ∧
      S4Hand.EntryTerm p th d none ∧ GhostStep g th gs fn r.2.2 ((fn, fr) :: gs) d.name := by
  subst hg
  simp only [tstep, ht] at hr
  repeat' split at hr
  all_goals try (simp [ol] at hr; done)
  simp only [ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
  obtain ⟨th', ⟨fr, hfr, hen⟩, rfl⟩ := hr
  simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfr
  obtain ⟨_, -, rfl⟩ := hfr
  obtain ⟨d2, -, -, hd2, hn2, -, hterm, -⟩ := enter_body hen
  refine ⟨_, d2, _, List.mem_of_getElem? ‹_›, List.mem_of_find?_eq_some hd2, hn2, hterm, ?_, ?_,
    .callc ht ‹_› ‹_› ‹_› (enter_stack hen)⟩
  · exact ⟨th, hth, .inr (by first
      | exact ⟨x, fa, a, e, _, _, _, ht, ‹_›, ‹_›, ‹_›⟩
      | exact ⟨x, fa, a, e, _, _, _, _, ht, ‹_›, ‹_›, ‹_›⟩)⟩
  · exact .inl (.inr (by first
      | exact ⟨x, fa, a, e, _, _, _, ht, ‹_›, ‹_›, ‹_›⟩
      | exact ⟨x, fa, a, e, _, _, _, _, ht, ‹_›, ‹_›, ‹_›⟩))

/-- G1–G3 at the witness: the `callc` of `main` names `h`. -/
theorem core : ∃ th th' fr, c1.ths[0]? = some th ∧ c2.ths[0]? = some th' ∧ CallsDecl pG c1 0 hD ∧
    S4Hand.EntryTerm pG th hD none ∧ GhostStep (gOf pG k0 arch0 c1 0) th [] "main" th' [("main", fr)] "h" := by
  obtain ⟨th, hth, hterm⟩ := Option.map_eq_some_iff.mp term1
  obtain ⟨r, hr, -, hget⟩ := TermLiveRel.threadSteps_rec hth step1
  obtain ⟨d, d2, fr, hd, hd2, hn, hb, hcd, hent, hgs⟩ := callc_facts hth rfl hterm [] "main" hr
  have e2 := term2
  rw [hget] at e2
  simp only [Option.map_some, Option.some.injEq] at e2
  rw [hb] at e2
  have h2 : d2 = hD := by
    simp only [pG] at hd2
    rcases List.mem_cons.1 hd2 with h | h
    · exact h
    · rw [List.mem_singleton.1 h] at e2; exact absurd e2 (by decide)
  subst h2
  have h1 : d = hD := by
    simp only [pG] at hd
    rcases List.mem_cons.1 hd with h | h
    · exact h
    · rw [List.mem_singleton.1 h] at hn; exact absurd hn (by decide)
  subst h1
  exact ⟨th, r.2.2, fr, hth, hget, hcd, hent, hgs⟩

theorem G1 : CallsDecl pG c1 0 hD := by
  obtain ⟨-, -, -, -, -, h, -⟩ := core; exact h
theorem G2 : ∃ th, c1.ths[0]? = some th ∧ S4Hand.EntryTerm pG th hD none := by
  obtain ⟨th, -, -, hth, -, -, h, -⟩ := core; exact ⟨th, hth, h⟩
theorem G3 : ∃ th th' fr, c1.ths[0]? = some th ∧ c2.ths[0]? = some th' ∧
    GhostStep (gOf pG k0 arch0 c1 0) th [] "main" th' [("main", fr)] "h" := by
  obtain ⟨th, th', fr, h1, h2, -, -, h⟩ := core; exact ⟨th, th', fr, h1, h2, h⟩

end S1Guard

#print axioms S1Guard.G1
#print axioms S1Guard.G2
#print axioms S1Guard.G3
#print axioms S1Guard.depth
