import WeakCore.TermLiveCertGen
/-! # TermLiveCertDevWit — (Dev, R5) the certificate finals are not vacuous on device memory

A one-thread program creates device memory with `devNew` (a `U32` cell), takes `ifnull`'s non-null branch and loads
the cell. `cD` is the configuration the machine reaches at that load: its memory holds the fresh `.dev` cell and the
thread's `q` is bound to it. `CfgCoh cD` holds, `havocSuccs` offers havoc reads there (one per value in `V`), and the
generator's certificate is accepted by `check` from `cD` and from the start `c0`. -/

namespace TermLiveCertDevWit
open CoreLang CoreTerm TermRun TermLiveCert TermLiveProps

/-- A device package: `∃d. Dev[d] × Reg[d, 32, ro]`. -/
def A : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))

/-- The device cell's type, `U32`. -/
def τ : Ty := .fix false .w32

/-- The body: `devNew`, then a load through the non-null branch. -/
def body : Expr :=
  .unpack (.var "a") "i" "x" (.split (.var "x") "h" "r"
    (.let_ "p" (.devNew (.var "h") none τ)
      (.ifnull (.var "p") (.ret .unit) "q" (.let_ "v" (.load false (.var "q")) (.ret .unit)))))

/-- The program. -/
def prog : Prog := [{ name := "f", idx := [], arg := "a", argTy := A, retTy := .unit, body := body }]

/-- The checker accepts it. -/
theorem accepted : accepts (checkProg prog) = true := by decide +kernel

/-- The thread, holding the device handle of device label 0. -/
def th0 : TTh :=
  { term := .let_ "p" (.devNew (.var "h") none τ)
      (.ifnull (.var "p") (.ret .unit) "q" (.let_ "v" (.load false (.var "q")) (.ret .unit))),
    env := [("h", .opq (.dev (.lit 0)), [cst (.loc ⟨0, 0⟩ 0)])] }

/-- The start: no memory, one thread. -/
def c0 : Cfg := { mem := #[], ths := #[th0], lbase := 1, devLo := 0, nDev := 1 }

/-- The device value set. -/
def V : List Nat := [0, 1]

theorem len0 : (threadSteps prog Promises.Knobs.all .arm c0 0).length = 2 := by decide +kernel

/-- After `devNew`'s fresh-label choice (`threadSteps`' second result). -/
def c1 : Cfg := (threadSteps prog Promises.Knobs.all .arm c0 0)[1]'(by rw [len0]; decide)

theorem len1 : (threadSteps prog Promises.Knobs.all .arm c1 0).length = 1 := by decide +kernel

/-- At the load: `ifnull`'s non-null branch taken. -/
def cD : Cfg := (threadSteps prog Promises.Knobs.all .arm c1 0)[0]'(by rw [len1]; decide)

theorem c1_mem : c1 ∈ threadSteps prog Promises.Knobs.all .arm c0 0 := List.getElem_mem _

theorem cD_mem : cD ∈ threadSteps prog Promises.Knobs.all .arm c1 0 := List.getElem_mem _

-- The device cell is in memory (its two messages, both at the fresh label 1) and the thread is at the load through `q`,
-- bound to a `.dev` pointer.
#guard cD.mem.size == 2 && cD.mem.all (fun m => m.loc.label == 1) && cD.ths.size == 1 &&
  (match cD.ths[0]? with
   | some th => (match th.env.head? with | some (x, t, _) => x == "q" && t == .ptr .dev τ | none => false) &&
       (match th.term with | .let_ "v" (.load false (.var "q")) _ => true | _ => false)
   | none => false)

-- The havoc reads of the cell: one per value in `V`.
#guard (havocSuccs Promises.Knobs.all .arm V cD 0).length == 2

/-- The start is coherent. -/
theorem cfgCoh_c0 : CfgCoh c0 := by
  intro i th h
  rcases i with _ | i
  · cases h; intro b; exact .inl rfl
  · simp [c0] at h

/-- The load configuration is coherent (two machine steps from `c0`). -/
theorem cfgCoh_cD : CfgCoh cD :=
  (threadSteps_coh cD_mem (threadSteps_coh c1_mem cfgCoh_c0).1).1

-- `check` accepts the generator's certificate from the load configuration and from the start, with no crash set:
-- the thread terminates whatever the havoc reads return.
#guard check prog Promises.Knobs.all .arm [] V (certOf prog Promises.Knobs.all .arm [] V 1000 cD) cD
#guard check prog Promises.Knobs.all .arm [] V (certOf prog Promises.Knobs.all .arm [] V 1000 c0) c0
-- And a havoc move is taken: some certificate node from `cD` offers havoc reads.
#guard (certOf prog Promises.Knobs.all .arm [] V 1000 cD).nodes.any fun c => !(havocSuccs Promises.Knobs.all .arm V c 0).isEmpty

end TermLiveCertDevWit
#print axioms TermLiveCertDevWit.accepted
#print axioms TermLiveCertDevWit.cfgCoh_c0
#print axioms TermLiveCertDevWit.cfgCoh_cD
