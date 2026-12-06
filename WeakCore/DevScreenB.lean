import WeakCore.TermLiveCertGen
import WeakCore.TermLiveG3
/-! # DevScreenB — (Dev, V3 screen B) a mutex critical section with a straight-line device load

`main` makes the library mutex, creates a `U32` device cell, locks, loads the cell (straight line, `TokPath`), and
releases; a `useMutex` waiter runs alongside. At every certificate node (from the two-thread configuration, havoc
values in `V`) where the holder is on its release path, every `movesPF` path of the holder releases within `pathLen`
own moves, and `check` accepts. Refutation criteria (none hit): a release missed within `pathLen`, a stuck holder on
the path, or `check` rejecting. -/

namespace DevScreenB
open CoreLang CoreTerm TermRun TermLiveCert TermLiveProps TermLiveL3

def τ : Ty := .fix false .w32

/-- Length of a `let` chain (as `TermLiveRel.pathLen`). -/
def pathLen : Expr → Nat
  | .let_ _ _ e => pathLen e + 1
  | _ => 0
def v (x : String) : At := .var x

/-- The worker's argument: the abstract mutex and the device cell. -/
def W : Ty := .prod (mutex .int) (.ptr .dev τ)

/-- From the lock's return to the release: a straight-line device load, then the token store. -/
def crit : Expr :=
  .let_ "d" (.load false (v "q")) (.let_ "u" (.store true (v "w") (.lit 0) (some (v "t"))) (.ret .unit))

def workerD : Decl where
  name := "worker"; idx := []; arg := "a"; argTy := W; retTy := .unit
  body := .split (v "a") "m" "q" (.unpack (v "m") "r" "s"
    (.let_ "w" (.fld 0 (v "s")) (.let_ "t" (.call "lock" ["r"] (v "s")) crit)))

def A : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))

/-- `main`: make the mutex, create the device cell, then lock, load the cell, release. -/
def tailM : Expr :=
  .let_ "m0" (.call "mkMutex" [] (.lit 0))
    (.let_ "p" (.devNew (v "h") none τ)
      (.ifnull (v "p") (.ret .unit) "q"
        (.unpack (v "m0") "r" "s"
          (.let_ "w" (.fld 0 (v "s")) (.let_ "t" (.call "lock" ["r"] (v "s")) crit)))))

def mainD : Decl where
  name := "main"; idx := []; arg := "a"; argTy := A; retTy := .unit
  body := .unpack (v "a") "i" "x" (.split (v "x") "h" "r" tailM)

def p : Prog := [lockD, unlockD, incrD, mkMutexD, useMutexD, mainD]

theorem accepted : accepts (checkProg p) = true := by decide +kernel
#guard TermLiveC.TokPath "w" "t" crit && pathLen crit == 2

def k0 : Promises.Knobs := Promises.Knobs.all
def V : List Nat := [0, 1, 2]
def th0 : TTh := { term := tailM, env := [("h", .opq (.dev (.lit 0)), [cst (.loc ⟨0, 0⟩ 0)])] }
def c0 : Cfg := { mem := #[], ths := #[th0], lbase := p.length, devLo := p.length - 1, nDev := 1 }

def atUnpack (c : Cfg) : Bool :=
  match c.ths[0]? with
  | some th => (match th.term with | .unpack (.var "m0") _ _ _ => true | _ => false)
  | none => false

/-- The first configuration (depth-first over thread 0's moves) where `main` is at `unpack m0`. -/
def findU : Nat → Cfg → Option Cfg
  | 0, _ => none
  | n + 1, c => if atUnpack c then some c else (movesPF p k0 .arm V c 0).findSome? (findU n)

def cU : Cfg := (findU 80 c0).getD c0
#guard atUnpack cU

/-- The waiter: a plain `useMutex` client on the same mutex, with `main`'s views (as a spawn would give). -/
def th1 (th : TTh) : TTh :=
  { term := .tail "useMutex" [] (v "a"),
    env := [("a", mutex .int, ((th.env.find? (·.1 == "m0")).map (·.2.2)).getD [])], vs := th.vs }

def cS : Cfg := match cU.ths[0]? with
  | some th => { cU with ths := cU.ths.push (th1 th) }
  | none => cU

def ct : Cert := certOf p k0 .arm [] V 5000 cS
#eval ct.nodes.size

def onPath (c : Cfg) : Option Expr :=
  match c.ths[0]? with
  | some th => if TermLiveC.TokPath "w" "t" th.term then some th.term else none
  | none => none

def released (c : Cfg) : Bool :=
  match c.ths[0]? with
  | some th => (match th.term with | .ret _ => true | _ => false)
  | none => false

/-- Thread 0's own moves until the release: the step counts of all paths (`none`: stuck or out of fuel). -/
def toRel : Nat → Cfg → List (Option Nat)
  | 0, _ => [none]
  | n + 1, c =>
    if released c then [some 0]
    else match movesPF p k0 .arm V c 0 with
      | [] => [none]
      | cs => cs.flatMap fun c' => (toRel n c').map (·.map (· + 1))

/-- At every certificate node with the holder on its release path: every own path releases within `pathLen`. -/
def relOK : Bool :=
  ct.nodes.all fun c => match onPath c with
    | some e => (toRel 10 c).all fun o => match o with | some n => n ≤ pathLen e | none => false
    | none => true

def nOnPath : Nat := (ct.nodes.filter fun c => (onPath c).isSome).size
#eval nOnPath
#guard cS.ths.size == 2
#guard 0 < nOnPath && relOK
-- Havoc branching is exercised on the path.
#guard ct.nodes.any fun c => (onPath c).isSome && (havocSuccs k0 .arm V c 0).length == 3
#guard check p k0 .arm [] V ct cS

end DevScreenB
#print axioms DevScreenB.accepted
