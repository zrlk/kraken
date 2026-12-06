import WeakCore.TermLiveCertGen
import WeakCore.S4Handler
/-! # DevScreenA — (Dev, V3 screen A) a restricted handler that loads a device cell and branches on the value

`main` creates a `U32` device cell with `devNew` and calls the restricted `h` on it; `h` loads the cell and branches on
the value (zero: return; non-zero: two more `let`s). Over every `movesPF` path (memory reads and havoc reads with values
in `V`), `h`'s own moves inside the invocation stay within its declared fuel `F = fuelDecl = 6` (attained), and `check`
accepts the generator's certificate. Refutation criteria (none hit): a path with more than `F` own moves, a path stuck
inside `h`, or `check` rejecting. -/

namespace DevScreenA
open CoreLang CoreTerm TermRun TermLiveCert TermLiveProps HandlerS4

def τ : Ty := .fix false .w32

def hBody : Expr :=
  .let_ "v" (.load false (.var "q"))
    (.let_ "n" (.toInt (.var "v"))
      (.ifeq (.var "n") (.lit 0) (.ret .unit)
        (.let_ "w" (.atom .unit) (.let_ "w2" (.atom .unit) (.ret .unit)))))

def hD (F : Nat) : Decl :=
  { name := "h", idx := [], arg := "q", argTy := .ptr .dev τ, retTy := .unit, body := hBody,
    kind := .restricted F 2 false none }

def A : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro)))

def tailM : Expr :=
  .let_ "p" (.devNew (.var "h") none τ)
    (.ifnull (.var "p") (.ret .unit) "q" (.let_ "z" (.call "h" [] (.var "q")) (.ret .unit)))

def mD : Decl :=
  { name := "main", idx := [], arg := "a", argTy := A, retTy := .unit,
    body := .unpack (.var "a") "i" "x" (.split (.var "x") "h" "r" tailM) }

def prog (F : Nat) : Prog := [hD F, mD]

/-- The declared fuel: `fuelDecl` computes 6. -/
def F : Nat := 6
def p : Prog := prog F

theorem accepted : accepts (checkProg p) = true := by decide +kernel
theorem fuel_eq : fuelDecl p (hD F) = 6 := by decide +kernel
theorem restricted : RestrictedCoreProg p := by unfold RestrictedCoreProg; decide +kernel

def th0 : TTh := { term := tailM, env := [("h", .opq (.dev (.lit 0)), [cst (.loc ⟨0, 0⟩ 0)])] }
def c0 : Cfg := { mem := #[], ths := #[th0], lbase := 1, devLo := 0, nDev := 1 }
def V : List Nat := [0, 1, 2]
def k0 : Promises.Knobs := Promises.Knobs.all

def mv (c : Cfg) : List Cfg := movesPF p k0 .arm V c 0

def callsH (c : Cfg) : Bool :=
  match c.ths[0]? with
  | some th => (match th.term with | .let_ _ (.call "h" _ _ _) _ => true | _ => false)
  | none => false

/-- Own-move counts inside the invocation, one per maximal path (`none`: stuck or out of fuel inside `h`). -/
def inside (base : Nat) : Nat → Cfg → List (Option Nat)
  | 0, _ => [none]
  | n + 1, c =>
    if depthAt c 0 < base || (match c.ths[0]? with | some th => isDone th | none => false) then [some 0]
    else match mv c with
      | [] => [none]
      | cs => cs.flatMap fun c' => (inside base n c').map (·.map (· + 1))

/-- From `c`, every path to a call of `h`; at each, the counts of the invocation (base = depth after the call). -/
def toCall : Nat → Cfg → List (List (Option Nat))
  | 0, _ => []
  | n + 1, c =>
    if callsH c then
      (mv c).map fun c' => (inside (depthAt c' 0) 50 c')
    else (mv c).flatMap (toCall n)

def res : List (List (Option Nat)) := toCall 20 c0
#eval res
#eval (certOf p k0 .arm [] V 1000 c0).nodes.size
-- Refutation criteria: a count above F, or a `none` (stuck/unbounded inside `h`), or `check` rejecting.
#guard !res.isEmpty && res.all fun l => l.all fun o => match o with | some n => n ≤ F | none => false
#guard res.any fun l => l.length > 1
#guard check p k0 .arm [] V (certOf p k0 .arm [] V 1000 c0) c0
#guard (certOf p k0 .arm [] V 1000 c0).nodes.any fun c => !(havocSuccs k0 .arm V c 0).isEmpty

-- The bound is tight: fuel 5 is refused.
#guard !(restrictedCoreDeclOK (prog 5) (hD 5))
end DevScreenA
#print axioms DevScreenA.accepted
#print axioms DevScreenA.fuel_eq
#print axioms DevScreenA.restricted
