import WeakCore.TermWrapDefs
/-! # Q1Probe.
It follows the SHIPPED
iflt rule (the bound must be v or v + 1). Idiom: compare
`iflt (lit n-1) len` (the undetermined length is the bound), then pin the fresh index with `ifeq z (n-1)`. Three programs: the capability walk (device-supplied U64
offset to a register), atLeast{n,a} (Win[n] + Win[a]) and checkedRead (U[w] + Unit) as ordinary functions; plus refusals:
gap (a) (rw carve from a wr=false window), gap (b) (unaligned carve after a variable-offset or k=0 split), and iflt on an
operand whose index is not a variable. Index terms are de Bruijn: `var 0` is the innermost index name. -/
namespace Q1Probe
open CoreLang CoreTerm

/-- The configuration window piece of a package, for device `d` = `var 0` of the decl: `∃n. WinD[d,n,12,ro,32] × Int[n]`. -/
def cfgPiece : Ty := .iex (.prod (.opq (.winD (.var 1) (.var 0) 12 false .w32)) (.intS (.var 0)))

/-- The walk: offset `o64` from the device (U64) → winSplitD[2] at o → iflt r < 4 → ge: winSplit[4] → winReg[32, ro].
After `unpack r1b` the index names are [r, s, o, n, d]. `iflt 3 < tn` (shipped rule: bound `r` is a variable); in `lt`,
[z, z_d, r, s, o, n, d] with `r := z + z_d + 1`, and `ifeq z 3` records `z := 3`, so `r ≡ 4 + z_d` (no index pushed).
The register is carved from the head `rw` (alignment `min 12 k`). -/
def walkBody (acc : RegAcc) (k : Nat) : Expr :=
  .split (.var "a") "pw" "o64" <|
  .unpack (.var "pw") "n" "w0" <|
  .let_ "oi" (.toInt (.var "o64")) <|
  .let_ "o" (.nameI (.var "oi")) <|
  .let_ "q" (.pair (.var "w0") (.var "o64")) <|
  .let_ "r1" (.ext (.winSplitD (.var 2) (.var 1) 12 false .w32 k) (.var "q")) <|
  .unpack (.var "r1") "s" "r1b" <|
  .unpack (.var "r1b") "r" "pr" <|
  .split (.var "pr") "hd" "tl" <|
  .split (.var "tl") "tw" "tn" <|
  .iflt (.lit 3) (.var "tn") "z"
    (.ifeq (.var "z") (.lit 3)
      (.let_ "q2" (.pair (.var "tw") (.lit 4)) <|
       .let_ "sp" (.ext (.winSplit (.var 6) (.lit 4) (.var 1) (min 12 k) false .w32) (.var "q2")) <|
       .split (.var "sp") "rw" "rest" <|
       .let_ "reg" (.ext (.winReg (.var 6) 4 (min 12 k) false .w32 .w32 acc) (.var "rw")) <|
       .ret .unit)
      (.ret .unit))    -- z ≠ 3: unreachable at run time (z is 3's value), must still type-check
    (.ret .unit)       -- ge: r ≤ 3, too short

def walkDecl (acc : RegAcc) (k : Nat) : Decl :=
  { name := "walk", idx := ["d"], arg := "a", argTy := .prod cfgPiece (.fix false .w64), retTy := .unit, body := walkBody acc k }

/-- atLeast{n=8, a}: `WinD[d,a,3,rw,64] × Int[a] → WinD[d,8] + WinD[d,a]`. Index names [a, d]. Shipped-rule form:
`iflt 7 < len`; in `lt`, [z, z_d, a, d] with `a := z + z_d + 1`, `ifeq z 7` gives `a ≡ 8 + z_d`; in `ge`, [z, z»e, a, d]. -/
def atLeastDecl : Decl :=
  { name := "atLeast", idx := ["d", "a"], arg := "x",
    argTy := .prod (.opq (.winD (.var 1) (.var 0) 3 true .w64)) (.intS (.var 0)),
    retTy := .sum (.opq (.winD (.var 1) (.lit 8) 3 true .w64)) (.opq (.winD (.var 1) (.var 0) 3 true .w64)),
    body :=
      .split (.var "x") "win" "len" <|
      .iflt (.lit 7) (.var "len") "z"
        (.ifeq (.var "z") (.lit 7)
          (.let_ "q" (.pair (.var "win") (.lit 8)) <|
           .let_ "sp" (.ext (.winSplit (.var 3) (.lit 8) (.var 1) 3 true .w64) (.var "q")) <|
           .split (.var "sp") "h" "t" <|
           .let_ "v" (.inl (.opq (.winD (.var 3) (.var 2) 3 true .w64)) (.var "h")) (.ret (.var "v")))
          (.let_ "v" (.inr (.opq (.winD (.var 3) (.lit 8) 3 true .w64)) (.var "win")) (.ret (.var "v"))))
        (.let_ "v" (.inr (.opq (.winD (.var 3) (.lit 8) 3 true .w64)) (.var "win")) (.ret (.var "v"))) }

/-- checkedRead[32]: `(WinD[d,a,3,ro,64] × Int[a]) × Int → U[32] + Unit` (the window is dropped). -/
def checkedReadDecl : Decl :=
  { name := "checkedRead", idx := ["d", "a"], arg := "x",
    argTy := .prod (.prod (.opq (.winD (.var 1) (.var 0) 3 false .w64)) (.intS (.var 0))) (.fix false .w64),
    retTy := .sum (.fix false .w32) .unit,
    body :=
      .let_ "r" (.ext (.winReadAtD (.var 1) (.var 0) 3 false .w64 .w32 .ro .plain) (.var "x")) <|
      .split (.var "r") "wb" "fv" <|
      .split (.var "fv") "f" "v" <|
      .ifeq (.var "f") (.lit 0)
        (.let_ "u" (.inr (.fix false .w32) .unit) (.ret (.var "u")))
        (.let_ "u" (.inl .unit (.var "v")) (.ret (.var "u"))) }

/-- An iflt whose operand's index is a compound (`n + 1`) and whose bound is a literal: still refused. -/
def compoundDecl : Decl :=
  { name := "compound", idx := ["n"], arg := "x", argTy := .intS (.add (.var 0) (.lit 1)), retTy := .unit,
    body := .iflt (.var "x") (.lit 4) "z" (.ret .unit) (.ret .unit) }

def run (d : Decl) : M Unit := checkProg [d]
/-- The scope pass on one decl, as TermScopeW.declWrapOK (copied: TermScopeW imports the proof layer). -/
def declCx (d : Decl) : Cx :=
  { inames := d.idx.reverse, vars := [(d.arg, d.argTy, true)], ret := d.retTy, ke := d.tparams.reverse.map some }
def wrapRun (d : Decl) : Bool :=
  TermScope.wrapOK d.argTy && TermScope.wrapOK d.retTy &&
  (match TermScope.checkW [d] (declCx d) d.body with | .ok _ => true | .error _ => false)
def msg (d : Decl) : String := match run d with | .ok _ => "OK" | .error e => e

#eval msg (walkDecl .ro 2)
#eval msg atLeastDecl
#eval msg checkedReadDecl
#eval msg (walkDecl .rw 2)
#eval msg (walkDecl .ro 0)
#eval msg compoundDecl
#guard accepts (run (walkDecl .ro 2))
-- FINDING: a sum whose other arm mentions an index is refused by inl/inr (`τ.wf _ 0`), so atLeast cannot be written.
-- pinned to the printed message text.
#guard msg atLeastDecl = "inl: the other arm must be closed"
#guard accepts (run checkedReadDecl)
#guard !accepts (run (walkDecl .rw 2))   -- gap (a): rw carve from a wr=false window
#guard !accepts (run (walkDecl .ro 0))   -- gap (b): k = 0 leaves the tail at alignment 0, so a 32-bit carve is refused
#guard !accepts (run compoundDecl)
#guard wrapRun (walkDecl .ro 2)            -- the scope pass (checkW) accepts the walk too
#guard wrapRun checkedReadDecl
end Q1Probe
