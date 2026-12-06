import WeakCore.TermWrapDefs
import WeakCore.TermRun
/-! # WinRaccTest: the remaining window checker items

- (c) read kind: `winReadAtD`/`winReadS` carry the program's read kind `racc` (a driver claim under T-W5, no trust
  text); `ok` refuses a kind that cannot read (`wo`); `ExtName.pure` admits exactly the `ro` window reads, so READ-ONLY
  restricted code may read a window with `racc = ro` and not with `rw`.
- (d) restricted (thread) code may carve and read windows (the core rule refuses only `park`/`current` among externs).
- (b) the handler kind admits a shared window (`Kind.admits` at `share, noOwn, copy`). This is a type property only:
  no rule here binds a value into a handler's environment, so a handler's use of a shared window is not checked yet.
Index terms are de Bruijn. -/
namespace WinRaccTest
open CoreLang CoreTerm

def S16 : Ty := .opq (.swin (.var 0) (.lit 16) 3 true .w64)
def W16 : Ty := .opq (.winD (.var 0) (.lit 16) 3 true .w64)
def rd (racc : RegAcc) : ExtName := .winReadS (.var 0) (.lit 16) 3 true .w64 .w32 racc .plain
def rdx (racc : RegAcc) : ExtName := .winReadAtD (.var 0) (.lit 16) 3 true .w64 .w32 racc .plain

/-! ## (c) the checker's read-kind test and the read-only rule -/
#guard (rd .ro).ok && (rd .rw).ok && (rd .re).ok && !(rd .wo).ok
#guard (rdx .ro).ok && !(rdx .wo).ok
#guard (rd .ro).pure && (rdx .ro).pure
#guard !(rd .rw).pure && !(rdx .rw).pure && !(rd .re).pure

/-- A restricted body that reads a shared window with read kind `racc`. -/
def roRead (ro : Bool) (racc : RegAcc) : Decl :=
  { name := "h", idx := ["d"], arg := "q", argTy := .prod (.prod S16 (.intS (.lit 16))) (.fix false .w64), retTy := .unit,
    kind := .restricted 4 4 ro none,
    body := .let_ "r" (.ext (rd racc) (.var "q")) <| .ret .unit }

/-- A restricted (thread) body that carves an exclusive window and reads the piece. -/
def carveRead : Decl :=
  { name := "c", idx := ["d"], arg := "a",
    argTy := .prod (.prod (.opq (.winD (.var 0) (.add (.lit 8) (.lit 8)) 3 true .w64)) (.intS (.lit 8))) (.fix false .w64),
    retTy := .unit,
    kind := .restricted 8 4 false none,
    body :=
      .split (.var "a") "w" "o" <|
      .let_ "t" (.ext (.winSplit (.var 0) (.lit 8) (.lit 8) 3 true .w64) (.var "w")) <|
      .split (.var "t") "w1" "w2" <|
      .let_ "p" (.pair (.var "w1") (.lit 8)) <|
      .let_ "q" (.pair (.var "p") (.var "o")) <|
      .let_ "r" (.ext (.winReadAtD (.var 0) (.lit 8) 3 true .w64 .w32 .rw .plain) (.var "q")) <|
      .ret .unit }

def msg (d : Decl) : String := match checkProg [d] with | .ok _ => "OK" | .error e => e
#eval msg (roRead true .ro)
#eval msg (roRead true .rw)
#eval msg (roRead false .rw)
#eval msg carveRead
-- the same four outcomes as guards: ro-restricted reads only with `racc = ro`; thread code carves and reads
#guard msg (roRead true .ro) == "OK"
#guard msg (roRead true .rw) != "OK"
#guard msg (roRead false .rw) == "OK"
#guard msg carveRead == "OK"

/-! ## (b) the handler kind of a shared window -/
def hk : Kind := { share := true, noOwn := true, copy := true }
#guard hk.admits (.opq (.swin (.lit 0) (.lit 16) 3 true .w64))

/-! ## run words: the read kind does not change the run (reads have no effect in the model) -/
def nw (n : Nat) : TermRun.Word := TermRun.cst (.num n)
#guard ((rd .ro).events [nw 64, nw 16, nw 4] [nw 1, nw 0]).length == ((rd .rw).events [nw 64, nw 16, nw 4] [nw 1, nw 0]).length

end WinRaccTest
