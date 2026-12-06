import WeakCore.TermRun
import WeakCore.Syntax
/-! # WinAlScreen: screen the alignment invariant before proving it.

Carve chain on a BAR piece (al 3, rw, mw 64, 32 bytes): static split at lit 4, then at lit 2, then reads of width 8/16/32
through `winReadAtD`.
(1) Static: the checker's al rules. After split 4 the tail has al = min 3 (tz 4) = 2; after split 2 it has al = min 2 1 = 1.
    So reads of width 8 and 16 are admitted on the last tail and width 32 is refused.
(2) Concrete runs at op level: compose the run words of `winSplit`/`winReadAtD` (`ExtName.resultsL`, `ExtName.events`)
    for every 8-aligned base b < 256 (T-W3 at al 3) and every offset o < 40. Check that every emitted `mmioR` event address
    x satisfies `w/8 ∣ x` (the invariant's conclusion) and that the address lies inside the piece. -/
namespace WinAlScreen
open CoreLang CoreTerm TermRun

/-- `d = var 0`; the piece is `WinD[d,32,3,rw,64]` (no length word: a static window). -/
def W (n al : Nat) : Ty := .opq (.winD (.var 0) (.lit n) al true .w64)

/-- split at lit 4, split the tail at lit 2, then read the last tail (28−2 = 26 bytes) at run-time offset `o64`. -/
def chain (alR : Nat) (w : Wd) : Decl :=
  { name := "chain", idx := ["d"], arg := "a", argTy := .prod (W 32 3) (.fix false .w64), retTy := .unit,
    body :=
      .split (.var "a") "w" "o64" <|
      .let_ "p1" (.pair (.var "w") (.lit 4)) <|
      .let_ "s1" (.ext (.winSplit (.var 0) (.lit 4) (.lit 28) 3 true .w64) (.var "p1")) <|
      .split (.var "s1") "h1" "t1" <|
      .let_ "p2" (.pair (.var "t1") (.lit 2)) <|
      .let_ "s2" (.ext (.winSplit (.var 0) (.lit 2) (.lit 26) 2 true .w64) (.var "p2")) <|
      .split (.var "s2") "h2" "t2" <|
      .let_ "q1" (.pair (.var "t2") (.lit 26)) <|
      .let_ "q2" (.pair (.var "q1") (.var "o64")) <|
      .let_ "r" (.ext (.winReadAtD (.var 0) (.lit 26) alR true .w64 w .ro .plain) (.var "q2")) <|
      .ret .unit }

def msg (d : Decl) : String := match checkProg [d] with | .ok _ => "OK" | .error e => e
#eval msg (chain 1 .w8)
#eval msg (chain 1 .w16)
#eval msg (chain 1 .w32)
#guard accepts (checkProg [chain 1 .w8])
#guard accepts (checkProg [chain 1 .w16])
#guard !accepts (checkProg [chain 1 .w32])     -- 4 > 2^1
#guard !accepts (checkProg [chain 2 .w32])     -- the tail's type has al 1, not 2

/-- One word. -/
def nw (n : Nat) : Word := cst (.num n)
/-- The run of the chain at base `b`, offset `o`, width `w`: the read's events. -/
def runChain (w : Wd) (b o : Nat) : List Event :=
  let s1 := (ExtName.winSplit (.var 0) (.lit 4) (.lit 28) 3 true .w64).resultsL 0 [nw b, nw 4] []
  match s1 with
  | [[_, t1]] =>
    match (ExtName.winSplit (.var 0) (.lit 2) (.lit 26) 2 true .w64).resultsL 0 [t1, nw 2] [] with
    | [[_, t2]] =>
      let n := ExtName.winReadAtD (.var 0) (.lit 26) 1 true .w64 w .ro .plain
      match n.resultsL 0 [t2, nw 26, nw o] [] with
      | [rs] => n.events [t2, nw 26, nw o] rs
      | _ => []
    | _ => []
  | _ => []

/-- Every event address of the chain is `w/8`-aligned and inside [b, b + 32). -/
def ok (w : Wd) (b o : Nat) : Bool :=
  (runChain w b o).all fun
    | .mmioR x w' _ _ => w' == w && x % (Wd.bits w / 8) == 0 && b ≤ x && x + Wd.bits w / 8 ≤ b + 32
    | _ => false
/-- How many runs emit an event (the read succeeded). -/
def hits (w : Wd) : Nat :=
  ((List.range 32).map (· * 8)).foldl (fun acc b => acc + ((List.range 40).filter fun o => !(runChain w b o).isEmpty).length) 0

#eval (hits .w8, hits .w16)
#guard ((List.range 32).map (· * 8)).all fun b => (List.range 40).all fun o => ok .w8 b o && ok .w16 b o
#guard hits .w8 = 32 * 26
#guard hits .w16 = 32 * 13
-- without T-W3 (base 1, not 8-aligned) a 16-bit read IS misaligned: the start hypothesis is needed.
#guard !((List.range 40).all fun o => ok .w16 1 o)
end WinAlScreen
