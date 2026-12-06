import WeakCore.CoreTerm
/-! BindRules: the binding start's board rules that are not checker
rules: I3 `bindReservedOK` (rule (b): no user declaration uses lineRun, lineForever or mkSlot; `rebind` stays callable) and
I6 `noLine` (no `Line[_]` in a non-binding start's types). Both are BoardOKL fields; the tests here check them alone.
-/
namespace BindRules
open CoreLang CoreTerm

/-- (Bind, I3) No call, tail call, spawn/spawnI or `fnptr` of a `bad` name anywhere in `e`. -/
def exprNoUseOf (bad : String → Bool) : Expr → Bool
  | .let_ _ (.call f _ _ _) e | .let_ _ (.fnptr f) e | .let_ _ (.tcall _ f _ _ _ _) e => !bad f && exprNoUseOf bad e
  | .let_ _ _ e | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e | .region _ _ _ _ e | .openPub _ _ _ _ e =>
      exprNoUseOf bad e
  | .case _ _ e₁ _ e₂ | .ifnull _ e₁ _ e₂ | .parity _ _ e₁ e₂ | .ifeq _ _ e₁ e₂ | .iflt _ _ _ e₁ e₂ =>
      exprNoUseOf bad e₁ && exprNoUseOf bad e₂
  | .cas _ _ _ _ _ _ ok fail | .casp _ _ _ _ _ _ _ _ ok fail => exprNoUseOf bad ok && exprNoUseOf bad fail
  | .ret _ => true
  | .tail f _ _ _ => !bad f

/-- (Bind, I3) The routines user code may not use (rebind stays callable: bind and unbind are rebind). -/
def lineRoutines : List String := ["lineRun", "lineForever", "mkSlot"]

/-- (Bind, I3; rule (b)) No user declaration calls, tail-calls, spawns or takes `fnptr` of lineRun, lineForever or mkSlot. -/
def bindReservedOK (user : Prog) : Bool :=
  user.all fun d => exprNoUseOf (fun f => lineRoutines.contains f) d.body

/-- (Bind, I6) No `Line[_]` anywhere in `t` (through references and code types too): every non-binding start's types. -/
def noLine : Ty → Bool
  | .opq (.line _) => false
  | .prod a b | .sum a b | .code a b _ => noLine a && noLine b
  | .array _ t | .ptr _ t | .ptrOpt _ t | .loc _ t | .refine t _ | .iex t | .iall t | .tex _ t | .mu t => noLine t
  | _ => true

end BindRules

#guard BindRules.noLine (.opq (.line (.lit 0))) == false
#guard BindRules.noLine .tid
