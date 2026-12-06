import WeakCore.CoreTerm
import WeakCore.TermWrapDefs

/-! # TermScopeDefs: the syntactic program scope check

`ProgScopeOK p`: every code block of `p` has `drf1` signature types and an `allOK` body.  `allOK` asks
every operation to be `opOK` (not `validate`, no ticket-lock operation, `drf1` annotations, and
`TermC1.opShareOK`: spawn type arguments region-free and not second-class) and the type arguments of
`tail` to be `drf1` and `TermSound.rgnFree` (no region reference reachable).  The module needs only
`CoreTerm` and `TermWrapDefs`; the theorems about these definitions are in `TermScope` and `TermSound`.
-/

namespace TermSound

open CoreLang CoreTerm

/-- (S7) No region reference reachable by `VR` (own references allowed; `VR`
does not descend into a reference's target).  A published cell's type is
`rgnFree` or `TermC1.drf1` (TermStep's `PubCpl`, M12 L1), and every `share`
witness is region-free (`WitOK`, `WitR`). -/
def rgnFree : Ty → Bool
  | .ptr (.rgn _) _    => false
  | .ptrOpt (.rgn _) _ => false
  | .loc (.rgn _) _    => false
  | .prod a b      => rgnFree a && rgnFree b
  | .sum a b       => rgnFree a && rgnFree b
  | .array _ t     => rgnFree t
  | .mu t          => rgnFree t
  | .tex _ t       => rgnFree t
  | .iall t        => rgnFree t
  | .iex t         => rgnFree t
  | .refine t _    => rgnFree t
  | _              => true

end TermSound

namespace TermScope

open CoreLang CoreTerm

/-- (r-simple) Every explicit type argument of `spawn`/`spawnI` is `rgnFree`
and not second-class (the `tail` arm is in `allOK1`). `call` type arguments and share `packT` witnesses
are unrestricted here: no proof needs the restriction. -/
def _root_.TermC1.opShareOK : Op → Bool
  -- (δ) a spawned value may be second-class; its type arguments carry no
  -- second-class capability
  | .tcall _ _ _ _ _ ts => ts.all TermSound.rgnFree && ts.all (!·.secondClass)
  | _ => true

/-- (`ProgScopeOK`, per operation) not `validate`, and (D5) not a
ticket-lock operation (`mkTicket`, `claim`); every annotation `drf`, including
`null`'s mode. -/
def opOK : Op → Bool
  | .validate _ => false
  | .mkTicket _ _ _ _ _ | .claim _ _ => false
  | .null μ τ => drfM μ && TermC1.drf1 τ
  | op => (opTys op).all TermC1.drf1 && TermC1.opShareOK op

/-- (`ProgScopeOK`, every subterm) every operation `opOK`; the `region` and
`openPub` binders are unrestricted; `tail`'s type arguments `drf1` and region-free. -/
def allOK : Expr → Bool
  | .let_ _ op e => opOK op && allOK e
  | .split _ _ _ e => allOK e
  | .unpack _ _ _ e => allOK e
  | .unpackT _ _ _ e => allOK e
  | .region _ _ _ _ e => allOK e
  | .openPub _ _ p _ e => allOK e
  | .case _ _ e₁ _ e₂ => allOK e₁ && allOK e₂
  | .ifnull _ e₁ _ e₂ => allOK e₁ && allOK e₂
  | .parity _ _ e₁ e₂ => allOK e₁ && allOK e₂
  | .ifeq _ _ e₁ e₂ => allOK e₁ && allOK e₂
  | .iflt _ _ _ e₁ e₂ => allOK e₁ && allOK e₂
  | .cas _ _ _ _ _ _ ok fail => allOK ok && allOK fail
  | .casp _ _ _ _ _ _ _ _ ok fail => allOK ok && allOK fail
  | .ret _ => true
  | .tail _ _ _ ts => ts.all TermC1.drf1 && ts.all TermSound.rgnFree

/-- **The program scope check** (S10 T1, region-free interim): every code
block has `drf` signature types and an `allOK` body. -/
def ProgScopeOK (p : Prog) : Bool := p.all fun d => TermC1.drf1 d.argTy && TermC1.drf1 d.retTy && allOK d.body

end TermScope
