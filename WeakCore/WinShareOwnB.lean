import WeakCore.WinShareOwn
import WeakCore.DevOwn
import WeakCore.TermStartLThm
/-! # WinShareOwnB: device ownership at the two older device starts and at the binding start

**Shared registers at the device starts.**
Two corollaries of `WinShareOwn.mmioS_own_device_of_init`, at `BoardOK` (`startD`) and `BoardOKI` (`startDI`), built the
same way as `DevOwn.mmioD_own_device` / `DevOwn.mmioD_own_deviceI` and `WinShareOwn.mmioS_own_deviceP`.
The device is existential ("some device"): a shared register carries no device word, so the statement says that the
register word is one the board assigns to some device label, not which handle or device index it came from.
Unindexed (`mmioR`/`mmioW`) accesses are not covered. No T-W2/T-W3 assumption is needed.

**The binding start.** The two device-ownership corollaries at the binding start `startDL p bl F S` (program
`progL p F S`): `DevOwn.mmioD_own_deviceL` (indexed register accesses) and `WinShareOwn.mmioS_own_deviceL` (shared
register accesses), from the `_of_init` theorems with `oblX_boardL` and `initShape_startDL`, as
`DevOwn.mmioD_own_device` / `WinShareOwn.mmioS_own_deviceP` do at their starts.
-/
namespace WinShareOwn
open CoreLang CoreTerm CoreTyping TermRun TermSound TermMem TermStep TermCut TermSys TermMain TermExtStep
  TermStartD TermStartDI TermStartP DevOwn WinAlign
open WeakMem (Arch)

/-- **Shared register accesses at a device start.** At every configuration reachable from `startD p b`, a thread about
to run `mmioRS`/`mmioWS` evaluates an argument whose first word is a register `r` that the board assigns to some device
label `l` (`b.devOf r = some l`). -/
theorem mmioS_own_device {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOK p b) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startD p b) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ b.devOf r = some l :=
  mmioS_own_device_of_init (Init := Init) (oblX_board B) hk (initShape_startD B) hr hth hterm hev

/-- **Shared register accesses at a `spawnI` device start.** As `mmioS_own_device`, from `startDI p b`. -/
theorem mmioS_own_deviceI {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {b : Board}
    (B : BoardOKI p b) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE p k arch (startDI p b) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ b.devOf r = some l :=
  mmioS_own_device_of_init (Init := Init) (oblX_boardI B) hk (initShape_startDI B) hr hth hterm hev

end WinShareOwn
#print axioms WinShareOwn.mmioS_own_device
#print axioms WinShareOwn.mmioS_own_deviceI

namespace DevOwn
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartL TermStartLEntry TermStartLThm
open WeakMem (Arch Ts)

/-- Indexed register accesses at the binding start name a register the board maps to the accessed device. -/
theorem mmioD_own_deviceL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr} {rt : Ty} {ws : List Word}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hn : n.devIndexed = true)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bl.b.devOf r = some l :=
  DevOwn.mmioD_own_device_of_init (Init := Init) (oblX_boardL B) hk (initShape_startDL B) hr hth hterm hn hev

end DevOwn

namespace WinShareOwn
open CoreLang CoreTerm CoreTyping TermRun TermSound TermCut TermScope TermInit TermStartW TermMain TermExtStep
open TermSys TermMem TermStep TermSpawn TermStartD TermStartL TermStartLEntry TermStartLThm
open WeakMem (Arch Ts)

/-- Shared register accesses at the binding start touch a register the board maps to some device. -/
theorem mmioS_own_deviceL {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {bl : BoardL} {F S : Nat}
    (B : BoardOKL p bl F S) (hk : k.storeDepRts = true) {c : Cfg} (hr : StepsE (progL p F S) k arch (startDL p bl F S) c)
    {i : Nat} {th : TTh} {x : String} {d : Idx} {w : Wd} {acc : RegAcc} {mo : Mo} {a : At} {e : Expr} {rt : Ty}
    {ws : List Word} (hth : c.ths[i]? = some th)
    (hterm : th.term = .let_ x (.ext (.mmioRS d w acc mo) a) e ∨ th.term = .let_ x (.ext (.mmioWS d w acc mo) a) e)
    (hev : evalAt th.env a = some (rt, ws)) :
    ∃ l r rest, ws.map (·.val) = .num r :: rest ∧ bl.b.devOf r = some l :=
  WinShareOwn.mmioS_own_device_of_init (Init := Init) (oblX_boardL B) hk (initShape_startDL B) hr hth hterm hev

end WinShareOwn
#print axioms DevOwn.mmioD_own_deviceL
#print axioms WinShareOwn.mmioS_own_deviceL
