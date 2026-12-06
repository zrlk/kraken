import WeakCore.DevOwn
import WeakCore.DevBoard
/-! # DevOwnWit: the checker accepts indexed register access, and `mmioD_own_device` applies

`progRW`: a device start whose argument is the package `∃d. Dev[d] × Reg[d, 32, rw]` (device label 3, register 4096).
`setup` unpacks it and runs `mmioRD` then `mmioWD` on the same device and register. `progBlk`: the same with a block
`Blk[d, 2, 32, rw, 4]` split by `regAtD`. Both pass `checkProg` and `BoardOK`. A concrete four-step machine run reaches the
`mmioRD` of `progRW`, and `mmioD_own_device` gives the board's device label and register there. `negProg`: the checker
refuses an `mmioRD` that pairs the device handle of one package with the register of another.
-/
namespace DevOwnWit
open CoreLang CoreTerm TermRun TermSound TermCut TermScope TermStartW TermStartD
open CoreTyping (ok_of_accepts)

/-- The device package: `∃d. Dev[d] × Reg[d, 32, rw]`. -/
def AR : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .rw)))

/-- Unpack the package, read the register (`mmioRD`), write the value back (`mmioWD`). -/
def setupRW : Expr :=
  .unpack (.var "a") "i" "x" <|
  .split (.var "x") "dv" "r" <|
  .let_ "q" (.pair (.var "dv") (.var "r")) <|
  .let_ "y" (.ext (.mmioRD (.var 0) .w32 .rw .plain) (.var "q")) <|
  .split (.var "y") "r2" "v" <|
  .let_ "p2" (.pair (.var "r2") (.var "v")) <|
  .let_ "q3" (.pair (.var "dv") (.var "p2")) <|
  .let_ "z" (.ext (.mmioWD (.var 0) .w32 .rw .plain) (.var "q3")) <|
  .let_ "u" (.atom .unit) <|
  .let_ "res" (.pair (.var "u") (.var "u")) (.ret (.var "res"))

/-- A device program whose `setup` takes `A` and runs `body`. -/
def mkProg (A : Ty) (body : Expr) : Prog := [
  { name := "setup", idx := [], arg := "a", argTy := A, retTy := .prod .unit .unit, body := body },
  { name := "devMain", idx := [], arg := "u", argTy := .unit, retTy := .unit, body := .ret .unit, kind := .device },
  { name := "main", idx := [], arg := "m", argTy := .prod .unit .tid, retTy := .unit,
    body := .split (.var "m") "a" "d" (.ret .unit) } ]

def progRW : Prog := mkProg AR setupRW

/-- One device at label 3 with register 4096; the start words are `Dev` (label 3) and the register. -/
def bdRW : Board :=
  { dev := "devMain", devTy := .unit, argTy := AR, args := [cst (.loc ⟨3, 0⟩ 0), cst (.num 4096)],
    devLo := 3, nDev := 1, regs := [(4096, 3)] }

/-- A block package: `∃d. Dev[d] × Blk[d, 2, 32, rw, stride 4]`. -/
def AB : Ty := .iex (.prod (.opq (.dev (.var 0))) (.opq (.blkD (.var 0) 2 .w32 .rw 4 [])))

/-- Unpack, split register 0 off the block (`regAtD`), read it (`mmioRD`) and write it (`mmioWD`). -/
def setupBlk : Expr :=
  .unpack (.var "a") "i" "x" <|
  .split (.var "x") "dv" "b" <|
  .let_ "rb" (.ext (.regAtD (.var 0) 2 .w32 .rw 4 [] 0) (.var "b")) <|
  .split (.var "rb") "r" "b2" <|
  .let_ "q" (.pair (.var "dv") (.var "r")) <|
  .let_ "y" (.ext (.mmioRD (.var 0) .w32 .rw .plain) (.var "q")) <|
  .split (.var "y") "r2" "v" <|
  .let_ "p2" (.pair (.var "r2") (.var "v")) <|
  .let_ "q3" (.pair (.var "dv") (.var "p2")) <|
  .let_ "z" (.ext (.mmioWD (.var 0) .w32 .rw .plain) (.var "q3")) <|
  .let_ "u" (.atom .unit) <|
  .let_ "res" (.pair (.var "u") (.var "u")) (.ret (.var "res"))

def progBlk : Prog := mkProg AB setupBlk

def bdBlk : Board :=
  { dev := "devMain", devTy := .unit, argTy := AB, args := [cst (.loc ⟨3, 0⟩ 0), cst (.num 4096)],
    devLo := 3, nDev := 1, regs := [(4096, 3), (4100, 3)] }

/-- Two packages; `mmioRD` at index `d` gets the device handle `dv` (`dv1` of the first package or `dv2` of the
second) and the register of the second. -/
def pairBody (dv : String) (d : Idx) : Expr :=
  .split (.var "a") "a1" "a2" <|
  .unpack (.var "a1") "i" "x1" <|
  .unpack (.var "a2") "j" "x2" <|
  .split (.var "x1") "dv1" "r1" <|
  .split (.var "x2") "dv2" "r2" <|
  .let_ "q" (.pair (.var dv) (.var "r2")) <|
  .let_ "y" (.ext (.mmioRD d .w32 .rw .plain) (.var "q")) <|
  .let_ "u" (.atom .unit) <|
  .let_ "res" (.pair (.var "u") (.var "u")) (.ret (.var "res"))

/-- The checker accepts both witness programs and refuses the mixed pairing at either index. -/
theorem rw_checked : accepts (checkProg progRW) = true := by decide +kernel
theorem blk_checked : accepts (checkProg progBlk) = true := by decide +kernel
-- negative: the device handle of package 1 with the register of package 2, at either index
#guard accepts (checkProg (mkProg (.prod AR AR) (pairBody "dv1" (.var 0)))) = false
#guard accepts (checkProg (mkProg (.prod AR AR) (pairBody "dv1" (.var 1)))) = false
-- control: the matched pair of package 2 (its index is the innermost, `var 0`) is accepted
#guard accepts (checkProg (mkProg (.prod AR AR) (pairBody "dv2" (.var 0)))) = true

/-! ## `BoardOK` at both boards (as `DevBoard.devBoard_ok`) -/

/-- The words half of `BoardArgOK` at a board whose words are `Dev` (label 3) and the number 4096. -/
theorem words_ok {p : Prog} (b : Board) (hw : b.args = [cst (.loc ⟨3, 0⟩ 0), cst (.num 4096)]) (hl : b.devLo = 3)
    (hn : b.nDev = 1) :
    ∀ w ∈ b.args, (∃ m, w = cst (.num m)) ∨ (∃ i, i < p.length ∧ w = cst (.loc ⟨i, 0⟩ 0)) ∨
      ∃ l, b.devLo ≤ l ∧ l < b.devLo + b.nDev ∧ w = cst (.loc ⟨l, 0⟩ 0) := by
  intro w h
  rw [hw] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact .inr (.inr ⟨3, by omega, by omega, rfl⟩)
  · exact .inl ⟨4096, rfl⟩

theorem rw_arg : BoardArgOK progRW bdRW := by
  unfold BoardArgOK
  refine ⟨words_ok bdRW rfl rfl rfl, ?_, ?_⟩
  · intro i
    refine ⟨_, _, 3, rfl, ?_⟩
    simp [bdRW, AR, VRR, VR, OpqR, RegAl, WinAl, cst, Promises.TVal.mk0, TEnv.DevL, Cut, TermInit.Eg0, Board.devOf, shp]
    refine ⟨Res.zero, Res.zero, (Res.add_zero _).symm, fun n hn => ?_⟩
    have e : n = 1 := by
      have h2 : some n = some 1 := by rw [← hn]; rfl
      exact Option.some.inj h2
    subst e
    exact ⟨by decide, ⟨⟨⟨by decide, by decide⟩, rfl⟩, rfl⟩, ⟨4096, rfl, rfl, rfl⟩, rfl⟩
  · simp only [bdRW, AR, Lay]
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro us h
      have : us = [Acc.two] := by
        have h' : accs AR = some [Acc.two] := by decide
        rw [AR] at h'; rw [h'] at h; exact (Option.some.inj h).symm
      subst this; rfl
    · decide
    · simp [Valid]

theorem rw_ok : BoardOK progRW bdRW where
  checked := ok_of_accepts rw_checked
  scope := by decide +kernel
  devKind := by decide +kernel
  wrap := ok_of_accepts (by decide +kernel)
  wrapW := ok_of_accepts (by decide +kernel)
  wrapScope := by decide +kernel
  argDrf := by decide +kernel
  argTv := by decide +kernel
  arg := rw_arg
  regsIn := fun r v h => by
    simp only [Board.devOf, bdRW, List.lookup] at h
    split at h <;> simp_all [bdRW]
  regsNodup := by decide
  devCode := .inr (by decide)
  noWinArg := by decide

theorem blk_arg : BoardArgOK progBlk bdBlk := by
  unfold BoardArgOK
  refine ⟨words_ok bdBlk rfl rfl rfl, ?_, ?_⟩
  · intro i
    refine ⟨_, _, 3, rfl, ?_⟩
    simp [bdBlk, AB, VRR, VR, OpqR, RegAl, WinAl, cst, Promises.TVal.mk0, TEnv.DevL, Cut, TermInit.Eg0, Board.devOf, shp]
    refine ⟨Res.zero, Res.zero, (Res.add_zero _).symm, fun n hn => ?_⟩
    have e : n = 1 := by
      have h2 : some n = some 1 := by rw [← hn]; rfl
      exact Option.some.inj h2
    subst e
    refine ⟨by decide, ⟨⟨⟨by decide, by decide⟩, rfl⟩, rfl⟩, ⟨4096, rfl, fun k hk => ?_⟩, rfl⟩
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega
  · simp only [bdBlk, AB, Lay]
    refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro us h
      have : us = [Acc.two] := by
        have h' : accs AB = some [Acc.two] := by decide
        rw [AB] at h'; rw [h'] at h; exact (Option.some.inj h).symm
      subst this; rfl
    · decide
    · simp [Valid]

theorem blk_ok : BoardOK progBlk bdBlk where
  checked := ok_of_accepts blk_checked
  scope := by decide +kernel
  devKind := by decide +kernel
  wrap := ok_of_accepts (by decide +kernel)
  wrapW := ok_of_accepts (by decide +kernel)
  wrapScope := by decide +kernel
  argDrf := by decide +kernel
  argTv := by decide +kernel
  arg := blk_arg
  regsIn := fun r v h => by
    simp only [Board.devOf, bdBlk, List.lookup] at h
    split at h
    · simp_all [bdBlk]
    · split at h <;> simp_all [bdBlk]
  regsNodup := by decide
  devCode := .inr (by decide)
  noWinArg := by decide

/-! ## A concrete run to the `mmioRD`, and `mmioD_own_device` there -/

/-- The knobs of the run (defaults; `storeDepRts = true`). -/
def K : Promises.Knobs := {}

/-- Thread 0's first thread step (each step of this run has exactly one). -/
def nx (c : Cfg) : Cfg := (threadSteps progRW K .arm c 0).headD c

/-- `startD`, then `call setup`, `unpack`, `split`, `let q = pair`: thread 0 is at the `mmioRD`. -/
def c4 : Cfg := nx (nx (nx (nx (startD progRW bdRW))))

/-- A step of thread 0 to `nx c`, certified by the empty solo run (no promises are made). -/
theorem step_nx {c : Cfg} (h : (threadSteps progRW K .arm c 0).length ≠ 0) (hp : noPromises (nx c) 0 = true) :
    Step progRW K .arm c (nx c) := by
  refine .thread 0 ?_ ⟨_, .refl _, hp⟩
  unfold nx
  cases e : threadSteps progRW K .arm c 0 with
  | nil => rw [e] at h; exact absurd rfl h
  | cons a l => exact List.mem_cons_self

/-- **The run**: `startD progRW bdRW` reaches `c4` by four machine steps. -/
theorem run4 : TermExtStep.StepsE progRW K .arm (startD progRW bdRW) c4 :=
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) (.refl _)

/-- The probe at a thread: it is at an `mmioRD` whose argument words are label 3's device word and register 4096. -/
def probe (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.ext (.mmioRD _ _ _ _) a) _ =>
      match evalAt th.env a with
      | some (_, ws) => ws.map (·.val) == [.loc ⟨3, 0⟩ 0, .num 4096]
      | none => false
  | _ => false

theorem probe_c4 : (c4.ths[0]?.map probe) = some true := by decide +kernel

/-- **Non-vacuity of `mmioD_own_device`**: at the reachable `c4`, thread 0 is at `let x := mmioRD … a; e`, all the
theorem's hypotheses hold, and the device label and register it yields are the board's: label 3, register 4096. -/
theorem own_at_c4 : ∃ th x d w acc mo a e rt ws, c4.ths[0]? = some th ∧
    th.term = .let_ x (.ext (.mmioRD d w acc mo) a) e ∧ evalAt th.env a = some (rt, ws) ∧
    ws.map (·.val) = [.loc ⟨3, 0⟩ 0, .num 4096] ∧
    ∃ l r rest, (ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bdRW.devOf r = some l) ∧ l = 3 ∧ r = 4096 := by
  have h := probe_c4
  cases hth : c4.ths[0]? with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.map_some, Option.some.injEq] at h
    unfold probe at h
    split at h
    next x d w acc mo a e hterm =>
      cases hev : evalAt th.env a with
      | none => rw [hev] at h; cases h
      | some p =>
        obtain ⟨rt, ws⟩ := p
        rw [hev] at h
        have hws : ws.map (·.val) = [.loc ⟨3, 0⟩ 0, .num 4096] := by simpa using h
        obtain ⟨l, r, rest, h1, h2⟩ :=
          DevOwn.mmioD_own_device (Init := .zero) rw_ok rfl run4 hth hterm rfl hev
        have h1' := h1
        rw [hws] at h1'
        simp only [List.cons.injEq, WeakMem.Val.loc.injEq, WeakMem.Val.num.injEq] at h1'
        obtain ⟨⟨hl, -⟩, hr, -⟩ := h1'
        exact ⟨th, x, d, w, acc, mo, a, e, rt, ws, rfl, hterm, hev, hws, l, r, rest, ⟨h1, h2⟩, (congrArg WeakMem.Address.label hl).symm, hr.symm⟩
    next => cases h

/-! ## On to the `mmioWD`: the extern step for `mmioRD`, then four more thread steps -/

/-- Thread 0's first extern step. -/
def nxE (c : Cfg) : Cfg := (extSteps c 0).headD c

/-- `c4`, then the `mmioRD` (an extern step), `split`, `pair`, `pair`: thread 0 is at the `mmioWD`. -/
def c8 : Cfg := nx (nx (nx (nxE c4)))

/-- Thread 0 is not at an `unpark` (so the extern step wakes no one). -/
def notUnpark (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.ext .unpark _) _ => false
  | _ => true

/-- The extern step of thread 0 to `nxE c`, certified by the empty solo run. -/
theorem ext_nxE {c : Cfg} (h : (extSteps c 0).length ≠ 0) (hnp : noPromises (nxE c) 0 = true)
    (hu : c.ths[0]?.map notUnpark = some true) : TermExtStep.Ext progRW K .arm c (nxE c) := by
  have hm : nxE c ∈ extSteps c 0 := by
    unfold nxE
    cases e : extSteps c 0 with
    | nil => rw [e] at h; exact absurd rfl h
    | cons a l => exact List.mem_cons_self
  obtain ⟨th, x, n, a, e, rt, ws, rs, hth, hterm, hnn, hev, hrs, heq⟩ := extSteps_elim hm
  have hX := TermExtStep.Ext.mk (p := progRW) (k := K) (arch := .arm) 0 x n a e th rt ws rs hth hterm
    (fun hh => absurd hh hnn) hev ((mem_resultsL _ _ _ _ _).1 hrs) ⟨_, .refl _, heq ▸ hnp⟩
  rw [hth] at hu
  simp only [Option.map_some, Option.some.injEq, notUnpark, hterm] at hu
  rw [heq]
  cases n <;> first | exact hX | simp at hu

theorem run8 : TermExtStep.StepsE progRW K .arm (startD progRW bdRW) c8 :=
  run4.trans <|
  .step (.inr (.inr (ext_nxE (by decide +kernel) (by decide +kernel) (by decide +kernel)))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) <|
  .step (.inl (step_nx (by decide +kernel) (by decide +kernel))) (.refl _)

/-- The probe at the `mmioWD`: its argument words start with label 3's device word and register 4096. -/
def probeW (th : TTh) : Bool :=
  match th.term with
  | .let_ _ (.ext (.mmioWD _ _ _ _) a) _ =>
      match evalAt th.env a with
      | some (_, ws) => (ws.map (·.val)).take 2 == [.loc ⟨3, 0⟩ 0, .num 4096]
      | none => false
  | _ => false

theorem probeW_c8 : (c8.ths[0]?.map probeW) = some true := by decide +kernel

/-- **`mmioD_own_device` at the `mmioWD`** of the reachable `c8`: the label and register are again 3 and 4096. -/
theorem own_at_c8 : ∃ th x d w acc mo a e rt ws, c8.ths[0]? = some th ∧
    th.term = .let_ x (.ext (.mmioWD d w acc mo) a) e ∧ evalAt th.env a = some (rt, ws) ∧
    ∃ l r rest, (ws.map (·.val) = .loc ⟨l, 0⟩ 0 :: .num r :: rest ∧ bdRW.devOf r = some l) ∧ l = 3 ∧ r = 4096 := by
  have h := probeW_c8
  cases hth : c8.ths[0]? with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [Option.map_some, Option.some.injEq] at h
    unfold probeW at h
    split at h
    next x d w acc mo a e hterm =>
      cases hev : evalAt th.env a with
      | none => rw [hev] at h; cases h
      | some p =>
        obtain ⟨rt, ws⟩ := p
        rw [hev] at h
        have hws : (ws.map (·.val)).take 2 = [.loc ⟨3, 0⟩ 0, .num 4096] := by simpa using h
        obtain ⟨l, r, rest, h1, h2⟩ :=
          DevOwn.mmioD_own_device (Init := .zero) rw_ok rfl run8 hth hterm rfl hev
        have h1' := hws
        rw [h1] at h1'
        simp only [List.take, List.cons.injEq, WeakMem.Val.loc.injEq, WeakMem.Val.num.injEq] at h1'
        obtain ⟨⟨hl, -⟩, hr, -⟩ := h1'
        exact ⟨th, x, d, w, acc, mo, a, e, rt, ws, rfl, hterm, hev, l, r, rest, ⟨h1, h2⟩,
          congrArg WeakMem.Address.label hl, hr⟩
    next => cases h

end DevOwnWit
#print axioms DevOwnWit.rw_checked
#print axioms DevOwnWit.blk_checked
#print axioms DevOwnWit.rw_ok
#print axioms DevOwnWit.blk_ok
#print axioms DevOwnWit.run4
#print axioms DevOwnWit.run8
#print axioms DevOwnWit.own_at_c4
#print axioms DevOwnWit.own_at_c8
