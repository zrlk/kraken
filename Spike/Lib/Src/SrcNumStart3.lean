import Spike.Lib.Src.SrcNumStart
import Spike.Lib.Src.SrcNum3
import Spike.Lib.Src.Accepted3Out

/-!
**`SrcNumStart` at `Accepted3a`**: every start keeps the invariant
(`invN_progInit3`), every reachable configuration does (`invN_reachP3`),
the printed cells hold numbers (`srcNumS_of_accepted3aP`) and the source's
reads are numbers (`srcRd_isNumP3`), from either start.
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm TermRun Scc.Sem
open TermFul (promsOf promsOf_some)
open Scc.Lower (litWalks2 shapeOf simpleTy Accepted3a setupOf)
open Scc.Sem.SrcSem
open Spike.Lib.Consumer1 (SrcRd)

/-- **Every start of an `Accepted3a` program keeps the invariant**
(`invN_progInit`'s twin). -/
theorem invN_progInit3 {p : Prog} (hacc : Accepted3a p = true) {c : Cfg} (h : progInit p c) :
    InvN p c := by
  cases hs : setupOf p with
  | none =>
    rw [progInit_of_setupOf_none3 hacc hs] at h
    subst h
    exact invN_initU hs
  | some s =>
    rw [progInit_of_setupOf_some hs] at h
    obtain ⟨meW, rfl⟩ := h
    exact invN_init hs meW

/-- **The setup result has its own layout** given its words
(`hset_of_valWords`'s twin). -/
theorem hset_of_valWords3 {p : Prog} (hacc : Accepted3a p = true)
    (hv : ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k) :
    ∀ s, setupOf p = some s → Compat s (shapeOf s) = true := fun s hs =>
  have ⟨_, hk⟩ := hv s hs
  have h := Spike.Lib.LowerShape.acc3_parts hacc
  compat_shapeOf_self (Spike.Lib.LowerShape.setup_simple3 h.2.2.1 h.2.2.2.1 s hs) hk

/-- **Every reachable configuration keeps the invariant** from either start
(`invN_reachP`'s twin). -/
theorem invN_reachP3 {P : SrcParams} {p : Prog} (hacc : Accepted3a p = true)
    (hn : ∀ q ∈ litWalks2 p, numQ q = true) (hv : ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k)
    (hinit : ∀ c, P.init c → progInit p c)
    (hH : P.hooks = SrcHooks.none ∨ SrcOutProto.UsesWc P p)
    {tr : List Ev} {s : Cfg} (h : (source P p).Reach tr s) : InvN p s := by
  obtain ⟨c0, h0, hrun⟩ := h
  exact invN_runF (NumF.ofAcc3a hacc (hset_of_valWords3 hacc hv)) (goodBlocks_of3 hacc hn) hH hrun
    (invN_progInit3 hacc (hinit c0 h0))

/-- **The printed cells of an `Accepted3a` program hold numbers** from
either start (`srcNumS_of_accepted2P`'s twin). -/
theorem srcNumS_of_accepted3aP {P : SrcParams} {p : Prog} (hacc : Accepted3a p = true)
    (hn : ∀ q ∈ litWalks2 p, numQ q = true) (hv : ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k)
    (hinit : ∀ c, P.init c → progInit p c)
    (hH : P.hooks = SrcHooks.none ∨ SrcOutProto.UsesWc P p) : SrcNumSP P p PrintLd := by
  intro tr s th hr hth hp c1 ht he c' l j hl hld
  obtain ⟨hN, -, th0, h0, hT⟩ := invN_reachP3 hacc hn hv hinit hH hr
  rw [hth] at h0; cases h0
  exact hN.latest hth hp (thN_hcellF (NumF.ofAcc3a hacc (hset_of_valWords3 hacc hv)) hT ht he hl hld)

/-- **The source's reads are numbers** for an `Accepted3a` program from
either start (`srcRd_isNumP`'s twin). -/
theorem srcRd_isNumP3 {P : SrcParams} {p : Prog} (hacc : Accepted3a p = true)
    (hn : ∀ q ∈ litWalks2 p, numQ q = true) (hv : ∀ s, setupOf p = some s → ∃ k, Scc.Obj.valWords s = some k)
    (hinit : ∀ c, P.init c → progInit p c)
    (hH : P.hooks = SrcHooks.none ∨ SrcOutProto.UsesWc P p) : SrcRd P p IsNum := by
  intro tr s th k m lbl x hr hs hp hm hrep
  obtain ⟨⟨-, hnp⟩, -, -⟩ := invN_reachP3 hacc hn hv hinit hH hr
  have hth : s.ths[0]? = some th := by rw [hs]; rfl
  obtain ⟨n, hv'⟩ := hnp k m hm (by rw [promsOf_some hth, hp]; exact List.not_mem_nil)
  refine ⟨n, hv', ?_⟩
  have h := hrep
  rw [hv'] at h
  exact h.1

/-- info: 'Spike.Lib.LowerNode.srcRd_isNumP3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srcRd_isNumP3

/-- info: 'Spike.Lib.LowerNode.srcNumS_of_accepted3aP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms srcNumS_of_accepted3aP

end Spike.Lib.LowerNode
