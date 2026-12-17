/-
**Control-flow graphs of segments with frames** (`SegWS`): the twins of
`Seg.loop` and `Seg.cfg` (`Spike/Lib/Seg.lean`) for segments with frames,
inside `W` and closed under `K`.

- `SegWS.loop`: a body from `H` whose exit is `H` again (a back edge, a
  tail call to the body's own entry) or `X` is a segment from `H` to `X`;
- `SegWS.cfg`: nodes `N i`, each a segment whose exit is some node or the
  graph's exit `X`, make one segment from any node to `X` (loops, joins,
  mutual tail calls);
- `SegWS.rank`: entries `N a` ranked by `rk a`, each a segment (given the
  lower ranks' segments) whose exit is its own `X a` or an entry of rank
  at most its own whose exit is inside `X a`, are segments to their exits
  (mutual tail recursion within a rank, plain calls to lower ranks).
-/
import Spike.Lib.SegS

namespace Spike.Lib

open CoreLang CoreTerm
open Kraken.Promising

namespace SegWS

variable {I : ISA} {W : FragS I} {K : I.State → I.State → Prop} {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat}
  {ms : List TermRun.Frame → MemSide I}

/-- **A tail-call loop with frames**: a body from `H` whose exit is `H`
again or `X`. -/
theorem loop {H X : FragS I} (h : SegWS W K p lbl ms H (fun s c fs => H s c fs ∨ X s c fs)) :
    SegWS W K p lbl ms H X := by
  obtain ⟨i, hs, hw, ho⟩ := h
  have hX : ∀ s c fs, (i s c fs ∨ (H s c fs ∨ X s c fs)) → (i s c fs ∨ X s c fs) := by
    rintro s c fs (h | h | h)
    · exact .inl h
    · exact .inl (hs s c fs h)
    · exact .inr h
  exact ⟨i, hs, hw, fun s c fs hi =>
    ⟨fun hK => ((ho s c fs hi).1 hK).mono fun s c fs h => h.mono hX, (ho s c fs hi).2.mono hX⟩⟩

/-- **A control-flow graph of segments with frames**: nodes `N i`, each a
segment whose exit is some node or the graph's exit `X`, make one segment
from any node to `X`. -/
theorem cfg {ι : Sort _} (N : ι → FragS I) {X : FragS I}
    (h : ∀ i, SegWS W K p lbl ms (N i) (fun s c fs => (∃ j, N j s c fs) ∨ X s c fs)) :
    SegWS W K p lbl ms (fun s c fs => ∃ i, N i s c fs) X :=
  loop (exists_pre h)

/-- **Ranked entries with frames**: each entry `N a` is a segment (given
every lower-ranked entry's segment to its exit) whose exit is its own exit
`X a`, or an entry `b` of rank at most `a`'s whose exit `X b` lies inside
`X a`; then every entry is a segment to its exit. By strong induction on
the rank, the entries of one rank at once (`cfg`). -/
theorem rank {α : Sort _} (rk : α → Nat) (N X : α → FragS I)
    (h : ∀ a, (∀ b, rk b < rk a → SegWS W K p lbl ms (N b) (X b)) →
      SegWS W K p lbl ms (N a) (fun s c fs => (∃ b, rk b ≤ rk a ∧ (∀ s c fs, X b s c fs → X a s c fs) ∧
        N b s c fs) ∨ X a s c fs)) :
    ∀ a, SegWS W K p lbl ms (N a) (X a) := by
  intro a
  induction hk : rk a using Nat.strongRecOn generalizing a with
  | _ k ih =>
    -- the entries of rank at most `k` whose exits lie inside `a`'s
    have hc := cfg (W := W) (K := K) (p := p) (lbl := lbl) (ms := ms) (X := X a)
      (fun (b : {b // rk b ≤ k ∧ ∀ s c fs, X b s c fs → X a s c fs}) => N b.1) fun ⟨b, hbk, hba⟩ => by
        rcases Nat.lt_or_eq_of_le hbk with hlt | heq
        · exact (ih (rk b) hlt b rfl).mono_post fun s c fs hx => .inr (hba s c fs hx)
        · refine (h b fun b' hb' => ih (rk b') (heq ▸ hb') b' rfl).mono_post fun s c fs hx => ?_
          rcases hx with ⟨b', hb'k, hb'b, hn⟩ | hx
          · exact .inl ⟨⟨b', by omega, fun s c fs hx => hba s c fs (hb'b s c fs hx)⟩, hn⟩
          · exact .inr (hba s c fs hx)
    exact hc.mono_pre fun s c fs hn => ⟨⟨a, Nat.le_of_eq hk, fun _ _ _ hx => hx⟩, hn⟩

end SegWS

end Spike.Lib
