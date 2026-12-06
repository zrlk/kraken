/-
**Address aliases against "normalise before resolve"**, under strict sized declarations
(`Decls.StrictSized`). ISA-neutral. "Normalise before resolve" (`EvTree.accessN`) is the
alternative design that normalises inside `EvTree.access`; these lemmas show the tree
transformation agrees with it wherever declarations do not reach a raw coloured footprint.

- `Decls.resolve_of_avoid`: under strict sized declarations, an access that no declaration
  overlaps resolves to its own footprint.
- `EvTree.alias_access_node` (general): aliasing an access node the adapter resolved raw is
  `accessN`, for any node whose alias is `aliasAt` of a continuation, given `AliasGood` (a
  coloured footprint resolves raw to itself; `aliasGood_of_avoid`). Instances for the adapters'
  shapes: `alias_access_load`, `alias_access_store`, `alias_access_rmw`; guarded forms
  `aliasG_access_load/_store/_rmw` (also outside `noAlias`, `AliasGoodG`).
- `EvTree.alias_reresolve`: whole trees, `alias ∘ reresolve ds = reresolveN` when every access
  is `AliasGood` (`AllGood`); `allGood_empty`: always, with no declarations; `aliasG_reresolve`:
  the guarded form with no `noAlias` range.
-/
import Kraken.Promising.Alias
import Kraken.Promising.SLR.EnvG.A64DeclsCommon

namespace Kraken.Promising

/-- **Under strict sized declarations an access that no declaration overlaps resolves to its
own footprint.** -/
theorem Decls.resolve_of_avoid {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hav : ∀ l ∈ ds.locs, Decls.overlaps l.addr l.bytes a n = false) : ds.resolve a n = .ok ⟨a, n⟩ := by
  have h1 : ds.locs.find? (·.addr == a) = none := by
    rw [List.find?_eq_none]
    intro l hl hla
    have hb := Nat.pos_of_ne_zero (hs.2 l hl)
    have hov := hav l hl
    have he : l.addr = a := by simpa using hla
    rw [he] at hov
    simp only [Decls.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hov
    omega
  have h2 : ds.locs.find? (fun l => l.bytes != 0 && Decls.overlaps l.addr l.bytes a n) = none := by
    rw [List.find?_eq_none]
    intro l hl h
    simp [hav l hl] at h
  unfold Decls.resolve
  rw [h1]
  simp only
  rw [h2]
  simp [hs.1]

namespace EvTree

/-- "Normalise before resolve": `EvTree.access` at the normalised address. -/
def accessN {σ : Type} (c : AliasCfg) (ds : Decls) (a : BitVec 64) (n : Nat) (k : Loc → EvTree σ) :
    EvTree σ :=
  EvTree.access ds (c.norm a) n k

/-- A coloured footprint `⟨a, n⟩` resolves raw to itself (declarations are at normal
addresses and do not reach it). -/
def AliasGood (c : AliasCfg) (ds : Decls) (a : BitVec 64) (n : Nat) : Prop :=
  c.coloured a = true → ds.resolve a n = .ok ⟨a, n⟩

theorem aliasGood_of_avoid {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64} {n : Nat}
    (hn : 0 < n) (hav : c.coloured a = true → ∀ l ∈ ds.locs, Decls.overlaps l.addr l.bytes a n = false) :
    AliasGood c ds a n :=
  fun hc => Decls.resolve_of_avoid hs hn (hav hc)

/-- **Node by node (the general statement)**: under strict sized declarations, aliasing an
access the adapter resolved raw is `accessN`, the access of the normalised address, for any node
`node` whose alias is `aliasAt` of `node'`. -/
theorem alias_access_node {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGood c ds a n) (node node' : Loc → EvTree σ)
    (hnode : ∀ l, alias c ds (node l) = aliasAt c ds l node') :
    alias c ds (EvTree.access ds a n node) = accessN c ds a n node' := by
  rw [alias_access]
  simp only [hnode]
  unfold accessN
  by_cases hc : c.coloured a = true
  · have h1 : EvTree.access ds a n (fun l => aliasAt c ds l node') = aliasAt c ds ⟨a, n⟩ node' := by
      unfold EvTree.access; rw [hg hc]
    rw [h1, aliasAt_of_coloured (l := ⟨a, n⟩) hc]
  · have hc' : c.coloured a = false := by simpa using hc
    rw [AliasCfg.norm_of_not_coloured hc']
    unfold EvTree.access
    cases hr : ds.resolve a n with
    | error m => rfl
    | ok l =>
      have hl := Decls.resolve_ok_of_strictSized hs hr
      subst hl
      exact aliasAt_of_not_coloured hc' node'

/-- The adapters' load shape. -/
theorem alias_access_load {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGood c ds a n) (k : LoadKind) (x : Bool) (ret : Val → EvTree σ) :
    alias c ds (EvTree.access ds a n fun l => .load k x l ret) =
      EvTree.access ds (c.norm a) n fun l => .load k x l fun v => alias c ds (ret v) :=
  alias_access_node hs hg _ _ fun _ => rfl

/-- The adapters' store shape. -/
theorem alias_access_store {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGood c ds a n) (k : StoreKind) (x : Bool) (v : Val) (ret : Bool → EvTree σ) :
    alias c ds (EvTree.access ds a n fun l => .store k x l v ret) =
      EvTree.access ds (c.norm a) n fun l => .store k x l v fun b => alias c ds (ret b) :=
  alias_access_node hs hg _ _ fun _ => rfl

/-- The adapters' RMW shape. -/
theorem alias_access_rmw {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGood c ds a n) (k : RmwKind) (nr : Bool) (op : Val → Option Val)
    (ret : Val → EvTree σ) :
    alias c ds (EvTree.access ds a n fun l => .rmw k nr l op ret) =
      EvTree.access ds (c.norm a) n fun l => .rmw k nr l op fun v => alias c ds (ret v) :=
  alias_access_node hs hg _ _ fun _ => rfl

/-- "Normalise before resolve" for a whole tree: `reresolve` through `accessN`. -/
def reresolveN {σ : Type} (c : AliasCfg) (ds : Decls) : EvTree σ → EvTree σ
  | .done s => .done s
  | .fault m => .fault m
  | .choose n k => .choose n fun i => reresolveN c ds (k i)
  | .load k x l ret => accessN c ds l.addr l.bytes fun l' => .load k x l' fun v => reresolveN c ds (ret v)
  | .store k x l v ret => accessN c ds l.addr l.bytes fun l' => .store k x l' v fun b => reresolveN c ds (ret b)
  | .rmw k nr l op ret => accessN c ds l.addr l.bytes fun l' => .rmw k nr l' op fun v => reresolveN c ds (ret v)
  | .fence k ret => .fence k fun u => reresolveN c ds (ret u)
  | .devRead k p e vs ret => .devRead k p e vs fun v => reresolveN c ds (ret v)
  | .devWrite k p e v ret => .devWrite k p e v fun u => reresolveN c ds (ret u)

/-- Every access of the tree is `AliasGood`. -/
def AllGood {σ : Type} (c : AliasCfg) (ds : Decls) : EvTree σ → Prop
  | .done _ => True
  | .fault _ => True
  | .choose _ k => ∀ i, AllGood c ds (k i)
  | .load _ _ l ret => AliasGood c ds l.addr l.bytes ∧ ∀ v, AllGood c ds (ret v)
  | .store _ _ l _ ret => AliasGood c ds l.addr l.bytes ∧ ∀ b, AllGood c ds (ret b)
  | .rmw _ _ l _ ret => AliasGood c ds l.addr l.bytes ∧ ∀ v, AllGood c ds (ret v)
  | .fence _ ret => ∀ u, AllGood c ds (ret u)
  | .devRead _ _ _ _ ret => ∀ v, AllGood c ds (ret v)
  | .devWrite _ _ _ _ ret => ∀ u, AllGood c ds (ret u)

/-- **Whole trees**: under strict sized declarations, aliasing a re-resolved tree is the
re-resolution through `accessN`, if every access is `AliasGood`. -/
theorem alias_reresolve {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) :
    ∀ t : EvTree σ, AllGood c ds t → alias c ds (t.reresolve ds) = reresolveN c ds t
  | .done _, _ => rfl
  | .fault _, _ => rfl
  | .choose _ k, h => by
    simp only [reresolve, reresolveN, alias]; congr 1; funext i; exact alias_reresolve hs (k i) (h i)
  | .load k x l ret, h => by
    simp only [reresolve, reresolveN]
    rw [alias_access_node hs h.1 _ (fun l' => .load k x l' fun v => alias c ds (reresolve ds (ret v)))
      (fun _ => rfl)]
    congr 1; funext l'; congr 1; funext v; exact alias_reresolve hs (ret v) (h.2 v)
  | .store k x l w ret, h => by
    simp only [reresolve, reresolveN]
    rw [alias_access_node hs h.1 _ (fun l' => .store k x l' w fun b => alias c ds (reresolve ds (ret b)))
      (fun _ => rfl)]
    congr 1; funext l'; congr 1; funext b; exact alias_reresolve hs (ret b) (h.2 b)
  | .rmw k nr l op ret, h => by
    simp only [reresolve, reresolveN]
    rw [alias_access_node hs h.1 _ (fun l' => .rmw k nr l' op fun v => alias c ds (reresolve ds (ret v)))
      (fun _ => rfl)]
    congr 1; funext l'; congr 1; funext v; exact alias_reresolve hs (ret v) (h.2 v)
  | .fence _ ret, h => by
    simp only [reresolve, reresolveN, alias]; congr 1; funext u; exact alias_reresolve hs (ret u) (h u)
  | .devRead _ _ _ _ ret, h => by
    simp only [reresolve, reresolveN, alias]; congr 1; funext v; exact alias_reresolve hs (ret v) (h v)
  | .devWrite _ _ _ _ ret, h => by
    simp only [reresolve, reresolveN, alias]; congr 1; funext u; exact alias_reresolve hs (ret u) (h u)

theorem strictSized_empty : ({} : Decls).StrictSized := ⟨rfl, fun _ h => nomatch h⟩

/-- With no declarations every tree is `AllGood`. -/
theorem allGood_empty {σ : Type} (c : AliasCfg) : ∀ t : EvTree σ, AllGood c {} t
  | .done _ => trivial
  | .fault _ => trivial
  | .choose _ k => fun i => allGood_empty c (k i)
  | .load _ _ _ ret => ⟨fun _ => rfl, fun v => allGood_empty c (ret v)⟩
  | .store _ _ _ _ ret => ⟨fun _ => rfl, fun b => allGood_empty c (ret b)⟩
  | .rmw _ _ _ _ ret => ⟨fun _ => rfl, fun v => allGood_empty c (ret v)⟩
  | .fence _ ret => fun u => allGood_empty c (ret u)
  | .devRead _ _ _ _ ret => fun v => allGood_empty c (ret v)
  | .devWrite _ _ _ _ ret => fun u => allGood_empty c (ret u)

end EvTree

namespace EvTree

/-- A coloured footprint resolves raw to itself and normalises outside `noAlias`. -/
def AliasGoodG (c : AliasCfg) (ds : Decls) (a : BitVec 64) (n : Nat) : Prop :=
  c.coloured a = true → ds.resolve a n = .ok ⟨a, n⟩ ∧ c.hitsNoAlias (c.norm a) n = false

/-- **Node by node, guarded**: as `alias_access_node`, for `aliasG`. -/
theorem aliasG_access_node {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGoodG c ds a n) (node node' : Loc → EvTree σ)
    (hnode : ∀ l, aliasG c ds (node l) = aliasAtG c ds l node') :
    aliasG c ds (EvTree.access ds a n node) = accessN c ds a n node' := by
  rw [aliasG_access]
  simp only [hnode]
  unfold accessN
  by_cases hc : c.coloured a = true
  · obtain ⟨hr, hn⟩ := hg hc
    have h1 : EvTree.access ds a n (fun l => aliasAtG c ds l node') = aliasAtG c ds ⟨a, n⟩ node' := by
      unfold EvTree.access; rw [hr]
    rw [h1, aliasAtG_of_coloured (l := ⟨a, n⟩) hc hn]
  · have hc' : c.coloured a = false := by simpa using hc
    rw [AliasCfg.norm_of_not_coloured hc']
    unfold EvTree.access
    cases hr : ds.resolve a n with
    | error m => rfl
    | ok l =>
      have hl := Decls.resolve_ok_of_strictSized hs hr
      subst hl
      exact aliasAtG_of_not_coloured hc' node'

theorem aliasG_access_load {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGoodG c ds a n) (k : LoadKind) (x : Bool) (ret : Val → EvTree σ) :
    aliasG c ds (EvTree.access ds a n fun l => .load k x l ret) =
      EvTree.access ds (c.norm a) n fun l => .load k x l fun v => aliasG c ds (ret v) :=
  aliasG_access_node hs hg _ _ fun _ => rfl

theorem aliasG_access_store {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGoodG c ds a n) (k : StoreKind) (x : Bool) (v : Val) (ret : Bool → EvTree σ) :
    aliasG c ds (EvTree.access ds a n fun l => .store k x l v ret) =
      EvTree.access ds (c.norm a) n fun l => .store k x l v fun b => aliasG c ds (ret b) :=
  aliasG_access_node hs hg _ _ fun _ => rfl

theorem aliasG_access_rmw {σ : Type} {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) {a : BitVec 64}
    {n : Nat} (hg : AliasGoodG c ds a n) (k : RmwKind) (nr : Bool) (op : Val → Option Val)
    (ret : Val → EvTree σ) :
    aliasG c ds (EvTree.access ds a n fun l => .rmw k nr l op ret) =
      EvTree.access ds (c.norm a) n fun l => .rmw k nr l op fun v => aliasG c ds (ret v) :=
  aliasG_access_node hs hg _ _ fun _ => rfl

/-- Whole trees, guarded, with no `noAlias` range. -/
theorem aliasG_reresolve {σ : Type} {c : AliasCfg} {ds : Decls} (hnil : c.noAlias = []) (hs : ds.StrictSized)
    (t : EvTree σ) (h : AllGood c ds t) : aliasG c ds (t.reresolve ds) = reresolveN c ds t := by
  rw [aliasG_nil hnil]; exact alias_reresolve hs t h

end EvTree

end Kraken.Promising
