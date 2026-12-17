/-
**Address aliases as a transformation of event trees.**

The GC's colour bits (a periodic top-level page table on x86-64, top byte ignore on AArch64)
make the aliases of a lower-half address one physical location. Nothing existing changes: an
ISA's instruction tree is built exactly as today (`ISA.exec`), and `EvTree.aliasG` rewrites
it afterwards; the aliased ISA is `ISA.aliasedG`. Design note: `Kraken/Promising/ALIAS.md`.

- `AliasCfg`: the colour mask, the bit `lowerBit` that marks the upper half (never
  normalised, so never coloured), and `noAlias`, ranges `[base, base + len)` that a coloured
  access may not reach (empty in the placement where private memory and devices lie in the
  upper half).
- `AliasCfg.coloured`, `AliasCfg.norm`: `effMask` excludes bits 0-11, so normalising keeps
  the page offset.
- `EvTree.aliasG cfg ds`: at every `load`/`store`/`rmw` node whose address is coloured, a
  fault if the normalised footprint meets `noAlias`, else the access re-resolved at the
  normalised address against `ds` (`EvTree.access`); every other node unchanged.
  `EvTree.alias` is the same with no `noAlias` test (`aliasG_nil`).
- `ISA.aliasedG`: the ISA whose instruction tree is the old one, aliased. Every exact-tree
  lemma `I.exec s = some t` lifts by one rewrite (`ISA.aliasedG_exec_of`).

**Placement conditions**, both vacuous at mask 0: (W1) `AliasCfg.WinUpper`, every device
window in the upper half; (W2) `AliasCfg.PrivUpper`, a thread's private memory in the upper
half. Upper-half addresses are never coloured (`not_coloured_of_upper`) and a normal form is
never upper-half (`norm_not_upper`), so under W1 a coloured address is in no window
(`not_contains_of_coloured`) and under W2 it is not private (`loadBytes_none_of_coloured`).

**Offset rule** (`norm_add`): `norm (a + d) = norm a + d` when the colour bits and the half
bit are at or above bit `P` (`PeriodAbove`; x86-64 `P = 44`, AArch64 TBI `P = 55`) and the
access does not cross a multiple of `2^P`.

Facts about `aliasG`: `aliasG_of_mask_zero` (mask 0 is the identity, also
`ISA.aliasedG_of_mask_zero`), `map_aliasG`, `aliasG_nil`, `aliasG_load_of_not_coloured` and
twins, `aliasAtG_fault`, `aliasG_store_load_same`, `normal_aliasG` (every event of an aliased
tree is at an uncoloured address), `NoDev.aliasG`, `RmwLive.aliasG`,
`NoDeadChoice.aliasG`.
-/
import Kraken.Promising.Basic
import Kraken.Mem

namespace Kraken.Promising

/-- Address aliasing: the colour bits `mask` (bits 0-11 never count), the bit `lowerBit` that
marks the upper half (47 on x86-64, 55 on AArch64), which is never normalised, and the ranges
`noAlias` (`[base, base + len)`) that a coloured access must not reach. The default is no
aliasing. -/
structure AliasCfg where
  mask : BitVec 64 := 0#64
  lowerBit : Nat := 47
  noAlias : List (BitVec 64 × Nat) := []
  deriving Repr, BEq, Inhabited

namespace AliasCfg

/-- The mask without bits 0-11: normalising keeps the 4 KiB page offset. -/
def effMask (c : AliasCfg) : BitVec 64 := c.mask &&& ~~~4095#64

/-- `a` is a coloured lower-half address: some colour bit is set. -/
def coloured (c : AliasCfg) (a : BitVec 64) : Bool :=
  c.mask != 0#64 && !a.getLsbD c.lowerBit && (a &&& c.effMask) != 0#64

/-- The address `a` translates as. -/
def norm (c : AliasCfg) (a : BitVec 64) : BitVec 64 :=
  if c.coloured a then a &&& ~~~c.effMask else a

/-- The footprint `[a, a + n)` meets a `noAlias` range. -/
def hitsNoAlias (c : AliasCfg) (a : BitVec 64) (n : Nat) : Bool :=
  c.noAlias.any fun r => Decls.overlaps r.1 r.2 a n

theorem hitsNoAlias_nil {c : AliasCfg} (h : c.noAlias = []) (a : BitVec 64) (n : Nat) :
    c.hitsNoAlias a n = false := by
  simp [hitsNoAlias, h]

theorem coloured_of_mask_zero {c : AliasCfg} (h : c.mask = 0#64) (a : BitVec 64) :
    c.coloured a = false := by
  simp [coloured, h]

theorem norm_of_not_coloured {c : AliasCfg} {a : BitVec 64} (h : c.coloured a = false) :
    c.norm a = a := by
  simp [norm, h]

@[simp] theorem norm_of_mask_zero {c : AliasCfg} (h : c.mask = 0#64) (a : BitVec 64) : c.norm a = a :=
  norm_of_not_coloured (coloured_of_mask_zero h a)

/-- A normal address is not coloured. -/
theorem coloured_norm (c : AliasCfg) (a : BitVec 64) : c.coloured (c.norm a) = false := by
  unfold norm
  split
  · have h0 : (a &&& ~~~c.effMask) &&& c.effMask = 0#64 := by ext i; simp
    simp [coloured, h0]
  · next h => simpa using h

theorem norm_norm (c : AliasCfg) (a : BitVec 64) : c.norm (c.norm a) = c.norm a :=
  norm_of_not_coloured (coloured_norm c a)

/-- An upper-half address is never coloured. -/
theorem not_coloured_of_upper {c : AliasCfg} {a : BitVec 64} (h : a.getLsbD c.lowerBit = true) :
    c.coloured a = false := by
  simp [coloured, h]

/-- An upper-half address is its own normal form. -/
theorem norm_of_upper {c : AliasCfg} {a : BitVec 64} (h : a.getLsbD c.lowerBit = true) : c.norm a = a :=
  norm_of_not_coloured (not_coloured_of_upper h)

/-- A coloured address is in the lower half. -/
theorem lower_of_coloured {c : AliasCfg} {a : BitVec 64} (h : c.coloured a = true) :
    a.getLsbD c.lowerBit = false := by
  cases hb : a.getLsbD c.lowerBit
  · rfl
  · rw [not_coloured_of_upper hb] at h; cases h

/-- **The normal form of a coloured address is in the lower half** (normalising never moves an
address into the upper half). -/
theorem norm_not_upper {c : AliasCfg} {a : BitVec 64} (h : c.coloured a = true) :
    (c.norm a).getLsbD c.lowerBit = false := by
  simp [norm, h, lower_of_coloured h]

/-! ### The offset rule -/

/-- The colour bits and the half bit all lie at or above bit `P` (x86-64 colours in bits
44-46, `lowerBit` 47: `P = 44`; AArch64 TBI, colours in the top byte, `lowerBit` 55: `P = 55`). -/
def PeriodAbove (c : AliasCfg) (P : Nat) : Prop := (∀ i, i < P → c.mask.getLsbD i = false) ∧ P ≤ c.lowerBit

private theorem toNat_add_of_low {P : Nat} (hP : P ≤ 64) {a d : BitVec 64}
    (hd : a.toNat % 2 ^ P + d.toNat < 2 ^ P) :
    (a + d).toNat = a.toNat + d.toNat ∧ (a.toNat + d.toNat) / 2 ^ P = a.toNat / 2 ^ P := by
  have hpos : 0 < 2 ^ P := Nat.two_pow_pos P
  have hdm := Nat.div_add_mod a.toNat (2 ^ P)
  have ha := a.isLt
  have hK : 2 ^ 64 = 2 ^ P * 2 ^ (64 - P) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : a.toNat / 2 ^ P < 2 ^ (64 - P) := Nat.div_lt_of_lt_mul (by rw [← hK]; exact ha)
  have hsum : a.toNat + d.toNat < 2 ^ 64 := by
    have h1 : 2 ^ P * (a.toNat / 2 ^ P + 1) ≤ 2 ^ P * 2 ^ (64 - P) := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hsum
  · have h2 : a.toNat + d.toNat = (a.toNat % 2 ^ P + d.toNat) + 2 ^ P * (a.toNat / 2 ^ P) := by omega
    rw [h2, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hd, Nat.zero_add]

private theorem and_not_eq_sub (x e : BitVec 64) : x &&& ~~~e = x - (x &&& e) := by
  have h0 : (x &&& ~~~e) &&& (x &&& e) = 0#64 := by ext i; simp; intros; assumption
  have h1 : (x &&& ~~~e) + (x &&& e) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0]
    ext i; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases x[i] <;> cases e[i] <;> rfl
  calc x &&& ~~~e = ((x &&& ~~~e) + (x &&& e)) - (x &&& e) := (BitVec.add_sub_cancel _ _).symm
    _ = x - (x &&& e) := by rw [h1]

/-- **The offset rule**: an access that does not cross a multiple of `2^P` normalises at its
base. -/
theorem norm_add {c : AliasCfg} {P : Nat} (hP : c.PeriodAbove P) (hP64 : P ≤ 64) {a d : BitVec 64}
    (hd : a.toNat % 2 ^ P + d.toNat < 2 ^ P) : c.norm (a + d) = c.norm a + d := by
  obtain ⟨hadd, hdiv⟩ := toNat_add_of_low hP64 hd
  have hhi : ∀ i, P ≤ i → (a + d).getLsbD i = a.getLsbD i := by
    intro i hi
    have e1 : (a + d).toNat.testBit i = ((a + d).toNat / 2 ^ P).testBit (i - P) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    have e2 : a.toNat.testBit i = (a.toNat / 2 ^ P).testBit (i - P) := by
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, e1, e2, hadd, hdiv]
  have heff : ∀ i, i < P → c.effMask.getLsbD i = false := by
    intro i hi; simp [effMask, hP.1 i hi]
  have hand : (a + d) &&& c.effMask = a &&& c.effMask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and]
    by_cases hi : i < P
    · simp [heff i hi]
    · rw [hhi i (by omega)]
  have hcol : c.coloured (a + d) = c.coloured a := by
    simp only [coloured, hand, hhi _ hP.2]
  unfold norm
  rw [hcol]
  split
  · rw [and_not_eq_sub, and_not_eq_sub, hand, BitVec.sub_add_comm]
  · rfl

end AliasCfg

/-! ## Placement conditions -/

/-- (W1) Every byte of every device window lies in the upper half. -/
def AliasCfg.WinUpper (c : AliasCfg) (dw : List DevWin) : Prop :=
  ∀ w ∈ dw, ∀ a : BitVec 64, w.contains a 1 = true → a.getLsbD c.lowerBit = true

/-- (W2) Every byte of the private memory `dmem` lies in the upper half. -/
def AliasCfg.PrivUpper (c : AliasCfg) (dmem : Mem 64) : Prop :=
  ∀ a : BitVec 64, dmem[a]?.isSome = true → a.getLsbD c.lowerBit = true

theorem AliasCfg.winUpper_of_mask_zero {c : AliasCfg} (h : c.mask = 0#64) (dw : List DevWin) :
    ∀ w ∈ dw, ∀ a : BitVec 64, w.contains a 1 = true → c.coloured a = false :=
  fun _ _ a _ => coloured_of_mask_zero h a

/-- **Under W1 a coloured access is in no window** (its first byte is not). -/
theorem AliasCfg.not_contains_of_coloured {c : AliasCfg} {dw : List DevWin} (hw : c.WinUpper dw)
    {a : BitVec 64} (h : c.coloured a = true) {n : Nat} (hn : 0 < n) : ∀ w ∈ dw, w.contains a n = false := by
  intro w hw' 
  cases hc : w.contains a n
  · rfl
  · have h1 : w.contains a 1 = true := by
      simp only [DevWin.contains, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢; omega
    have := hw w hw' a h1
    rw [lower_of_coloured h] at this; cases this

/-- **Under W2 a coloured access is not private**: the adapters' raw lookup misses. -/
theorem AliasCfg.loadBytes_none_of_coloured {c : AliasCfg} {dmem : Mem 64} (hp : c.PrivUpper dmem)
    {a : BitVec 64} (h : c.coloured a = true) {n : Nat} (hn : 0 < n) : Mem.loadBytes dmem a n = none := by
  have hg : dmem[a]? = none := by
    cases hx : dmem[a]?
    · rfl
    · have := hp a (by rw [hx]; rfl)
      rw [lower_of_coloured h] at this; cases this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Mem.loadBytes, List.range_succ_eq_map, List.allSome, hg]

namespace EvTree

/-- The aliased form of an access at the (already resolved) location `l`, continuing with `k`:
uncoloured, `k l`; coloured, the access re-resolved at the normalised address. -/
def aliasAt {σ : Type} (c : AliasCfg) (ds : Decls) (l : Loc) (k : Loc → EvTree σ) : EvTree σ :=
  if c.coloured l.addr then .access ds (c.norm l.addr) l.bytes k else k l

/-- **The aliased tree**: every load, store and RMW through `aliasAt`; the rest unchanged. -/
def alias {σ : Type} (c : AliasCfg) (ds : Decls) : EvTree σ → EvTree σ
  | .done s => .done s
  | .fault m => .fault m
  | .choose n k => .choose n fun i => alias c ds (k i)
  | .load k x l ret => aliasAt c ds l fun l' => .load k x l' fun v => alias c ds (ret v)
  | .store k x l v ret => aliasAt c ds l fun l' => .store k x l' v fun b => alias c ds (ret b)
  | .rmw k nr l op ret => aliasAt c ds l fun l' => .rmw k nr l' op fun v => alias c ds (ret v)
  | .fence k ret => .fence k fun u => alias c ds (ret u)
  | .devRead k p l vs ret => .devRead k p l vs fun v => alias c ds (ret v)
  | .devWrite k p l v ret => .devWrite k p l v fun u => alias c ds (ret u)

theorem aliasAt_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : Loc → EvTree σ) : aliasAt c ds l k = k l := by
  simp [aliasAt, h]

theorem aliasAt_of_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = true) (k : Loc → EvTree σ) :
    aliasAt c ds l k = .access ds (c.norm l.addr) l.bytes k := by
  simp [aliasAt, h]

/-- With no declarations an access is at its normalised address. -/
theorem aliasAt_empty {σ : Type} (c : AliasCfg) (l : Loc) (k : Loc → EvTree σ) :
    aliasAt c {} l k = k ⟨c.norm l.addr, l.bytes⟩ := by
  unfold aliasAt
  split
  · rfl
  · next hc => rw [AliasCfg.norm_of_not_coloured (by simpa using hc)]

/-- **Mask 0 is the identity.** -/
theorem alias_of_mask_zero {σ : Type} {c : AliasCfg} (h : c.mask = 0#64) (ds : Decls) :
    ∀ t : EvTree σ, alias c ds t = t
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [alias]; congr 1; funext i; exact alias_of_mask_zero h ds (k i)
  | .load _ _ l ret => by
    simp only [alias, aliasAt_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact alias_of_mask_zero h ds (ret v)
  | .store _ _ l _ ret => by
    simp only [alias, aliasAt_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact alias_of_mask_zero h ds (ret v)
  | .rmw _ _ l _ ret => by
    simp only [alias, aliasAt_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact alias_of_mask_zero h ds (ret v)
  | .fence _ ret => by
    simp only [alias]; congr 1; funext u; exact alias_of_mask_zero h ds (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [alias]; congr 1; funext v; exact alias_of_mask_zero h ds (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [alias]; congr 1; funext u; exact alias_of_mask_zero h ds (ret u)

theorem map_access_alias {σ τ : Type} (f : σ → τ) (ds : Decls) (a : BitVec 64) (n : Nat)
    (k : Loc → EvTree σ) : (EvTree.access ds a n k).map f = EvTree.access ds a n fun l => (k l).map f := by
  unfold EvTree.access; split <;> rfl

theorem map_aliasAt {σ τ : Type} (f : σ → τ) (c : AliasCfg) (ds : Decls) (l : Loc) (k : Loc → EvTree σ) :
    (aliasAt c ds l k).map f = aliasAt c ds l fun l' => (k l').map f := by
  unfold aliasAt
  split
  · exact map_access_alias f ds _ _ k
  · rfl

/-- **`alias` commutes with `map`.** -/
theorem map_alias {σ τ : Type} (f : σ → τ) (c : AliasCfg) (ds : Decls) :
    ∀ t : EvTree σ, (alias c ds t).map f = alias c ds (t.map f)
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [alias, map]; congr 1; funext i; exact map_alias f c ds (k i)
  | .load _ _ _ ret => by
    simp only [alias, map, map_aliasAt]; congr 1; funext l; congr 1; funext v
    exact map_alias f c ds (ret v)
  | .store _ _ _ _ ret => by
    simp only [alias, map, map_aliasAt]; congr 1; funext l; congr 1; funext v
    exact map_alias f c ds (ret v)
  | .rmw _ _ _ _ ret => by
    simp only [alias, map, map_aliasAt]; congr 1; funext l; congr 1; funext v
    exact map_alias f c ds (ret v)
  | .fence _ ret => by
    simp only [alias, map]; congr 1; funext u; exact map_alias f c ds (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [alias, map]; congr 1; funext v; exact map_alias f c ds (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [alias, map]; congr 1; funext u; exact map_alias f c ds (ret u)

/-- `alias` passes through an access node of the original tree. -/
theorem alias_access {σ : Type} (c : AliasCfg) (ds ds' : Decls) (a : BitVec 64) (n : Nat) (k : Loc → EvTree σ) :
    alias c ds (EvTree.access ds' a n k) = EvTree.access ds' a n fun l => alias c ds (k l) := by
  unfold EvTree.access; split <;> rfl

/-! ### An access at an uncoloured address is unchanged -/

theorem alias_load_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : LoadKind) (x : Bool) (ret : Val → EvTree σ) :
    alias c ds (.load k x l ret) = .load k x l fun v => alias c ds (ret v) := by
  simp only [alias, aliasAt_of_not_coloured h]

theorem alias_store_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : StoreKind) (x : Bool) (v : Val) (ret : Bool → EvTree σ) :
    alias c ds (.store k x l v ret) = .store k x l v fun b => alias c ds (ret b) := by
  simp only [alias, aliasAt_of_not_coloured h]

theorem alias_rmw_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : RmwKind) (nr : Bool) (op : Val → Option Val) (ret : Val → EvTree σ) :
    alias c ds (.rmw k nr l op ret) = .rmw k nr l op fun v => alias c ds (ret v) := by
  simp only [alias, aliasAt_of_not_coloured h]

/-- **A coloured store, then an uncoloured load of the same word, are one location** (the
normal address `b`), whenever `ds` resolves `b` to its own footprint. -/
theorem alias_store_load_same {σ : Type} {c : AliasCfg} {ds : Decls} {a b : BitVec 64} {n : Nat}
    (hca : c.coloured a = true) (hab : c.norm a = b) (hres : ds.resolve b n = .ok ⟨b, n⟩)
    (ks : StoreKind) (kl : LoadKind) (xs xl : Bool) (v : Val) (ret : Val → EvTree σ) :
    alias c ds (.store ks xs ⟨a, n⟩ v fun _ => .load kl xl ⟨b, n⟩ ret) =
      .store ks xs ⟨b, n⟩ v fun _ => .load kl xl ⟨b, n⟩ fun w => alias c ds (ret w) := by
  subst hab
  have hb : c.coloured (c.norm a) = false := AliasCfg.coloured_norm c a
  simp only [alias, aliasAt_of_coloured (l := ⟨a, n⟩) hca, EvTree.access, hres,
    aliasAt_of_not_coloured (l := ⟨c.norm a, n⟩) hb]

/-- Every location normalised: `EvTree.access {}` at the normalised address
(`k ⟨norm a, n⟩`) on every node. -/
def normLocs {σ : Type} (c : AliasCfg) : EvTree σ → EvTree σ
  | .done s => .done s
  | .fault m => .fault m
  | .choose n k => .choose n fun i => normLocs c (k i)
  | .load k x l ret => .load k x ⟨c.norm l.addr, l.bytes⟩ fun v => normLocs c (ret v)
  | .store k x l v ret => .store k x ⟨c.norm l.addr, l.bytes⟩ v fun b => normLocs c (ret b)
  | .rmw k nr l op ret => .rmw k nr ⟨c.norm l.addr, l.bytes⟩ op fun v => normLocs c (ret v)
  | .fence k ret => .fence k fun u => normLocs c (ret u)
  | .devRead k p l vs ret => .devRead k p l vs fun v => normLocs c (ret v)
  | .devWrite k p l v ret => .devWrite k p l v fun u => normLocs c (ret u)

/-- **No declarations: every location normalised.** -/
theorem alias_empty {σ : Type} (c : AliasCfg) : ∀ t : EvTree σ, alias c {} t = normLocs c t
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [alias, normLocs]; congr 1; funext i; exact alias_empty c (k i)
  | .load _ _ l ret => by
    simp only [alias, normLocs, aliasAt_empty]; congr 1; funext v; exact alias_empty c (ret v)
  | .store _ _ l _ ret => by
    simp only [alias, normLocs, aliasAt_empty]; congr 1; funext v; exact alias_empty c (ret v)
  | .rmw _ _ l _ ret => by
    simp only [alias, normLocs, aliasAt_empty]; congr 1; funext v; exact alias_empty c (ret v)
  | .fence _ ret => by
    simp only [alias, normLocs]; congr 1; funext u; exact alias_empty c (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [alias, normLocs]; congr 1; funext v; exact alias_empty c (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [alias, normLocs]; congr 1; funext u; exact alias_empty c (ret u)

end EvTree

/-! ## The aliased ISA -/

/-- The ISA whose instruction tree is `I`'s, aliased without `noAlias` test (`EvTree.alias`),
against the thread's declarations `dsOf s`. -/
def ISA.aliased (I : ISA) (c : AliasCfg) (dsOf : I.State → Decls) : ISA :=
  { I with exec := fun s => (I.exec s).map (EvTree.alias c (dsOf s)) }

theorem ISA.aliased_exec (I : ISA) (c : AliasCfg) (dsOf : I.State → Decls) (s : I.State) :
    (I.aliased c dsOf).exec s = (I.exec s).map (EvTree.alias c (dsOf s)) := rfl

/-- **Lifting an exact-tree lemma**: one rewrite. -/
theorem ISA.aliased_exec_of {I : ISA} {c : AliasCfg} {dsOf : I.State → Decls} {s : I.State}
    {t : EvTree I.State} (h : I.exec s = some t) :
    (I.aliased c dsOf).exec s = some (EvTree.alias c (dsOf s) t) := by
  rw [ISA.aliased_exec, h]; rfl

/-- Mask 0: the aliased ISA is the ISA. -/
theorem ISA.aliased_of_mask_zero (I : ISA) {c : AliasCfg} (h : c.mask = 0#64) (dsOf : I.State → Decls) :
    I.aliased c dsOf = I := by
  have : (fun s => (I.exec s).map (EvTree.alias c (dsOf s))) = I.exec := by
    funext s; cases I.exec s <;> simp [EvTree.alias_of_mask_zero h]
  simp only [ISA.aliased, this]

/-! ## The guarded transformation -/

/-- A resolved access is at the address resolved. -/
theorem Decls.addr_of_resolve_ok {ds : Decls} {a : BitVec 64} {n : Nat} {l : Loc} (h : ds.resolve a n = .ok l) :
    l.addr = a := by
  unfold Decls.resolve at h
  split at h
  · next l₀ hf =>
    have ha : l₀.addr = a := by simpa using List.find?_some hf
    split at h
    · cases h; exact ha
    · split at h
      · split at h
        · cases h; exact ha
        · cases h
      · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h; rfl

namespace EvTree

/-- The fault of a coloured access into a `noAlias` range. -/
def aliasFaultMsg : String := "a coloured address reaches a non-aliased region"

/-- The guarded form of an access at the (already resolved) location `l`, continuing with `k`:
uncoloured, `k l`; coloured, a fault if the normalised footprint meets `noAlias`, else the
access re-resolved at the normalised address. -/
def aliasAtG {σ : Type} (c : AliasCfg) (ds : Decls) (l : Loc) (k : Loc → EvTree σ) : EvTree σ :=
  if c.coloured l.addr then
    if c.hitsNoAlias (c.norm l.addr) l.bytes then .fault aliasFaultMsg
    else .access ds (c.norm l.addr) l.bytes k
  else k l

/-- **The aliased tree**: every load, store and RMW through `aliasAtG`; the rest unchanged. -/
def aliasG {σ : Type} (c : AliasCfg) (ds : Decls) : EvTree σ → EvTree σ
  | .done s => .done s
  | .fault m => .fault m
  | .choose n k => .choose n fun i => aliasG c ds (k i)
  | .load k x l ret => aliasAtG c ds l fun l' => .load k x l' fun v => aliasG c ds (ret v)
  | .store k x l v ret => aliasAtG c ds l fun l' => .store k x l' v fun b => aliasG c ds (ret b)
  | .rmw k nr l op ret => aliasAtG c ds l fun l' => .rmw k nr l' op fun v => aliasG c ds (ret v)
  | .fence k ret => .fence k fun u => aliasG c ds (ret u)
  | .devRead k p l vs ret => .devRead k p l vs fun v => aliasG c ds (ret v)
  | .devWrite k p l v ret => .devWrite k p l v fun u => aliasG c ds (ret u)

theorem aliasAtG_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : Loc → EvTree σ) : aliasAtG c ds l k = k l := by
  simp [aliasAtG, h]

theorem aliasAtG_of_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = true) (hn : c.hitsNoAlias (c.norm l.addr) l.bytes = false)
    (k : Loc → EvTree σ) : aliasAtG c ds l k = .access ds (c.norm l.addr) l.bytes k := by
  simp [aliasAtG, h, hn]

/-- **A coloured access into a `noAlias` range faults.** -/
theorem aliasAtG_fault {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = true) (hn : c.hitsNoAlias (c.norm l.addr) l.bytes = true)
    (k : Loc → EvTree σ) : aliasAtG c ds l k = .fault aliasFaultMsg := by
  simp [aliasAtG, h, hn]

theorem aliasAtG_nil {σ : Type} {c : AliasCfg} (h : c.noAlias = []) (ds : Decls) (l : Loc)
    (k : Loc → EvTree σ) : aliasAtG c ds l k = aliasAt c ds l k := by
  simp [aliasAtG, aliasAt, AliasCfg.hitsNoAlias_nil h]

/-- **With no `noAlias` range the guarded form is `alias`.** -/
theorem aliasG_nil {σ : Type} {c : AliasCfg} (h : c.noAlias = []) (ds : Decls) :
    ∀ t : EvTree σ, aliasG c ds t = alias c ds t
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [aliasG, alias]; congr 1; funext i; exact aliasG_nil h ds (k i)
  | .load _ _ _ ret => by
    simp only [aliasG, alias, aliasAtG_nil h]; congr 1; funext l; congr 1; funext v; exact aliasG_nil h ds (ret v)
  | .store _ _ _ _ ret => by
    simp only [aliasG, alias, aliasAtG_nil h]; congr 1; funext l; congr 1; funext v; exact aliasG_nil h ds (ret v)
  | .rmw _ _ _ _ ret => by
    simp only [aliasG, alias, aliasAtG_nil h]; congr 1; funext l; congr 1; funext v; exact aliasG_nil h ds (ret v)
  | .fence _ ret => by
    simp only [aliasG, alias]; congr 1; funext u; exact aliasG_nil h ds (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [aliasG, alias]; congr 1; funext v; exact aliasG_nil h ds (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [aliasG, alias]; congr 1; funext u; exact aliasG_nil h ds (ret u)

/-- **Mask 0 is the identity.** -/
theorem aliasG_of_mask_zero {σ : Type} {c : AliasCfg} (h : c.mask = 0#64) (ds : Decls) :
    ∀ t : EvTree σ, aliasG c ds t = t
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [aliasG]; congr 1; funext i; exact aliasG_of_mask_zero h ds (k i)
  | .load _ _ l ret => by
    simp only [aliasG, aliasAtG_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact aliasG_of_mask_zero h ds (ret v)
  | .store _ _ l _ ret => by
    simp only [aliasG, aliasAtG_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact aliasG_of_mask_zero h ds (ret v)
  | .rmw _ _ l _ ret => by
    simp only [aliasG, aliasAtG_of_not_coloured (AliasCfg.coloured_of_mask_zero h l.addr)]
    congr 1; funext v; exact aliasG_of_mask_zero h ds (ret v)
  | .fence _ ret => by
    simp only [aliasG]; congr 1; funext u; exact aliasG_of_mask_zero h ds (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [aliasG]; congr 1; funext v; exact aliasG_of_mask_zero h ds (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [aliasG]; congr 1; funext u; exact aliasG_of_mask_zero h ds (ret u)

theorem map_aliasAtG {σ τ : Type} (f : σ → τ) (c : AliasCfg) (ds : Decls) (l : Loc) (k : Loc → EvTree σ) :
    (aliasAtG c ds l k).map f = aliasAtG c ds l fun l' => (k l').map f := by
  unfold aliasAtG
  split
  · split
    · rfl
    · exact map_access_alias f ds _ _ k
  · rfl

/-- **`aliasG` commutes with `map`.** -/
theorem map_aliasG {σ τ : Type} (f : σ → τ) (c : AliasCfg) (ds : Decls) :
    ∀ t : EvTree σ, (aliasG c ds t).map f = aliasG c ds (t.map f)
  | .done _ => rfl
  | .fault _ => rfl
  | .choose _ k => by
    simp only [aliasG, map]; congr 1; funext i; exact map_aliasG f c ds (k i)
  | .load _ _ _ ret => by
    simp only [aliasG, map, map_aliasAtG]; congr 1; funext l; congr 1; funext v
    exact map_aliasG f c ds (ret v)
  | .store _ _ _ _ ret => by
    simp only [aliasG, map, map_aliasAtG]; congr 1; funext l; congr 1; funext v
    exact map_aliasG f c ds (ret v)
  | .rmw _ _ _ _ ret => by
    simp only [aliasG, map, map_aliasAtG]; congr 1; funext l; congr 1; funext v
    exact map_aliasG f c ds (ret v)
  | .fence _ ret => by
    simp only [aliasG, map]; congr 1; funext u; exact map_aliasG f c ds (ret u)
  | .devRead _ _ _ _ ret => by
    simp only [aliasG, map]; congr 1; funext v; exact map_aliasG f c ds (ret v)
  | .devWrite _ _ _ _ ret => by
    simp only [aliasG, map]; congr 1; funext u; exact map_aliasG f c ds (ret u)

/-- `aliasG` passes through an access node of the original tree. -/
theorem aliasG_access {σ : Type} (c : AliasCfg) (ds ds' : Decls) (a : BitVec 64) (n : Nat) (k : Loc → EvTree σ) :
    aliasG c ds (EvTree.access ds' a n k) = EvTree.access ds' a n fun l => aliasG c ds (k l) := by
  unfold EvTree.access; split <;> rfl

theorem aliasG_load_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : LoadKind) (x : Bool) (ret : Val → EvTree σ) :
    aliasG c ds (.load k x l ret) = .load k x l fun v => aliasG c ds (ret v) := by
  simp only [aliasG, aliasAtG_of_not_coloured h]

theorem aliasG_store_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : StoreKind) (x : Bool) (v : Val) (ret : Bool → EvTree σ) :
    aliasG c ds (.store k x l v ret) = .store k x l v fun b => aliasG c ds (ret b) := by
  simp only [aliasG, aliasAtG_of_not_coloured h]

theorem aliasG_rmw_of_not_coloured {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc}
    (h : c.coloured l.addr = false) (k : RmwKind) (nr : Bool) (op : Val → Option Val) (ret : Val → EvTree σ) :
    aliasG c ds (.rmw k nr l op ret) = .rmw k nr l op fun v => aliasG c ds (ret v) := by
  simp only [aliasG, aliasAtG_of_not_coloured h]

/-- **A coloured store, then an uncoloured load of the same word, are one location** (the
normal address `b`), when `b` is outside `noAlias` and `ds` resolves it to its own footprint. -/
theorem aliasG_store_load_same {σ : Type} {c : AliasCfg} {ds : Decls} {a b : BitVec 64} {n : Nat}
    (hca : c.coloured a = true) (hab : c.norm a = b) (hn : c.hitsNoAlias b n = false)
    (hres : ds.resolve b n = .ok ⟨b, n⟩) (ks : StoreKind) (kl : LoadKind) (xs xl : Bool) (v : Val)
    (ret : Val → EvTree σ) :
    aliasG c ds (.store ks xs ⟨a, n⟩ v fun _ => .load kl xl ⟨b, n⟩ ret) =
      .store ks xs ⟨b, n⟩ v fun _ => .load kl xl ⟨b, n⟩ fun w => aliasG c ds (ret w) := by
  subst hab
  have hb : c.coloured (c.norm a) = false := AliasCfg.coloured_norm c a
  simp only [aliasG, aliasAtG_of_coloured (l := ⟨a, n⟩) hca hn, EvTree.access, hres,
    aliasAtG_of_not_coloured (l := ⟨c.norm a, n⟩) hb]

/-! ### Every event of an aliased tree is at an uncoloured address -/

/-- Every load, store and RMW of the tree is at an uncoloured address. -/
def Normal {σ : Type} (c : AliasCfg) : EvTree σ → Prop
  | .done _ => True
  | .fault _ => True
  | .choose _ k => ∀ i, Normal c (k i)
  | .load _ _ l ret => c.coloured l.addr = false ∧ ∀ v, Normal c (ret v)
  | .store _ _ l _ ret => c.coloured l.addr = false ∧ ∀ b, Normal c (ret b)
  | .rmw _ _ l _ ret => c.coloured l.addr = false ∧ ∀ v, Normal c (ret v)
  | .fence _ ret => ∀ u, Normal c (ret u)
  | .devRead _ _ _ _ ret => ∀ v, Normal c (ret v)
  | .devWrite _ _ _ _ ret => ∀ u, Normal c (ret u)

theorem Normal.aliasAtG {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc} {k : Loc → EvTree σ}
    (h : ∀ l', c.coloured l'.addr = false → (k l').Normal c) : (aliasAtG c ds l k).Normal c := by
  unfold EvTree.aliasAtG
  split
  · split
    · trivial
    · unfold EvTree.access
      split
      · next l' hr =>
        apply h
        rw [Decls.addr_of_resolve_ok hr]
        exact AliasCfg.coloured_norm c l.addr
      · trivial
  · next hc => exact h l (by simpa using hc)

/-- **Every event of an aliased tree is at an uncoloured address.** -/
theorem normal_aliasG {σ : Type} (c : AliasCfg) (ds : Decls) : ∀ t : EvTree σ, (aliasG c ds t).Normal c
  | .done _ => trivial
  | .fault _ => trivial
  | .choose _ k => fun i => normal_aliasG c ds (k i)
  | .load _ _ _ ret => Normal.aliasAtG fun _ hl => ⟨hl, fun v => normal_aliasG c ds (ret v)⟩
  | .store _ _ _ _ ret => Normal.aliasAtG fun _ hl => ⟨hl, fun b => normal_aliasG c ds (ret b)⟩
  | .rmw _ _ _ _ ret => Normal.aliasAtG fun _ hl => ⟨hl, fun v => normal_aliasG c ds (ret v)⟩
  | .fence _ ret => fun u => normal_aliasG c ds (ret u)
  | .devRead _ _ _ _ ret => fun v => normal_aliasG c ds (ret v)
  | .devWrite _ _ _ _ ret => fun u => normal_aliasG c ds (ret u)

theorem Normal.map {σ τ : Type} {c : AliasCfg} (f : σ → τ) : ∀ {t : EvTree σ}, t.Normal c → (t.map f).Normal c
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => Normal.map f (h i)
  | .load _ _ _ _, h => ⟨h.1, fun v => Normal.map f (h.2 v)⟩
  | .store _ _ _ _ _, h => ⟨h.1, fun b => Normal.map f (h.2 b)⟩
  | .rmw _ _ _ _ _, h => ⟨h.1, fun v => Normal.map f (h.2 v)⟩
  | .fence _ _, h => fun u => Normal.map f (h u)
  | .devRead _ _ _ _ _, h => fun v => Normal.map f (h v)
  | .devWrite _ _ _ _ _, h => fun u => Normal.map f (h u)

/-! ### Preservation of the predicates Kraken's proofs use -/

theorem NoDev.aliasAtG {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc} {k : Loc → EvTree σ}
    (h : ∀ l', (k l').NoDev) : (aliasAtG c ds l k).NoDev := by
  unfold EvTree.aliasAtG
  split
  · split
    · trivial
    · exact NoDev.access h
  · exact h l

/-- `aliasG` adds no device access. -/
theorem NoDev.aliasG {σ : Type} {c : AliasCfg} {ds : Decls} : ∀ {t : EvTree σ}, t.NoDev → (aliasG c ds t).NoDev
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => NoDev.aliasG (h i)
  | .load _ _ _ _, h => NoDev.aliasAtG fun _ v => NoDev.aliasG (h v)
  | .store _ _ _ _ _, h => NoDev.aliasAtG fun _ b => NoDev.aliasG (h b)
  | .rmw _ _ _ _ _, h => NoDev.aliasAtG fun _ v => NoDev.aliasG (h v)
  | .fence _ _, h => fun u => NoDev.aliasG (h u)
  | .devRead .., h => h.elim
  | .devWrite .., h => h.elim

/-- No dead choice: every `choose` has a branch. (x86-64's adapter builds no other kind; the
AArch64 `CASP` tree has dead branches.) -/
def NoDeadChoice {σ : Type} : EvTree σ → Prop
  | .done _ => True
  | .fault _ => True
  | .choose n k => n ≠ 0 ∧ ∀ i, NoDeadChoice (k i)
  | .load _ _ _ ret => ∀ v, NoDeadChoice (ret v)
  | .store _ _ _ _ ret => ∀ b, NoDeadChoice (ret b)
  | .rmw _ _ _ _ ret => ∀ v, NoDeadChoice (ret v)
  | .fence _ ret => ∀ u, NoDeadChoice (ret u)
  | .devRead _ _ _ _ ret => ∀ v, NoDeadChoice (ret v)
  | .devWrite _ _ _ _ ret => ∀ u, NoDeadChoice (ret u)

theorem NoDeadChoice.access {σ : Type} {ds : Decls} {a : BitVec 64} {n : Nat} {k : Loc → EvTree σ}
    (h : ∀ l, (k l).NoDeadChoice) : (EvTree.access ds a n k).NoDeadChoice := by
  unfold EvTree.access; split
  · exact h _
  · trivial

theorem NoDeadChoice.accessChecked {σ : Type} {ok : Bool} {rule : String} {ds : Decls} {a : BitVec 64} {n : Nat}
    {k : Loc → EvTree σ} (h : ∀ l, (k l).NoDeadChoice) : (EvTree.accessChecked ok rule ds a n k).NoDeadChoice := by
  unfold EvTree.accessChecked; split
  · exact NoDeadChoice.access h
  · trivial

theorem NoDeadChoice.aliasAtG {σ : Type} {c : AliasCfg} {ds : Decls} {l : Loc} {k : Loc → EvTree σ}
    (h : ∀ l', (k l').NoDeadChoice) : (aliasAtG c ds l k).NoDeadChoice := by
  unfold EvTree.aliasAtG
  split
  · split
    · trivial
    · exact NoDeadChoice.access h
  · exact h l

theorem NoDeadChoice.aliasG {σ : Type} {c : AliasCfg} {ds : Decls} :
    ∀ {t : EvTree σ}, t.NoDeadChoice → (aliasG c ds t).NoDeadChoice
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => ⟨h.1, fun i => NoDeadChoice.aliasG (h.2 i)⟩
  | .load _ _ _ _, h => NoDeadChoice.aliasAtG fun _ v => NoDeadChoice.aliasG (h v)
  | .store _ _ _ _ _, h => NoDeadChoice.aliasAtG fun _ b => NoDeadChoice.aliasG (h b)
  | .rmw _ _ _ _ _, h => NoDeadChoice.aliasAtG fun _ v => NoDeadChoice.aliasG (h v)
  | .fence _ _, h => fun u => NoDeadChoice.aliasG (h u)
  | .devRead _ _ _ _ _, h => fun v => NoDeadChoice.aliasG (h v)
  | .devWrite _ _ _ _ _, h => fun u => NoDeadChoice.aliasG (h u)

theorem NoDeadChoice.map {σ τ : Type} (f : σ → τ) : ∀ {t : EvTree σ}, t.NoDeadChoice → (t.map f).NoDeadChoice
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => ⟨h.1, fun i => NoDeadChoice.map f (h.2 i)⟩
  | .load _ _ _ _, h => fun v => NoDeadChoice.map f (h v)
  | .store _ _ _ _ _, h => fun b => NoDeadChoice.map f (h b)
  | .rmw _ _ _ _ _, h => fun v => NoDeadChoice.map f (h v)
  | .fence _ _, h => fun u => NoDeadChoice.map f (h u)
  | .devRead _ _ _ _ _, h => fun v => NoDeadChoice.map f (h v)
  | .devWrite _ _ _ _ _, h => fun u => NoDeadChoice.map f (h u)

end EvTree

/-- **The aliased ISA**: `I`'s instruction tree, aliased (`EvTree.aliasG`) against the
thread's declarations `dsOf s`. -/
def ISA.aliasedG (I : ISA) (c : AliasCfg) (dsOf : I.State → Decls) : ISA :=
  { I with exec := fun s => (I.exec s).map (EvTree.aliasG c (dsOf s)) }

theorem ISA.aliasedG_exec (I : ISA) (c : AliasCfg) (dsOf : I.State → Decls) (s : I.State) :
    (I.aliasedG c dsOf).exec s = (I.exec s).map (EvTree.aliasG c (dsOf s)) := rfl

/-- **Lifting an exact-tree lemma**: one rewrite. -/
theorem ISA.aliasedG_exec_of {I : ISA} {c : AliasCfg} {dsOf : I.State → Decls} {s : I.State}
    {t : EvTree I.State} (h : I.exec s = some t) :
    (I.aliasedG c dsOf).exec s = some (EvTree.aliasG c (dsOf s) t) := by
  rw [ISA.aliasedG_exec, h]; rfl

/-- The converse: every tree of the aliased ISA is an aliased tree of `I`. -/
theorem ISA.aliasedG_exec_inv {I : ISA} {c : AliasCfg} {dsOf : I.State → Decls} {s : I.State}
    {t : EvTree I.State} (h : (I.aliasedG c dsOf).exec s = some t) :
    ∃ t₀, I.exec s = some t₀ ∧ t = EvTree.aliasG c (dsOf s) t₀ := by
  rw [ISA.aliasedG_exec] at h
  cases h0 : I.exec s with
  | none => rw [h0] at h; cases h
  | some t₀ => rw [h0] at h; exact ⟨t₀, rfl, (Option.some.inj h).symm⟩

/-- Mask 0: the aliased ISA is the ISA. -/
theorem ISA.aliasedG_of_mask_zero (I : ISA) {c : AliasCfg} (h : c.mask = 0#64) (dsOf : I.State → Decls) :
    I.aliasedG c dsOf = I := by
  have : (fun s => (I.exec s).map (EvTree.aliasG c (dsOf s))) = I.exec := by
    funext s; cases I.exec s <;> simp [EvTree.aliasG_of_mask_zero h]
  simp only [ISA.aliasedG, this]

/-- **Every instruction tree of the aliased ISA is at uncoloured addresses.** -/
theorem ISA.aliasedG_normal {I : ISA} {c : AliasCfg} {dsOf : I.State → Decls} {s : I.State}
    {t : EvTree I.State} (h : (I.aliasedG c dsOf).exec s = some t) : t.Normal c := by
  obtain ⟨t₀, -, rfl⟩ := ISA.aliasedG_exec_inv h
  exact EvTree.normal_aliasG c _ t₀

instance ISA.aliasedG_noDev {I : ISA} [hI : ISA.NoDev I] {c : AliasCfg} {dsOf : I.State → Decls} :
    ISA.NoDev (I.aliasedG c dsOf) where
  noDev s t h := by
    obtain ⟨t₀, h0, rfl⟩ := ISA.aliasedG_exec_inv h
    exact EvTree.NoDev.aliasG (hI.noDev s t₀ h0)

end Kraken.Promising
