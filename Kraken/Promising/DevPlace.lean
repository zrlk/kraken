/-
Where device arrivals live: a plain load never returns a device arrival, and no
store writes or fulfils one.

`DevSep inW m` says that a predicate `inW` on locations (for an adapter, "lies in
some device window") separates the memory: every tagged message is at a location
in `inW`, and every untagged message and every initialised location is outside it.
A tree is `DevPlaced inW` when its loads, stores and RMWs are at locations outside
`inW` and its device reads and writes at locations inside it.

- `readSuccs_untagged`: under `DevSep`, a load of a location outside `inW` reads
  the initial value or an untagged message.
- `runTree_devSep`: a run of a `DevPlaced` tree keeps `DevSep` (stores append only
  untagged messages, device accesses only tagged ones).
- `writeSuccs_fulfil_dev` (`RelFulfilsLive.lean`): a store never fulfils a tagged
  message, whatever the placement.
-/
import Kraken.Promising.InvLink

namespace Kraken.Promising

/-- `inW` separates the memory: tagged messages are inside it, untagged messages
and initialised locations outside. -/
structure DevSep (inW : Loc → Prop) (m : Memory) : Prop where
  tagged : ∀ w ∈ m.msgs.toList, w.dev.isSome → inW w.loc
  untagged : ∀ w ∈ m.msgs.toList, w.dev = none → ¬ inW w.loc
  init : ∀ p ∈ m.init, ¬ inW p.1

/-- A tree's CPU accesses are outside `inW` and its device accesses inside. -/
def EvTree.DevPlaced {σ : Type} (inW : Loc → Prop) : EvTree σ → Prop
  | .done _ => True
  | .fault _ => True
  | .choose _ k => ∀ i, (k i).DevPlaced inW
  | .load _ _ l ret => ¬ inW l ∧ ∀ v, (ret v).DevPlaced inW
  | .store _ _ l _ ret => ¬ inW l ∧ ∀ b, (ret b).DevPlaced inW
  | .rmw _ _ l _ ret => ¬ inW l ∧ ∀ v, (ret v).DevPlaced inW
  | .fence _ ret => ∀ u, (ret u).DevPlaced inW
  | .devRead _ _ l _ ret => inW l ∧ ∀ v, (ret v).DevPlaced inW
  | .devWrite _ _ l _ ret => inW l ∧ ∀ u, (ret u).DevPlaced inW

namespace DevSep

variable {inW : Loc → Prop}

theorem get? {m : Memory} (_h : DevSep inW m) {t : Time} {w : Msg} (hw : m.get? t = some w) :
    w ∈ m.msgs.toList := by
  unfold Memory.get? at hw
  split at hw
  · cases hw
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hw)

/-- A message at a location outside `inW` is untagged. -/
theorem untagged_of_out {m : Memory} (h : DevSep inW m) {t : Time} {w : Msg} (hw : m.get? t = some w)
    (hl : ¬ inW w.loc) : w.dev = none := by
  cases hd : w.dev with
  | none => rfl
  | some _ => exact absurd (h.tagged w (h.get? hw) (by simp [hd])) hl

/-- Appending a message on the right side of `inW` keeps `DevSep`. -/
theorem append {m : Memory} (h : DevSep inW m) {w : Msg} (ht : w.dev.isSome → inW w.loc)
    (hu : w.dev = none → ¬ inW w.loc) : DevSep inW (m.append w).1 := by
  have hm : (m.append w).1.msgs.toList = m.msgs.toList ++ [w] := by simp [Memory.append]
  refine ⟨fun w' hw' => ?_, fun w' hw' => ?_, h.init⟩ <;> rw [hm] at hw' <;>
    rcases List.mem_append.mp hw' with hw' | hw'
  · exact h.tagged w' hw'
  · rw [List.mem_singleton.mp hw']; exact ht
  · exact h.untagged w' hw'
  · rw [List.mem_singleton.mp hw']; exact hu

end DevSep

section Rules

variable (A : Arch) (tid : Nat) (iv : InstrViews)

/-- **A load of a location outside `inW` never returns a device arrival**: it
reads the initial value (timestamp 0) or an untagged message. -/
theorem readSuccs_untagged {inW : Loc → Prop} {c : Ctx} {k : LoadKind} {xcl : Bool} {l : Loc}
    {noRet : Bool} {x : Time × Val × Ctx} (hx : x ∈ readSuccs A iv c k xcl l noRet)
    (hs : DevSep inW c.mem) (hl : ¬ inW l) :
    x.1 = 0 ∨ ∃ w, c.mem.get? x.1 = some w ∧ w.loc = l ∧ w.val = x.2.1 ∧ w.dev = none := by
  obtain ⟨hr, -⟩ := readSuccs_read A iv hx
  unfold Memory.read? at hr
  split at hr
  · exact .inl ‹_›
  · right
    split at hr
    · next w hw =>
      split at hr
      · next he =>
        have hwl : w.loc = l := beq_iff_eq.mp he
        exact ⟨w, hw, hwl, Option.some.inj hr, hs.untagged_of_out hw (hwl ▸ hl)⟩
      · cases hr
    · cases hr

private theorem ite_none_right'' {α : Type} {p : Prop} [Decidable p] {y : Option α} {x : α}
    (h : (if p then y else none) = some x) : y = some x := by
  by_cases hp : p
  · rwa [ite_eq_left hp] at h
  · rw [ite_eq_right hp] at h; cases h

/-- A store appends only an untagged message, at its own location. -/
theorem writeSuccs_devSep {inW : Loc → Prop} {xr : View} {c c' : Ctx} {k : StoreKind} {xcl : Bool} {l : Loc}
    {v : Val} {tr : Option Time} {extra : View} (h : c' ∈ writeSuccs A tid iv c k xcl l v tr extra xr)
    (hs : DevSep inW c.mem) (hl : ¬ inW l) : DevSep inW c'.mem := by
  unfold writeSuccs at h
  rw [List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨t, -, ht⟩ | h
  · split at ht
    · have h := ite_none_right'' ht
      simp only [Option.some.injEq] at h
      subst h
      exact hs
    · cases ht
  · simp only [List.mem_ite_nil_right, List.mem_singleton] at h
    obtain ⟨-, rfl⟩ := h
    exact hs.append (w := { loc := l, val := v, tid }) (by simp) (fun _ => hl)

/-- A device access appends only its tagged arrival, at its register. -/
theorem devSuccs_devSep {inW : Loc → Prop} {c : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} {c' : Ctx} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals)
    (hs : DevSep inW c.mem) (hl : inW dl) : DevSep inW c'.mem := by
  rcases devSuccs_mem A tid iv h with h0 | h0
  · exact h0 ▸ hs
  · rw [h0]
    exact hs.append (w := devMsg tid (op.prof A) pr dl v) (fun _ => hl) (by simp [devMsg])

private theorem fenceOpt_mem' (c : Ctx) (b : Bool) (k : FenceKind) :
    (if b then fenceStep c k else c).mem = c.mem := by
  cases b
  · rfl
  · exact fenceStep_mem c k

/-- **A run of a `DevPlaced` tree keeps `DevSep`.** -/
theorem runTree_devSep {σ : Type} {inW : Loc → Prop} (tree : EvTree σ) :
    ∀ (c : Ctx) (s : σ) (c' : Ctx), .ok (s, c') ∈ runTree A tid iv c tree → tree.DevPlaced inW →
      DevSep inW c.mem → DevSep inW c'.mem := by
  induction tree with
  | done s0 =>
    intro c s c' h _ hs
    simp only [runTree, List.mem_singleton, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hs
  | fault msg => intro c s c' h; simp [runTree] at h
  | choose n k ih =>
    intro c s c' h hP hs
    simp only [runTree, List.mem_flatMap] at h
    obtain ⟨i, _, hi⟩ := h
    exact ih i c s c' hi (hP i) hs
  | load k xcl l ret ih =>
    intro c s c' h hP hs
    simp only [runTree, List.mem_flatMap] at h
    obtain ⟨⟨t, v, c0⟩, h0, h⟩ := h
    obtain ⟨-, hm0⟩ := readSuccs_read A iv h0
    exact ih v c0 s c' h (hP.2 v) (hm0 ▸ hs)
  | store k xcl l v ret ih =>
    intro c s c' h hP hs
    simp only [runTree, List.mem_append] at h
    rcases h with h | h
    · rw [List.mem_ite_nil_left, List.mem_flatMap] at h
      obtain ⟨-, c0, hc0, h⟩ := h
      exact ih true c0 s c' h (hP.2 true) (writeSuccs_devSep A tid _ hc0 hs hP.1)
    · rw [List.mem_ite_nil_right] at h
      exact ih false _ s c' h.2 (hP.2 false) hs
  | fence k ret ih =>
    intro c s c' h hP hs
    simp only [runTree] at h
    exact ih () _ s c' h (hP ()) ((fenceStep_mem c k).symm ▸ hs)
  | devRead k pr dl vals ret ih =>
    intro c s c' h hP hs
    simp only [runTree, List.mem_flatMap] at h
    obtain ⟨⟨v, c0⟩, h0, h⟩ := h
    exact ih v c0 s c' h (hP.2 v) (devSuccs_devSep A tid iv h0 hs hP.1)
  | devWrite k pr dl wv ret ih =>
    intro c s c' h hP hs
    simp only [runTree, List.mem_flatMap] at h
    obtain ⟨⟨v, c0⟩, h0, h⟩ := h
    exact ih () c0 s c' h (hP.2 ()) (devSuccs_devSep A tid iv h0 hs hP.1)
  | rmw k noRet l op ret ih =>
    intro c s c' h hP hs
    simp only [runTree] at h
    have h1 := fenceOpt_mem' c A.rmwFence .sy
    generalize (if A.rmwFence then fenceStep c .sy else c) = c1 at h h1
    rw [List.mem_flatMap] at h
    obtain ⟨⟨tr, old, c2⟩, h2, h⟩ := h
    obtain ⟨-, hm2⟩ := readSuccs_read A iv h2
    have hs2 : DevSep inW c2.mem := hm2 ▸ h1 ▸ hs
    simp only at h
    split at h
    · exact ih old _ s c' h (hP.2 old) ((fenceOpt_mem' c2 A.rmwFence .sy).symm ▸ hs2)
    · rw [List.mem_flatMap] at h
      obtain ⟨c3, hc3, h⟩ := h
      have hs3 := writeSuccs_devSep A tid _ hc3 hs2 hP.1
      refine ih old _ s c' h (hP.2 old) ?_
      rw [fenceOpt_mem']
      split <;> exact hs3

end Rules

/-! ## Every reachable configuration -/

section Reach

variable {I : ISA} {inW : Loc → Prop}

/-- Every instruction tree of the ISA is `DevPlaced inW`. -/
def ISA.DevPlacedBy (I : ISA) (inW : Loc → Prop) : Prop :=
  ∀ s tree, I.exec s = some tree → tree.DevPlaced inW

/-- One instruction keeps `DevSep`. -/
theorem stepOne_devSep (hI : I.DevPlacedBy inW) (A : Arch) {t : Thread I} {tid : Nat} {mem : Memory}
    {outs : List (Except String (Outcome I))} (hstep : stepOne A t tid mem = some outs) {o : Outcome I}
    (ho : .ok o ∈ outs) (hs : DevSep inW mem) : DevSep inW o.mem := by
  unfold stepOne at hstep
  cases hex : I.exec t.st with
  | none => rw [hex] at hstep; cases hstep
  | some tree =>
    rw [hex] at hstep
    have hstep' : _ = outs := Option.some.inj hstep
    subst hstep'
    rw [List.mem_flatMap] at ho
    obtain ⟨r, hr, ho⟩ := ho
    cases r with
    | error m => simp at ho
    | ok p =>
      obtain ⟨st, c'⟩ := p
      simp only [List.mem_map, Except.ok.injEq] at ho
      obtain ⟨th, -, rfl⟩ := ho
      exact runTree_devSep A tid _ tree _ st c' hr (hI _ _ hex) hs

/-- A promise-free run of one thread keeps `DevSep`. -/
theorem ThreadNP.devSep (hI : I.DevPlacedBy inW) {A : Arch} {tid : Nat} {p q : Thread I × Memory}
    (h : ThreadNP A tid p q) : DevSep inW p.2 → DevSep inW q.2 := by
  induction h with
  | refl => exact id
  | step hs _ ih =>
    obtain ⟨outs, o, h3, h4, rfl⟩ := hs
    exact fun h0 => ih (stepOne_devSep hI A h3 h4 h0)

/-- **`DevSep` holds at every reachable configuration**, promises included: an
instruction runs a `DevPlaced` tree, and a promised message is one that a
promise-free run of the thread writes, so it lies on its side of `inW`. -/
theorem devSep_reachableK (hI : I.DevPlacedBy inW) {A : Arch} {c0 c : Config I} (h0 : DevSep inW c0.mem)
    (h : Live.Bridge.ReachableK A c0 c) : DevSep inW c.mem := by
  refine h.inv (P := fun c => DevSep inW c.mem) (fun c c' hc hs => ?_) h0
  cases hs with
  | instr _ hstep ho => exact stepOne_devSep hI A hstep ho hc
  | @promise tid t p _ hw =>
    obtain ⟨t1, mem1, outs, o, hnp, hstep, ho, hp⟩ := hw
    have ho' := stepOne_devSep hI A hstep ho (hnp.devSep hI hc)
    obtain ⟨-, hmsgs⟩ := stepOne_ext A hstep ho
    have hw : p.1 ∈ o.mem.msgs.toList := by
      rw [hmsgs]; exact List.mem_append_right _ (List.mem_map_of_mem hp)
    exact hc.append (w := { p.1 with tid }) (fun hd => ho'.tagged p.1 hw hd) (fun hd => ho'.untagged p.1 hw hd)

/-- **A load never returns a device arrival, at any reachable configuration**:
a load of a location outside `inW` reads the initial value or an untagged
message. -/
theorem readSuccs_untagged_reachableK (hI : I.DevPlacedBy inW) {A : Arch} {c0 c : Config I}
    (h0 : DevSep inW c0.mem) (h : Live.Bridge.ReachableK A c0 c) (iv : InstrViews) {cx : Ctx}
    (hm : cx.mem = c.mem) {k : LoadKind} {xcl : Bool} {l : Loc} {noRet : Bool}
    {x : Time × Val × Ctx} (hx : x ∈ readSuccs A iv cx k xcl l noRet) (hl : ¬ inW l) :
    x.1 = 0 ∨ ∃ w, cx.mem.get? x.1 = some w ∧ w.loc = l ∧ w.val = x.2.1 ∧ w.dev = none :=
  readSuccs_untagged A iv hx (hm ▸ devSep_reachableK hI h0 h) hl

end Reach

/-! ## Device windows as `inW` -/

/-- **No window in the first 64 bytes** (`DevWin.WF.noLow`, stated on the windows
alone for the lemmas below that have no `WF` in scope). `devRoute` checks an
access's footprint `[addr, addr + n)` without wrap-around (`Nat`), while an
adapter's pieces of one access (the halves of a pair, the 8-byte pieces of a
vector access) sit at `addr + off` in `BitVec 64`, which wraps. A wrapped piece
lies in `[0, 64)` (the largest footprint is 64 bytes), so with no window there it
stays outside the windows. -/
def DevWin.NoLow (dw : List DevWin) : Prop := ∀ w ∈ dw, 64 ≤ w.base.toNat

theorem DevWin.WF.noLow' {dw : List DevWin} {ds : Decls} {init : List (Loc × Val)}
    (hwf : DevWin.WF dw ds init) : DevWin.NoLow dw := hwf.noLow

/-- The locations that touch a device window. -/
def DevWin.inWin (dw : List DevWin) (l : Loc) : Prop :=
  ∃ w ∈ dw, Decls.overlaps w.base w.len l.addr (max l.bytes 1) = true

/-- Under `DevWin.WF` the initial memory is separated by the windows. -/
theorem DevWin.devSep_init {dw : List DevWin} {ds : Decls} {init : List (Loc × Val)} (hwf : DevWin.WF dw ds init) :
    DevSep (DevWin.inWin dw) { init, msgs := #[] } := by
  refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun p hp ⟨w, hw, ho⟩ => ?_⟩
  have := hwf.initOut p hp w hw
  simp only [Decls.overlaps, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at ho this
  omega

/-- A resolved access is at its own address, of the access's width or unsized. -/
theorem Decls.resolve_ok {ds : Decls} {a : BitVec 64} {n : Nat} {l : Loc} (h : ds.resolve a n = .ok l) :
    l.addr = a ∧ (l.bytes = n ∨ l.bytes = 0) := by
  unfold Decls.resolve at h
  split at h
  · next l₀ hf =>
    have ha : l₀.addr = a := by simpa using List.find?_some hf
    split at h
    · next hb => cases h; exact ⟨ha, .inl (by simpa using hb)⟩
    · split at h
      · next hb0 =>
        split at h
        · cases h; exact ⟨ha, .inr (by simpa using hb0)⟩
        · cases h
      · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; exact ⟨rfl, .inr rfl⟩
        · cases h
      · cases h; exact ⟨rfl, .inl rfl⟩

/-- `[b, b + m)` is outside every window. -/
def DevWin.Out (dw : List DevWin) (b : BitVec 64) (m : Nat) : Prop :=
  ∀ w ∈ dw, Decls.overlaps w.base w.len b (max m 1) = false

/-- Every `m`-byte range at offset `k` (wrapping) inside `[a, a + n)` is outside
every window. -/
def DevWin.OutWithin (dw : List DevWin) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ (b : BitVec 64) (k m : Nat), b.toNat = (a.toNat + k) % 2 ^ 64 → k + m ≤ n → 1 ≤ m → DevWin.Out dw b m

namespace DevWin

variable {dw : List DevWin}

/-- What `devRoute` returns. -/
theorem devRoute_cases {addr : BitVec 64} {n : Nat} :
    (devRoute dw addr n = .ok none → DevWin.Out dw addr n) ∧
    (∀ w, devRoute dw addr n = .ok (some w) → w ∈ dw ∧ w.contains addr n = true) := by
  unfold devRoute
  split
  · next hf =>
    refine ⟨fun _ w hw => ?_, fun _ h => by cases h⟩
    simpa using List.find?_eq_none.mp hf w hw
  · next w hf =>
    refine ⟨fun h => ?_, fun w' h => ?_⟩
    · split at h <;> cases h
    · split at h
      · cases h; exact ⟨List.mem_of_find?_eq_some hf, ‹_›⟩
      · cases h

/-- A routed access outside every window is `OutWithin` (no wrap below 64 bytes). -/
theorem OutWithin.of_out (hlow : NoLow dw) {a : BitVec 64} {n : Nat} (hn : n ≤ 64) (ho : Out dw a n) :
    OutWithin dw a n := by
  intro b k m hb hkm hm w hw
  have h1 := ho w hw
  have h2 := hlow w hw
  have h3 := a.isLt
  have h4 := b.isLt
  simp only [Decls.overlaps, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.reducePow] at h1 h3 h4 hb ⊢
  omega

/-- The rest of `OutWithin` after `j` bytes. -/
theorem OutWithin.shift {a a' : BitVec 64} {n j : Nat} (h : OutWithin dw a n) (ha : a'.toNat = (a.toNat + j) % 2 ^ 64) :
    OutWithin dw a' (n - j) := by
  intro b k m hb hkm hm
  by_cases hj : j ≤ n
  · refine h b (j + k) m ?_ (by omega) hm
    rw [hb, ha]; simp only [Nat.reducePow] at *; omega
  · omega

theorem OutWithin.out {a : BitVec 64} {n m : Nat} (h : OutWithin dw a n) (hm : m ≤ n) (h1 : 1 ≤ m) : Out dw a m :=
  h a 0 m (by have := a.isLt; simp only [Nat.reducePow] at *; omega) (by omega) h1

/-- A location resolved from an access outside every window is not in a window. -/
theorem not_inWin {a : BitVec 64} {n : Nat} {l : Loc} (ho : Out dw a n) (h : l.addr = a ∧ (l.bytes = n ∨ l.bytes = 0)) :
    ¬ inWin dw l := by
  rintro ⟨w, hw, hl⟩
  have := ho w hw
  obtain ⟨ha, hb⟩ := h
  subst ha
  simp only [Decls.overlaps, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hl this
  rcases hb with hb | hb <;> rw [hb] at hl <;> omega

/-- A register of a window is in a window. -/
theorem inWin_of_contains {w : DevWin} (hw : w ∈ dw) {a : BitVec 64} {n : Nat} (hc : w.contains a n = true)
    (hn : 1 ≤ n) : inWin dw { addr := a, bytes := n } := by
  refine ⟨w, hw, ?_⟩
  simp only [DevWin.contains, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [Decls.overlaps, Bool.and_eq_true, decide_eq_true_eq]
  omega

end DevWin

/-- An access resolved outside every window is placed if its continuation is. -/
theorem EvTree.access_devPlaced {σ : Type} {dw : List DevWin} {ds : Decls} {a : BitVec 64} {n : Nat}
    {k : Loc → EvTree σ} (ho : DevWin.Out dw a n) (hk : ∀ l, ¬ DevWin.inWin dw l → (k l).DevPlaced (DevWin.inWin dw)) :
    (EvTree.access ds a n k).DevPlaced (DevWin.inWin dw) := by
  unfold EvTree.access
  split
  · next l hl => exact hk l (DevWin.not_inWin ho (Decls.resolve_ok hl))
  · trivial

/-- An alignment-checked access resolved outside every window is placed if its
continuation is (the unaligned branch is a fault). -/
theorem EvTree.accessChecked_devPlaced {σ : Type} {dw : List DevWin} {ok : Bool} {rule : String} {ds : Decls}
    {a : BitVec 64} {n : Nat} {k : Loc → EvTree σ} (ho : DevWin.Out dw a n)
    (hk : ∀ l, ¬ DevWin.inWin dw l → (k l).DevPlaced (DevWin.inWin dw)) :
    (EvTree.accessChecked ok rule ds a n k).DevPlaced (DevWin.inWin dw) := by
  unfold EvTree.accessChecked
  split
  · exact EvTree.access_devPlaced ho hk
  · trivial

/-- A routed access is placed if its normal tree is (outside every window) and
its device tree is (for a window containing it). -/
theorem EvTree.devAccess_devPlaced {σ : Type} {dw : List DevWin} {a : BitVec 64} {n : Nat} {normal : EvTree σ}
    {dev : DevWin → EvTree σ} (hn : DevWin.Out dw a n → normal.DevPlaced (DevWin.inWin dw))
    (hd : ∀ w ∈ dw, w.contains a n = true → (dev w).DevPlaced (DevWin.inWin dw)) :
    (EvTree.devAccess dw a n normal dev).DevPlaced (DevWin.inWin dw) := by
  unfold EvTree.devAccess
  split
  · next h => exact hn (DevWin.devRoute_cases.1 h)
  · next w h => exact (fun ⟨hw, hc⟩ => hd w hw hc) (DevWin.devRoute_cases.2 w h)
  · trivial

namespace DevWin

variable {dw : List DevWin}

/-- The low `m` bytes of an access outside every window. -/
theorem Out.le (hlow : NoLow dw) {a : BitVec 64} {n m : Nat} (hn : n ≤ 64) (ho : Out dw a n) (hm : m ≤ n)
    (h1 : 1 ≤ m) : Out dw a m :=
  (OutWithin.of_out hlow hn ho).out hm h1

/-- The `m` bytes at offset `j` (wrapping) of an access outside every window. -/
theorem Out.at (hlow : NoLow dw) {a : BitVec 64} {n j m : Nat} (hn : n ≤ 64) (ho : Out dw a n)
    (hjm : j + m ≤ n) (h1 : 1 ≤ m) : Out dw (a + BitVec.ofNat 64 j) m :=
  OutWithin.of_out hlow hn ho _ j m (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega)
    hjm h1

end DevWin

namespace EvTree

variable {σ : Type} {inW : Loc → Prop}

theorem DevPlaced.map {τ : Type} (f : σ → τ) : ∀ {t : EvTree σ}, t.DevPlaced inW → (t.map f).DevPlaced inW
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => DevPlaced.map f (h i)
  | .load _ _ _ _, h => ⟨h.1, fun v => DevPlaced.map f (h.2 v)⟩
  | .store _ _ _ _ _, h => ⟨h.1, fun b => DevPlaced.map f (h.2 b)⟩
  | .rmw _ _ _ _ _, h => ⟨h.1, fun v => DevPlaced.map f (h.2 v)⟩
  | .fence _ _, h => fun u => DevPlaced.map f (h u)
  | .devRead _ _ _ _ _, h => ⟨h.1, fun v => DevPlaced.map f (h.2 v)⟩
  | .devWrite _ _ _ _ _, h => ⟨h.1, fun u => DevPlaced.map f (h.2 u)⟩

theorem load_placed {k : LoadKind} {x : Bool} {l : Loc} {ret : Val → EvTree σ} (hl : ¬ inW l)
    (h : ∀ v, (ret v).DevPlaced inW) : (EvTree.load k x l ret).DevPlaced inW := ⟨hl, h⟩

theorem store_placed {k : StoreKind} {x : Bool} {l : Loc} {v : Val} {ret : Bool → EvTree σ} (hl : ¬ inW l)
    (h : ∀ b, (ret b).DevPlaced inW) : (EvTree.store k x l v ret).DevPlaced inW := ⟨hl, h⟩

theorem rmw_placed {k : RmwKind} {nr : Bool} {l : Loc} {op : Val → Option Val} {ret : Val → EvTree σ}
    (hl : ¬ inW l) (h : ∀ v, (ret v).DevPlaced inW) : (EvTree.rmw k nr l op ret).DevPlaced inW := ⟨hl, h⟩

theorem fence_placed {k : FenceKind} {ret : Unit → EvTree σ} (h : ∀ u, (ret u).DevPlaced inW) :
    (EvTree.fence k ret).DevPlaced inW := h

theorem choose_placed {n : Nat} {k : Fin n → EvTree σ} (h : ∀ i, (k i).DevPlaced inW) :
    (EvTree.choose n k).DevPlaced inW := h

theorem fault_placed {m : String} : (EvTree.fault m : EvTree σ).DevPlaced inW := trivial

/-- A device read of a window's register is placed. -/
theorem devRead_placed {dw : List DevWin} {w : DevWin} (hw : w ∈ dw) {k : LoadKind} {a : BitVec 64} {n : Nat}
    (hc : w.contains a n = true) (hn : 1 ≤ n) {vals : List Val} {ret : Val → EvTree σ}
    (h : ∀ v, (ret v).DevPlaced (DevWin.inWin dw)) :
    (EvTree.devRead k w.periph { addr := a, bytes := n } vals ret).DevPlaced (DevWin.inWin dw) :=
  ⟨DevWin.inWin_of_contains hw hc hn, h⟩

/-- A device write to a window's register is placed. -/
theorem devWrite_placed {dw : List DevWin} {w : DevWin} (hw : w ∈ dw) {k : StoreKind} {a : BitVec 64} {n : Nat}
    (hc : w.contains a n = true) (hn : 1 ≤ n) {v : Val} {ret : Unit → EvTree σ}
    (h : ∀ u, (ret u).DevPlaced (DevWin.inWin dw)) :
    (EvTree.devWrite k w.periph { addr := a, bytes := n } v ret).DevPlaced (DevWin.inWin dw) :=
  ⟨DevWin.inWin_of_contains hw hc hn, h⟩

end EvTree

/-- **`DevSep` at every reachable configuration of a machine whose trees are
placed by the windows**, from an initial configuration under `DevWin.WF`. -/
theorem DevWin.devSep_reachableK {I : ISA} {dw : List DevWin} {ds : Decls} {init : List (Loc × Val)}
    (hI : I.DevPlacedBy (DevWin.inWin dw)) (hwf : DevWin.WF dw ds init) {A : Arch} {states : List I.State}
    {c : Config I} (h : Live.Bridge.ReachableK A (Config.init states init) c) : DevSep (DevWin.inWin dw) c.mem :=
  Kraken.Promising.devSep_reachableK hI (DevWin.devSep_init hwf) h

end Kraken.Promising
