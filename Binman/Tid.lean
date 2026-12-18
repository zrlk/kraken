import Binman.Theorems

/-! # Thread identities: a `ThreadId` names one incarnation

Spawn reuses a descriptor only when its thread object is free, and allocates a fresh object
(a new identity) for the new incarnation. -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {s : St}

/-- While any live reference (a root, or a field of a reachable object, e.g. a saved stack)
names a descriptor's thread object, the object is not free: `sp` cannot reuse the descriptor.
In particular an exited thread's descriptor is reused only after every stale `ThreadId` is
gone and choose has freed the object. -/
theorem sp_needs_free (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : Reach C D s) {u : Nat}
    {r : Ref} {e o : Nat} (hr : LRef C s r) (he : r = .ptr (C.tid u) e o) :
    ¬ s.avail C (C.tid u) :=
  fun h => h.1 ((Inv.ofReach hf4 hf5 hR).r.live_of_lref hr he)

/-- Every live reference carries an identity older than the next fresh one. -/
theorem oid_lt_nid (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : Reach C D s) {r : Ref}
    {a e o : Nat} (hr : LRef C s r) (he : r = .ptr a e o) : o < s.nid := by
  have I := (Inv.ofReach hf4 hf5 hR).r
  rw [← I.oidref r hr a e o he]
  exact I.oidlt _ (I.live _ (Rch.ofLRef hr he))

/-- **Fresh incarnation.** A spawn (under the guards of `sp`) into descriptor `u` hands out a `ThreadId` whose identity
differs from that of every reference live before the spawn: no stale `ThreadId` (of an earlier
incarnation, or of anything else) can name the new thread. -/
theorem sp_fresh (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : Reach C D s)
    {t u c j : Nat} {A : Nat → Prop} {arg : Nat → Nat} {r : Ref} {a e o : Nat}
    (ht : s.ctxOK C t false) (hu : s.parked u)
    (hr : LRef C s r) (he : r = .ptr a e o) :
    ∃ e', (spSt (alSt C D s t j (C.tid u)) t u c A arg).slot t j = .ptr (C.tid u) e' s.nid ∧
      o ≠ s.nid := by
  refine ⟨s.cseen (s.cpu t), ?_, Nat.ne_of_lt (oid_lt_nid hf4 hf5 hR hr he)⟩
  have htu : t ≠ u := fun h => ht.1.2.1 (h ▸ hu)
  simp [spSt, alSt, upd, htu]

/-- **A `ThreadId` names the current incarnation.** A `ThreadId` held in a live place reaches
the descriptor's thread object itself (thread objects are never evacuated), which is live and
carries the identity the `ThreadId` was created with; with `sp_fresh`, that identity is the one
handed out by the spawn of the incarnation it was created for. -/
theorem tid_cur (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : Reach C D s) {u : Nat}
    {r : Ref} {e o : Nat} (hr : LRef C s r) (he : r = .ptr (C.tid u) e o) :
    s.fwdA (C.tid u) = C.tid u ∧ s.live (C.tid u) ∧ s.oid (C.tid u) = o := by
  have I := (Inv.ofReach hf4 hf5 hR).r
  have T := TInv.ofReach hf4 hf5 hR
  have hf : s.fwdA (C.tid u) = C.tid u := by
    simp [St.fwdA, fwdR, I.rsun _ (T u)]
  refine ⟨hf, I.live_of_lref hr he, ?_⟩
  have := I.oidref r hr _ e o he
  rwa [hf] at this

end Binman
