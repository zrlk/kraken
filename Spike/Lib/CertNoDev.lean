/-
**The certification semantics builds no device access, so a certified thread
promises no device arrival.**

- `soloExec_noDev`: every tree of `Kernel.soloExec` (the canonical certification
  semantics, `Kernel.certSem`) has no device event, for an ISA with none.
- `certOkC_prom_untagged`: under a certification semantics whose trees have no
  device event, every outstanding promise of a certified thread is an untagged
  message: a device arrival is fulfilled only by a device access
  (`Ctx.DOrd.dev`), so it would stay outstanding along every solo run.
-/
import Scc.Sem.CertStep
import Kraken.Promising.LiveWfProm

namespace Spike.Lib.CertNoDev

open Kraken Kraken.Promising Scc.Sem

theorem leaves_noDev {I : ISA} (ss : List I.State) : (Kernel.leaves ss).NoDev := fun _ => trivial

/-- Every tree of `soloExec` has no device event: its kernel leaves are choices
of `done`s, and everything else is the ISA's own tree. -/
theorem soloExec_noDev {I : ISA} [I.NoDev] (K : Kernel.Abi I) (A : Arch) (μ : Marks) (x : Kernel.KState)
    (tid : Nat) : ∀ s tr, Kernel.soloExec K A μ x tid s = some tr → tr.NoDev := by
  intro s tr h
  unfold Kernel.soloExec at h
  split at h
  · cases h; exact leaves_noDev _
  · split at h
    · split at h <;> first | (cases h; exact leaves_noDev _) | exact ISA.NoDev.noDev s tr h
    · exact ISA.NoDev.noDev s tr h

/-- **Every outstanding promise of a certified thread is untagged**, under a
certification semantics with no device event. -/
theorem certOkC_prom_untagged {I : ISA} {A : Arch} {cs : CertSem I} {tid : Nat}
    (hnd : ∀ s tr, cs.exec s = some tr → tr.NoDev) {t : Thread I} {mem : Memory}
    (hc : CertOkC A cs tid t mem) {ts : Time} {w : Msg} (hts : ts ∈ t.prom) (hw : mem.get? ts = some w) :
    w.dev = none := by
  obtain ⟨t', mem', h, hp⟩ := hc
  suffices ∀ p q, ThreadNPC A cs tid p q → q.1.prom = [] → ∀ ts w, ts ∈ p.1.prom → p.2.get? ts = some w →
      w.dev = none from this _ _ h hp ts w hts hw
  intro p q h
  induction h with
  | refl p => intro hq ts w hts _; rw [hq] at hts; cases hts
  | @step p q r hs _ ih =>
    intro hq ts w hts hw
    obtain ⟨outs, o, hstep, ho, rfl⟩ := hs
    obtain ⟨tree, st, c', hex, hr, hth, hm⟩ := stepOneWith_runOut A hstep ho
    have hd := runTree_dord A tid _ tree _ st c' hr (hnd _ _ hex)
    have hpr := (finishInstr_relKey hth).1
    by_cases hin : ts ∈ o.thread.prom
    · refine ih hq ts w hin ?_
      show o.mem.get? ts = some w
      rw [hm, hd.mem.get? (p.2.last_le_of_get?_eq_some hw)]
      exact hw
    · exact hd.dev ts hts (by rw [← hpr]; exact hin) w hw

end Spike.Lib.CertNoDev
