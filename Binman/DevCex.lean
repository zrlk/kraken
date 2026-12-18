import Binman.DevThm

/-!
# Counterexample: the device-pool sweep without the last-activity stamp

One thread, one CPU, one device buffer at address 1. In epoch 0 (no cycle has run; the collector
is idle, `cp = done`, so the sweep may run) the thread creates the buffer. Creation outside a
marking epoch does not set the mark bit (as for any allocation). The sweep without the stamp
condition sees "unmarked, not lent" and frees the pages, while the thread holds the only
reference in a root slot, and the thread may then access the buffer's cells.

With the stamp (`X.stamp = true`) the sweep is not enabled: the record's stamp is the current
cycle (`stamp_blocks`), and DB2 holds in every reachable state.
-/

namespace Binman.DevCex

open Binman Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }
def X : DCfg C := { dev := fun a => a = 1, lt := fun k => k = 0, alone := fun _ _ _ h => h,
                    stamp := false }

/-- Thread 0 creates buffer 1 into slot 0. -/
def s1 : DSt :=
  { dinit with h := alSt C D dinit.h 0 0 1, dlive := upd dinit.dlive 1 True,
               lent := upd dinit.lent 1 none, last := upd dinit.last 1 (cyc dinit.h.ep),
               dat := upd dinit.dat 1 (fun _ => 0) }

/-- The sweep (without the stamp) frees its pages. -/
def s2 : DSt := { s1 with dlive := upd s1.dlive 1 False }

theorem ctx0 (s : DSt) (hs : s.h.parked = init.parked) (hc : s.h.cpu = init.cpu)
    (hseen : s.h.seen = init.seen) (hcs : s.h.cseen = init.cseen) (hpc : s.h.pc = init.pc) :
    s.h.ctxOK C 0 false := by
  simp [St.ctxOK, St.runs, hs, hc, hseen, hcs, hpc, init, C]

theorem step1 : DStep C D X dinit {} s1 :=
  DStep.dnew dinit 0 0 1 (ctx0 dinit rfl rfl rfl rfl rfl) (by simp [dinit, init])
    (by simp [St.avail, dinit, init]) rfl (fun h => h) (fun u => by simp [C]; omega)

theorem step2 : DStep C D X s1 {} s2 :=
  DStep.dsw s1 1 (Or.inr (Or.inr (Or.inr rfl))) rfl (by simp [s1, upd])
    (by simp [s1, alSt, isMark, dinit, init]) (by simp [s1, upd])
    (fun h => by simp [X] at h)

theorem slot0 : s2.h.slot 0 0 = .ptr 1 0 1 := by
  simp [s2, s1, alSt, upd, dinit, init]

/-- **The sweep without the stamp frees a buffer a thread holds**: a reachable state in which
buffer 1 is reachable from a root slot and its pages are free, and a step in which the thread
then accesses its cells. -/
theorem freed_held :
    DReach C D X s2 ∧ Rch C s2.h 1 ∧ ¬ s2.dlive 1 ∧
      ∃ s3, DStep C D X s2 { mu := fun y => y = 1 } s3 := by
  refine ⟨DReach.step (DReach.step DReach.init step1) step2, ?_, by simp [s2, upd], ?_⟩
  · have := RchG.slot (C := C) (cl' := s2.h.cl) (pc' := s2.h.pc) (q' := s2.h.q)
      (bf := s2.h.buf) (fl := s2.h.fld) (rs' := s2.h.rs) 0 0 1 0 1 (by decide) slot0
    simpa [fwdR, s2, s1, alSt, dinit, init] using this
  · exact ⟨_, DStep.dacc s2 0 false 0 0 7 1 0 1
      (ctx0 s2 rfl rfl rfl rfl rfl) (by simp [s2, s1, alSt, upd, dinit, init]) slot0 rfl⟩

/-- With the stamp, the same sweep is not enabled: the record was created in the current cycle. -/
theorem stamp_blocks : ¬ s1.last 1 < cyc s1.h.ep := by
  simp [s1, upd, cyc, alSt, dinit, init]

end

end Binman.DevCex
