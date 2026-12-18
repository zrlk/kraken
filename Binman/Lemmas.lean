import Binman.Model

/-! # Projection lemmas for the composite steps -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

section ack
variable (s : St) (c : Nat)
@[simp] theorem ackSt_ep : (ackSt C s c).ep = s.ep := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_cp : (ackSt C s c).cp = s.cp := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_live : (ackSt C s c).live = s.live := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_fld : (ackSt C s c).fld = s.fld := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_oid : (ackSt C s c).oid = s.oid := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_nid : (ackSt C s c).nid = s.nid := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_young : (ackSt C s c).young = s.young := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_mark : (ackSt C s c).mark = s.mark := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_q : (ackSt C s c).q = s.q := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_ccnt : (ackSt C s c).ccnt = s.ccnt := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_ev : (ackSt C s c).ev = s.ev := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_cop : (ackSt C s c).cop = s.cop := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_seen : (ackSt C s c).seen = s.seen := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_parked : (ackSt C s c).parked = s.parked := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_cpu : (ackSt C s c).cpu = s.cpu := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_slot : (ackSt C s c).slot = s.slot := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_deep : (ackSt C s c).deep = s.deep := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_pc : (ackSt C s c).pc = s.pc := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_rstage : (ackSt C s c).rstage = s.rstage := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_r0 : (ackSt C s c).r0 = s.r0 := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_rc0 : (ackSt C s c).rc0 = s.rc0 := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_rack : (ackSt C s c).rack = s.rack := by unfold ackSt; split <;> rfl
@[simp] theorem ackSt_rbuf : (ackSt C s c).rbuf = s.rbuf := by unfold ackSt; split <;> rfl
theorem ackSt_cseen : (ackSt C s c).cseen =
    if s.cseen c < s.ep then upd s.cseen c s.ep else s.cseen := by unfold ackSt; split <;> rfl
end ack

section ck
variable (s : St) (t : Nat) (Dp : Nat → Prop)
@[simp] theorem ckSt_ep : (ckSt C s t Dp).ep = s.ep := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_cp : (ckSt C s t Dp).cp = s.cp := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_live : (ckSt C s t Dp).live = s.live := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_fld : (ckSt C s t Dp).fld = s.fld := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_oid : (ckSt C s t Dp).oid = s.oid := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_nid : (ckSt C s t Dp).nid = s.nid := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_young : (ckSt C s t Dp).young = s.young := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_mark : (ckSt C s t Dp).mark = s.mark := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_q : (ckSt C s t Dp).q = s.q := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_ccnt : (ckSt C s t Dp).ccnt = s.ccnt := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_ev : (ckSt C s t Dp).ev = s.ev := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_cop : (ckSt C s t Dp).cop = s.cop := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_parked : (ckSt C s t Dp).parked = s.parked := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_cpu : (ckSt C s t Dp).cpu = s.cpu := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_pc : (ckSt C s t Dp).pc = s.pc := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_rstage : (ckSt C s t Dp).rstage = s.rstage := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_r0 : (ckSt C s t Dp).r0 = s.r0 := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_rc0 : (ckSt C s t Dp).rc0 = s.rc0 := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_rack : (ckSt C s t Dp).rack = s.rack := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_rbuf : (ckSt C s t Dp).rbuf = s.rbuf := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_seen : (ckSt C s t Dp).seen = upd s.seen t s.ep := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_deep : (ckSt C s t Dp).deep = upd s.deep t Dp := by simp [ckSt, healToBuf]
@[simp] theorem ckSt_cseen : (ckSt C s t Dp).cseen = (ackSt C s (s.cpu t)).cseen := by
  simp [ckSt, healToBuf]
end ck

end Binman
