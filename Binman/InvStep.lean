import Binman.ScanStep

/-! # The invariant is inductive (designs with fixes F4 and F5, variant (a)) -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

theorem RInv.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (E : EpInv C s) (I : RInv C s) (S : ScanInv C s) (T : TInv C s) (hst : Step C D s l s') :
    RInv C s' := by
  cases hst with
  | ld t h i f j a e o hc hi _ hs => exact RInv.ld E I hc hi hs
  | sl t h a f j sr x e o hp => exact RInv.sl E I hp
  | hl t h a f j sr v w hp => exact RInv.hl E I hp
  | st t h i f j a e o hc hi hj hs => exact RInv.st E I hc hi hj hs
  | mv t h i j hc hi _ => exact RInv.mv I hc hi
  | nul t h j _ _ => exact RInv.nul I
  | al t j b hc _ hav _ => exact RInv.al hf4 E I hc hav
  | rc t k j hc _ => exact RInv.rc I hc
  | rb t k i j hc _ _ => exact RInv.rb E I hc
  | frT t i hc hd => exact RInv.frT E I hc hd
  | frC t i ht hd => exact RInv.frC E I ht hd
  | ck t Dp ht _ hcn hi0 hi1 hlt _ _ => exact RInv.ck E I ht hcn hi0 hi1 hlt
  | cAck c hc _ => exact RInv.cAck E I hc
  | pk t _ => exact RInv.pk I t
  | res t c Dp ht hp _ _ hc _ _ => exact RInv.res E I ht hp hc
  | mg t c _ _ _ _ => exact RInv.mg I t c
  | scP t ht hp hlt _ => exact RInv.scP E I ht hp hlt
  | h1 hcp _ _ => exact RInv.h1 E I hcp
  | h1c hcp _ => exact RInv.h1c I hcp
  | fl c hc => exact RInv.fl I hc
  | tr x hcp hq => exact RInv.tr E I hcp hq
  | rS _ _ => exact RInv.rS I
  | rX => exact RInv.rX I
  | rB5 c _ h1 _ hb => exact RInv.rB5 I c h1 hb
  | rQ5 _ h1 hrb hq _ => exact RInv.rQ5 I h1 hrb hq
  | rA5 t _ h2 _ hpi => exact RInv.rA5 E I t h2 hpi
  | rE5 _ h2 hra hc hcc => exact RInv.rE5 E I h2 hra hc hcc
  | rA0 _ h0 => simp [hf5] at h0
  | rB0 _ h0 => simp [hf5] at h0
  | rQ0 h0 => simp [hf5] at h0
  | rE0 h0 => simp [hf5] at h0
  | ch Ev hcp _ _ => exact RInv.ch E I hcp Ev
  | h3 hcp _ => exact RInv.h3 E I hcp
  | h3c hcp _ => exact RInv.h3c I hcp
  | cpy x b hcp hev hmx _ _ hav _ => exact RInv.cpy E I hcp hev hmx hav
  | ins x b hco => exact RInv.ins E I hco
  | trM x _ hcp hq _ =>
    split
    · rename_i hmx; exact RInv.trM I hcp hmx
    · exact RInv.trMU I x
  | trR => rcopy I
  | pkP t k e o hc hd _ hk =>
    exact RInv.pkP E I hc hd hk (fun x b h hx => T t (hx ▸ (I.cop x b h).2.1))
  | wk t w k e o ht hp _ hw hdk hk => exact RInv.wk E I ht hp hw hdk hk
  | sp t u c j A arg hc _ hpu _ hcn _ hav hA =>
    exact RInv.sp (s := alSt C D s t j (C.tid u)) (by epcopy E) (RInv.al hf4 E I hc hav) hc hpu
      hcn hA
  | ex t _ _ => exact RInv.ex I t
  | trC x f v _ hsc _ =>
    have h := S.scan x hsc
    exact RInv.scC E I h.1 h.2.1 h.2.2.1
  | trE x _ hsc hall _ =>
    have h := S.scan x hsc
    exact RInv.scE E I h.1 h.2.1 (fun g => if hg : g < C.nf then h.2.2.2.1 g (hall g hg) else by
      rw [S.fnull x g (by omega)]; trivial)
  | rd hcp _ hco => exact RInv.rd I hcp hco

theorem Inv.ofInit : Inv C Binman.init := ⟨EpInv.ofInit, RInv.ofInit⟩

theorem Inv.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (I : Inv C s) (S : ScanInv C s) (T : TInv C s) (hst : Step C D s l s') : Inv C s' :=
  ⟨EpInv.step hf5 I.ep hst, RInv.step hf4 hf5 I.ep I.r S T hst⟩

/-- Every reachable state of a design with fixes F4 and F5 satisfies all four invariant
groups. -/
theorem Inv.ofReachS (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : Reach C D s) :
    Inv C s ∧ ScanInv C s ∧ TInv C s := by
  induction h with
  | init => exact ⟨Inv.ofInit, ScanInv.ofInit, fun _ h => h⟩
  | step _ hst ih =>
    exact ⟨Inv.step hf4 hf5 ih.1 ih.2.1 ih.2.2 hst, ScanInv.step ih.1.ep ih.1.r ih.2.1 hst,
      TInv.step ih.2.2 hst⟩

/-- Every reachable state of a design with fixes F4 and F5 satisfies the invariant. -/
theorem Inv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : Reach C D s) :
    Inv C s := (Inv.ofReachS hf4 hf5 h).1

theorem ScanInv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : Reach C D s) :
    ScanInv C s := (Inv.ofReachS hf4 hf5 h).2.1

theorem TInv.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s : St} (h : Reach C D s) :
    TInv C s := (Inv.ofReachS hf4 hf5 h).2.2

end Binman
