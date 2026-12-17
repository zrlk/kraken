import WeakCore.RSkelEval

/-!
# RSkelOp — one `let` step keeps the skeleton invariant (every `OpT` rule)

`op_res`: for a `let x = op` the checker accepts (`OpT`, from `checkOp_sound`), every run-time result of `evalOp`
is `OpRes`: the checker's new context is a `Sim` frame of the old one with `x` bound at a type whose erasure,
closed, is the run-time result type's.  Calls, `callc`, externs and trusted calls have no `evalOp` result (they are
frame or configuration steps, handled where they return); the allocating operations are refused by the rule.
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

theorem kinds_word {ke : KEnv} {σs : List Ty} (hK : KindsOK ke σs) {u : Ty} (haf : affine ke u = false) (P : Proto) :
    cs (close σs u) ≠ .word (.lit 0) P :=
  cs_ne_word (wordFree_close hK u (wordFreeIn_of_affine u haf)) P

/-- A load's run-time result is the run-time cell type when the static cell type is copyable. -/
theorem load_rt {σs : List Ty} {ke : KEnv} (hK : KindsOK ke σs) {t ra u T : Ty} {μ : Mode}
    (hc : cellOf t = some (μ, u)) (hca : cs ra = cs (close σs t)) (hT : cs (close σs T) = cs (close σs u))
    (haf : affine ke T = false) :
    ∃ μ' u', cellOf ra = some (μ', u') ∧ wordOf ra = none ∧ cs u' = cs (close σs T) := by
  obtain ⟨μ', u', h1, h2, h3⟩ := cell_rt hc hca
  refine ⟨μ', u', h1, ?_, by rw [h2, hT]⟩
  cases hw : wordOf ra with
  | none => rfl
  | some wr =>
      obtain ⟨r', e, -⟩ := h3 wr hw
      exact absurd (hT.trans e) (kinds_word hK haf wr.2)

theorem ite_rt {ra : Ty} {μ μ' : Mode} {u u' rt : Ty} (h1 : cellOf ra = some (μ, u)) (h2 : cellOf ra = some (μ', u'))
    (hw : wordOf ra = none) (hrt : rt = if (wordOf ra).isSome then .int else u) : rt = u' := by
  rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨-, rfl⟩ := h2
  simpa [hw] using hrt

set_option maxHeartbeats 1000000 in
theorem op_res {p : Prog} {g : G} {cx c' : Cx} {σs : List Ty} {env : Env} {s s' : St} {x : String} {op : Op}
    {rt : Ty} {ws : List Word} (hT : OpT p cx x op c') (hS : SkC cx σs env) (hK : KindsOK cx.ke σs)
    (hP : ProgT p) (hg : g.p = p) (hna : opAllocates op = false)
    (hm : (s', rt, ws) ∈ evalOp g env σs s op) : OpRes cx c' σs x rt := by
  cases hT with
  | atom hu hb =>
      obtain ⟨ra, wa, he, hc⟩ := use_ag hS hu
      obtain rfl := ev_atom he hm
      exact opRes_bind (sim_use hu) hb hc
  | pair hu1 hu2 hb =>
      obtain ⟨ra, wa, he, hc⟩ := use_ag hS hu1
      obtain ⟨rb, wb, hf, hd⟩ := use_ag (skc_sim hS (sim_use hu1)) hu2
      obtain rfl := ev_pair he hf hm
      exact opRes_bind (sim_trans (sim_use hu1) (sim_use hu2)) hb
        (show Ty.prod (cs ra) (cs rb) = Ty.prod _ _ by rw [hc, hd]; rfl)
  | inl _ hu hb =>
      obtain ⟨ra, wa, he, hc⟩ := use_ag hS hu
      obtain rfl := ev_inl he hm
      exact opRes_bind (sim_use hu) hb (show Ty.sum (cs ra) _ = Ty.sum _ _ by rw [hc]; rfl)
  | inr _ hu hb =>
      obtain ⟨ra, wa, he, hc⟩ := use_ag hS hu
      obtain rfl := ev_inr he hm
      exact opRes_bind (sim_use hu) hb (show Ty.sum _ (cs ra) = Ty.sum _ _ by rw [hc]; rfl)
  | addS _ _ _ _ hb =>
      obtain rfl := ev_int (.inl ⟨_, _, rfl⟩) hm; exact opRes_bind (sim_refl _) hb rfl
  | addI _ _ _ _ hb =>
      obtain rfl := ev_int (.inl ⟨_, _, rfl⟩) hm; exact opRes_bind (sim_refl _) hb rfl
  | subS _ _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inl ⟨_, _, rfl⟩)) hm; exact opRes_bind (sim_refl _) hb rfl
  | new => simp [opAllocates] at hna
  | devNew | devNewArr => simp [opAllocates] at hna
  | isTy _ _ _ _ _ hb => obtain rfl := ev_isTy hm; exact opRes_bind (sim_refl _) hb rfl
  | publish => simp [opAllocates] at hna
  | publishBuf => simp [opAllocates] at hna
  | intoRgn => simp [opAllocates] at hna
  | intoRgnBuf => simp [opAllocates] at hna
  | newBuf => simp [opAllocates] at hna
  | idxOwn hp hbuf _ _ _ _ hu hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain rfl := ev_idx he hbe hm
      exact opRes_bind (sim_use hu) hb (show Ty.loc .pub (cs u') = Ty.loc .pub _ by rw [hu']; rfl)
  | idxShared hp hbuf _ _ _ _ _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain rfl := ev_idx he hbe hm
      exact opRes_bind (sim_refl _) hb (show Ty.loc .pub (cs u') = Ty.loc .pub _ by rw [hu']; rfl)
  | bufInit hu hbuf _ _ _ hu2 _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := use_ag hS hu
      obtain ⟨μ', u', n', ψ, rfl, -, hu'⟩ := buf_rt hbuf hc
      obtain ⟨j, rfl⟩ := ev_bufInit he rfl hm
      exact opRes_bind (sim_trans (sim_use hu) (sim_use hu2)) hb
        (show rf (Ty.loc .pub (Ty.array (.lit 0) (cs u'))) = rf (Ty.loc .pub (Ty.array (.lit 0) _)) by rw [hu']; rfl)
  | null _ hb => obtain rfl := ev_null hm; exact opRes_bind (sim_refl _) hb rfl
  | fold _ hu _ hb => obtain rfl := ev_fold hm; exact opRes_bind (sim_use hu) hb rfl
  | fldOwn hp hc hunf _ hu hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', hcell, hu', -⟩ := cell_rt hc hca
      obtain ⟨c1r, c2r, hur, h1, h2⟩ := unfold_rt hu' hunf
      obtain rfl := ev_fld he hcell hur hm
      refine opRes_bind (sim_use hu) hb ?_
      split <;> rename_i hi <;> (try simp only [hi, ite_true, ite_false, reduceIte]) <;>
        first | exact (show Ty.loc .pub (cs c1r) = Ty.loc .pub _ by rw [h1]; rfl)
              | exact (show Ty.loc .pub (cs c2r) = Ty.loc .pub _ by rw [h2]; rfl)
  | fldShared hp hc _ hunf _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', hcell, hu', -⟩ := cell_rt hc hca
      obtain ⟨c1r, c2r, hur, h1, h2⟩ := unfold_rt hu' hunf
      obtain rfl := ev_fld he hcell hur hm
      refine opRes_bind (sim_refl _) hb ?_
      split <;> rename_i hi <;> (try simp only [hi, ite_true, ite_false, reduceIte]) <;>
        first | exact (show Ty.loc .pub (cs c1r) = Ty.loc .pub _ by rw [h1]; rfl)
              | exact (show Ty.loc .pub (cs c2r) = Ty.loc .pub _ by rw [h2]; rfl)
  | loadWord hp hw _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨r', hwr⟩ := word_rt hw hca
      obtain ⟨μ, u, -, hrt⟩ := ev_load he hm
      rw [hwr] at hrt; simp only [Option.isSome_some, ite_true] at hrt; subst hrt
      exact opRes_bind (sim_observe _ _ _ _) hb rfl
  | loadOwn hp hw hc haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hwn, hu'⟩ := load_rt hK hc hca rfl haf
      obtain ⟨μ, u, h0, hrt⟩ := ev_load he hm
      obtain rfl := ite_rt h0 h1 hwn hrt
      exact opRes_bind (sim_refl _) hb hu'
  | loadPub hp hw hc haf _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hwn, hu'⟩ := load_rt hK hc hca rfl haf
      obtain ⟨μ, u, h0, hrt⟩ := ev_load he hm
      obtain rfl := ite_rt h0 h1 hwn hrt
      exact opRes_bind (sim_refl _) hb hu'
  | loadDev hp hw hc haf _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hwn, hu'⟩ := load_rt hK hc hca rfl haf
      obtain ⟨μ, u, h0, hrt⟩ := ev_load he hm
      obtain rfl := ite_rt h0 h1 hwn hrt
      exact opRes_bind (sim_refl _) hb hu'
  | loadRgn hp hw hc _ haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hwn, hu'⟩ := load_rt hK hc hca (cs_close_congr σs (cs_adapt _ _)) haf
      obtain ⟨μ, u, h0, hrt⟩ := ev_load he hm
      obtain rfl := ite_rt h0 h1 hwn hrt
      exact opRes_bind (sim_refl _) hb hu'
  | loadCap hp hw hc _ _ haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hwn, hu'⟩ := load_rt hK hc hca (cs_close_congr σs (cs_adapt _ _)) haf
      obtain ⟨μ, u, h0, hrt⟩ := ev_load he hm
      obtain rfl := ite_rt h0 h1 hwn hrt
      exact opRes_bind (sim_refl _) hb hu'
  | loadTorn hp hw hc _ hx1 hx2 =>
      rename_i u r _ _
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ', u', h1, hu', hword⟩ := cell_rt hc hca
      obtain ⟨μ, u0, h0, hrt⟩ := ev_load he hm
      have hfr : ∀ y T b, (y, T, b) ∈ cx.vars → y ≠ x := by
        intro y T b hm' he'; subst he'
        simp only [List.any_eq_false, beq_iff_eq] at hx1; exact hx1 _ hm' rfl
      have hft : ∀ tn ∈ cx.torn, tn.x ≠ x := by
        intro tn hm' he'
        simp only [List.any_eq_false, beq_iff_eq] at hx2; exact hx2 _ hm' he'
      refine ⟨cx, sim_refl _, hfr, hft, .inr ⟨_, rfl, rfl, rfl, ?_⟩⟩
      have had : cs (close σs (adapt r u)) = cs (close σs u) := cs_close_congr σs (cs_adapt _ _)
      cases hw' : wordOf ra with
      | some wr =>
          obtain ⟨r', e, -⟩ := hword wr hw'
          exact .inr ⟨wr.2, had.trans e⟩
      | none =>
          rw [h0] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨-, rfl⟩ := h1
          simp only [hw', Option.isSome_none, Bool.false_eq_true, ite_false] at hrt
          subst hrt
          exact .inl (hu'.trans had.symm)
  | storeWordGive _ _ hu _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeWordKeep _ _ hu _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeWordHand _ _ hu _ _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeOwn _ _ _ _ hu _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storePub _ _ _ _ hu _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeDev _ _ _ _ hu _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeRgn _ _ _ _ hu _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | storeCap _ _ _ _ hu _ _ _ hb =>
      obtain rfl := ev_unit (.inl ⟨_, _, _, _, rfl⟩) hm; exact opRes_bind (sim_use hu) hb rfl
  | fence hb =>
      obtain rfl := ev_unit (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))) hm
      exact opRes_bind (sim_fence _ _) hb rfl
  | mkWord => simp [opAllocates] at hna
  | mkWordGhost => simp [opAllocates] at hna
  | mkWord2 => simp [opAllocates] at hna
  | ldp _ _ hb =>
      obtain rfl := ev_ldp hm
      exact opRes_bind (sim_trans (sim_push _ _) (sim_push _ _)) hb rfl
  | mkEPair => simp [opAllocates] at hna
  | mkTicket => simp [opAllocates] at hna
  | claim _ _ _ hu _ _ _ hb =>
      obtain rfl := ev_unit (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))) hm
      exact opRes_bind (sim_use hu) hb rfl
  | fetchCell hp hw hc hu _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain rfl := ev_fetch he hm
      have hwn : wordOf ra = none := by
        cases hw' : wordOf ra with
        | none => rfl
        | some wr =>
            rcases hc with hc | ⟨r, hc, -⟩ <;>
            · obtain ⟨μ', u', -, hu', hword⟩ := cell_rt hc hca
              obtain ⟨r', -, rfl⟩ := hword wr hw'
              cases hu'
      have hrt : fetchCellRt ra = .int := by
        rcases hc with hc | ⟨r, hc, -⟩ <;>
        · obtain ⟨μ', u', h1, hu', -⟩ := cell_rt hc hca
          rw [show cs (close σs Ty.int) = Ty.int from rfl] at hu'
          unfold fetchCellRt; rw [h1]
          cases u' <;> first | rfl | simp [cs] at hu'
      exact opRes_bind (sim_use hu) hb (by simp only [fetchRtTy, hwn, hrt]; rfl)
  | @fetchFix _ _ _ _ _ _ _ _ _ _ w hp hw hc hu _ hb _ =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain rfl := ev_fetch he hm
      have hwn : wordOf ra = none := by
        cases hw' : wordOf ra with
        | none => rfl
        | some wr =>
            rcases hc with hc | ⟨r, hc, -⟩ <;>
            · obtain ⟨μ', u', -, hu', hword⟩ := cell_rt hc hca
              obtain ⟨r', -, rfl⟩ := hword wr hw'
              cases hu'
      have hrt : fetchCellRt ra = .fix false w := by
        rcases hc with hc | ⟨r, hc, -⟩ <;>
        · obtain ⟨μ', u', h1, hu', -⟩ := cell_rt hc hca
          have e : u' = .fix false w := cs_eq_fix hu'
          unfold fetchCellRt; rw [h1, e]
      exact opRes_bind (sim_use hu) hb (by simp only [fetchRtTy, hwn, hrt]; rfl)
  | fetchEpoch hp hw hep _ _ _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain rfl := ev_fetch he hm
      obtain ⟨r', hwr⟩ := word_rt hw hca
      exact opRes_bind (sim_refl _) hb (by simp only [fetchRtTy, hwr, hep, ite_true]; rfl)
  | fetchShare hp hw hep _ _ _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain rfl := ev_fetch he hm
      obtain ⟨r', hwr⟩ := word_rt hw hca
      exact opRes_bind (sim_refl _) hb (by simp only [fetchRtTy, hwr, hep]; rfl)
  | stpGive _ _ hu _ _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inr (.inl ⟨_, _, _, _, _, rfl⟩)) hm; exact opRes_bind (sim_use hu) hb rfl
  | stpKeep _ _ hu _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inr (.inl ⟨_, _, _, _, _, rfl⟩)) hm; exact opRes_bind (sim_use hu) hb rfl
  | pack _ _ hu _ _ hb => obtain rfl := ev_pack hm; exact opRes_bind (sim_use hu) hb rfl
  | packT _ _ _ hu _ _ hb => obtain rfl := ev_packT hm; exact opRes_bind (sim_use hu) hb rfl
  | validate hf _ _ haf hb =>
      have hmem := List.mem_of_find?_eq_some hf
      have hx := List.find?_some hf
      simp only [beq_iff_eq] at hx
      rcases hS.torn _ hmem with ⟨ry, wy, hl, hc⟩ | ⟨P, hP⟩
      · rw [hx] at hl
        obtain rfl := ev_validate hl hm
        exact opRes_bind (sim_refl _) hb hc
      · exact absurd hP (kinds_word hK haf P)
  | call => exact (ev_none (.inl ⟨_, _, _, _, rfl⟩) hm).elim
  | tcall => exact (ev_none (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩))) hm).elim
  | ext | extPeek => exact (ev_none (.inr (.inr (.inl ⟨_, _, rfl⟩))) hm).elim
  | borrow _ _ _ hu hb =>
      obtain rfl := ev_borrow hm
      refine opRes_bind ?_ hb ?_
      · exact (sim_trans (sim_use hu) (sim_of_eq rfl rfl))
      · exact rfl
  | freeze hu _ hb => obtain rfl := ev_freeze hm; exact opRes_bind (sim_use hu) hb rfl
  | endBorrow _ _ hb =>
      obtain rfl := ev_unit (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))) hm
      exact opRes_bind (sim_endCx _ _) hb rfl
  | xchg hp hx hu _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨μ, hrt⟩ := ev_xchg he hm
      cases hx with
      | own _ hc _ =>
          obtain ⟨μ', u', h1, hu', -⟩ := cell_rt hc hca
          rw [h1] at hrt; simp only [Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨-, rfl⟩ := hrt
          exact opRes_bind (sim_use hu) hb hu'
      | rgn _ hc _ _ _ =>
          obtain ⟨μ', u', h1, hu', -⟩ := cell_rt hc hca
          rw [h1] at hrt; simp only [Option.some.injEq, Prod.mk.injEq] at hrt
          obtain ⟨-, rfl⟩ := hrt
          exact opRes_bind (sim_use hu) hb (hu'.trans (cs_close_congr σs (cs_adapt _ _)).symm)
  | fnptr hf htp hidx hb =>
      rename_i d
      have hd := find_ok hf
      obtain rfl := ev_fnptr (by rw [hg]; exact hd) hm
      obtain ⟨hwa, hwr, -, -, -⟩ := hP d (List.mem_of_find?_eq_some hd)
      have hwa' : d.argTy.wf 0 0 = true := by simpa [htp, hidx] using hwa
      have hwr' : d.retTy.wf 0 0 = true := by simpa [htp, hidx] using hwr
      refine opRes_bind (sim_refl _) hb (cs_of_eskel ?_)
      exact congrArg etok (skel_close_wf σs (v := .code _ _ _) (ni := 0) (by simp [Ty.wf, hwa', hwr'])).symm
  | callc => exact (ev_none (.inr (.inl ⟨_, _, rfl⟩)) hm).elim
  | rem _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inl ⟨_, _, rfl⟩))) hm
      refine opRes_bind ?_ hb ?_
      · exact (sim_trans (sim_trans (sim_push cx (x ++ "_d")) (sim_push _ x)) (sim_of_eq rfl rfl))
      · exact rfl
  | nameI hidx hb =>
      obtain ⟨ta, hpa, hia⟩ := hidx
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hpa
      obtain rfl := ev_nameI he hm
      refine opRes_bind ?_ hb ?_
      · exact (sim_trans (sim_push cx x) (sim_of_eq rfl rfl))
      · exact (hca.trans (cs_close_intOf hia))
  | nameIP hpa hia hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hpa
      obtain rfl := ev_nameI he hm
      refine opRes_bind ?_ hb ?_
      · exact (sim_trans (sim_push cx x) (sim_of_eq rfl rfl))
      · exact (hca.trans (cs_close_intOf hia))
  | xchgAt hp hbuf _ _ _ _ hu _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain ⟨μ, hrt⟩ := ev_xchgAt he hm
      rw [hbe] at hrt; simp only [Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨-, rfl⟩ := hrt
      exact opRes_bind (sim_use hu) hb hu'
  | loadAt hp hbuf _ _ _ _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain ⟨μ, hrt⟩ := ev_loadAt he hm
      rw [hbe] at hrt; simp only [Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨-, rfl⟩ := hrt
      exact opRes_bind (sim_refl _) hb hu'
  | bits _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))) hm; exact opRes_bind (sim_refl _) hb rfl
  | bit1 _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))) hm; exact opRes_bind (sim_refl _) hb rfl
  | vmatch _ _ _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))) hm
      exact opRes_bind (sim_refl _) hb rfl
  | band _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))))) hm
      refine opRes_bind ?_ hb ?_
      · exact (sim_trans (sim_trans (sim_push cx (x ++ "_d")) (sim_push _ x)) (sim_of_eq rfl rfl))
      · exact rfl
  | zero _ _ _ hb => obtain rfl := ev_zero hm; exact opRes_bind (sim_refl _) hb rfl
  | xchgAtF hp hbuf hcomp _ _ _ _ _ hu _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain ⟨o, ho⟩ := ev_xchgAtF he hbe hm
      exact opRes_bind (sim_use hu) hb (comp_rt _ hcomp hu' ho)
  | loadAtF hp hbuf hcomp _ _ _ _ _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain ⟨o, ho⟩ := ev_loadAtF he hbe hm
      exact opRes_bind (sim_refl _) hb (comp_rt _ hcomp hu' ho)
  | cvt _ _ hb => obtain rfl := ev_cvt hm; exact opRes_bind (sim_refl _) hb rfl
  | toInt _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))) hm
      exact opRes_bind (sim_refl _) hb rfl
  | asLanes _ _ hb => obtain rfl := ev_asLanes hm; exact opRes_bind (sim_refl _) hb rfl
  | fop hp _ hq _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨q', hq', rfl⟩ := ev_fop he hm
      rw [fix_rt hq hca] at hq'; cases hq'
      exact opRes_bind (sim_refl _) hb rfl
  | fcmp _ _ _ _ hb =>
      obtain rfl := ev_int (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))))))) hm
      exact opRes_bind (sim_refl _) hb rfl
  | fop1 hp hq hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨q', hq', rfl⟩ := ev_fop1 he hm
      rw [fix_rt hq hca] at hq'; cases hq'
      exact opRes_bind (sim_refl _) hb rfl
  | lane hp hq _ _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨q', hq', rfl⟩ := ev_lane he hm
      rw [lanes_rt hq hca] at hq'; cases hq'
      exact opRes_bind (sim_refl _) hb rfl
  | setLane hp hq _ _ _ _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hS hp
      obtain ⟨q', hq', rfl⟩ := ev_setLane he hm
      rw [lanes_rt hq hca] at hq'; cases hq'
      exact opRes_bind (sim_refl _) hb rfl
  | ldlw hp hbuf hq _ _ _ _ _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain rfl := ev_ldlw he hbe (lanes_rt hq hu') hm
      exact opRes_bind (sim_refl _) hb rfl
  | stlw _ _ _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) hm; exact opRes_bind (sim_refl _) hb rfl
  | ldl hp hbuf hq _ _ _ hb =>
      obtain ⟨rb, wb, he, hc⟩ := at_ag hS hp
      obtain ⟨μ', u', n', ψ, -, hbe, hu'⟩ := buf_rt hbuf hc
      obtain rfl := ev_ldl he hbe (lanes_rt hq hu') hm
      exact opRes_bind (sim_refl _) hb rfl
  | stl _ _ _ _ _ _ _ _ hb =>
      obtain rfl := ev_unit (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) hm; exact opRes_bind (sim_refl _) hb rfl

end RSkel
