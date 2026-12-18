import Binman.RAlloc

/-! # Group 2: a generic root-heal step

A set `R` of root references is healed: the objects they name are pinned (relocation) or
pushed (marking), and some slots and closures are replaced by healed copies of members of
`R`. Every scheduling step that heals (checkpoint, CPU acknowledgement, resume, `rebind`,
frontier returns, scanning a parked thread) is an instance. -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem healR_ptr {r : Ref} {y e' o' : Nat} (h : s.healR r = .ptr y e' o') :
    ∃ a e, r = .ptr a e o' ∧ y = s.fwdA a ∧ e' = s.ep := by
  cases r with
  | null => cases h
  | ptr a e o => simp only [St.healR, Ref.ptr.injEq] at h; obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; exact ⟨a, e, rfl, rfl, rfl⟩

theorem EpLe_healR (r : Ref) : EpLe s.ep (s.healR r) := by
  cases r with
  | null => trivial
  | ptr a e o => exact Nat.le_refl _

theorem EpGe_healR {m : Nat} (hm : m ≤ s.ep) (r : Ref) : EpGe m (s.healR r) := by
  cases r with
  | null => trivial
  | ptr a e o => exact hm

/-- References in live places are covered by the facts about all references. -/
theorem lref_okG (I : RInv C s) {r : Ref} (hr : LRef C s r) : RefOK C s r ∧ EpLe s.ep r := by
  rcases hr with (⟨t, i, _, h⟩ | ⟨c, k, _, h⟩ | ⟨t, h', a, f, j, sr, v, _, hp, h | h⟩ |
      ⟨t, h', a, f, j, sr, v, w, _, hp, h | h⟩) | ⟨x, f, _, h⟩ <;> subst h
  · exact ⟨I.ok.2.1 t i, I.le.2.1 t i⟩
  · exact ⟨I.ok.2.2.1 c k, I.le.2.2.1 c k⟩
  · exact ⟨(I.ok.2.2.2.1 _ _ _ _ _ _ _ hp).1, (I.le.2.2.2.1 _ _ _ _ _ _ _ hp).1⟩
  · exact ⟨(I.ok.2.2.2.1 _ _ _ _ _ _ _ hp).2, (I.le.2.2.2.1 _ _ _ _ _ _ _ hp).2⟩
  · exact ⟨(I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).1, (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).1⟩
  · exact ⟨(I.ok.2.2.2.2 _ _ _ _ _ _ _ _ hp).2, (I.le.2.2.2.2 _ _ _ _ _ _ _ _ hp).2⟩
  · exact ⟨I.ok.1 x f, I.le.1 x f⟩

/-- A good reference in a live place, in a marking epoch, names a shaded object: it carries
the current epoch, so its target is shaded and not moved. (This is why a root treatment need
not push a good reference.) -/
theorem good_shaded (I : RInv C s) {a e o : Nat} (hr : LRef C s (.ptr a e o)) (hm : isMark s.ep)
    (hg : (Ref.ptr a e o).good s.ep = true) : shaded C s (s.fwdA a) := by
  have hw := I.win _ hr
  have he : e = s.ep := (good_win hw.2 hw.1 (by omega) (Nat.le_refl _)).mp hg a e o rfl
  have hok : TgtOK C s a e := (lref_okG I hr).1
  have h1 := hok.1 he
  rw [St.fwdA_of_not_moved h1.2.1]; exact h1.2.2.1 hm

theorem RInv.healL (I : RInv C s) {s' : St} {R : Ref → Prop}
    (hR : ∀ r, R r → LRef C s r)
    (hfinR : (s.cp = .ended ∨ s.cp = .chosen) → isMark s.ep →
      ∀ a e o, R (.ptr a e o) → s.mark (s.fwdA a))
    (hep : s'.ep = s.ep) (hcp : s'.cp = s.cp) (hlive : s'.live = s.live) (hfld : s'.fld = s.fld)
    (hoid : s'.oid = s.oid) (hnid : s'.nid = s.nid) (hyoung : s'.young = s.young)
    (hmark : s'.mark = s.mark) (hev : s'.ev = s.ev) (hcop : s'.cop = s.cop) (hpc : s'.pc = s.pc)
    (hrstage : s'.rstage = s.rstage)
    (hps : PinStep C s.ev s.rs s'.rs)
    (hpin : ∀ a, ¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .untouched →
      (∃ e o, R (.ptr a e o)) → s'.rs a = .pinned)
    (hent : ∀ x, Entry C s' x ↔
      Entry C s x ∨ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false ∧
        x = s.fwdA a))
    (hsl : ∀ u k, s'.slot u k = s.slot u k ∨ ∃ r, R r ∧ s'.slot u k = s.healR r)
    (hcl : ∀ c k, s'.cl c k = s.cl c k ∨ ∃ r, R r ∧ s'.cl c k = s.healR r)
    (hseen : ∀ u, s'.seen u ≠ s.seen u → ∀ h, s.pc u h = .idle)
    (hfslot : ∀ u k, ¬ s'.deep u k → EpGe (s'.seen u) (s'.slot u k))
    (hfcl : ∀ c k, EpGe (s'.cseen c) (s'.cl c k))
    (hr1 : s.rstage = 1 → (∀ t, ¬ s'.rack t) ∧
      ∀ c, s'.rbuf c → (∀ x, ¬ s'.buf c x) ∨ s'.cnt c ≠ s'.r0 c)
    (hrm : s.rstage ≠ 0 → (∀ c, s'.r0 c ≤ s'.cnt c) ∧ s'.rc0 ≤ s'.ccnt)
    (hr2 : s.rstage = 2 → dirty C s' ∨
      (entMarked C s' ∧ ∀ t h a f j sr v, s'.pc t h = .slow a f j sr v → ¬ s'.rack t)) :
    RInv C s' := by
  cases s' with
  | mk ep' cp' live' fld' oid' nid' young' mark' q' buf' cnt' ccnt' ev' rs' cop' seen'
      parked' cpu' slot' deep' pc' cseen' cl' rstage' r0' rc0' rack' rbuf' =>
  dsimp only at hep hcp hlive hfld hoid hnid hyoung hmark hev hcop hpc hrstage
  subst hep hcp hlive hfld hoid hnid hyoung hmark hev hcop hpc hrstage
  dsimp only at hps hpin hent hsl hcl hseen hfslot hfcl hr1 hrm hr2
  have hy : ∀ a e o, R (.ptr a e o) → Rch C s (s.fwdA a) := fun a e o h =>
    Rch.ofLRef (hR _ h) rfl
  have hroot' : ∀ r, Root C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } r →
      Root C s r ∨ ∃ r0, R r0 ∧ r = s.healR r0 := by
    intro r hr'
    rcases hr' with ⟨u, k, hu, h'⟩ | ⟨c, k, hc, h'⟩ | h' | h'
    · rcases hsl u k with h'' | ⟨r0, hr0, h''⟩
      · exact .inl (.inl ⟨u, k, hu, h''.symm.trans h'⟩)
      · exact .inr ⟨r0, hr0, h'.symm.trans h''⟩
    · rcases hcl c k with h'' | ⟨r0, hr0, h''⟩
      · exact .inl (.inr (.inl ⟨c, k, hc, h''.symm.trans h'⟩))
      · exact .inr ⟨r0, hr0, h'.symm.trans h''⟩
    · exact .inl (.inr (.inr (.inl h')))
    · exact .inl (.inr (.inr (.inr h')))
  have hHR : ∀ r0, R r0 → ∀ a' e' o', s.healR r0 = .ptr a' e' o' →
      Rch C s (s.fwdA a') ∧ s.fwdA a' = a' ∧ s.oid a' = o' := by
    intro r0 hr0 a' e' o' he
    obtain ⟨a, e, hr, hy', _⟩ := healR_ptr he
    subst hr hy'
    have hff := St.fwdA_of_not_moved (I.fwd_fix a)
    refine ⟨by rw [hff]; exact hy a e o' hr0, hff, ?_⟩
    exact I.oidref _ (hR _ hr0) a e o' rfl
  have hR' : ∀ y, Rch C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } y →
      Rch C s y := by
    refine rch_sub (fun a => hps.fwd a) rfl (fun x hx => ?_) (fun r a' e' o' hr' he => ?_)
    · rcases (hent x).mp hx with h' | ⟨_, a, e, o, h', _, rfl⟩
      · exact Rch.ofEntry h'
      · exact hy a e o h'
    · rcases hroot' r hr' with h' | ⟨r0, hr0, rfl⟩
      · exact Rch.ofRoot h' he
      · exact (hHR r0 hr0 a' e' o' he).1
  have hL : ∀ r, LRef C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } r →
      LRef C s r ∨ ∃ r0, R r0 ∧ r = s.healR r0 := by
    intro r hr'
    rcases lref_sub hR' rfl hr' with h' | h'
    · rcases hroot' r h' with h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
    · exact .inl h'
  have hshS : ∀ z, shaded C s z → shaded C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } z :=
    fun z hz => hz.elim .inl (fun he => .inr ((hent z).mpr (.inl he)))
  have hmono : ∀ r, RefOK C s r → RefOK C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } r := fun r h' =>
    RefOK.mono (s := s) (s' := { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' }) rfl rfl (fun _ h => h) (fun _ _ hm => hps.moved hm) (fun _ => hshS) rfl
      (fun _ hpn => hps.pinned hpn) h'
  have hHok : ∀ r0, R r0 → RefOK C { s with q := q', buf := buf', cnt := cnt', ccnt := ccnt', rs := rs', seen := seen', parked := parked', cpu := cpu', slot := slot', deep := deep', cseen := cseen', cl := cl', r0 := r0', rc0 := rc0', rack := rack', rbuf := rbuf' } (s.healR r0) := by
    intro r0 hr0
    cases r0 with
    | null => trivial
    | ptr a e o =>
      have hya := hy a e o hr0
      refine ⟨fun _ => ⟨I.live _ hya, fun ⟨b, hb⟩ => I.fwd_fix a ⟨b, hps.moved hb⟩,
        fun hm => ?_, fun hm hev' => ?_⟩,
        fun he => absurd (show s.ep + 1 = s.ep from he) (by omega)⟩
      · cases hg : (Ref.ptr a e o).good s.ep
        · exact .inr ((hent _).mpr (.inr ⟨hm, a, e, o, hr0, hg, rfl⟩))
        · exact hshS _ (good_shaded I (hR _ hr0) hm hg)
      by_cases hxm : ∃ b, s.rs a = .moved b
      · obtain ⟨b, hb⟩ := hxm
        have hfx : s.fwdA a = b := by unfold St.fwdA fwdR; rw [hb]
        rw [hfx] at hev'; exact absurd hev' (I.mvd a b hb).2.2.1
      · have hfx : s.fwdA a = a := St.fwdA_of_not_moved hxm
        show rs' (s.fwdA a) = .pinned
        rw [hfx] at hev' ⊢
        cases hra : s.rs a with
        | untouched => exact hpin a hm hev' hra ⟨e, o, hr0⟩
        | pinned => exact hps.pinned hra
        | moved b => exact absurd ⟨b, hra⟩ hxm
  exact
  { I with
    le := ⟨I.le.1, fun u k => by
        rcases hsl u k with h' | ⟨r0, _, h'⟩ <;> (show EpLe s.ep (slot' u k); rw [h'])
        · exact I.le.2.1 u k
        · exact EpLe_healR r0,
      fun c k => by
        rcases hcl c k with h' | ⟨r0, _, h'⟩ <;> (show EpLe s.ep (cl' c k); rw [h'])
        · exact I.le.2.2.1 c k
        · exact EpLe_healR r0, I.le.2.2.2.1, I.le.2.2.2.2⟩
    ok := ⟨fun x f => hmono _ (I.ok.1 x f), fun u k => by
        rcases hsl u k with h' | ⟨r0, hr0, h'⟩ <;> (show RefOK C _ (slot' u k); rw [h'])
        · exact hmono _ (I.ok.2.1 u k)
        · exact hHok r0 hr0,
      fun c k => by
        rcases hcl c k with h' | ⟨r0, hr0, h'⟩ <;> (show RefOK C _ (cl' c k); rw [h'])
        · exact hmono _ (I.ok.2.2.1 c k)
        · exact hHok r0 hr0,
      fun t h a f j sr v hp => ⟨hmono _ (I.ok.2.2.2.1 t h a f j sr v hp).1,
        hmono _ (I.ok.2.2.2.1 t h a f j sr v hp).2⟩,
      fun t h a f j sr v w hp => ⟨hmono _ (I.ok.2.2.2.2 t h a f j sr v w hp).1,
        hmono _ (I.ok.2.2.2.2 t h a f j sr v w hp).2⟩⟩
    win := fun r hr' => by
      rcases hL r hr' with h' | ⟨r0, _, rfl⟩
      · exact I.win r h'
      · exact ⟨EpLe_healR r0, EpGe_healR (lowW_le _) r0⟩
    fslot := hfslot
    fcl := hfcl
    fslow := fun t h a f j sr v hp => by
      by_cases hs : seen' t = s.seen t
      · show EpGe (seen' t) sr; rw [hs]; exact I.fslow t h a f j sr v hp
      · have := hseen t hs h; rw [this] at hp; cases hp
    fheal := fun t h a f j sr v w hp => by
      by_cases hs : seen' t = s.seen t
      · show EpGe (seen' t) sr ∧ EpGe (seen' t) w; rw [hs]; exact I.fheal t h a f j sr v w hp
      · have := hseen t hs h; rw [this] at hp; cases hp
    black := fun hm z hz hmz f' => I.black hm z (hR' z hz) hmz f'
    rsun := fun a' hn => by
      show rs' a' = .untouched
      rw [show rs' a' = s.rs a' from hps.ev_of_ne hn]; exact I.rsun a' hn
    mvd := fun a' b hb => I.mvd a' b (hps.moved hb)
    copmv := fun x' b hb a' hm => I.copmv x' b hb a' (hps.moved hm)
    noent := fun hnm z hz => ((hent z).mp hz).elim (I.noent hnm z) (fun h' => hnm h'.1)
    cop := fun x' b hcb => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := I.cop x' b hcb
      have hHb : ∀ r0, R r0 → ∀ e o, s.healR r0 ≠ .ptr b e o := fun r0 hr0 e o he => by
        have := (hHR r0 hr0 b e o he); rw [this.2.1] at this; exact c14 this.1
      refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun hu => c9 (hps.untouched hu), c10, c11,
        ⟨c12.1, fun u k e o he => ?_, fun c k e o he => ?_, c12.2.2.2.1, c12.2.2.2.2⟩,
        fun r hr' e o => ?_, fun hb' => c14 (hR' b hb')⟩
      · rcases hsl u k with h' | ⟨r0, hr0, h'⟩ <;> (have he : slot' u k = _ := he; rw [h'] at he)
        · exact c12.2.1 u k e o he
        · exact absurd he (hHb r0 hr0 e o)
      · rcases hcl c k with h' | ⟨r0, hr0, h'⟩ <;> (have he : cl' c k = _ := he; rw [h'] at he)
        · exact c12.2.2.1 c k e o he
        · exact absurd he (hHb r0 hr0 e o)
      · rcases hL r hr' with h' | ⟨r0, hr0, rfl⟩
        · exact c13 r h' e o
        · exact hHb r0 hr0 e o
    r1 := hr1
    rmono := hrm
    r2 := hr2
    fin := fun hcp => by
      have h0 := I.fin hcp
      refine ⟨fun x hx => ?_, h0.2⟩
      rcases (hent x).mp hx with h' | ⟨hm, a, e, o, h', _, rfl⟩
      · exact h0.1 x h'
      · exact hfinR hcp hm a e o h'
    post := fun hpm z hz => I.post hpm z (hR' z hz)
    live := fun z hz => I.live z (hR' z hz)
    entnm := fun z hz => by
      rcases (hent z).mp hz with h' | ⟨_, a, e, o, _, _, rfl⟩
      · exact fun ⟨b, hb⟩ => I.entnm z h' ⟨b, hps.moved hb⟩
      · exact fun ⟨b, hb⟩ => I.fwd_fix a ⟨b, hps.moved hb⟩
    oidref := fun r hr' a' e' o' he => by
      show s.oid (fwdR rs' a') = o'
      rw [hps.fwd]
      rcases hL r hr' with h' | ⟨r0, hr0, rfl⟩
      · exact I.oidref r h' a' e' o' he
      · have := hHR r0 hr0 a' e' o' he
        show s.oid (s.fwdA a') = o'
        rw [this.2.1]; exact this.2.2
    oidinj := fun a b ha hb => I.oidinj a b (hR' a ha) (hR' b hb) }

/-- `RInv.healL` for heals of root references. -/
theorem RInv.heal (I : RInv C s) {s' : St} {R : Ref → Prop}
    (hR : ∀ r, R r → Root C s r)
    (hfinR : (s.cp = .ended ∨ s.cp = .chosen) → isMark s.ep →
      ∀ a e o, R (.ptr a e o) → s.mark (s.fwdA a))
    (hep : s'.ep = s.ep) (hcp : s'.cp = s.cp) (hlive : s'.live = s.live) (hfld : s'.fld = s.fld)
    (hoid : s'.oid = s.oid) (hnid : s'.nid = s.nid) (hyoung : s'.young = s.young)
    (hmark : s'.mark = s.mark) (hev : s'.ev = s.ev) (hcop : s'.cop = s.cop) (hpc : s'.pc = s.pc)
    (hrstage : s'.rstage = s.rstage)
    (hps : PinStep C s.ev s.rs s'.rs)
    (hpin : ∀ a, ¬ isMark s.ep → s.ev (C.reg a) → s.rs a = .untouched →
      (∃ e o, R (.ptr a e o)) → s'.rs a = .pinned)
    (hent : ∀ x, Entry C s' x ↔
      Entry C s x ∨ (isMark s.ep ∧ ∃ a e o, R (.ptr a e o) ∧ (Ref.ptr a e o).good s.ep = false ∧
        x = s.fwdA a))
    (hsl : ∀ u k, s'.slot u k = s.slot u k ∨ ∃ r, R r ∧ s'.slot u k = s.healR r)
    (hcl : ∀ c k, s'.cl c k = s.cl c k ∨ ∃ r, R r ∧ s'.cl c k = s.healR r)
    (hseen : ∀ u, s'.seen u ≠ s.seen u → ∀ h, s.pc u h = .idle)
    (hfslot : ∀ u k, ¬ s'.deep u k → EpGe (s'.seen u) (s'.slot u k))
    (hfcl : ∀ c k, EpGe (s'.cseen c) (s'.cl c k))
    (hr1 : s.rstage = 1 → (∀ t, ¬ s'.rack t) ∧
      ∀ c, s'.rbuf c → (∀ x, ¬ s'.buf c x) ∨ s'.cnt c ≠ s'.r0 c)
    (hrm : s.rstage ≠ 0 → (∀ c, s'.r0 c ≤ s'.cnt c) ∧ s'.rc0 ≤ s'.ccnt)
    (hr2 : s.rstage = 2 → dirty C s' ∨
      (entMarked C s' ∧ ∀ t h a f j sr v, s'.pc t h = .slow a f j sr v → ¬ s'.rack t)) :
    RInv C s' :=
  RInv.healL I (fun r h => .inl (hR r h)) hfinR hep hcp hlive hfld hoid hnid hyoung hmark hev hcop hpc hrstage hps hpin hent hsl hcl hseen hfslot hfcl hr1 hrm hr2

end Binman
