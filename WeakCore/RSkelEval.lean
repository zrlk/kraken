import WeakCore.RSkelCs

/-!
# RSkelEval — the run-time result type of each operation (`evalOp`), read off its definition
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

variable {g : G} {env : Env} {σs : List Ty} {s s' : St} {rt : Ty} {ws : List Word}

set_option hygiene false in
/-- Take an `evalOp` membership apart. -/
macro "evt" : tactic => `(tactic| (
  try simp only [evalOp, ol, Option.mem_toList, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    List.mem_map, List.mem_filterMap, List.mem_flatMap, List.mem_cons, List.mem_singleton, Option.map_eq_some_iff,
    Prod.mk.injEq, Option.pure_def, Option.some.injEq, List.not_mem_nil, Prod.exists] at h
  repeat (first
    | (simp only [List.not_mem_nil] at h)
    | split at h
    | (obtain ⟨_, _, h⟩ := h)
    | (obtain ⟨_, h⟩ := h)
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
        Prod.exists, List.mem_map, List.mem_filterMap, List.mem_flatMap, Option.mem_def] at h)
    | (obtain ⟨rfl, rfl⟩ := ‹_ = _ ∧ _ = _›)
    | (obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := ‹(_ = _ ∧ _ = _ ∧ _ = _) ∧ _ = _›)
    | (subst_vars; first
        | rfl
        | exact ⟨_, rfl⟩
        | exact ⟨_, _, ‹_›, rfl⟩
        | exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩
        | exact ⟨_, _, _, _, ‹_›, ‹_›, rfl⟩
        | exact ⟨_, _, _, ‹_›, ‹_›⟩
        | exact ⟨_, _, _, _, _, rfl, rfl⟩)
    | simp_all)))

theorem ev_atom {a : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.atom a)) : rt = ra := by evt

theorem ev_pair {a b : At} {ra rb : Ty} {wa wb : List Word} (he : evalAt env a = some (ra, wa))
    (hf : evalAt env b = some (rb, wb)) (h : (s', rt, ws) ∈ evalOp g env σs s (.pair a b)) : rt = .prod ra rb := by
  evt

theorem ev_inl {a : At} {τ ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.inl τ a)) : rt = .sum ra (close σs τ) := by evt

theorem ev_inr {a : At} {τ ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.inr τ a)) : rt = .sum (close σs τ) ra := by evt

theorem ev_int {op : Op} (hop : (∃ a b, op = .add a b) ∨ (∃ a b, op = .sub a b) ∨ (∃ a n, op = .rem a n) ∨
    (∃ o a b, op = .bits o a b) ∨ (∃ o a, op = .bit1 o a) ∨ (∃ lo hi b, op = .vmatch lo hi b) ∨
    (∃ a m, op = .band a m) ∨ (∃ a, op = .toInt a) ∨ (∃ o a b, op = .fcmp o a b))
    (h : (s', rt, ws) ∈ evalOp g env σs s op) : rt = .int := by
  rcases hop with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> evt

theorem ev_unit {op : Op} (hop : (∃ r a v t, op = .store r a v t) ∨ (∃ r a v0 v1 t, op = .stp r a v0 v1 t) ∨
    (∃ b i v, op = .stl b i v) ∨ (∃ b wi j v, op = .stlw b wi j v) ∨ (∃ f, op = .fence f) ∨
    (∃ t, op = .endBorrow t) ∨ (∃ a t, op = .claim a t))
    (h : (s', rt, ws) ∈ evalOp g env σs s op) : rt = .unit := by
  rcases hop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> evt

theorem ev_borrow {c : Cap} {a : At} (h : (s', rt, ws) ∈ evalOp g env σs s (.borrow c a)) :
    rt = .cap c (.lit 0) := by evt

theorem ev_freeze {a : At} (h : (s', rt, ws) ∈ evalOp g env σs s (.freeze a)) : rt = .cap .frz (.lit 0) := by evt

theorem ev_cvt {sg : Bool} {w : Wd} {a : At} (h : (s', rt, ws) ∈ evalOp g env σs s (.cvt sg w a)) :
    rt = .fix sg w := by evt

theorem ev_asLanes {sg : Bool} {w : Wd} {a : At} (h : (s', rt, ws) ∈ evalOp g env σs s (.asLanes sg w a)) :
    rt = .lanes sg w := by evt

theorem ev_fop {o : FOp} {a b : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.fop o a b)) : ∃ q, fixOf ra = some q ∧ rt = .fix q.1 q.2 := by
  evt

theorem ev_fop1 {o : FOp1} {a : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.fop1 o a)) : ∃ q, fixOf ra = some q ∧ rt = .fix q.1 q.2 := by
  evt

theorem ev_lane {a j : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.lane a j)) : ∃ q, lanesOf ra = some q ∧ rt = .fix q.1 q.2 := by
  evt

theorem ev_setLane {a j v : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.setLane a j v)) : ∃ q, lanesOf ra = some q ∧ rt = .lanes q.1 q.2 := by
  evt

theorem ev_ldl {b i : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {u : Ty} {q : Bool × Wd} (hb : bufElem rb = some (μ, u)) (hq : lanesOf u = some q)
    (h : (s', rt, ws) ∈ evalOp g env σs s (.ldl b i)) : rt = .fix q.1 q.2 := by
  evt

theorem ev_ldlw {b wi j : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {u : Ty} {q : Bool × Wd} (hb : bufElem rb = some (μ, u)) (hq : lanesOf u = some q)
    (h : (s', rt, ws) ∈ evalOp g env σs s (.ldlw b wi j)) : rt = .fix q.1 q.2 := by
  evt

theorem ev_ldp {acq : Bool} {a : At} {n0 n1 : String} (h : (s', rt, ws) ∈ evalOp g env σs s (.ldp acq a n0 n1)) :
    rt = .prod .int .int := by evt

theorem ev_isTy {a : At} {τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.isTy a τ)) :
    rt = .ptrOpt .pub (close σs τ) := by evt

theorem ev_null {μ : Mode} {τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.null μ τ)) :
    rt = .ptrOpt μ (close σs τ) := by evt

theorem ev_fold {a : At} {τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.fold a τ)) : rt = close σs τ := by evt

theorem ev_pack {a : At} {w : String} {τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.pack a w τ)) :
    rt = close σs τ := by evt

theorem ev_packT {a : At} {σ τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.packT a σ τ)) :
    rt = close σs τ := by evt

theorem ev_zero {τ : Ty} (h : (s', rt, ws) ∈ evalOp g env σs s (.zero τ)) : rt = close σs τ := by evt

theorem ev_validate {y : String} {ry : Ty} {wy : List Word} (he : lookupE env y = some (ry, wy))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.validate y)) : rt = ry := by evt

theorem ev_nameI {a : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.nameI a)) : rt = ra := by evt

theorem ev_fetch {o : FetchOp} {acq rel : Bool} {a v : At} {ra : Ty} {wa : List Word}
    (he : evalAt env a = some (ra, wa)) (h : (s', rt, ws) ∈ evalOp g env σs s (.fetch o acq rel a v)) :
    rt = fetchRtTy ra := by evt

theorem ev_fld {i : Nat} {a : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    {μ : Mode} {u c1 c2 : Ty} (hc : cellOf ra = some (μ, u)) (hu : unfold1 u = .prod c1 c2)
    (h : (s', rt, ws) ∈ evalOp g env σs s (.fld i a)) : rt = .loc μ (if i == 0 then c1 else c2) := by
  evt

theorem ev_load {acq : Bool} {a : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.load acq a)) :
    ∃ μ u, cellOf ra = some (μ, u) ∧ rt = if (wordOf ra).isSome then .int else u := by
  evt

theorem ev_xchg {a v : At} {ra : Ty} {wa : List Word} (he : evalAt env a = some (ra, wa))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.xchg a v)) : ∃ μ, cellOf ra = some (μ, rt) := by
  evt

theorem ev_idx {b i : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {u : Ty} (hb : bufElem rb = some (μ, u))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.idx b i)) : rt = .loc μ u := by
  evt

theorem ev_bufInit {b i v : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {n : Idx} {u : Ty} {ψ : Pred} (hb : rb = .refine (.loc μ (.array n u)) ψ)
    (h : (s', rt, ws) ∈ evalOp g env σs s (.bufInit b i v)) : ∃ j, rt = .refine (.loc μ (.array n u)) (.ini (.lit j)) := by
  subst hb
  simp only [evalOp, he, bufElem] at h
  evt

theorem ev_loadAt {b i : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.loadAt b i)) : ∃ μ, bufElem rb = some (μ, rt) := by
  evt

theorem ev_xchgAt {b i v : At} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.xchgAt b i v)) : ∃ μ, bufElem rb = some (μ, rt) := by
  evt

theorem ev_loadAtF {b i : At} {q : List Nat} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {u : Ty} (hb : bufElem rb = some (μ, u))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.loadAtF b i q)) : ∃ o, compOff u q = some (rt, o) := by
  evt

theorem ev_xchgAtF {b i v : At} {q : List Nat} {rb : Ty} {wb : List Word} (he : evalAt env b = some (rb, wb))
    {μ : Mode} {u : Ty} (hb : bufElem rb = some (μ, u))
    (h : (s', rt, ws) ∈ evalOp g env σs s (.xchgAtF b i q v)) : ∃ o, compOff u q = some (rt, o) := by
  evt

theorem ev_fnptr {f : String} {d : Decl} (hd : g.p.find? (·.name == f) = some d)
    (h : (s', rt, ws) ∈ evalOp g env σs s (.fnptr f)) :
    rt = .code d.argTy d.retTy (match d.kind with | .restricted f s ro _ => .restricted f s ro | _ => .plain) := by
  evt

theorem ev_none {op : Op} (hop : (∃ f is a ts, op = .call f is a ts) ∨ (∃ f a, op = .callc f a) ∨
    (∃ n a, op = .ext n a) ∨ (∃ t f is a T ts, op = .tcall t f is a T ts))
    (h : (s', rt, ws) ∈ evalOp g env σs s op) : False := by
  rcases hop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> simp [evalOp] at h

end RSkel
