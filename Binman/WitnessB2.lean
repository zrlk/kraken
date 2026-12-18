import Binman.WitnessB

/-!
# The hypotheses of the backstop's part (b) on a run that copies (`WitnessB2`)

A concrete infinite run satisfying every hypothesis of `BCtx`, in which every cycle evacuates
one object: one thread (`nt = 1`) on one CPU, regions of one address each (`reg = id`), thread
descriptors at odd addresses. Each period of 19 steps:

* the thread allocates an object `A` (at done, so H1 clears its region's young bit) into its
  slot 0;
* H1, the thread's checkpoint pushes `A` (its reference has the old colour), H1 completes, the
  buffer is flushed, `A` is traced (marked), the final round runs (start, observe, the thread's
  safe point, end);
* the thread drops its reference (so H3 does not pin `A`);
* choose with the evacuation set `{A}` (old objects, unmarked, are freed);
* H3, the thread's checkpoint, H3 completes; the collector copies `A` to `A + 2` and installs
  the copy; `rd` ends the copy phase.

So `copy_ends` runs a real copy and install each cycle, and `Room`, `CopyFin` and `CFair` are
exercised (`copy_real`). The thread does no loads: the mutator fairness conditions of slow
paths and heals stay vacuous.
-/

namespace Binman
namespace WitnessB2

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 2 * u + 1 }
def D : Design := { f4 := true, f5 := true }

/-- The object of this period (after its allocation). -/
def A (s : St) : Nat := 4 * s.nid

/-- The `k`-th step of a period. -/
def nx (k : Nat) (s : St) : St :=
  match k with
  | 0 => alSt C D s 0 0 (4 * s.nid + 4)
  | 1 => { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                  young := fun _ => False, rstage := 0 }
  | 2 => ckSt C s 0 (fun _ => False)
  | 3 => { s with cp := .trace }
  | 4 => { s with q := fun x => s.q x ∨ s.buf 0 x, buf := upd s.buf 0 (fun _ => False) }
  | 5 => trSt s (A s)
  | 6 => { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                  rack := fun _ => False, rbuf := fun _ => False }
  | 7 => { s with rbuf := upd s.rbuf 0 True }
  | 8 => { s with rstage := 2 }
  | 9 => { s with rack := upd s.rack 0 True }
  | 10 => { s with cp := .ended, rstage := 0 }
  | 11 => { s with slot := upd s.slot 0 (upd (s.slot 0) 0 .null) }
  | 12 => chSt C s (fun r => r = A s)
  | 13 => { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                   buf := fun _ _ => False }
  | 14 => ckSt C s 0 (fun _ => False)
  | 15 => { s with cp := .copy }
  | 16 => { s with live := upd s.live (A s + 2) True, fld := upd s.fld (A s + 2) (s.fld (A s)),
                   oid := upd s.oid (A s + 2) (s.oid (A s)), mark := upd s.mark (A s + 2) True,
                   cop := upd s.cop (A s) (some (A s + 2)) }
  | 17 => if s.rs (A s) = .untouched then
            { s with rs := upd s.rs (A s) (.moved (A s + 2)), cop := upd s.cop (A s) none }
          else { s with live := upd s.live (A s + 2) False, cop := upd s.cop (A s) none }
  | _ => { s with cp := .done }

/-- The run. -/
def ρ : Nat → St
  | 0 => init
  | n + 1 => nx (n % 19) (ρ n)

/-- What holds at every step. -/
structure Com (s : St) : Prop where
  pc : ∀ t h, s.pc t h = .idle
  deep : ∀ t i, ¬ s.deep t i
  parked : ∀ t, ¬ s.parked t
  cpu : ∀ t, s.cpu t = 0
  cl : ∀ c k, s.cl c k = .null
  sc : s.sc = none
  slot : ∀ t i, (t ≠ 0 ∨ i ≠ 0) → s.slot t i = .null
  live : ∀ a, s.live a → a < 4 * s.nid + 4
  ev : ∀ r, s.ev r → r < 4 * s.nid + 4
  cop : ∀ a b, s.cop a = some b → a < 4 * s.nid + 4
  rs : ∀ a, s.rs a ≠ .untouched → a < 4 * s.nid + 4
  buf : ∀ c, c ≠ 0 → ∀ a, ¬ s.buf c a

/-- The thread and its CPU have acknowledged the current epoch. -/
def E (s : St) : Prop := s.seen 0 = s.ep ∧ s.cseen 0 = s.ep
/-- Both are one epoch behind. -/
def E1 (s : St) : Prop := s.seen 0 + 1 = s.ep ∧ s.cseen 0 + 1 = s.ep

def NoBQ (s : St) : Prop := (∀ c a, ¬ s.buf c a) ∧ ∀ a, ¬ s.q a

/-- The state before marking: the object, unmarked and fresh. -/
def Pre (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ s.rs (A s) = .untouched ∧ (∀ f, s.fld (A s) f = .null) ∧
  (∀ a, s.cop a = none)

/-- The state in the marking epoch before choose: nothing young, `A` marked. -/
def Mk (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ s.rs (A s) = .untouched ∧ (∀ a, s.cop a = none) ∧
  (∀ r, ¬ s.young r) ∧ s.mark (A s) ∧ s.ep % 2 = 1

/-- The state after choose: the evacuation set is `{A}`, `A` marked. -/
def Ev (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ (∀ r, s.ev r ↔ r = A s) ∧ s.mark (A s) ∧ s.slot 0 0 = .null

/-- What holds at position `k` of a period. -/
def Ph (k : Nat) (s : St) : Prop :=
  match k with
  | 0 => s.cp = .done ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ s.slot 0 0 = .null ∧ NoBQ s ∧
      ∀ a, s.cop a = none
  | 1 => s.cp = .done ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Pre s ∧
      ∃ o, s.slot 0 0 = .ptr (A s) s.ep o
  | 2 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E1 s ∧ s.ep % 2 = 1 ∧ NoBQ s ∧ Pre s ∧
      (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧
      (∃ e o, s.slot 0 0 = .ptr (A s) e o ∧ e + 1 = s.ep)
  | 3 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a)
  | 4 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a)
  | 5 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ c a, ¬ s.buf c a) ∧
      (∀ a, s.q a ↔ a = A s) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a)
  | 6 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s
  | 7 => s.cp = .trace ∧ s.rstage = 1 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0
  | 8 => s.cp = .trace ∧ s.rstage = 1 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0 ∧ s.rbuf 0
  | 9 => s.cp = .trace ∧ s.rstage = 2 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0
  | 10 => s.cp = .trace ∧ s.rstage = 2 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0 ∧ s.rack 0
  | 11 => s.cp = .ended ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s
  | 12 => s.cp = .ended ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.slot 0 0 = .null
  | 13 => s.cp = .chosen ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 14 => s.cp = .h3wait ∧ s.rstage = 0 ∧ E1 s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 15 => s.cp = .h3wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 16 => s.cp = .copy ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 17 => s.cp = .copy ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧
      (∀ r, s.ev r ↔ r = A s) ∧ s.mark (A s) ∧ s.slot 0 0 = .null ∧
      s.rs (A s) = .untouched ∧ (∀ a, s.cop a = if a = A s then some (A s + 2) else none)
  | _ => s.cp = .copy ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧
      (∀ r, s.ev r ↔ r = A s) ∧ s.mark (A s) ∧ s.slot 0 0 = .null ∧
      s.rs (A s) = .moved (A s + 2) ∧ (∀ a, s.cop a = none)

/-! ## Root heals with no pointer, and in a marking epoch -/

theorem hb_rs_np {s : St} {R : Ref → Prop} {c : Nat} (h : ∀ a e o, ¬ R (.ptr a e o)) :
    (healToBuf C s R c).rs = s.rs := by
  funext a; simp [healToBuf, pinSet, h]

theorem hb_rs_mk {s : St} {R : Ref → Prop} {c : Nat} (hm : s.ep % 2 = 1) :
    (healToBuf C s R c).rs = s.rs := by
  funext a; simp [healToBuf, pinSet, isMark, hm]

theorem hb_buf_np {s : St} {R : Ref → Prop} {c : Nat} (h : ∀ a e o, ¬ R (.ptr a e o)) :
    (healToBuf C s R c).buf = s.buf := by
  simp only [healToBuf]
  split
  · funext d x
    by_cases hd : d = c
    · subst hd; simp [upd, pushSet, h]
    · simp [upd, hd]
  · rfl

theorem hb_buf_rel {s : St} {R : Ref → Prop} {c : Nat} (hm : s.ep % 2 = 0) :
    (healToBuf C s R c).buf = s.buf := by
  simp only [healToBuf]
  rw [if_neg (by simp [isMark]; omega)]

theorem cl_np {s : St} {c : Nat} (hcl : ∀ c k, s.cl c k = .null) :
    ∀ a e o, ¬ (fun r => ∃ k, s.cl c k = r) (.ptr a e o) := by
  rintro a e o ⟨k, hk⟩; rw [hcl] at hk; cases hk

theorem ack_rs {s : St} {c : Nat} (hcl : ∀ c k, s.cl c k = .null) : (ackSt C s c).rs = s.rs := by
  unfold ackSt; split
  · exact hb_rs_np (c := c) (cl_np hcl)
  · rfl

theorem ack_buf {s : St} {c : Nat} (hcl : ∀ c k, s.cl c k = .null) :
    (ackSt C s c).buf = s.buf := by
  unfold ackSt; split
  · exact hb_buf_np (c := c) (cl_np hcl)
  · rfl

theorem ack_cl {s : St} {c : Nat} (hcl : ∀ c k, s.cl c k = .null) :
    ∀ d k, (ackSt C s c).cl d k = .null := by
  intro d k
  unfold ackSt; split
  · simp only [upd]; split
    · rename_i h; subst h; simp [hcl, St.healR]
    · exact hcl d k
  · exact hcl d k

theorem ck_cl {s : St} {t : Nat} (hcl : ∀ c k, s.cl c k = .null) :
    ∀ d k, (ckSt C s t (fun _ => False)).cl d k = .null := by
  intro d k
  have : (ckSt C s t (fun _ => False)).cl = (ackSt C s (s.cpu t)).cl := by
    simp [ckSt, healToBuf]
  rw [this]; exact ack_cl hcl d k

theorem ck_slot {s : St} {t u i : Nat} :
    (ckSt C s t (fun _ => False)).slot u i =
      if u = t then s.healR (s.slot t i) else s.slot u i := by
  simp only [ckSt, upd]; split
  · rename_i h; subst h; simp
  · rfl

theorem ck_rs_np {s : St} {t : Nat} (hcl : ∀ c k, s.cl c k = .null)
    (hsl : ∀ i, s.slot t i = .null) : (ckSt C s t (fun _ => False)).rs = s.rs := by
  have : (ckSt C s t (fun _ => False)).rs =
      (healToBuf C (ackSt C s (s.cpu t)) (fun r => ∃ i, ¬ False ∧ s.slot t i = r) (s.cpu t)).rs :=
    rfl
  rw [this, hb_rs_np, ack_rs hcl]
  rintro a e o ⟨i, -, hi⟩; rw [hsl] at hi; cases hi

theorem ck_buf_rel {s : St} {t : Nat} (hcl : ∀ c k, s.cl c k = .null) (hm : s.ep % 2 = 0) :
    (ckSt C s t (fun _ => False)).buf = s.buf := by
  have : (ckSt C s t (fun _ => False)).buf =
      (healToBuf C (ackSt C s (s.cpu t)) (fun r => ∃ i, ¬ False ∧ s.slot t i = r) (s.cpu t)).buf :=
    rfl
  rw [this, hb_buf_rel (by simpa using hm), ack_buf hcl]

theorem ck_rs_mk {s : St} {t : Nat} (hcl : ∀ c k, s.cl c k = .null) (hm : s.ep % 2 = 1) :
    (ckSt C s t (fun _ => False)).rs = s.rs := by
  have : (ckSt C s t (fun _ => False)).rs =
      (healToBuf C (ackSt C s (s.cpu t)) (fun r => ∃ i, ¬ False ∧ s.slot t i = r) (s.cpu t)).rs :=
    rfl
  rw [this, hb_rs_mk (by simpa using hm), ack_rs hcl]

/-- The marking checkpoint of thread 0 pushes `a`, the only object its slots name, with an old
colour. -/
theorem ck_buf_mk {s : St} {a e o : Nat} (K : Com s) (hm : s.ep % 2 = 1)
    (h0 : s.slot 0 0 = .ptr a e o) (he : e + 1 = s.ep) (hu : s.rs a = .untouched) :
    ∀ d x, (ckSt C s 0 (fun _ => False)).buf d x ↔ s.buf d x ∨ (d = 0 ∧ x = a) := by
  have hR : ∀ a' e' o', (∃ i, ¬ False ∧ s.slot 0 i = .ptr a' e' o') ↔ (a' = a ∧ e' = e ∧ o' = o) := by
    intro a' e' o'
    constructor
    · rintro ⟨i, -, hi⟩
      by_cases hi0 : i = 0
      · subst hi0; rw [h0] at hi; cases hi; exact ⟨rfl, rfl, rfl⟩
      · rw [K.slot 0 i (.inr hi0)] at hi; cases hi
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨0, id, h0⟩
  have hg : (Ref.ptr a e o).good s.ep = false := by
    simp only [Ref.good, colOf]
    have h1 : e % 2 = 0 := by omega
    rw [if_pos h1, if_neg (by omega)]
    split <;> rfl
  have : (ckSt C s 0 (fun _ => False)).buf =
      (healToBuf C (ackSt C s (s.cpu 0)) (fun r => ∃ i, ¬ False ∧ s.slot 0 i = r) (s.cpu 0)).buf :=
    rfl
  intro d x
  rw [this, K.cpu 0]
  simp only [healToBuf, ackSt_ep]
  rw [if_pos (by simp [isMark, hm]), ack_buf K.cl]
  simp only [upd]
  by_cases hd : d = 0
  · subst hd
    simp only [if_true, pushSet, isMark, hm, true_and, ackSt_ep]
    have key : (s.buf 0 x ∨ ∃ a' e' o', ((∃ i, ¬ False ∧ s.slot 0 i = .ptr a' e' o') ∧
        (Ref.ptr a' e' o').good s.ep = false) ∧ x = (ackSt C s 0).fwdA a') ↔ (s.buf 0 x ∨ x = a) := by
      constructor
      · rintro (h | ⟨a', e', o', ⟨hr, hgd⟩, hx⟩)
        · exact .inl h
        · obtain ⟨rfl, rfl, rfl⟩ := (hR a' e' o').1 hr
          refine .inr ?_
          rw [hx]; simp [St.fwdA, fwdR, ack_rs K.cl, hu]
      · rintro (h | rfl)
        · exact .inl h
        · refine .inr ⟨x, e, o, ⟨(hR x e o).2 ⟨rfl, rfl, rfl⟩, hg⟩, ?_⟩
          simp [St.fwdA, fwdR, ack_rs K.cl, hu]
    simpa using key
  · simp [hd]

/-! ## The invariant, step by step -/

macro "comK" K:ident : tactic => `(tactic| exact ⟨($K).pc, ($K).deep, ($K).parked, ($K).cpu,
  ($K).cl, ($K).sc, ($K).slot, ($K).live, ($K).ev, ($K).cop, ($K).rs, ($K).buf⟩)

variable {s : St}

theorem nt1 {t : Nat} (h : t < C.nt) : t = 0 := by simp [C] at h; omega
theorem nc1 {c : Nat} (h : c < C.nc) : c = 0 := by simp [C] at h; omega

theorem hs_of (hE : E s) : s.hsDone C :=
  ⟨fun t ht _ => by rw [nt1 ht]; exact hE.1, fun c hc => by rw [nc1 hc]; exact hE.2⟩

theorem ctx (K : Com s) (hE : E s) : s.ctxOK C 0 false :=
  ⟨⟨by decide, K.parked 0, by rw [K.cpu]; decide, by rw [K.cpu, hE.1, hE.2]⟩, K.pc 0 false,
    fun _ => K.pc 0 true⟩

theorem deep_upd (K : Com s) : ∀ t i, ¬ upd s.deep 0 (fun _ => False) t i := by
  intro t i h
  by_cases ht : t = 0
  · subst ht; simp [upd] at h
  · rw [upd_ne _ _ ht] at h; exact K.deep t i h

theorem t0 (K : Com s) (P : Ph 0 s) : Com (nx 0 s) ∧ Ph 1 (nx 0 s) := by
  obtain ⟨hcp, hr0, hE, hev, hsl, ⟨hb, hq⟩, hco⟩ := P
  have hodd : ¬ s.ep % 2 = 1 := by omega
  have hbuf : (nx 0 s).buf = s.buf := by simp [nx, alSt, isMark, hodd]
  have hlive : ∀ a, (nx 0 s).live a → a ≤ 4 * s.nid + 4 := by
    intro a ha
    by_cases hab : a = 4 * s.nid + 4
    · omega
    · have : s.live a := by simpa [nx, alSt, upd, hab] using ha
      have := K.live a this; omega
  have hnid : (nx 0 s).nid = s.nid + 1 := rfl
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, fun t i h => ?_, fun a ha => ?_,
    fun r hr => ?_, fun a b h => ?_, fun a h => ?_, fun c hc a => ?_⟩, ?_⟩
  · by_cases ht : t = 0
    · subst ht
      have hi : i ≠ 0 := by omega
      simp only [nx, alSt, upd, if_true, hi, if_false]; exact K.slot 0 i (.inr hi)
    · simp only [nx, alSt, upd, ht, if_false]; exact K.slot t i (.inl ht)
  · have := hlive a ha; rw [hnid]; omega
  · have := K.ev r hr; rw [hnid]; omega
  · have := K.cop a b h; rw [hnid]; omega
  · have := K.rs a h; rw [hnid]; omega
  · rw [hbuf]; exact K.buf c hc a
  · refine ⟨hcp, hr0, hE, hev, ⟨by rw [hbuf]; exact hb, hq⟩, ⟨fun a ha => ?_, ?_, fun f => ?_, hco⟩,
      ⟨s.nid, ?_⟩⟩
    · have := hlive a ha; simp only [A, hnid]; omega
    · show s.rs (4 * (s.nid + 1)) = .untouched
      refine Classical.byContradiction fun h => ?_
      have := K.rs _ h; omega
    · show upd s.fld (4 * s.nid + 4) (fun _ => .null) (4 * (s.nid + 1)) f = .null
      rw [show 4 * (s.nid + 1) = 4 * s.nid + 4 by omega]; simp
    · show upd s.slot 0 (upd (s.slot 0) 0 (.ptr (4 * s.nid + 4) (s.cseen (s.cpu 0)) s.nid)) 0 0 =
        .ptr (4 * (s.nid + 1)) s.ep s.nid
      rw [K.cpu, hE.2, show 4 * (s.nid + 1) = 4 * s.nid + 4 by omega]; simp

theorem t1 (K : Com s) (P : Ph 1 s) : Com (nx 1 s) ∧ Ph 2 (nx 1 s) := by
  obtain ⟨hcp, hr0, hE, hev, hbq, hpre, o, hsl⟩ := P
  refine ⟨by comK K, rfl, rfl, ⟨?_, ?_⟩, ?_, hbq, hpre, fun _ h => h, fun _ h => h,
    ⟨s.ep, o, hsl, rfl⟩⟩
  · show s.seen 0 + 1 = s.ep + 1; rw [hE.1]
  · show s.cseen 0 + 1 = s.ep + 1; rw [hE.2]
  · show (s.ep + 1) % 2 = 1; omega

theorem t2 (K : Com s) (P : Ph 2 s) : Com (nx 2 s) ∧ Ph 3 (nx 2 s) := by
  obtain ⟨hcp, hr0, hE, hev, ⟨hb, hq⟩, ⟨hl, hu, hf, hco⟩, hy, hm, e, o, hsl, he⟩ := P
  have hB := ck_buf_mk K hev hsl he hu
  have hrs := ck_rs_mk (t := 0) K.cl hev
  have hcs : (nx 2 s).cseen 0 = (nx 2 s).ep := by
    show (ckSt C s 0 (fun _ => False)).cseen 0 = (ckSt C s 0 (fun _ => False)).ep
    rw [ckSt_ep, ckSt_cseen, K.cpu]; exact ackSt_cseen_at (by have := hE.2; omega)
  refine ⟨⟨fun t h => ?_, deep_upd K, fun t => ?_, fun t => ?_, ck_cl K.cl, ?_,
    fun t i h => ?_, fun a ha => ?_, fun r hr => ?_, fun a b h => ?_, fun a h => ?_,
    fun c hc a h => ?_⟩, ?_⟩
  · show (ckSt C s 0 _).pc t h = _; rw [ckSt_pc]; exact K.pc t h
  · show ¬ (ckSt C s 0 _).parked t; rw [ckSt_parked]; exact K.parked t
  · show (ckSt C s 0 _).cpu t = 0; rw [ckSt_cpu]; exact K.cpu t
  · show (ckSt C s 0 _).sc = none; rw [ckSt_sc]; exact K.sc
  · show (ckSt C s 0 _).slot t i = .null
    rw [ck_slot]; split
    · rename_i ht; subst ht
      rw [K.slot 0 i (by omega)]; rfl
    · rename_i ht; exact K.slot t i (.inl ht)
  · show a < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.live a (by simpa [nx] using ha)
  · show r < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.ev r (by simpa [nx] using hr)
  · show a < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.cop a b (by simpa [nx] using h)
  · show a < 4 * (ckSt C s 0 _).nid + 4
    rw [ckSt_nid]; exact K.rs a (by rw [← hrs]; exact h)
  · rcases (hB c a).1 h with h' | ⟨h', _⟩
    · exact K.buf c hc a h'
    · exact hc h'
  · refine ⟨by simp [nx, hcp], by simp [nx, hr0], ⟨?_, hcs⟩, by simp [nx, hev], fun a => ?_,
      by simpa [nx] using hq, ⟨?_, ?_, ?_, by simpa [nx] using hco⟩, by simpa [nx] using hy,
      by simpa [nx] using hm⟩
    · show (ckSt C s 0 _).seen 0 = (ckSt C s 0 _).ep; simp
    · show (ckSt C s 0 _).buf 0 a ↔ a = 4 * (ckSt C s 0 _).nid
      rw [hB 0 a, ckSt_nid]; simp [A, hb]
    · intro a ha; simpa [A, nx] using hl a (by simpa [nx] using ha)
    · show (ckSt C s 0 _).rs (4 * (ckSt C s 0 _).nid) = _; rw [hrs, ckSt_nid]; exact hu
    · intro f; simpa [A, nx] using hf f

theorem t3 (K : Com s) (P : Ph 3 s) : Com (nx 3 s) ∧ Ph 4 (nx 3 s) := by
  obtain ⟨_, hr0, hE, hev, hb, hq, hpre, hy, hm⟩ := P
  exact ⟨by comK K, rfl, hr0, hE, hev, hb, hq, hpre, hy, hm⟩

theorem t4 (K : Com s) (P : Ph 4 s) : Com (nx 4 s) ∧ Ph 5 (nx 4 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, hpre, hy, hm⟩ := P
  have hB : ∀ c a, ¬ (nx 4 s).buf c a := by
    intro c a h
    by_cases hc : c = 0
    · subst hc; simp [nx, upd] at h
    · have : s.buf c a := by simpa [nx, upd, hc] using h
      exact K.buf c hc a this
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs,
    fun c _ a => hB c a⟩, hcp, hr0, hE, hev, hB, fun a => ?_, hpre, hy, hm⟩
  show s.q a ∨ s.buf 0 a ↔ a = A s
  rw [hb a]; constructor
  · rintro (h | h); exact absurd h (hq a); exact h
  · exact .inr

theorem t5 (K : Com s) (P : Ph 5 s) : Com (nx 5 s) ∧ Ph 6 (nx 5 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, hf, hco⟩, hy, hm⟩ := P
  have hr : nx 5 s = { s with
      q := fun y => (y ≠ A s ∧ s.q y) ∨ pushSet s (fun r => ∃ f,
        (s.fld (A s) f).good s.ep = false ∧ s.fld (A s) f = r) y
      mark := upd s.mark (A s) True
      fld := upd s.fld (A s) (fun f => if (s.fld (A s) f).good s.ep = false then
        s.healR (s.fld (A s) f) else s.fld (A s) f)
      ccnt := if ∃ f, (s.fld (A s) f).good s.ep = false then s.ccnt + 1 else s.ccnt } :=
    if_neg (hm (A s))
  rw [hr]
  refine ⟨by comK K, hcp, hr0, hE, ⟨hb, fun a ha => ?_⟩, hl, hu, hco, hy,
    by show upd s.mark (A s) True (A s); simp, hev⟩
  rcases ha with ⟨hne, hqa⟩ | ⟨_, a', e', o', ⟨f, _, hfa⟩, _⟩
  · exact hne ((hq a).1 hqa)
  · rw [hf f] at hfa; cases hfa

theorem t6 (K : Com s) (P : Ph 6 s) : Com (nx 6 s) ∧ Ph 7 (nx 6 s) := by
  obtain ⟨hcp, _, hE, hbq, hmk⟩ := P
  exact ⟨by comK K, hcp, rfl, hE, hbq, hmk, rfl, rfl⟩

theorem t7 (K : Com s) (P : Ph 7 s) : Com (nx 7 s) ∧ Ph 8 (nx 7 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk, hc, hcc⟩ := P
  exact ⟨by comK K, hcp, hr, hE, hbq, hmk, hc, hcc, by simp [nx, upd]⟩

theorem t8 (K : Com s) (P : Ph 8 s) : Com (nx 8 s) ∧ Ph 9 (nx 8 s) := by
  obtain ⟨hcp, _, hE, hbq, hmk, hc, hcc, _⟩ := P
  exact ⟨by comK K, hcp, rfl, hE, hbq, hmk, hc, hcc⟩

theorem t9 (K : Com s) (P : Ph 9 s) : Com (nx 9 s) ∧ Ph 10 (nx 9 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk, hc, hcc⟩ := P
  exact ⟨by comK K, hcp, hr, hE, hbq, hmk, hc, hcc, by simp [nx, upd]⟩

theorem t10 (K : Com s) (P : Ph 10 s) : Com (nx 10 s) ∧ Ph 11 (nx 10 s) := by
  obtain ⟨_, _, hE, hbq, hmk, _⟩ := P
  exact ⟨by comK K, rfl, rfl, hE, hbq, hmk⟩

theorem t11 (K : Com s) (P : Ph 11 s) : Com (nx 11 s) ∧ Ph 12 (nx 11 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, fun t i h => ?_, K.live, K.ev, K.cop,
    K.rs, K.buf⟩, hcp, hr, hE, hbq, hmk, by simp [nx, upd]⟩
  by_cases ht : t = 0
  · subst ht
    have hi : i ≠ 0 := by omega
    simp only [nx, upd, if_true, hi, if_false]; exact K.slot 0 i (.inr hi)
  · simp only [nx, upd, ht, if_false]; exact K.slot t i (.inl ht)

theorem t12 (K : Com s) (P : Ph 12 s) : Com (nx 12 s) ∧ Ph 13 (nx 12 s) := by
  obtain ⟨_, hr, hE, hbq, ⟨hl, _, hco, hy, hmA, hev⟩, hsl⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, fun a ha => K.live a ha.1,
    fun r hr => ?_, K.cop, fun a h => absurd rfl h, K.buf⟩, rfl, hr, hE, hev, hbq,
    ⟨fun a ha => hl a ha.1, fun _ => Iff.rfl, hmA, hsl⟩, fun _ => rfl, hco⟩
  have : r = 4 * s.nid := hr
  show r < 4 * s.nid + 4
  omega

theorem t13 (K : Com s) (P : Ph 13 s) : Com (nx 13 s) ∧ Ph 14 (nx 13 s) := by
  obtain ⟨_, hr, hE, hev, _, hEv, hrs, hco⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs,
    fun _ _ _ h => h⟩, rfl, hr, ⟨?_, ?_⟩, ?_, ⟨fun _ _ h => h, fun _ h => h⟩, hEv, hrs, hco⟩
  · show s.seen 0 + 1 = s.ep + 1; rw [hE.1]
  · show s.cseen 0 + 1 = s.ep + 1; rw [hE.2]
  · show (s.ep + 1) % 2 = 0; omega

theorem t14 (K : Com s) (P : Ph 14 s) : Com (nx 14 s) ∧ Ph 15 (nx 14 s) := by
  obtain ⟨hcp, hr, hE, hev, ⟨hb, hq⟩, ⟨hl, hevs, hmA, hsl⟩, hrs, hco⟩ := P
  have hsl0 : ∀ i, s.slot 0 i = .null := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hsl
    · exact K.slot 0 i (.inr hi)
  have hR := ck_rs_np (t := 0) K.cl hsl0
  have hB := ck_buf_rel (t := 0) K.cl hev
  have hcs : (nx 14 s).cseen 0 = (nx 14 s).ep := by
    show (ckSt C s 0 (fun _ => False)).cseen 0 = (ckSt C s 0 (fun _ => False)).ep
    rw [ckSt_ep, ckSt_cseen, K.cpu]; exact ackSt_cseen_at (by have := hE.2; omega)
  have hS : ∀ t i, (nx 14 s).slot t i = s.slot t i := by
    intro t i
    show (ckSt C s 0 _).slot t i = _
    rw [ck_slot]; split
    · rename_i ht; subst ht; rw [hsl0 i]; rfl
    · rfl
  refine ⟨⟨fun t h => ?_, deep_upd K, fun t => ?_, fun t => ?_, ck_cl K.cl, ?_,
    fun t i h => by rw [hS]; exact K.slot t i h, fun a ha => ?_, fun r hr => ?_,
    fun a b h => ?_, fun a h => ?_, fun c hc a h => ?_⟩, ?_⟩
  · show (ckSt C s 0 _).pc t h = _; rw [ckSt_pc]; exact K.pc t h
  · show ¬ (ckSt C s 0 _).parked t; rw [ckSt_parked]; exact K.parked t
  · show (ckSt C s 0 _).cpu t = 0; rw [ckSt_cpu]; exact K.cpu t
  · show (ckSt C s 0 _).sc = none; rw [ckSt_sc]; exact K.sc
  · show a < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.live a (by simpa [nx] using ha)
  · show r < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.ev r (by simpa [nx] using hr)
  · show a < 4 * (ckSt C s 0 _).nid + 4; rw [ckSt_nid]; exact K.cop a b (by simpa [nx] using h)
  · show a < 4 * (ckSt C s 0 _).nid + 4
    rw [ckSt_nid]; exact K.rs a (by rw [← hR]; exact h)
  · exact K.buf c hc a (by rw [← hB]; exact h)
  · refine ⟨by simp [nx, hcp], by simp [nx, hr], ⟨?_, hcs⟩, by simp [nx, hev],
      ⟨fun c a h => hb c a (by rw [← hB]; exact h), by simpa [nx] using hq⟩,
      ⟨fun a ha => ?_, fun r => ?_, by simpa [nx, A] using hmA, by rw [hS]; exact hsl⟩,
      fun a => by show (ckSt C s 0 _).rs a = _; rw [hR]; exact hrs a, by simpa [nx] using hco⟩
    · show (ckSt C s 0 _).seen 0 = (ckSt C s 0 _).ep; simp
    · simpa [A, nx] using hl a (by simpa [nx] using ha)
    · simpa [A, nx] using hevs r

theorem t15 (K : Com s) (P : Ph 15 s) : Com (nx 15 s) ∧ Ph 16 (nx 15 s) := by
  obtain ⟨_, hr, hE, hev, hbq, hEv, hrs, hco⟩ := P
  exact ⟨by comK K, rfl, hr, hE, hev, hbq, hEv, hrs, hco⟩

theorem t16 (K : Com s) (P : Ph 16 s) : Com (nx 16 s) ∧ Ph 17 (nx 16 s) := by
  obtain ⟨hcp, hr, hE, hev, hbq, ⟨hl, hevs, hmA, hsl⟩, hrs, hco⟩ := P
  have hA : A s = 4 * s.nid := rfl
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, fun a ha => ?_, K.ev,
    fun a b h => ?_, K.rs, K.buf⟩, hcp, hr, hE, hev, hbq, hevs, ?_, hsl, hrs _, fun a => ?_⟩
  · by_cases hab : a = A s + 2
    · show a < 4 * s.nid + 4; omega
    · exact K.live a (by simpa [nx, upd, hab] using ha)
  · by_cases hab : a = A s
    · show a < 4 * s.nid + 4; omega
    · exact K.cop a b (by simpa [nx, upd, hab] using h)
  · show upd s.mark (A s + 2) True (A s); rw [upd_ne _ _ (by omega)]; exact hmA
  · show upd s.cop (A s) (some (A s + 2)) a = if a = A s then some (A s + 2) else none
    by_cases hab : a = A s
    · subst hab; simp
    · simp [upd, hab, hco]

theorem t17 (K : Com s) (P : Ph 17 s) : Com (nx 17 s) ∧ Ph 18 (nx 17 s) := by
  obtain ⟨hcp, hr, hE, hev, hbq, hevs, hmA, hsl, hu, hco⟩ := P
  have hA : A s = 4 * s.nid := rfl
  have h : nx 17 s = { s with
      rs := upd s.rs (A s) (.moved (A s + 2))
      cop := upd s.cop (A s) none } := if_pos hu
  rw [h]
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev,
    fun a b h => ?_, fun a h => ?_, K.buf⟩, hcp, hr, hE, hev, hbq, hevs, hmA, hsl,
    by show upd s.rs (A s) (.moved (A s + 2)) (A s) = .moved (A s + 2); simp, fun a => ?_⟩
  · by_cases hab : a = A s
    · subst hab; simp at h
    · exact K.cop a b (by simpa [upd, hab] using h)
  · by_cases hab : a = A s
    · show a < 4 * s.nid + 4; omega
    · exact K.rs a (by simpa [upd, hab] using h)
  · by_cases hab : a = A s
    · subst hab; simp
    · have := hco a; simp only [hab, if_false] at this; simp [upd, hab, this]

theorem t18 (K : Com s) (P : Ph 18 s) : Com (nx 18 s) ∧ Ph 0 (nx 18 s) := by
  obtain ⟨_, hr, hE, hev, hbq, _, _, hsl, _, hco⟩ := P
  exact ⟨by comK K, rfl, hr, hE, hev, hsl, hbq, hco⟩

theorem com_init : Com init := by
  constructor <;> simp [init]

theorem inv : ∀ n, Com (ρ n) ∧ Ph (n % 19) (ρ n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨com_init, ?_⟩
    show Ph 0 init
    exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨fun _ _ h => h, fun _ h => h⟩, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨K, P⟩ := ih
    show Com (nx (n % 19) (ρ n)) ∧ Ph ((n + 1) % 19) (nx (n % 19) (ρ n))
    rw [Nat.add_mod]
    have hk : n % 19 < 19 := Nat.mod_lt _ (by decide)
    generalize n % 19 = k at hk P ⊢
    generalize ρ n = s at K P ⊢
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 := by omega
    · exact t0 K P
    · exact t1 K P
    · exact t2 K P
    · exact t3 K P
    · exact t4 K P
    · exact t5 K P
    · exact t6 K P
    · exact t7 K P
    · exact t8 K P
    · exact t9 K P
    · exact t10 K P
    · exact t11 K P
    · exact t12 K P
    · exact t13 K P
    · exact t14 K P
    · exact t15 K P
    · exact t16 K P
    · exact t17 K P
    · exact t18 K P

theorem com (n : Nat) : Com (ρ n) := (inv n).1

theorem ph {n k : Nat} (h : n % 19 = k) : Ph k (ρ n) := h ▸ (inv n).2

/-! ## The run -/

theorem steps (n : Nat) : ∃ l, Step C D (ρ n) l (ρ (n + 1)) := by
  show ∃ l, Step C D (ρ n) l (nx (n % 19) (ρ n))
  have K := com n
  have P := (inv n).2
  have hk : n % 19 < 19 := Nat.mod_lt _ (by decide)
  generalize n % 19 = k at hk P ⊢
  generalize ρ n = s at K P ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  · obtain ⟨_, _, hE, _, _, _, _⟩ := P
    exact ⟨_, Step.al s 0 0 (4 * s.nid + 4) (ctx K hE) (K.deep 0 0)
      ⟨fun h => by have := K.live _ h; omega,
       fun h => by have := K.ev (4 * s.nid + 4) h; omega⟩
      (fun u h => by simp [C] at h; omega)⟩
  · obtain ⟨hcp, _, hE, _, _, ⟨_, _, _, hco⟩, _⟩ := P
    exact ⟨_, Step.h1 s hcp (hs_of hE) hco⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (K.pc 0 false) (K.pc 0 true) (by have := hE.1; omega) (K.deep 0)
      (fun u _ _ => ⟨K.pc u false, K.pc u true⟩)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h1c s hcp (hs_of hE)⟩
  · exact ⟨_, Step.fl s 0 (by decide)⟩
  · obtain ⟨hcp, _, _, _, _, hq, _⟩ := P
    exact ⟨_, Step.tr s (A s) hcp ((hq _).2 rfl) rfl K.sc⟩
  · obtain ⟨hcp, hr0, _⟩ := P
    exact ⟨_, Step.rS s hcp hr0⟩
  · obtain ⟨_, hr, _, hbq, _⟩ := P
    exact ⟨_, Step.rB5 s 0 rfl hr (by decide) (hbq.1 0)⟩
  · obtain ⟨_, hr, hE, hbq, _, _, _, hrb⟩ := P
    exact ⟨_, Step.rQ5 s rfl hr (fun c hc => by rw [nc1 hc]; exact hrb) hbq.2
      (fun t ht => by rw [nt1 ht]; exact ⟨hE.1, K.deep 0⟩)⟩
  · obtain ⟨_, hr, _⟩ := P
    exact ⟨_, Step.rA5 s 0 rfl hr (by decide) (.inr ⟨K.pc 0 false, K.pc 0 true⟩)⟩
  · obtain ⟨_, hr, _, _, _, hc0, hcc, hrk⟩ := P
    exact ⟨_, Step.rE5 s rfl hr (fun t ht => by rw [nt1 ht]; exact hrk)
      (fun c hc => by rw [nc1 hc]; exact hc0) hcc K.sc⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.nul s 0 false 0 (ctx K hE) (K.deep 0 0)⟩
  · obtain ⟨hcp, _, _, _, ⟨_, _, _, hy, _⟩, _⟩ := P
    exact ⟨_, Step.ch s (fun r => r = A s) hcp (fun r _ => hy r)
      (fun r hr u => by
        have : r = 4 * s.nid := hr
        show 2 * u + 1 ≠ r; omega)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h3 s hcp (hs_of hE)⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (K.pc 0 false) (K.pc 0 true) (by have := hE.1; omega) (K.deep 0)
      (fun u _ _ => ⟨K.pc u false, K.pc u true⟩)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h3c s hcp (hs_of hE)⟩
  · obtain ⟨hcp, _, _, _, _, ⟨hl, hevs, hmA, _⟩, hrs, hco⟩ := P
    exact ⟨_, Step.cpy s (A s) (A s + 2) hcp ((hevs (A s)).2 rfl) hmA (hrs _) (hco _)
      ⟨fun h => by have := hl _ h; omega, fun h => by have := (hevs (A s + 2)).1 h; omega⟩
      (fun u h => by simp [C, A] at h; omega)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, hco⟩ := P
    exact ⟨_, Step.ins s (A s) (A s + 2) (by rw [hco]; simp)⟩
  · obtain ⟨hcp, _, _, _, _, hevs, _, _, hmv, hco⟩ := P
    exact ⟨_, Step.rd s hcp (fun x hx _ h => by
      rw [show x = A s from (hevs x).1 hx, hmv] at h; cases h) hco⟩

theorem run : Run C D ρ := ⟨.init, steps⟩

/-! ## Fairness and the other hypotheses -/

theorem io {k : Nat} (hk : k < 19) {tk : Nat → Prop} (h : ∀ n, n % 19 = k → tk n) :
    InfOft tk :=
  fun N => ⟨19 * N + k, by omega, h _ (by omega)⟩

theorem dis_at {k : Nat} (hk : k < 19) {en : Nat → Prop} (h : ∀ n, n % 19 = k → ¬ en n)
    {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis (io hk h)

theorem dis_all {en : Nat → Prop} (h : ∀ n, ¬ en n) {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis fun N => ⟨N, Nat.le_refl _, h N⟩

theorem slow_dis (t : Nat) (h : Bool) {P : Pc} (hP : P ≠ .idle) {tk : Nat → Prop} :
    WFair (fun n => (ρ n).pc t h = P) tk :=
  dis_all fun n e => hP (by rw [← e, (com n).pc])

/-- **The hypotheses of part (b) hold on a run that copies.** -/
theorem bctx : BCtx C D ρ := by
  refine ⟨rfl, rfl, rfl, by decide, run, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- MFair
  · intro t h a f j sr x e o; exact slow_dis t h (by simp)
  · intro t h a f j sr v w; exact slow_dis t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t _; exact dis_all fun n h => (com n).parked t h.1
  · intro c _ _
    exact io (k := 4) (by decide) fun n h => (ph (n := n + 1) (k := 5) (by omega)).2.2.2.2.1 c
  · intro x; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).1] at hen; exact absurd hen.1 (by simp)
  · intro _; exact io (k := 6) (by decide) fun n h => (ph (n := n + 1) (k := 7) (by omega)).2.1
  · intro c hc _
    rw [nc1 hc]
    exact io (k := 7) (by decide) fun n h =>
      (ph (n := n + 1) (k := 8) (by omega)).2.2.2.2.2.2.2
  · intro _; exact io (k := 8) (by decide) fun n h => (ph (n := n + 1) (k := 9) (by omega)).2.1
  · intro t ht _
    rw [nt1 ht]
    exact io (k := 9) (by decide) fun n h =>
      (ph (n := n + 1) (k := 10) (by omega)).2.2.2.2.2.2.2
  · intro _; exact io (k := 10) (by decide) fun n h => (ph (n := n + 1) (k := 11) (by omega)).1
  · exact dis_at (k := 0) (by decide) fun n h hf => by
      have := (ph h).2.1; have := hf.1; omega
  -- HFair
  · intro t h a f j sr x e o; exact slow_dis t h (by simp)
  · intro t h a f j sr v w; exact slow_dis t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t ht _
    rw [nt1 ht]
    exact io (k := 2) (by decide) fun n h => (ph (n := n + 1) (k := 3) (by omega)).2.2.1.1
  · intro c hc
    exact dis_all fun n ⟨_, h⟩ => h 0 (by decide) ((com n).parked 0) (by rw [(com n).cpu, nc1 hc])
  · intro _; exact io (k := 3) (by decide) fun n h => (ph (n := n + 1) (k := 4) (by omega)).1
  · intro _; exact io (k := 15) (by decide) fun n h => (ph (n := n + 1) (k := 16) (by omega)).1
  -- CFair
  · intro x; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).1] at hen; exact absurd hen.1 (by simp)
  · intro x b; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).2.2.2.2.2.2 x] at hen; cases hen
  · intro _; exact io (k := 18) (by decide) fun n h => (ph (n := n + 1) (k := 0) (by omega)).1
  -- choose, H3, H1
  · intro _; exact io (k := 12) (by decide) fun n h => (ph (n := n + 1) (k := 13) (by omega)).1
  · intro _; exact io (k := 13) (by decide) fun n h => (ph (n := n + 1) (k := 14) (by omega)).1
  · intro _; exact io (k := 1) (by decide) fun n h => (ph (n := n + 1) (k := 2) (by omega)).1
  -- FPrio
  · intro n _ c
    exact ⟨n, Nat.le_refl _, fun m _ ⟨t, h, _, _, _, _, _, hn⟩ =>
      hn ⟨(com (m + 1)).pc t h, (com (m + 1)).parked t, by rw [(com (m + 1)).cpu, (com m).cpu]⟩⟩
  -- Abandon
  · intro n h0 h1
    have P0 := (inv n).2
    have P1 := (inv (n + 1)).2
    rw [Nat.add_mod] at P1
    have hk : n % 19 < 19 := Nat.mod_lt _ (by decide)
    generalize n % 19 = k at hk P0 P1
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
        k = 16 ∨ k = 17 ∨ k = 18 := by omega
    all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at P1
    all_goals first
      | exact absurd P0.2.1 h0
      | exact .inl P1.1
      | (have := P1.2.1; omega)
  -- DFin
  · intro n t; exact ⟨0, fun i _ => (com n).deep t i⟩
  -- Room
  · intro m _
    exact ⟨4 * (ρ m).nid + 4, ⟨fun h => by have := (com m).live _ h; omega,
      fun h => by have := (com m).ev (4 * (ρ m).nid + 4) h; omega⟩,
      fun u h => by simp [C] at h; omega⟩
  -- CopyFin
  · intro n _
    refine ⟨4 * (ρ n).nid + 4, fun x hx => ⟨fun h => by have := (com n).ev x h.1; omega, ?_⟩⟩
    cases h : (ρ n).cop x with
    | none => rfl
    | some b => have := (com n).cop x b h; omega

theorem nx17_nid (s : St) : (nx 17 s).nid = s.nid := by
  simp only [nx]; split <;> rfl

/-- **Every cycle copies.** Infinitely often the copy phase starts with `A` to copy, the
evacuation set is `{A}`, and two steps later `A` is moved to `A + 2`. -/
theorem copy_real (N : Nat) : ∃ n, N ≤ n ∧ (ρ n).cp = .copy ∧
    (∀ r, (ρ n).ev r ↔ r = A (ρ n)) ∧ ToCopy C (ρ n) (A (ρ n)) ∧
    (ρ (n + 2)).rs (A (ρ n)) = .moved (A (ρ n) + 2) := by
  refine ⟨19 * N + 16, by omega, ?_⟩
  have h16 : (19 * N + 16) % 19 = 16 := by omega
  obtain ⟨hcp, _, _, _, _, ⟨_, hevs, hmA, _⟩, hrs, _⟩ := ph h16
  have P18 := ph (n := 19 * N + 16 + 2) (k := 18) (by omega)
  have e1 : ρ (19 * N + 16 + 1) = nx 16 (ρ (19 * N + 16)) := by
    show nx ((19 * N + 16) % 19) _ = _; rw [h16]
  have e2 : ρ (19 * N + 16 + 2) = nx 17 (ρ (19 * N + 16 + 1)) := by
    show nx ((19 * N + 16 + 1) % 19) _ = _; rw [show (19 * N + 16 + 1) % 19 = 17 by omega]
  have hA : A (ρ (19 * N + 16 + 2)) = A (ρ (19 * N + 16)) := by
    simp only [A]; rw [e2, nx17_nid, e1]; rfl
  refine ⟨hcp, hevs, ⟨(hevs _).2 rfl, hmA, hrs _⟩, ?_⟩
  have := P18.2.2.2.2.2.2.2.2.1
  rw [hA] at this; exact this

/-- `choose_follows` holds on this run. -/
theorem choose_follows_sat (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h) (ρ (h + 1)) ∧ (ρ m).cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j)) ∧ ∃ E, ρ (m + 1) = chSt C (ρ m) E :=
  choose_follows bctx n

/-- The run with the ghost of `Backstop`. -/
def σ : Nat → SHB
  | 0 => ⟨init, Rch C init⟩
  | n + 1 => ⟨ρ (n + 1), fun a => (¬ isH1 (σ n).s (ρ (n + 1)) ∧ (σ n).seen a) ∨ Rch C (ρ (n + 1)) a⟩

theorem σ_s : ∀ n, (σ n).s = ρ n
  | 0 => rfl
  | _ + 1 => rfl

theorem σ_step (n : Nat) : ∃ l, StepHB C D (σ n) l (σ (n + 1)) := by
  obtain ⟨l, h⟩ := steps n
  rw [← σ_s n] at h
  exact ⟨l, StepHB.mk (σ n) l (ρ (n + 1)) h⟩

/-- `wake_or_abort` holds on this run. -/
theorem wake_or_abort_sat (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (σ h).s (σ (h + 1)).s ∧ (σ (m + 1)).s = chSt C (σ m).s E ∧
      ∀ b, (σ (m + 1)).s.avail C b ∨ E (C.reg b) ∨ (σ m).s.young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (σ j).s a := by
  have hK : BCtx C D (fun k => (σ k).s) := by
    have : (fun k => (σ k).s) = ρ := funext σ_s
    rw [this]; exact bctx
  exact wake_or_abort .init σ_step hK n

end

end WitnessB2
end Binman
