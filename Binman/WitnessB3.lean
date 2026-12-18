import Binman.WitnessB2

/-!
# Part (b)'s hypotheses on a run whose loads take the slow path (`WitnessB3`)

The run of `WitnessB2` with a load in every marking epoch: one thread on one CPU, one object
copied per cycle. Each period of 23 steps adds four mutator steps to `WitnessB2`'s 19:

* after allocating `A`, the thread stores its reference to `A` (coloured with that relocation
  epoch) into `A`'s field 0;
* after H1 and the thread's checkpoint, it loads field 0 of `A` into slot 0. The value has the
  old colour, so the fast path fails (`ld` takes the slow path); the slow path pushes `A` to the
  CPU's buffer (`sl`); the heal replaces field 0 with the healed reference and delivers it
  (`hl`). The buffer is flushed after these steps, so the push lands before the final round.

The rest of the period is `WitnessB2`'s. The slow-path and heal conditions of `MFair` and
`HFair` are enabled once per period and the actions are taken (`heal_real`); in `WitnessB2` they
are never enabled.
-/

namespace Binman
namespace WitnessB3

open Classical

noncomputable section

def C : Cfg := { nt := 1, nc := 1, reg := id, nf := 1, tid := fun u => 2 * u + 1 }
def D : Design := { f4 := true, f5 := true }

/-- The object of this period (after its allocation). -/
def A (s : St) : Nat := 4 * s.nid

/-- The slow path of the thread's load in flight, if any. -/
def slN (s : St) : St :=
  match s.pc 0 false with
  | .slow a f j sr (.ptr x e o) => slSt C s 0 false a f j sr x e o
  | _ => s

/-- The heal of the thread's load in flight, if any. -/
def hlN (s : St) : St :=
  match s.pc 0 false with
  | .heal a f j _ v w => hlSt s 0 false a f j v w
  | _ => s

/-- The `k`-th step of a period. -/
def nx (k : Nat) (s : St) : St :=
  match k with
  | 0 => alSt C D s 0 0 (4 * s.nid + 4)
  | 1 => { s with fld := upd s.fld (A s) (upd (s.fld (A s)) 0 (s.slot 0 0)) }
  | 2 => { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                  young := fun _ => False, rstage := 0 }
  | 3 => ckSt C s 0 (fun _ => False)
  | 4 => ldSt s 0 false (A s) 0 0 (s.slot 0 0)
  | 5 => slN s
  | 6 => hlN s
  | 7 => { s with cp := .trace }
  | 8 => { s with q := fun x => s.q x ∨ s.buf 0 x, buf := upd s.buf 0 (fun _ => False) }
  | 9 => trSt s (A s)
  | 10 => { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                   rack := fun _ => False, rbuf := fun _ => False }
  | 11 => { s with rbuf := upd s.rbuf 0 True }
  | 12 => { s with rstage := 2 }
  | 13 => { s with rack := upd s.rack 0 True }
  | 14 => { s with cp := .ended, rstage := 0 }
  | 15 => { s with slot := upd s.slot 0 (upd (s.slot 0) 0 .null) }
  | 16 => chSt C s (fun r => r = A s)
  | 17 => { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                   buf := fun _ _ => False }
  | 18 => ckSt C s 0 (fun _ => False)
  | 19 => { s with cp := .copy }
  | 20 => { s with live := upd s.live (A s + 2) True, fld := upd s.fld (A s + 2) (s.fld (A s)),
                   oid := upd s.oid (A s + 2) (s.oid (A s)), mark := upd s.mark (A s + 2) True,
                   cop := upd s.cop (A s) (some (A s + 2)) }
  | 21 => if s.rs (A s) = .untouched then
            { s with rs := upd s.rs (A s) (.moved (A s + 2)), cop := upd s.cop (A s) none }
          else { s with live := upd s.live (A s + 2) False, cop := upd s.cop (A s) none }
  | _ => { s with cp := .done }

/-- The run. -/
def ρ : Nat → St
  | 0 => init
  | n + 1 => nx (n % 23) (ρ n)

/-- What holds at every step. -/
structure Com (s : St) : Prop where
  pc : ∀ t h, (t ≠ 0 ∨ h = true) → s.pc t h = .idle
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

/-- The state before marking: the object, unmarked, its fields other than 0 null. -/
def Pre (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ s.rs (A s) = .untouched ∧
  (∀ f, f ≠ 0 → s.fld (A s) f = .null) ∧ (∀ a, s.cop a = none)

/-- The state in the marking epoch before choose: nothing young, `A` marked. -/
def Mk (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ s.rs (A s) = .untouched ∧ (∀ a, s.cop a = none) ∧
  (∀ r, ¬ s.young r) ∧ s.mark (A s) ∧ s.ep % 2 = 1

/-- The state after choose: the evacuation set is `{A}`, `A` marked. -/
def Ev (s : St) : Prop :=
  (∀ a, s.live a → a ≤ A s) ∧ (∀ r, s.ev r ↔ r = A s) ∧ s.mark (A s) ∧ s.slot 0 0 = .null

/-- Field 0 of the object holds its healed reference. -/
def G (s : St) : Prop := ∃ o, s.fld (A s) 0 = .ptr (A s) s.ep o

/-- What holds at position `k` of a period. -/
def Ph (k : Nat) (s : St) : Prop :=
  match k with
  | 0 => s.cp = .done ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ s.slot 0 0 = .null ∧ NoBQ s ∧
      ∀ a, s.cop a = none
  | 1 => s.cp = .done ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Pre s ∧
      ∃ o, s.slot 0 0 = .ptr (A s) s.ep o
  | 2 => s.cp = .done ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Pre s ∧
      ∃ o, s.slot 0 0 = .ptr (A s) s.ep o ∧
      s.fld (A s) 0 = .ptr (A s) s.ep o
  | 3 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E1 s ∧ s.ep % 2 = 1 ∧ NoBQ s ∧ Pre s ∧
      (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧
      (∃ e o, s.slot 0 0 = .ptr (A s) e o ∧ e + 1 = s.ep ∧ s.fld (A s) 0 = .ptr (A s) e o)
  | 4 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧
      ∃ e o, e + 1 = s.ep ∧ s.slot 0 0 = .ptr (A s) s.ep o ∧ s.fld (A s) 0 = .ptr (A s) e o
  | 5 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧
      ∃ e o, e + 1 = s.ep ∧ s.slot 0 0 = .ptr (A s) s.ep o ∧ s.fld (A s) 0 = .ptr (A s) e o ∧
      s.pc 0 false = .slow (A s) 0 0 (.ptr (A s) s.ep o) (.ptr (A s) e o)
  | 6 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧
      ∃ e o, e + 1 = s.ep ∧ s.slot 0 0 = .ptr (A s) s.ep o ∧ s.fld (A s) 0 = .ptr (A s) e o ∧
      s.pc 0 false = .heal (A s) 0 0 (.ptr (A s) s.ep o) (.ptr (A s) e o) (.ptr (A s) s.ep o)
  | 7 => s.cp = .h1wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧ G s
  | 8 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ a, s.buf 0 a ↔ a = A s) ∧
      (∀ a, ¬ s.q a) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧ G s
  | 9 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ (∀ c a, ¬ s.buf c a) ∧
      (∀ a, s.q a ↔ a = A s) ∧ Pre s ∧ (∀ r, ¬ s.young r) ∧ (∀ a, ¬ s.mark a) ∧ G s
  | 10 => s.cp = .trace ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s
  | 11 => s.cp = .trace ∧ s.rstage = 1 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0
  | 12 => s.cp = .trace ∧ s.rstage = 1 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0 ∧ s.rbuf 0
  | 13 => s.cp = .trace ∧ s.rstage = 2 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0
  | 14 => s.cp = .trace ∧ s.rstage = 2 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0 ∧ s.rack 0
  | 15 => s.cp = .ended ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s
  | 16 => s.cp = .ended ∧ s.rstage = 0 ∧ E s ∧ NoBQ s ∧ Mk s ∧ s.slot 0 0 = .null
  | 17 => s.cp = .chosen ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 1 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 18 => s.cp = .h3wait ∧ s.rstage = 0 ∧ E1 s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 19 => s.cp = .h3wait ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 20 => s.cp = .copy ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧ Ev s ∧
      (∀ a, s.rs a = .untouched) ∧ (∀ a, s.cop a = none)
  | 21 => s.cp = .copy ∧ s.rstage = 0 ∧ E s ∧ s.ep % 2 = 0 ∧ NoBQ s ∧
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

theorem slN_eq {s : St} {a f j : Nat} {sr : Ref} {x e o : Nat}
    (h : s.pc 0 false = .slow a f j sr (.ptr x e o)) : slN s = slSt C s 0 false a f j sr x e o := by
  unfold slN; rw [h]

theorem hlN_eq {s : St} {a f j : Nat} {sr v w : Ref} (h : s.pc 0 false = .heal a f j sr v w) :
    hlN s = hlSt s 0 false a f j v w := by
  unfold hlN; rw [h]

/-- A reference of the relocation epoch before a marking epoch fails that epoch's fast path. -/
theorem bad_old {a e o m : Nat} (he : e + 1 = m) (hm : m % 2 = 1) :
    (Ref.ptr a e o).good m = false := by
  simp only [Ref.good, colOf]
  have h1 : e % 2 = 0 := by omega
  rw [if_pos h1, if_neg (by omega)]
  split <;> rfl

/-- Changing only the thread context's program counter keeps the others idle. -/
theorem pc_upd {s : St} (K : Com s) (X : Pc) :
    ∀ t h, (t ≠ 0 ∨ h = true) → upd s.pc 0 (upd (s.pc 0) false X) t h = .idle := by
  intro t h hth
  by_cases ht : t = 0
  · subst ht
    have hh : h = true := by
      rcases hth with h' | h'
      · exact absurd rfl h'
      · exact h'
    subst hh
    rw [upd_same, upd_ne _ _ (by decide : true ≠ false)]
    exact K.pc 0 true (.inr rfl)
  · rw [upd_ne _ _ ht]; exact K.pc t h hth

/-! ## The invariant, step by step -/

macro "comK" K:ident : tactic => `(tactic| exact ⟨($K).pc, ($K).deep, ($K).parked, ($K).cpu,
  ($K).cl, ($K).sc, ($K).slot, ($K).live, ($K).ev, ($K).cop, ($K).rs, ($K).buf⟩)

variable {s : St}

theorem nt1 {t : Nat} (h : t < C.nt) : t = 0 := by simp [C] at h; omega
theorem nc1 {c : Nat} (h : c < C.nc) : c = 0 := by simp [C] at h; omega

theorem hs_of (hE : E s) : s.hsDone C :=
  ⟨fun t ht _ => by rw [nt1 ht]; exact hE.1, fun c hc => by rw [nc1 hc]; exact hE.2⟩

theorem ctx (K : Com s) (hE : E s) (hI : s.pc 0 false = .idle) : s.ctxOK C 0 false :=
  ⟨⟨by decide, K.parked 0, by rw [K.cpu]; decide, by rw [K.cpu, hE.1, hE.2]⟩, hI,
    fun _ => K.pc 0 true (.inr rfl)⟩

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
  · refine ⟨hcp, hr0, hE, hev, ⟨by rw [hbuf]; exact hb, hq⟩,
      ⟨fun a ha => ?_, ?_, fun f _ => ?_, hco⟩,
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
  obtain ⟨hcp, hr0, hE, hev, hbq, ⟨hl, hu, hf, hco⟩, o, hsl⟩ := P
  refine ⟨by comK K, hcp, hr0, hE, hev, hbq, ⟨hl, hu, fun f hf0 => ?_, hco⟩, o, hsl, ?_⟩
  · show upd s.fld (A s) (upd (s.fld (A s)) 0 (s.slot 0 0)) (A s) f = .null
    rw [upd_same, upd_ne _ _ hf0]; exact hf f hf0
  · show upd s.fld (A s) (upd (s.fld (A s)) 0 (s.slot 0 0)) (A s) 0 = _
    rw [upd_same, upd_same, hsl]; rfl

theorem t2 (K : Com s) (P : Ph 2 s) : Com (nx 2 s) ∧ Ph 3 (nx 2 s) := by
  obtain ⟨hcp, hr0, hE, hev, hbq, hpre, o, hsl, hfl⟩ := P
  refine ⟨by comK K, rfl, rfl, ⟨?_, ?_⟩, ?_, hbq, hpre, fun _ h => h, fun _ h => h,
    ⟨s.ep, o, hsl, rfl, hfl⟩⟩
  · show s.seen 0 + 1 = s.ep + 1; rw [hE.1]
  · show s.cseen 0 + 1 = s.ep + 1; rw [hE.2]
  · show (s.ep + 1) % 2 = 1; omega

theorem t3 (K : Com s) (P : Ph 3 s) : Com (nx 3 s) ∧ Ph 4 (nx 3 s) := by
  obtain ⟨hcp, hr0, hE, hev, ⟨hb, hq⟩, ⟨hl, hu, hf, hco⟩, hy, hm, e, o, hsl, he, hfl⟩ := P
  have hB := ck_buf_mk K hev hsl he hu
  have hrs := ck_rs_mk (t := 0) K.cl hev
  have hcs : (nx 3 s).cseen 0 = (nx 3 s).ep := by
    show (ckSt C s 0 (fun _ => False)).cseen 0 = (ckSt C s 0 (fun _ => False)).ep
    rw [ckSt_ep, ckSt_cseen, K.cpu]; exact ackSt_cseen_at (by have := hE.2; omega)
  refine ⟨⟨fun t h hth => ?_, deep_upd K, fun t => ?_, fun t => ?_, ck_cl K.cl, ?_,
    fun t i h => ?_, fun a ha => ?_, fun r hr => ?_, fun a b h => ?_, fun a h => ?_,
    fun c hc a h => ?_⟩, ?_⟩
  · show (ckSt C s 0 _).pc t h = _; rw [ckSt_pc]; exact K.pc t h hth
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
      by simpa [nx] using hm, e, o, by simpa [nx] using he, ?_, ?_⟩
    · show (ckSt C s 0 _).seen 0 = (ckSt C s 0 _).ep; simp
    · show (ckSt C s 0 _).buf 0 a ↔ a = 4 * (ckSt C s 0 _).nid
      rw [hB 0 a, ckSt_nid]; simp [A, hb]
    · intro a ha; simpa [A, nx] using hl a (by simpa [nx] using ha)
    · show (ckSt C s 0 _).rs (4 * (ckSt C s 0 _).nid) = _; rw [hrs, ckSt_nid]; exact hu
    · intro f; simpa [A, nx] using hf f
    · have hA : A (ckSt C s 0 (fun _ => False)) = A s := by simp [A]
      show (ckSt C s 0 (fun _ => False)).slot 0 0 =
        .ptr (A (ckSt C s 0 (fun _ => False))) (ckSt C s 0 (fun _ => False)).ep o
      rw [ck_slot, hA]; simp [hsl, St.healR, St.fwdA, fwdR, hu]
    · have hA : A (ckSt C s 0 (fun _ => False)) = A s := by simp [A]
      show (ckSt C s 0 (fun _ => False)).fld (A (ckSt C s 0 (fun _ => False))) 0 =
        .ptr (A (ckSt C s 0 (fun _ => False))) e o
      rw [hA, ckSt_fld]; exact hfl

/-- The load of field 0 into slot 0: the old colour fails the fast path. -/
theorem t4 (K : Com s) (P : Ph 4 s) : Com (nx 4 s) ∧ Ph 5 (nx 4 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, hpre, hy, hm, e, o, he, hsl, hfl⟩ := P
  have hr : nx 4 s = { s with pc := upd s.pc 0 (upd (s.pc 0) false
      (.slow (A s) 0 0 (s.slot 0 0) (s.fld (A s) 0))) } := by
    show ldSt s 0 false (A s) 0 0 (s.slot 0 0) = _
    simp only [ldSt]
    rw [if_neg (by rw [hfl, hE.1, bad_old he hev]; decide)]
  rw [hr]
  refine ⟨⟨pc_upd K _, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs,
    K.buf⟩, hcp, hr0, hE, hev, hb, hq, hpre, hy, hm, e, o, he, hsl, hfl, ?_⟩
  show upd s.pc 0 (upd (s.pc 0) false (.slow (A s) 0 0 (s.slot 0 0) (s.fld (A s) 0))) 0 false = _
  rw [upd_same, upd_same, hsl, hfl]; rfl

/-- The slow path: in a marking epoch it pushes `A` to the CPU's buffer. -/
theorem t5 (K : Com s) (P : Ph 5 s) : Com (nx 5 s) ∧ Ph 6 (nx 5 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, hf, hco⟩, hy, hm, e, o, he, hsl, hfl, hpc⟩ := P
  have hr : nx 5 s = slSt C s 0 false (A s) 0 0 (.ptr (A s) s.ep o) (A s) e o := slN_eq hpc
  have hfw : s.fwdA (A s) = A s := by simp [St.fwdA, fwdR, hu]
  have hrs : (slSt C s 0 false (A s) 0 0 (.ptr (A s) s.ep o) (A s) e o).rs = s.rs := by
    simp [slSt, isMark, hev]
  have hbuf : (slSt C s 0 false (A s) 0 0 (.ptr (A s) s.ep o) (A s) e o).buf =
      upd s.buf 0 (upd (s.buf 0) (A s) True) := by
    simp [slSt, isMark, hev, K.cpu, hfw]
  rw [hr]
  refine ⟨⟨pc_upd K _, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop,
    fun a h => K.rs a (by rwa [hrs] at h), fun c hc a h => K.buf c hc a ?_⟩, hcp, hr0, hE, hev,
    fun a => ?_, hq, ⟨hl, by rw [hrs]; exact hu, hf, hco⟩, hy, hm, e, o, he, hsl, hfl, ?_⟩
  · rw [hbuf, upd_ne _ _ hc] at h; exact h
  · show (slSt C s 0 false (A s) 0 0 (.ptr (A s) s.ep o) (A s) e o).buf 0 a ↔ a = A s
    rw [hbuf, upd_same]
    by_cases ha : a = A s
    · subst ha; simp
    · rw [upd_ne _ _ ha]; exact hb a
  · show upd s.pc 0 (upd (s.pc 0) false (.heal (A s) 0 0 (.ptr (A s) s.ep o) (.ptr (A s) e o)
      (.ptr (s.fwdA (A s)) s.ep o))) 0 false = _
    rw [upd_same, upd_same, hfw]; rfl

/-- The heal: field 0 still holds the value read, so it is replaced by the healed reference. -/
theorem t6 (K : Com s) (P : Ph 6 s) : Com (nx 6 s) ∧ Ph 7 (nx 6 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, hf, hco⟩, hy, hm, e, o, he, hsl, hfl, hpc⟩ := P
  have hr : nx 6 s = hlSt s 0 false (A s) 0 0 (.ptr (A s) e o) (.ptr (A s) s.ep o) := hlN_eq hpc
  have hfld : (hlSt s 0 false (A s) 0 0 (.ptr (A s) e o) (.ptr (A s) s.ep o)).fld =
      upd s.fld (A s) (upd (s.fld (A s)) 0 (.ptr (A s) s.ep o)) := by
    simp only [hlSt]; rw [if_pos hfl]
  have hA : A (hlSt s 0 false (A s) 0 0 (.ptr (A s) e o) (.ptr (A s) s.ep o)) = A s := rfl
  rw [hr]
  refine ⟨⟨pc_upd K _, K.deep, K.parked, K.cpu, K.cl, K.sc, fun t i h => ?_, K.live, K.ev,
    K.cop, K.rs, K.buf⟩, hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, fun f hf0 => ?_, hco⟩, hy, hm,
    o, ?_⟩
  · show upd s.slot 0 (upd (s.slot 0) 0 (.ptr (A s) s.ep o)) t i = .null
    by_cases ht : t = 0
    · subst ht
      have hi : i ≠ 0 := by omega
      rw [upd_same, upd_ne _ _ hi]; exact K.slot 0 i (.inr hi)
    · rw [upd_ne _ _ ht]; exact K.slot t i (.inl ht)
  · rw [hfld, hA, upd_same, upd_ne _ _ hf0]; exact hf f hf0
  · rw [hfld, hA, upd_same, upd_same]; rfl

theorem t7 (K : Com s) (P : Ph 7 s) : Com (nx 7 s) ∧ Ph 8 (nx 7 s) := by
  obtain ⟨_, hr0, hE, hev, hb, hq, hpre, hy, hm, hg⟩ := P
  exact ⟨by comK K, rfl, hr0, hE, hev, hb, hq, hpre, hy, hm, hg⟩

theorem t8 (K : Com s) (P : Ph 8 s) : Com (nx 8 s) ∧ Ph 9 (nx 8 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, hpre, hy, hm, hg⟩ := P
  have hB : ∀ c a, ¬ (nx 8 s).buf c a := by
    intro c a h
    by_cases hc : c = 0
    · subst hc; simp [nx, upd] at h
    · have : s.buf c a := by simpa [nx, upd, hc] using h
      exact K.buf c hc a this
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs,
    fun c _ a => hB c a⟩, hcp, hr0, hE, hev, hB, fun a => ?_, hpre, hy, hm, hg⟩
  show s.q a ∨ s.buf 0 a ↔ a = A s
  rw [hb a]; constructor
  · rintro (h | h); exact absurd h (hq a); exact h
  · exact .inr

theorem t9 (K : Com s) (P : Ph 9 s) : Com (nx 9 s) ∧ Ph 10 (nx 9 s) := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, hf, hco⟩, hy, hm, hg⟩ := P
  have hr : nx 9 s = { s with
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
  rcases ha with ⟨hne, hqa⟩ | ⟨_, a', e', o', ⟨f, hbad, hfa⟩, _⟩
  · exact hne ((hq a).1 hqa)
  · by_cases hf0 : f = 0
    · subst hf0
      obtain ⟨o0, ho0⟩ := hg
      rw [ho0] at hbad
      simp [Ref.good] at hbad
    · rw [hf f hf0] at hfa; cases hfa

theorem t10 (K : Com s) (P : Ph 10 s) : Com (nx 10 s) ∧ Ph 11 (nx 10 s) := by
  obtain ⟨hcp, _, hE, hbq, hmk⟩ := P
  exact ⟨by comK K, hcp, rfl, hE, hbq, hmk, rfl, rfl⟩

theorem t11 (K : Com s) (P : Ph 11 s) : Com (nx 11 s) ∧ Ph 12 (nx 11 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk, hc, hcc⟩ := P
  exact ⟨by comK K, hcp, hr, hE, hbq, hmk, hc, hcc, by simp [nx, upd]⟩

theorem t12 (K : Com s) (P : Ph 12 s) : Com (nx 12 s) ∧ Ph 13 (nx 12 s) := by
  obtain ⟨hcp, _, hE, hbq, hmk, hc, hcc, _⟩ := P
  exact ⟨by comK K, hcp, rfl, hE, hbq, hmk, hc, hcc⟩

theorem t13 (K : Com s) (P : Ph 13 s) : Com (nx 13 s) ∧ Ph 14 (nx 13 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk, hc, hcc⟩ := P
  exact ⟨by comK K, hcp, hr, hE, hbq, hmk, hc, hcc, by simp [nx, upd]⟩

theorem t14 (K : Com s) (P : Ph 14 s) : Com (nx 14 s) ∧ Ph 15 (nx 14 s) := by
  obtain ⟨_, _, hE, hbq, hmk, _⟩ := P
  exact ⟨by comK K, rfl, rfl, hE, hbq, hmk⟩

theorem t15 (K : Com s) (P : Ph 15 s) : Com (nx 15 s) ∧ Ph 16 (nx 15 s) := by
  obtain ⟨hcp, hr, hE, hbq, hmk⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, fun t i h => ?_, K.live, K.ev, K.cop,
    K.rs, K.buf⟩, hcp, hr, hE, hbq, hmk, by simp [nx, upd]⟩
  by_cases ht : t = 0
  · subst ht
    have hi : i ≠ 0 := by omega
    simp only [nx, upd, if_true, hi, if_false]; exact K.slot 0 i (.inr hi)
  · simp only [nx, upd, ht, if_false]; exact K.slot t i (.inl ht)

theorem t16 (K : Com s) (P : Ph 16 s) : Com (nx 16 s) ∧ Ph 17 (nx 16 s) := by
  obtain ⟨_, hr, hE, hbq, ⟨hl, _, hco, hy, hmA, hev⟩, hsl⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, fun a ha => K.live a ha.1,
    fun r hr => ?_, K.cop, fun a h => absurd rfl h, K.buf⟩, rfl, hr, hE, hev, hbq,
    ⟨fun a ha => hl a ha.1, fun _ => Iff.rfl, hmA, hsl⟩, fun _ => rfl, hco⟩
  have : r = 4 * s.nid := hr
  show r < 4 * s.nid + 4
  omega

theorem t17 (K : Com s) (P : Ph 17 s) : Com (nx 17 s) ∧ Ph 18 (nx 17 s) := by
  obtain ⟨_, hr, hE, hev, _, hEv, hrs, hco⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs,
    fun _ _ _ h => h⟩, rfl, hr, ⟨?_, ?_⟩, ?_, ⟨fun _ _ h => h, fun _ h => h⟩, hEv, hrs, hco⟩
  · show s.seen 0 + 1 = s.ep + 1; rw [hE.1]
  · show s.cseen 0 + 1 = s.ep + 1; rw [hE.2]
  · show (s.ep + 1) % 2 = 0; omega

theorem t18 (K : Com s) (P : Ph 18 s) : Com (nx 18 s) ∧ Ph 19 (nx 18 s) := by
  obtain ⟨hcp, hr, hE, hev, ⟨hb, hq⟩, ⟨hl, hevs, hmA, hsl⟩, hrs, hco⟩ := P
  have hsl0 : ∀ i, s.slot 0 i = .null := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hsl
    · exact K.slot 0 i (.inr hi)
  have hR := ck_rs_np (t := 0) K.cl hsl0
  have hB := ck_buf_rel (t := 0) K.cl hev
  have hcs : (nx 18 s).cseen 0 = (nx 18 s).ep := by
    show (ckSt C s 0 (fun _ => False)).cseen 0 = (ckSt C s 0 (fun _ => False)).ep
    rw [ckSt_ep, ckSt_cseen, K.cpu]; exact ackSt_cseen_at (by have := hE.2; omega)
  have hS : ∀ t i, (nx 18 s).slot t i = s.slot t i := by
    intro t i
    show (ckSt C s 0 _).slot t i = _
    rw [ck_slot]; split
    · rename_i ht; subst ht; rw [hsl0 i]; rfl
    · rfl
  refine ⟨⟨fun t h hth => ?_, deep_upd K, fun t => ?_, fun t => ?_, ck_cl K.cl, ?_,
    fun t i h => by rw [hS]; exact K.slot t i h, fun a ha => ?_, fun r hr => ?_,
    fun a b h => ?_, fun a h => ?_, fun c hc a h => ?_⟩, ?_⟩
  · show (ckSt C s 0 _).pc t h = _; rw [ckSt_pc]; exact K.pc t h hth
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

theorem t19 (K : Com s) (P : Ph 19 s) : Com (nx 19 s) ∧ Ph 20 (nx 19 s) := by
  obtain ⟨_, hr, hE, hev, hbq, hEv, hrs, hco⟩ := P
  exact ⟨by comK K, rfl, hr, hE, hev, hbq, hEv, hrs, hco⟩

theorem t20 (K : Com s) (P : Ph 20 s) : Com (nx 20 s) ∧ Ph 21 (nx 20 s) := by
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

theorem t21 (K : Com s) (P : Ph 21 s) : Com (nx 21 s) ∧ Ph 22 (nx 21 s) := by
  obtain ⟨hcp, hr, hE, hev, hbq, hevs, hmA, hsl, hu, hco⟩ := P
  have hA : A s = 4 * s.nid := rfl
  have h : nx 21 s = { s with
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

theorem t22 (K : Com s) (P : Ph 22 s) : Com (nx 22 s) ∧ Ph 0 (nx 22 s) := by
  obtain ⟨_, hr, hE, hev, hbq, _, _, hsl, _, hco⟩ := P
  exact ⟨by comK K, rfl, hr, hE, hev, hsl, hbq, hco⟩

theorem com_init : Com init := by
  constructor <;> simp [init]

theorem inv : ∀ n, Com (ρ n) ∧ Ph (n % 23) (ρ n) := by
  intro n
  induction n with
  | zero =>
    refine ⟨com_init, ?_⟩
    show Ph 0 init
    exact ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨fun _ _ h => h, fun _ h => h⟩, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨K, P⟩ := ih
    show Com (nx (n % 23) (ρ n)) ∧ Ph ((n + 1) % 23) (nx (n % 23) (ρ n))
    rw [Nat.add_mod]
    have hk : n % 23 < 23 := Nat.mod_lt _ (by decide)
    generalize n % 23 = k at hk P ⊢
    generalize ρ n = s at K P ⊢
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨
        k = 21 ∨ k = 22 := by omega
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
    · exact t19 K P
    · exact t20 K P
    · exact t21 K P
    · exact t22 K P

theorem com (n : Nat) : Com (ρ n) := (inv n).1

theorem ph {n k : Nat} (h : n % 23 = k) : Ph k (ρ n) := h ▸ (inv n).2

theorem nx_pc (k : Nat) (s : St) (hk : k < 23) (h4 : k ≠ 4) (h5 : k ≠ 5) (h6 : k ≠ 6) :
    (nx k s).pc = s.pc := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k
      = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k =
      21 ∨ k = 22 := by omega
  all_goals first
    | exact absurd rfl h4
    | exact absurd rfl h5
    | exact absurd rfl h6
    | rfl
    | (simp only [nx, trSt]; split <;> rfl)
    | (simp only [nx]; split <;> rfl)
    | (simp [nx]; done)

/-- The thread context is idle except while its load is on the slow path or healing. -/
theorem idle : ∀ n, n % 23 ≠ 5 → n % 23 ≠ 6 → (ρ n).pc 0 false = .idle
  | 0, _, _ => rfl
  | n + 1, h5, h6 => by
    show (nx (n % 23) (ρ n)).pc 0 false = .idle
    by_cases h : n % 23 = 6
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc⟩ := ph h
      rw [h, show nx 6 (ρ n) = _ from hlN_eq hpc]
      simp only [hlSt, upd_same]
    · have h4 : n % 23 ≠ 4 := by omega
      have h5' : n % 23 ≠ 5 := by omega
      rw [nx_pc _ _ (Nat.mod_lt _ (by decide)) h4 h5' h]
      exact idle n h5' h

/-! ## The run -/

theorem steps (n : Nat) : ∃ l, Step C D (ρ n) l (ρ (n + 1)) := by
  show ∃ l, Step C D (ρ n) l (nx (n % 23) (ρ n))
  have K := com n
  have P := (inv n).2
  have I := idle n
  have hk : n % 23 < 23 := Nat.mod_lt _ (by decide)
  generalize n % 23 = k at hk P I ⊢
  generalize ρ n = s at K P I ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k
      = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k =
      21 ∨ k = 22 := by omega
  · obtain ⟨_, _, hE, _, _, _, _⟩ := P
    exact ⟨_, Step.al s 0 0 (4 * s.nid + 4) (ctx K hE (I (by decide) (by decide))) (K.deep 0 0)
      ⟨fun h => by have := K.live _ h; omega,
       fun h => by have := K.ev (4 * s.nid + 4) h; omega⟩
      (fun u h => by simp [C] at h; omega)⟩
  · obtain ⟨_, _, hE, _, _, _, o, hsl⟩ := P
    exact ⟨_, Step.st s 0 false 0 0 0 (A s) s.ep o (ctx K hE (I (by decide) (by decide)))
      (K.deep 0 0) (K.deep 0 0) hsl (by decide)⟩
  · obtain ⟨hcp, _, hE, _, _, ⟨_, _, _, hco⟩, _⟩ := P
    exact ⟨_, Step.h1 s hcp (hs_of hE) hco⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (I (by decide) (by decide)) (K.pc 0 true (.inr rfl)) (by have := hE.1; omega) (K.deep 0)
      (fun u hu _ => by
        rw [nt1 hu]; exact ⟨I (by decide) (by decide), K.pc 0 true (.inr rfl)⟩)⟩
  · obtain ⟨_, _, hE, _, _, _, _, _, _, e, o, _, hsl, _⟩ := P
    exact ⟨_, Step.ld s 0 false 0 0 0 (A s) s.ep o (ctx K hE (I (by decide) (by decide)))
      (K.deep 0 0) (K.deep 0 0) hsl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, e, o, _, _, _, hpc⟩ := P
    rw [show nx 5 s = _ from slN_eq hpc]
    exact ⟨_, Step.sl s 0 false _ _ _ _ _ _ _ hpc⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, e, o, _, _, _, hpc⟩ := P
    rw [show nx 6 s = _ from hlN_eq hpc]
    exact ⟨_, Step.hl s 0 false _ _ _ _ _ _ hpc⟩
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
    exact ⟨_, Step.rA5 s 0 rfl hr (by decide)
      (.inr ⟨I (by decide) (by decide), K.pc 0 true (.inr rfl)⟩)⟩
  · obtain ⟨_, hr, _, _, _, hc0, hcc, hrk⟩ := P
    exact ⟨_, Step.rE5 s rfl hr (fun t ht => by rw [nt1 ht]; exact hrk)
      (fun c hc => by rw [nc1 hc]; exact hc0) hcc K.sc⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.nul s 0 false 0 (ctx K hE (I (by decide) (by decide))) (K.deep 0 0)⟩
  · obtain ⟨hcp, _, _, _, ⟨_, _, _, hy, _⟩, _⟩ := P
    exact ⟨_, Step.ch s (fun r => r = A s) hcp (fun r _ => hy r)
      (fun r hr u => by
        have : r = 4 * s.nid := hr
        show 2 * u + 1 ≠ r; omega)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h3 s hcp (hs_of hE)⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (I (by decide) (by decide)) (K.pc 0 true (.inr rfl)) (by have := hE.1; omega) (K.deep 0)
      (fun u hu _ => by
        rw [nt1 hu]; exact ⟨I (by decide) (by decide), K.pc 0 true (.inr rfl)⟩)⟩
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

theorem io {k : Nat} (hk : k < 23) {tk : Nat → Prop} (h : ∀ n, n % 23 = k → tk n) :
    InfOft tk :=
  fun N => ⟨23 * N + k, by omega, h _ (by omega)⟩

theorem dis_at {k : Nat} (hk : k < 23) {en : Nat → Prop} (h : ∀ n, n % 23 = k → ¬ en n)
    {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis (io hk h)

theorem dis_all {en : Nat → Prop} (h : ∀ n, ¬ en n) {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis fun N => ⟨N, Nat.le_refl _, h N⟩

theorem idle0 {n : Nat} (h : n % 23 = 0) (t : Nat) (b : Bool) : (ρ n).pc t b = .idle := by
  by_cases hth : t ≠ 0 ∨ b = true
  · exact (com n).pc t b hth
  · simp only [not_or, not_not, Bool.not_eq_true] at hth
    obtain ⟨rfl, rfl⟩ := hth
    exact idle n (by omega) (by omega)

/-- The slow path and the heal are disabled at the start of every period. -/
theorem pc_dis (t : Nat) (b : Bool) {P : Pc} (hP : P ≠ .idle) {tk : Nat → Prop} :
    WFair (fun n => (ρ n).pc t b = P) tk :=
  dis_at (k := 0) (by decide) fun n h e => hP (by rw [← e, idle0 h])

/-- A context idle at `m` while a checkpoint is pending is idle at `m + 1`: the load starts only
once the thread has acknowledged the epoch. -/
theorem start_idle {c m t : Nat} {h : Bool} (ht : t < C.nt) (hp : PendOn C (ρ m) c)
    (hi : (ρ m).pc t h = .idle) : (ρ (m + 1)).pc t h = .idle := by
  rw [nt1 ht] at hi ⊢
  cases h with
  | true => exact (com (m + 1)).pc 0 true (.inr rfl)
  | false =>
    by_cases h5 : (m + 1) % 23 = 5
    · exfalso
      obtain ⟨u, hu, _, _, hlt⟩ := hp
      rw [nt1 hu] at hlt
      have P4 := ph (n := m) (k := 4) (by omega)
      have := P4.2.2.1.1
      omega
    · by_cases h6 : (m + 1) % 23 = 6
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc⟩ := ph (n := m) (k := 5) (by omega)
        rw [hpc] at hi; cases hi
      · exact idle (m + 1) h5 h6

/-- **The hypotheses of part (b) hold on a run that copies and whose loads heal.** -/
theorem bctx : BCtx C D ρ := by
  refine ⟨rfl, rfl, rfl, by decide, run, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- MFair
  · intro t h a f j sr x e o; exact pc_dis t h (by simp)
  · intro t h a f j sr v w; exact pc_dis t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t _; exact dis_all fun n h => (com n).parked t h.1
  · intro c _ _
    exact io (k := 8) (by decide) fun n h => (ph (n := n + 1) (k := 9) (by omega)).2.2.2.2.1 c
  · intro x; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).1] at hen; exact absurd hen.1 (by simp)
  · intro _; exact io (k := 10) (by decide) fun n h => (ph (n := n + 1) (k := 11) (by omega)).2.1
  · intro c hc _
    rw [nc1 hc]
    exact io (k := 11) (by decide) fun n h =>
      (ph (n := n + 1) (k := 12) (by omega)).2.2.2.2.2.2.2
  · intro _; exact io (k := 12) (by decide) fun n h => (ph (n := n + 1) (k := 13) (by omega)).2.1
  · intro t ht _
    rw [nt1 ht]
    exact io (k := 13) (by decide) fun n h =>
      (ph (n := n + 1) (k := 14) (by omega)).2.2.2.2.2.2.2
  · intro _; exact io (k := 14) (by decide) fun n h => (ph (n := n + 1) (k := 15) (by omega)).1
  · exact dis_at (k := 0) (by decide) fun n h hf => by
      have := (ph h).2.1; have := hf.1; omega
  -- HFair
  · intro t h a f j sr x e o; exact pc_dis t h (by simp)
  · intro t h a f j sr v w; exact pc_dis t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t ht _
    rw [nt1 ht]
    exact io (k := 3) (by decide) fun n h => (ph (n := n + 1) (k := 4) (by omega)).2.2.1.1
  · intro c hc
    exact dis_all fun n ⟨_, h⟩ => h 0 (by decide) ((com n).parked 0) (by rw [(com n).cpu, nc1 hc])
  · intro _; exact io (k := 7) (by decide) fun n h => (ph (n := n + 1) (k := 8) (by omega)).1
  · intro _; exact io (k := 19) (by decide) fun n h => (ph (n := n + 1) (k := 20) (by omega)).1
  -- CFair
  · intro x; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).1] at hen; exact absurd hen.1 (by simp)
  · intro x b; exact dis_at (k := 0) (by decide) fun n h hen => by
      rw [(ph h).2.2.2.2.2.2 x] at hen; cases hen
  · intro _; exact io (k := 22) (by decide) fun n h => (ph (n := n + 1) (k := 0) (by omega)).1
  -- choose, H3, H1
  · intro _; exact io (k := 16) (by decide) fun n h => (ph (n := n + 1) (k := 17) (by omega)).1
  · intro _; exact io (k := 17) (by decide) fun n h => (ph (n := n + 1) (k := 18) (by omega)).1
  · intro _; exact io (k := 2) (by decide) fun n h => (ph (n := n + 1) (k := 3) (by omega)).1
  -- FPrio
  · intro n _ c
    exact ⟨n, Nat.le_refl _, fun m _ ⟨t, h, ht, _, _, hp, hi, hn⟩ =>
      hn ⟨start_idle ht hp hi, (com (m + 1)).parked t, by rw [(com (m + 1)).cpu, (com m).cpu]⟩⟩
  -- Abandon
  · intro n h0 h1
    have P0 := (inv n).2
    have P1 := (inv (n + 1)).2
    rw [Nat.add_mod] at P1
    have hk : n % 23 < 23 := Nat.mod_lt _ (by decide)
    generalize n % 23 = k at hk P0 P1
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨
        k = 21 ∨ k = 22 := by omega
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

theorem nx21_nid (s : St) : (nx 21 s).nid = s.nid := by
  simp only [nx]; split <;> rfl

/-- **Every cycle copies.** Infinitely often the copy phase starts with `A` to copy, the
evacuation set is `{A}`, and two steps later `A` is moved to `A + 2`. -/
theorem copy_real (N : Nat) : ∃ n, N ≤ n ∧ (ρ n).cp = .copy ∧
    (∀ r, (ρ n).ev r ↔ r = A (ρ n)) ∧ ToCopy C (ρ n) (A (ρ n)) ∧
    (ρ (n + 2)).rs (A (ρ n)) = .moved (A (ρ n) + 2) := by
  refine ⟨23 * N + 20, by omega, ?_⟩
  have h16 : (23 * N + 20) % 23 = 20 := by omega
  obtain ⟨hcp, _, _, _, _, ⟨_, hevs, hmA, _⟩, hrs, _⟩ := ph h16
  have P18 := ph (n := 23 * N + 20 + 2) (k := 22) (by omega)
  have e1 : ρ (23 * N + 20 + 1) = nx 20 (ρ (23 * N + 20)) := by
    show nx ((23 * N + 20) % 23) _ = _; rw [h16]
  have e2 : ρ (23 * N + 20 + 2) = nx 21 (ρ (23 * N + 20 + 1)) := by
    show nx ((23 * N + 20 + 1) % 23) _ = _; rw [show (23 * N + 20 + 1) % 23 = 21 by omega]
  have hA : A (ρ (23 * N + 20 + 2)) = A (ρ (23 * N + 20)) := by
    simp only [A]; rw [e2, nx21_nid, e1]; rfl
  refine ⟨hcp, hevs, ⟨(hevs _).2 rfl, hmA, hrs _⟩, ?_⟩
  have := P18.2.2.2.2.2.2.2.2.1
  rw [hA] at this; exact this

/-- **Every period's load takes the slow path and heals.** Infinitely often the thread's load
is on the slow path, the next step is its heal, and the step after that has written the healed
reference into the field and left the thread idle. -/
theorem heal_real (N : Nat) : ∃ n, N ≤ n ∧
    (∃ a f j sr x e o, (ρ n).pc 0 false = .slow a f j sr (.ptr x e o)) ∧
    (∃ a f j sr v w, (ρ (n + 1)).pc 0 false = .heal a f j sr v w ∧ (ρ (n + 2)).fld a f = w) ∧
    (ρ (n + 2)).pc 0 false = .idle := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc5⟩ :=
    ph (n := 23 * N + 5) (k := 5) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, e, o, _, _, hfl, hpc⟩ :=
    ph (n := 23 * N + 5 + 1) (k := 6) (by omega)
  have e2 : ρ (23 * N + 5 + 2) = nx 6 (ρ (23 * N + 5 + 1)) := by
    show nx ((23 * N + 5 + 1) % 23) _ = _
    rw [show (23 * N + 5 + 1) % 23 = 6 by omega]
  refine ⟨23 * N + 5, by omega, ⟨_, _, _, _, _, _, _, hpc5⟩, ⟨_, _, _, _, _, _, hpc, ?_⟩,
    idle _ (by omega) (by omega)⟩
  rw [e2, show nx 6 (ρ (23 * N + 5 + 1)) = _ from hlN_eq hpc]
  simp [hlSt, hfl, upd]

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

end WitnessB3
end Binman
