import Scc.Cert.MapsWinA64

/-!
# Torn-read windows on AArch64: hand-built texts (untrusted test)

The AArch64 twin of `Spike/Test/MapsWinX64Test.lean`: a window (`ldar` observation, `ldr` word
load, `dmb ishld`, `ldr` re-read, `cmp`, `b.ne`, the lowering's form) with its retry is accepted,
and so are the other ordered forms (all acquire; `ldar` word load without the fence; plain
observation with `dmb ishld` after it); the mutants are refused with their rule named, among
them the AArch64-only ones: a writeback word load (`win_a64_writeback`), a register-offset load,
an exclusive store in the range, and the unordered loads `a64_no_dmb` and `a64_plain_obs` (the load-order rule).
-/

namespace Scc.Cert.MapsWinA64Test
open Scc.Cert.Maps Scc.Cert.MapsA64

inductive TI where
  | L (l : String)
  | I (d : Directive)

/-- Instructions at 4-byte steps, and labels. -/
def build (ts : List TI) : List (Nat × Directive) × List (Nat × String) :=
  let r := ts.foldl (fun (acc : List (Nat × Directive) × List (Nat × String) × Nat) t =>
    match t with
    | .L l => (acc.1, (acc.2.2, l) :: acc.2.1, acc.2.2)
    | .I d => ((acc.2.2, d) :: acc.1, acc.2.1, acc.2.2 + 4)) ([], [], 0)
  (r.1.reverse, r.2.1.reverse)

def op {w : RegWidth} (o : Operation w) : TI := .I (.instr ⟨w, o⟩)
def x (r : XReg) : RegOrZr .W64 := .low (.reg r) .W64
def xs (r : XReg) : RegOrSp .W64 := .low (.reg r) .W64
def addr (b : XReg) (o : Int) (ix : Option Index := none) : AddrExpr :=
  ⟨xs b, .imm { imm := .int64 (Int64.ofInt o), index := ix }⟩
def ld (d b : XReg) (o : Int := 0) (ix : Option Index := none) : TI := op (.LDR (x d) (.addr (addr b o ix)))
def ldar (d b : XReg) : TI := op (.LDAR .acq false .W64 (x d) (xs b))
def ldapr (d b : XReg) : TI := op (.LDAR .acqPc false .W64 (x d) (xs b))
def ldrReg (d b i : XReg) : TI :=
  op (.LDR (x d) (.addr ⟨xs b, .reg { reg := ⟨.W64, x i⟩, ext := ⟨.UXTX, .E0⟩ }⟩))
def dmbLd : TI := op (.DMB .ld)
def cmpR (a b : XReg) : TI := op (.SUBS_s (.low .XZR .W64) (x a) ⟨x b, 0, .LSL⟩)
def bne (l : String) : TI := op (.B_cond .NE (.label l))
def b (l : String) : TI := op (.B (.label l))
def bl (g : String) : TI := op (.BL (.label g))
def ret : TI := op (.RET (x .X30))
/-- `tbnz r, #bit, l`; `tbnz P, #0, F` is the parity test (W2′). -/
def tbnz (r : XReg) (l : String) (bit : Nat := 0) : TI := op (.TBNZ (x r) bit (.label l))
def mov (d s : XReg) : TI := op (.ORR_s (x d) (.low .XZR .W64) ⟨x s, 0, .LSL⟩)
def str (s bb : XReg) (o : Int) : TI := op (.STR (x s) (addr bb o))
def stxr (s bb : XReg) : TI := op (.STXR .plain .W64 (.low (.reg .X17) .W32) (x s) (xs bb))

def wR := twName "R" "0"
def wS := twName "S" "0"
def wC := twName "C" "0"
def wF := twName "F" "0"

/-- W = `[x20]`, P = x9 (`ldar`), D = x10 (the field at 16 of B = x19), Q = x11. -/
def win (fence : Bool := true) (o : Int := 16) : List TI :=
  [.L wR, ldar .X9 .X20, .L wS, ld .X10 .X19 o] ++ (if fence then [dmbLd] else []) ++
  [ld .X11 .X20, cmpR .X11 .X9, bne wF, .L wC]

/-- The parity test at C (W2′): an odd P leaves by F. -/
def par : List TI := [tbnz .X9 wF]

def withWin (w : List TI) : List TI :=
  [.L "f", bl "g"] ++ w ++ par ++ [mov .X0 .X10, ret, .L wF, bl "g", b wR]
def pos : List TI := withWin (win)

def ss (rs : List (Loc × Tag) := [(.reg 19, .heap), (.reg 20, .heap)]) : RootMap :=
  { pt := ⟨.seqStart, 4⟩, roots := rs }
/-- The descriptor of a window of `n` instructions (R included). -/
def desc (n : Nat := 6) : Rseq := { start := 8, commit := 4 + 4 * n, restart := 4, fail := 16 + 4 * n }
/-- The tables: maps `ms`, descriptors `qs`, and a call map at each retry call's return
address (the instruction after F). -/
def tabs (ms : List RootMap := [ss]) (qs : List Rseq := [desc]) : Tables :=
  { maps := ms ++ qs.map (fun q => { pt := ⟨.call, q.fail + 4⟩, roots := [] }), succs := [], rseq := qs }

def check (ts : List TI) (t : Tables := tabs) : String :=
  let (ds, ls) := build ts
  match windowsOk ds ls t with
  | .ok _ => ""
  | .error e => e

def refuses (r : String) (ts : List TI) (t : Tables := tabs) : Bool := containsK (check ts t) r

/-- Item `i` of the fenced window replaced by `t` (item 5 the re-read, 6 the compare). -/
def subst (i : Nat) (t : TI) : List TI := withWin ((win.take i) ++ [t] ++ (win.drop (i + 1)))

-- Accepted (the load-order rule): the lowering's form `ldar; ldr; dmb ishld; ldr`; all acquire (`ldar`, offset 0);
-- `ldapr` loads; an acquire word load without the fence; a plain observation with `dmb ishld`
-- after it and after the word load.
#guard check pos == "" && (tabs).g2Ok
#guard check (withWin [.L wR, ldar .X9 .X20, .L wS, ldar .X10 .X19, ldar .X11 .X20, cmpR .X9 .X11, bne wF, .L wC])
  (tabs [ss] [desc 5]) == ""
#guard check (withWin [.L wR, ldapr .X9 .X20, .L wS, ldapr .X10 .X19, ld .X11 .X20, cmpR .X9 .X11, bne wF, .L wC])
  (tabs [ss] [desc 5]) == ""
#guard check (withWin [.L wR, ld .X9 .X20, .L wS, dmbLd, ld .X10 .X19 16, dmbLd, ld .X11 .X20, cmpR .X11 .X9,
  bne wF, .L wC]) (tabs [ss] [desc 7]) == ""
-- a64_no_dmb: the word load is a plain ldr and no `dmb ishld` precedes the re-read; also with
-- the fence after the observation only.
#guard refuses "W4o" (withWin (win false)) (tabs [ss] [desc 5])
#guard refuses "W4o" (withWin [.L wR, ld .X9 .X20, .L wS, dmbLd, ld .X10 .X19 16, ld .X11 .X20, cmpR .X11 .X9,
  bne wF, .L wC]) (tabs [ss] [desc 6])
-- a64_plain_obs: a plain ldr observation with no `dmb ishld` after it, with the word load fenced
-- or acquire.
#guard refuses "W4o" (subst 1 (ld .X9 .X20))
#guard refuses "W4o" (withWin [.L wR, ld .X9 .X20, .L wS, ldar .X10 .X19, ld .X11 .X20, cmpR .X9 .X11, bne wF, .L wC])
  (tabs [ss] [desc 5])
-- reg_root_missing: the sequence-start map omits W's base.
#guard refuses "W5a′" pos (tabs [ss [(.reg 19, .heap)]])

def shape := "window 0: W3: the range is not exactly the observation, [dmb ishld,] the word load, [dmb ishld,] the re-read, cmp and b.ne"
#guard check (subst 5 (ld .X11 .X20)) == ""
-- win_call, win_store, win_lock (stxr), a register move, in place of the re-read: the whitelist.
#guard [subst 5 (bl "scc_rt_alloc"), subst 5 (str .X10 .X29 (-8)), subst 5 (stxr .X10 .X19),
  subst 5 (mov .X11 .X10)].all fun ts => check ts == shape
-- win_a64_writeback: the word load pre- or post-indexed; and a register-offset word load.
#guard check (subst 3 (ld .X10 .X19 16 (some .Pre))) == shape
#guard check (subst 3 (ld .X10 .X19 16 (some .Post))) == shape
#guard check (subst 3 (ldrReg .X10 .X19 .X12)) == shape
-- A barrier other than `dmb ishld` in the fence's place.
#guard check (subst 4 (op (.DMB .sy))) == "window 0: W3: the range [R, C) is not the window's 5 instructions"
-- win_two_words: a second word load (the range is longer than the window).
#guard refuses "W3" (withWin ([.L wR, ldar .X9 .X20, .L wS, ld .X10 .X19 16, ld .X12 .X19 24] ++ (win.drop 4)))
  (tabs [ss] [desc 7])
-- win_base_clobber: D is W's base.
#guard refuses "W3′" (withWin [.L wR, ldar .X9 .X20, .L wS, ld .X20 .X19 16, dmbLd, ld .X11 .X20, cmpR .X11 .X9,
  bne wF, .L wC])
-- win_other_field: the word load's base is not the map's B.
#guard refuses "W4/W5a" (subst 3 (ld .X10 .X21 16))
-- win_obs_mismatch.
#guard refuses "W4" (subst 5 (ld .X11 .X20 8))
-- The word load's offset is not a word multiple.
#guard refuses "W4" (withWin (win true 12))
-- w_misaligned: the protocol word W at an offset that is not a multiple of 8 (here 4; a plain
-- ldr observation, as `ldar` has no offset); at 8 it is accepted.
/-- The window with W = `[x20, #o]`, plain loads fenced. -/
def winW (o : Int) : List TI :=
  [.L wR, ld .X9 .X20 o, .L wS, dmbLd, ld .X10 .X19 16, dmbLd, ld .X11 .X20 o, cmpR .X11 .X9, bne wF, .L wC]
#guard check (withWin (winW 4)) (tabs [ss] [desc 7]) ==
  "window 0: W4: the protocol word's displacement is not a multiple of 8"
#guard check (withWin (winW 8)) (tabs [ss] [desc 7]) == ""
-- The compare is not of P and Q.
#guard refuses "W4" (subst 6 (cmpR .X11 .X10))
-- win_entry_at_S.
#guard refuses "W2" (pos ++ [b wS])
-- win_backedge.
#guard refuses "W2" (subst 7 (bne wS))
-- win_restart_not_obs.
#guard refuses "W1" ([.L "f", .L wR, bl "g"] ++ (win.drop 1) ++ [mov .X0 .X10, ret, .L wF, bl "g", b wR])
  (tabs [{ ss with pt := ⟨.seqStart, 0⟩ }] [{ desc with restart := 0 }])
-- win_orphan_label.
#guard refuses "W1" (pos ++ [.L (twName "S" "7"), ret])
-- start_map_dest / start_map_nobase / start_map_missing.
#guard refuses "W5a" pos (tabs [ss [(.reg 19, .heap), (.reg 20, .heap), (.reg 10, .heap)]])
#guard refuses "W4/W5a" pos (tabs [ss [(.reg 20, .heap)]])
#guard refuses "W5a" pos (tabs [])
-- torn_reg_in_map: a map at F names Q.
#guard refuses "W5c" pos (tabs [ss, { pt := ⟨.blockEntry, 40⟩, roots := [(.reg 11, .heap)] }])
-- d_in_map_at_C: any map at C (here one naming D, and a rootless one).
#guard refuses "W2′" pos (tabs [ss, { pt := ⟨.blockEntry, 28⟩, roots := [(.reg 10, .heap)] }])
#guard refuses "W2′" pos (tabs [ss, { pt := ⟨.blockEntry, 28⟩, roots := [] }])
-- no_parity: no parity test at C.
#guard refuses "W2′" ([.L "f", bl "g"] ++ win ++ [mov .X0 .X10, ret, .L wF, bl "g", b wR])
  (tabs [ss] [{ desc with fail := 36 }])
-- The parity test of Q, of bit 1, `tbz`, or to a label other than F.
#guard [tbnz .X11 wF, tbnz .X9 wF 1, op (.TBZ (x .X9) 0 (.label wF)), tbnz .X9 wR].all fun t =>
  refuses "W2′" ([.L "f", bl "g"] ++ win ++ [t, mov .X0 .X10, ret, .L wF, bl "g", b wR])
-- A jump to C.
#guard refuses "W2" (pos ++ [b wC])
-- dest_live_after_fail.
#guard refuses "W5b" ([.L "f", bl "g"] ++ win ++ par ++ [mov .X0 .X10, ret, .L wF, mov .X0 .X10, bl "g", b wR])
-- retry_no_poll.
#guard refuses "W6" ([.L "f", bl "g"] ++ win ++ par ++ [mov .X0 .X10, ret, .L wF, b wR])
-- retry_unmapped_call: the retry's call has no call map at its return address.
#guard refuses "W6" pos { tabs with maps := [ss] }
-- retry_indirect: F's registers are dead, then `br` (unresolved flow is reachable).
#guard refuses "W6" ([.L "f", bl "g"] ++ win ++ par ++ [mov .X0 .X10, ret, .L wF, mov .X9 .X0, mov .X10 .X0,
  mov .X11 .X0, op (.BR (x .X16)), bl "g", b wR])
-- win_fail_is_commit.
#guard refuses "W2" ([.L "f", bl "g"] ++ win ++ [.L wF, bl "g", b wR]) (tabs [ss] [{ desc with fail := desc.commit }])
-- win_fail_mismatch: the descriptor's fail point is not F.
#guard refuses "W1" pos (tabs [ss] [{ desc with fail := desc.fail + 4 }])

end Scc.Cert.MapsWinA64Test
