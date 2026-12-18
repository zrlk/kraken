import Scc.Cert.MapsWinX64
import Scc.Cert.MapsSer

/-!
# Torn-read windows on x64: hand-built texts (untrusted test)

scc cannot emit a torn read while its frontend refuses `validate`, so `windowsOk` and
`Tables.g2Ok` are tested on hand-built texts: a function with one window and a retry loop whose
back edge calls (`F: call g; jmp R`), and one with two windows, are accepted; each mutant of the
window-check design's list is refused, with the rule it breaks named in the message. The
accepted tables also serialise and read back (`Scc.Cert.Maps.roundTrip`).

Not built here: `win_flags_live` (no text that passes W3 can keep a flags value live across the
range: its `cmp` writes the flags before every exit) and `defassign_seqstart` (DefAssign's test).
-/

namespace Scc.Cert.MapsWinX64Test
open Scc.Cert.Maps Scc.Cert.MapsX64
open Scc.Emit.X64 (i64 mem)

/-- A text item: a label or an instruction. -/
inductive TI where
  | L (l : String)
  | I (d : Directive)

/-- The instructions (each of size 1, at its index) and labels of a hand-built text. -/
def build (ts : List TI) : List (Nat × Directive) × List (Nat × String) :=
  let r := ts.foldl (fun (acc : List (Nat × Directive) × List (Nat × String) × Nat) t =>
    match t with
    | .L l => (acc.1, (acc.2.2, l) :: acc.2.1, acc.2.2)
    | .I d => ((acc.2.2, d) :: acc.1, acc.2.1, acc.2.2 + 1)) ([], [], 0)
  (r.1.reverse, r.2.1.reverse)

def ld (d b : Reg64) (o : Int := 0) : TI := .I (i64 (.mov (.reg (.low d .W64)) (.regOrMem (.mem (mem b o)))))
def mv (d s : Reg64) : TI := .I (i64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low s .W64)))))
def cmpR (a b : Reg64) : TI := .I (i64 (.cmp (.reg (.low a .W64)) (.regOrMem (.reg (.low b .W64)))))
def jne (l : String) : TI := .I (i64 (.jcc .nz l))
def rel (l : String) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)
def jmp (l : String) : TI := .I (i64 (.jmp (rel l)))
def call (g : String) : TI := .I (i64 (.call (rel g)))
def ret : TI := .I (i64 .ret)
def st (b : Reg64) (o : Int) (s : Reg64) : TI := .I (i64 (.mov (.mem (mem b o)) (.regOrMem (.reg (.low s .W64)))))
def push (s : Reg64) : TI := .I (i64 (.push (.regOrMem (.reg (.low s .W64)))))
def lockAdd (b : Reg64) : TI := .I (i64 (.lockBin .add (mem b 0) (.imm (.int64 1))))
def testI (r : Reg64) : TI := .I (i64 (.test (.reg (.low r .W64)) (.imm (.int64 7))))
/-- `testq $1, r`: the parity test (W2′). -/
def testP (r : Reg64) : TI := .I (i64 (.test (.reg (.low r .W64)) (.imm (.int64 1))))

def wR := twName "R" "0"
def wS := twName "S" "0"
def wC := twName "C" "0"
def wF := twName "F" "0"

/-- The window: W = `(%r12)`, P = `%r10`, D = `%r11` (the field at 16 of B = `%rbx`), Q = `%rax`. -/
def win (o : Int := 16) : List TI :=
  [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx o, ld .rax .r12, cmpR .rax .r10, jne wF, .L wC]

/-- The parity test at C (W2′): an odd P leaves by F. -/
def par : List TI := [testP .r10, jne wF]

/-- A function with one window: a call before it, the parity test, the success path, and the
retry path. -/
def pos : List TI :=
  [.L "f", call "g"] ++ win ++ par ++ [mv .rdi .r11, ret, .L wF, call "g", jmp wR]

/-- Its sequence-start map at R (1): B and W's base, heap roots. -/
def ss (rs : List (Loc × Tag) := [(.reg 3, .heap), (.reg 12, .heap)]) : RootMap :=
  { pt := ⟨.seqStart, 1⟩, roots := rs }

def desc : Rseq := { start := 2, commit := 6, restart := 1, fail := 10 }
/-- The tables: maps `ms`, descriptors `qs`, and a call map at each retry call's return
address (the instruction after F). -/
def tabs (ms : List RootMap := [ss]) (qs : List Rseq := [desc]) : Tables :=
  { maps := ms ++ qs.map (fun q => { pt := ⟨.call, q.fail + 1⟩, roots := [] }), succs := [], rseq := qs }

/-- The check's message (`""`: accepted). -/
def check (ts : List TI) (t : Tables := tabs) : String :=
  let (ds, ls) := build ts
  match windowsOk ds ls t with
  | .ok _ => ""
  | .error e => e

/-- The message names the rule `r` (`r` occurs in it). -/
def refuses (r : String) (ts : List TI) (t : Tables := tabs) : Bool :=
  containsK (check ts t) r

-- Accepted: the window, its tables have the shape with windows, and they serialise and read
-- back.
#guard check pos == ""
#guard (tabs).g2Ok
#guard ((roundTrip (tabs) (fun a => some s!"L{a}") { stackmap := none, msStart := none, msRet := none }
    (fun l => if l.startsWith "L" then (l.drop 1).toNat?.map (0x400000 + ·) else
      if l == "scc_text_start" then some 0x400000 else if l == "scc_text_end" then some 0x400040 else none)
    0x600000).toOption.map (·.2)) == some (tabs)
-- A text without windows and tables without descriptors: nothing to check.
#guard check [.L "f", call "g", ret] (tabs [] []) == ""

/-- Two windows in one function (ids 0 and 1), each with its retry. -/
def two : List TI :=
  [.L "f", call "g"] ++ win ++ par ++
  [.L (twName "R" "1"), ld .r10 .r12 8, .L (twName "S" "1"), ld .r11 .rbx 24, ld .rax .r12 8,
   cmpR .r10 .rax, jne (twName "F" "1"), .L (twName "C" "1"), testP .r10, jne (twName "F" "1"), ret,
   .L wF, call "g", jmp wR, .L (twName "F" "1"), call "g", jmp (twName "R" "1")]
def twoT : Tables :=
  tabs [ss, { pt := ⟨.seqStart, 8⟩, roots := [(.reg 3, .heap), (.reg 12, .heap)] }]
    [{ desc with fail := 16 }, { start := 9, commit := 13, restart := 8, fail := 18 }]
#guard check two twoT == "" && twoT.g2Ok

/-! ## The mutants: each refused, its rule named -/

/-- `pos` with the window's instructions replaced by `w`. -/
def withWin (w : List TI) : List TI := [.L "f", call "g"] ++ w ++ par ++ [mv .rdi .r11, ret, .L wF, call "g", jmp wR]

-- win_call / win_alloc: a call between the word load and the re-read.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, call "scc_rt_alloc", ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_two_words: a second word load.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .r9 .rbx 24, ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_base_clobber: D is W's base register.
#guard refuses "W3′" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r12 .rbx 16, ld .rax .r12, cmpR .rax .r10,
  jne wF, .L wC])
-- win_live_clobber / win_readD: a register move inside the range.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, mv .r9 .r11, ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_entry_at_S: a jump from after C to S.
#guard refuses "W2" (pos ++ [jmp wS])
-- win_fail_is_commit: F = C.
#guard refuses "W2" ([.L "f", call "g"] ++
  [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .rax .r12, cmpR .rax .r10, jne wF, .L wC, .L wF,
   call "g", jmp wR]) (tabs [ss] [{ desc with fail := 6 }])
-- win_other_field: the word load's base is not the map's B.
#guard refuses "W4" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .r13 16, ld .rax .r12, cmpR .rax .r10,
  jne wF, .L wC])
-- The word load's displacement is not a word multiple.
#guard refuses "W4" (withWin (win 12))
-- w_misaligned: the protocol word W at a displacement that is not a multiple of 8 (here 4);
-- at a multiple of 8 (8, -8) it is accepted.
/-- The window with W = `o(%r12)`. -/
def winW (o : Int) : List TI :=
  [.L wR, ld .r10 .r12 o, .L wS, ld .r11 .rbx 16, ld .rax .r12 o, cmpR .rax .r10, jne wF, .L wC]
#guard check (withWin (winW 4)) == "window 0: W4: the protocol word's displacement is not a multiple of 8"
#guard [8, -8].all fun o => check (withWin (winW o)) == ""
-- win_backedge: the range's jump goes back to S.
#guard refuses "W2" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .rax .r12, cmpR .rax .r10,
  jne wS, .L wC])
-- win_store: a store to a frame slot inside the range.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, st .rbp (-8) .r11, ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_push.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, push .r11, ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_lock.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, lockAdd .rbx, ld .rax .r12,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- win_test (barrier_before_validate): `test D, mask` before C.
#guard refuses "W3" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .rax .r12, testI .r11,
  cmpR .rax .r10, jne wF, .L wC]) (tabs [ss] [{ desc with commit := 7, fail := 11 }])
-- The same forbidden instructions in place of one of the five (the range keeps its length, so
-- the whitelist itself refuses them): a call, a store, a push, a locked add, a register move in
-- place of the re-read, and `test` in place of the compare.
/-- `pos` with item `i` of `win` replaced by `x` (item 4 the re-read, 5 the compare). -/
def subst (i : Nat) (x : TI) : List TI := withWin ((win.take i) ++ [x] ++ (win.drop (i + 1)))
#guard check (subst 4 (ld .rax .r12)) == ""
#guard [subst 4 (call "scc_rt_alloc"), subst 4 (st .rbp (-8) .r11), subst 4 (push .r11), subst 4 (lockAdd .rbx),
  subst 4 (mv .rax .r11), subst 5 (testI .r11)].all fun ts =>
  check ts == "window 0: W3: the range is not exactly the observation, the word load, the re-read, cmp and jne"
-- win_obs_mismatch: the re-read's displacement differs.
#guard refuses "W4" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .rax .r12 8, cmpR .rax .r10,
  jne wF, .L wC])
-- The compare is not of P and Q.
#guard refuses "W4" (withWin [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, ld .rax .r12, cmpR .rax .r11,
  jne wF, .L wC])
-- win_restart_inside: restart := S (the shape refuses it; so does W1).
#guard !(tabs [{ ss with pt := ⟨.seqStart, 2⟩ }] [{ desc with restart := 2 }]).g2Ok
-- win_restart_not_obs: R is not the instruction just before S.
#guard refuses "W1" ([.L "f", .L wR, call "g"] ++ (win.drop 1) ++ [mv .rdi .r11, ret, .L wF, call "g", jmp wR])
  (tabs [{ ss with pt := ⟨.seqStart, 0⟩ }] [{ desc with restart := 0 }])
-- win_label_target: a jump from outside into (S, C).
#guard refuses "W2" ([.L "f", call "g"] ++
  [.L wR, ld .r10 .r12, .L wS, ld .r11 .rbx 16, .L ".Lin", ld .rax .r12, cmpR .rax .r10, jne wF, .L wC] ++
  par ++ [mv .rdi .r11, ret, .L wF, call "g", jmp wR, jmp ".Lin"])
-- win_map_inside: a block-entry map keyed inside [S, C) (the shape refuses it).
#guard !(tabs [ss, { pt := ⟨.blockEntry, 3⟩, roots := [] }]).g2Ok
-- win_overlap: two descriptors overlap (the shape refuses it).
#guard !(tabs [ss, { ss with pt := ⟨.seqStart, 3⟩ }] [desc, { start := 4, commit := 8, restart := 3, fail := 9 }]).g2Ok
-- win_orphan_label: a reserved label with no descriptor.
#guard refuses "W1" (pos ++ [.L (twName "R" "9"), ret])
-- ... and a descriptor with no labels.
#guard refuses "W1" ([.L "f", call "g", ld .r10 .r12, ld .r11 .rbx 16, ld .rax .r12, cmpR .rax .r10, ret])
-- start_map_missing (the shape refuses it; so does the window check).
#guard !(tabs []).g2Ok
#guard refuses "W5a" pos (tabs [])
-- start_map_dest: the sequence-start map names D.
#guard refuses "W5a" pos (tabs [ss [(.reg 3, .heap), (.reg 12, .heap), (.reg 11, .heap)]])
-- start_map_nobase: the sequence-start map omits B.
#guard refuses "W5a" pos (tabs [ss [(.reg 12, .heap)]])
-- reg_root_missing: the sequence-start map omits W's base (or lists it as a stack address); W = B is one root.
#guard refuses "W5a′" pos (tabs [ss [(.reg 3, .heap)]])
#guard refuses "W5a′" pos (tabs [ss [(.reg 3, .heap), (.reg 12, .stack)]])
#guard check (withWin [.L wR, ld .r10 .rbx 8, .L wS, ld .r11 .rbx 16, ld .rax .rbx 8, cmpR .rax .r10, jne wF, .L wC])
  (tabs [ss [(.reg 3, .heap)]]) == ""
/-- `movq a, d` for any address operand. -/
def ldA (d : Reg64) (a : AddrExpr) : TI := .I (i64 (.mov (.reg (.low d .W64)) (.regOrMem (.mem a))))
-- w_indexed / w_riprel: W's operand has an index register, or is `%rip`-relative.
def wIdx : AddrExpr := { base := some (.reg .r12), idx := some ⟨.r9, .W8⟩, disp := .int64 0 }
def wRip : AddrExpr := Scc.Emit.X64.ripSym "gw"
#guard [wIdx, wRip].all fun a => refuses "W5a′"
  (withWin [.L wR, ldA .r10 a, .L wS, ld .r11 .rbx 16, ldA .rax a, cmpR .rax .r10, jne wF, .L wC])
-- torn_reg_in_map: a map at F names P.
#guard refuses "W5c" pos (tabs [ss, { pt := ⟨.blockEntry, 10⟩, roots := [(.reg 10, .heap)] }])
-- d_in_map_at_C: any map at C (here one naming D, and a rootless one), or at the parity branch.
#guard refuses "W2′" pos (tabs [ss, { pt := ⟨.blockEntry, 6⟩, roots := [(.reg 11, .heap)] }])
#guard refuses "W2′" pos (tabs [ss, { pt := ⟨.blockEntry, 6⟩, roots := [] }])
#guard refuses "W2′" pos (tabs [ss, { pt := ⟨.blockEntry, 7⟩, roots := [] }])
-- no_parity: no parity test at C.
#guard refuses "W2′" ([.L "f", call "g"] ++ win ++ [mv .rdi .r11, ret, .L wF, call "g", jmp wR])
  (tabs [ss] [{ desc with fail := 8 }])
-- The parity test of Q, with a mask other than 1, or not followed by `jne F`.
#guard [testP .rax, testI .r10, jmp wF].all fun x => refuses "W2′" ([.L "f", call "g"] ++ win ++ [x, jne wF, mv .rdi .r11, ret,
  .L wF, call "g", jmp wR])
#guard refuses "W2′" ([.L "f", call "g"] ++ win ++ [testP .r10, jne wR, mv .rdi .r11, ret, .L wF, call "g", jmp wR])
-- A jump to C, or to the parity branch.
#guard refuses "W2" (pos ++ [jmp wC])
#guard refuses "W2" ([.L "f", call "g"] ++ win ++ [testP .r10, .L ".Lp", jne wF, mv .rdi .r11, ret, .L wF, call "g",
  jmp wR, jmp ".Lp"])
-- dest_live_after_fail: F reads D before writing it.
#guard refuses "W5b" ([.L "f", call "g"] ++ win ++ par ++ [mv .rdi .r11, ret, .L wF, mv .rdi .r11, call "g", jmp wR])
-- retry_no_poll: F → R without a call.
#guard refuses "W6" ([.L "f", call "g"] ++ win ++ par ++ [mv .rdi .r11, ret, .L wF, jmp wR])
-- retry_unmapped_call: the retry's call has no call map at its return address.
#guard refuses "W6" pos { tabs with maps := [ss] }
-- retry_indirect: F's registers are dead, then an indirect jump (unresolved flow is reachable).
#guard refuses "W6" ([.L "f", call "g"] ++ win ++ par ++ [mv .rdi .r11, ret, .L wF, mv .r10 .rdi, mv .r11 .rdi,
  mv .rax .rdi, .I (i64 (.jmp (.reg (.low .rdx .W64)))), call "g", jmp wR])
-- A label used twice.
#guard refuses "W1" (pos ++ [.L wF, ret])
-- win_fail_mismatch: the descriptor's fail point is not F.
#guard refuses "W1" pos (tabs [ss] [{ desc with fail := 11 }])

end Scc.Cert.MapsWinX64Test
