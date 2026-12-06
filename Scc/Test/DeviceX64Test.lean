import Scc.Emit.X64
import Scc.Test.BarPage

/-!
# Tests of device accesses and the bounds check, x86-64 (`Scc.Lower.Device`)

On `Scc.Test.BarPage.goldenProg` and `barProg`:

* the exact instruction text of the bounds check `bc_<s>` for `s = 1, 2, 4, 8`: three compares
  (`cmp`/`jb`, `cmp`/`ja`, `and`+`cmp`/`jne`; no alignment test for `s = 1`), one `sub`, one
  `and`, one wrapping `add`, and no abort, call, system call or `jc` (the checked addition's
  carry branch);
* the exact text of the split check (size 0) `sc_1`, `sc_off4`, `sc_addr4`: no length test, the
  alignment test (mask 3) on the offset before the address computation, or on the address after it;
* byte and halfword stores, device or not, are one `movb`/`movw` (x86-64 needs no device path);
* every device load, plain or acquire, is the `mov` of its width and then `lfence` (`loadsFn`); an
  ordinary load, a cell load and a device store have no `lfence`;
* every item re-parses, for both programs.

The `Scc.Lower.Device.check` refusals are ISA-independent and tested in `Scc.Test.DeviceA64`.
-/

namespace Scc.Test.DeviceX64

open Scc.IR Scc.Emit.X64 Scc.Test.BarPage

/-- The printed lines of a function's items (from its label to its `.size` line). -/
def fnLines (its : List Item) (f : String) : List String :=
  let r := its.dropWhile fun it => it.line? != some s!"{f}:"
  (r.takeWhile fun it => it.line? != some s!"\t.size {f}, .-{f}").filterMap (·.line?)

def goldenItems : List Item := ((emitItemsMaps goldenProg).toOption.map (·.1)).getD []

/-- No abort edge, call or system call in the lines. -/
def noAbortLines (ls : List String) : Bool :=
  ls.all fun l => !(l.contains "abort" || l.contains "scc_rt" || l.contains "ovf" ||
    l.startsWith "\tcall" || l.startsWith "\tsyscall" || l.startsWith "\tjc" ||
    l.startsWith "\tjae")

/-- The bounds sequence of `bc_<s>`: its lines from the check's entry label `chk` to the success
exit `ok` (exclusive). -/
def seqLines (s : Nat) : List String :=
  ((fnLines goldenItems s!"bc_{s}").dropWhile (!·.endsWith "chk:")).takeWhile (!·.endsWith "ok:")

/-- The split check of `f` (`Scc.Test.BarPage.splitFns`): its lines from `chk` to `ok` (exclusive). -/
def scLines (f : String) : List String :=
  ((fnLines goldenItems f).dropWhile (!·.endsWith "chk:")).takeWhile (!·.endsWith "ok:")

#guard !goldenItems.isEmpty
#guard goldenItems.all (·.roundTrips)
#guard (emitItemsMaps barProg).toOption.any fun (its, _) => its.all (·.roundTrips)
#guard [1, 2, 4, 8].all fun s => noAbortLines (fnLines goldenItems s!"bc_{s}")
#guard ["sc_1", "sc_off4", "sc_addr4"].all fun f => noAbortLines (fnLines goldenItems f) && !(scLines f).isEmpty
#guard [1, 2, 4, 8].all fun s => !(seqLines s).isEmpty

/-- info: .Lbc_1.chk:
	movq -16(%rbp), %rax
	movq $1, %rcx
	cmpq %rcx, %rax
	jb .Lbc_1.fail
	jmp .Lbc_1.chk_off
.Lbc_1.chk_off:
	movq -16(%rbp), %rax
	movq $1, %rcx
	subq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -24(%rbp), %rax
	movq -32(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lbc_1.fail
	jmp .Lbc_1.chk_addr
.Lbc_1.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -40(%rbp)
	jmp .Lbc_1.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 1))
/-- info: .Lbc_2.chk:
	movq -16(%rbp), %rax
	movq $2, %rcx
	cmpq %rcx, %rax
	jb .Lbc_2.fail
	jmp .Lbc_2.chk_off
.Lbc_2.chk_off:
	movq -16(%rbp), %rax
	movq $2, %rcx
	subq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -24(%rbp), %rax
	movq -32(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lbc_2.fail
	jmp .Lbc_2.chk_al
.Lbc_2.chk_al:
	movq -24(%rbp), %rax
	movq $1, %rcx
	andq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -32(%rbp), %rax
	movq $0, %rcx
	cmpq %rcx, %rax
	jne .Lbc_2.fail
	jmp .Lbc_2.chk_addr
.Lbc_2.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -40(%rbp)
	jmp .Lbc_2.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 2))
/-- info: .Lbc_4.chk:
	movq -16(%rbp), %rax
	movq $4, %rcx
	cmpq %rcx, %rax
	jb .Lbc_4.fail
	jmp .Lbc_4.chk_off
.Lbc_4.chk_off:
	movq -16(%rbp), %rax
	movq $4, %rcx
	subq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -24(%rbp), %rax
	movq -32(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lbc_4.fail
	jmp .Lbc_4.chk_al
.Lbc_4.chk_al:
	movq -24(%rbp), %rax
	movq $3, %rcx
	andq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -32(%rbp), %rax
	movq $0, %rcx
	cmpq %rcx, %rax
	jne .Lbc_4.fail
	jmp .Lbc_4.chk_addr
.Lbc_4.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -40(%rbp)
	jmp .Lbc_4.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 4))
/-- info: .Lbc_8.chk:
	movq -16(%rbp), %rax
	movq $8, %rcx
	cmpq %rcx, %rax
	jb .Lbc_8.fail
	jmp .Lbc_8.chk_off
.Lbc_8.chk_off:
	movq -16(%rbp), %rax
	movq $8, %rcx
	subq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -24(%rbp), %rax
	movq -32(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lbc_8.fail
	jmp .Lbc_8.chk_al
.Lbc_8.chk_al:
	movq -24(%rbp), %rax
	movq $7, %rcx
	andq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -32(%rbp), %rax
	movq $0, %rcx
	cmpq %rcx, %rax
	jne .Lbc_8.fail
	jmp .Lbc_8.chk_addr
.Lbc_8.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -40(%rbp)
	jmp .Lbc_8.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (seqLines 8))
/-- info: .Lsc_1.chk:
	jmp .Lsc_1.chk_off
.Lsc_1.chk_off:
	movq -24(%rbp), %rax
	movq -16(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lsc_1.fail
	jmp .Lsc_1.chk_addr
.Lsc_1.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -32(%rbp)
	jmp .Lsc_1.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_1"))
/-- info: .Lsc_off4.chk:
	jmp .Lsc_off4.chk_off
.Lsc_off4.chk_off:
	movq -24(%rbp), %rax
	movq -16(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lsc_off4.fail
	jmp .Lsc_off4.chk_al
.Lsc_off4.chk_al:
	movq -24(%rbp), %rax
	movq $3, %rcx
	andq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -32(%rbp), %rax
	movq $0, %rcx
	cmpq %rcx, %rax
	jne .Lsc_off4.fail
	jmp .Lsc_off4.chk_addr
.Lsc_off4.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -40(%rbp)
	jmp .Lsc_off4.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_off4"))
/-- info: .Lsc_addr4.chk:
	jmp .Lsc_addr4.chk_off
.Lsc_addr4.chk_off:
	movq -24(%rbp), %rax
	movq -16(%rbp), %rcx
	cmpq %rcx, %rax
	ja .Lsc_addr4.fail
	jmp .Lsc_addr4.chk_addr
.Lsc_addr4.chk_addr:
	movq -8(%rbp), %rax
	movq -24(%rbp), %rcx
	addq %rcx, %rax
	movq %rax, -32(%rbp)
	movq -32(%rbp), %rax
	movq $3, %rcx
	andq %rcx, %rax
	movq %rax, -40(%rbp)
	movq -40(%rbp), %rax
	movq $0, %rcx
	cmpq %rcx, %rax
	jne .Lsc_addr4.fail
	jmp .Lsc_addr4.ok -/
#guard_msgs in
#eval IO.println ("\n".intercalate (scLines "sc_addr4"))
/-- info: st_narrow:
	pushq %rbp
	movq %rsp, %rbp
	subq $32, %rsp
	movq %rdi, -8(%rbp)
	movq %rsi, -16(%rbp)
	movq %rdx, -24(%rbp)
.Lst_narrow.entry:
	movq -8(%rbp), %rcx
	movq -24(%rbp), %rax
	movb %al, 1(%rcx)
	movq -8(%rbp), %rcx
	movq -24(%rbp), %rax
	movw %ax, 2(%rcx)
	movq -16(%rbp), %rcx
	movq -24(%rbp), %rax
	movb %al, 1(%rcx)
	movq -16(%rbp), %rcx
	movq -24(%rbp), %rax
	movw %ax, 2(%rcx)
	movq %rbp, %rsp
	popq %rbp
.Lst_narrow.x0:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines goldenItems "st_narrow"))

/-! ## Device loads wait for their value: `mov; lfence` -/

def loadsItems : List Item :=
  ((emitItemsMaps { goldenProg with funcs := goldenProg.funcs ++ [loadsFn] }).toOption.map (·.1)).getD []

#guard !loadsItems.isEmpty && loadsItems.all (·.roundTrips)
-- six device loads, six `lfence`
#guard (fnLines loadsItems "ld_dev").count "\tlfence" == 6

/-- info: ld_dev:
	pushq %rbp
	movq %rsp, %rbp
	subq $80, %rsp
	movq %rdi, -8(%rbp)
	movq %rsi, -16(%rbp)
.Lld_dev.entry:
	movq -8(%rbp), %rcx
	movb 1(%rcx), %al
	lfence
	movzbl %al, %eax
	movq %rax, -24(%rbp)
	movq -8(%rbp), %rcx
	movw 2(%rcx), %ax
	lfence
	movzwl %ax, %eax
	movq %rax, -32(%rbp)
	movq -8(%rbp), %rcx
	movl 4(%rcx), %eax
	lfence
	movq %rax, -40(%rbp)
	movq -8(%rbp), %rcx
	movq 8(%rcx), %rax
	lfence
	movq %rax, -48(%rbp)
	movq -8(%rbp), %rcx
	movl 4(%rcx), %eax
	lfence
	movq %rax, -56(%rbp)
	movq -8(%rbp), %rcx
	movq 8(%rcx), %rax
	lfence
	movq %rax, -64(%rbp)
	movq -16(%rbp), %rcx
	movq (%rcx), %rax
	movq %rax, -72(%rbp)
	movq -16(%rbp), %rcx
	movq 8(%rcx), %rax
	movq %rax, -80(%rbp)
	movq -8(%rbp), %rcx
	movq -40(%rbp), %rax
	movl %eax, 4(%rcx)
	movq %rbp, %rsp
	popq %rbp
.Lld_dev.x0:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines loadsItems "ld_dev"))

/-! ## Single-width cells: one `mov` of each access's width, no fence (TSO) -/

def cellItems : List Item :=
  ((emitItemsMaps { goldenProg with funcs := goldenProg.funcs ++ [cellFn] }).toOption.map (·.1)).getD []

#guard !cellItems.isEmpty && cellItems.all (·.roundTrips)
#guard (fnLines cellItems "cellDev").all (· != "\tlfence")

/-- info: cellDev:
	pushq %rbp
	movq %rsp, %rbp
	subq $64, %rsp
	movq %rdi, -8(%rbp)
.LcellDev.entry:
	movq -8(%rbp), %rcx
	movb (%rcx), %al
	movzbl %al, %eax
	movq %rax, -16(%rbp)
	movq -8(%rbp), %rcx
	movw 2(%rcx), %ax
	movzwl %ax, %eax
	movq %rax, -24(%rbp)
	movq -8(%rbp), %rcx
	movb 1(%rcx), %al
	movzbl %al, %eax
	movq %rax, -32(%rbp)
	movq -8(%rbp), %rcx
	movw 4(%rcx), %ax
	movzwl %ax, %eax
	movq %rax, -40(%rbp)
	movq -8(%rbp), %rcx
	movl 8(%rcx), %eax
	movq %rax, -48(%rbp)
	movq -8(%rbp), %rcx
	movq 16(%rcx), %rax
	movq %rax, -56(%rbp)
	movq -8(%rbp), %rcx
	movq $1, %rax
	movb %al, 1(%rcx)
	movq -8(%rbp), %rcx
	movq $2, %rax
	movw %ax, 4(%rcx)
	movq -8(%rbp), %rcx
	movq $3, %rax
	movb %al, (%rcx)
	movq -8(%rbp), %rcx
	movq $4, %rax
	movw %ax, 2(%rcx)
	movq -8(%rbp), %rcx
	movq $5, %rax
	movl %eax, 8(%rcx)
	movq -8(%rbp), %rcx
	movq $6, %rax
	movq %rax, 16(%rcx)
	movq %rbp, %rsp
	popq %rbp
.LcellDev.x0:
	ret -/
#guard_msgs in
#eval IO.println ("\n".intercalate (fnLines cellItems "cellDev"))

end Scc.Test.DeviceX64
