module

public import KrakenSDM.Proofs.AddMem
public import KrakenSDM.Proofs.AddImm
public import KrakenSDM.Proofs.Xchg
import all Kraken.Mem

/-!
# `xadd` and `cmpxchg` without `lock`

Soundness and completeness of Kraken's `xadd` (`0F C0 /r`, `0F C1 /r`) and `cmpxchg` (`0F B0 /r`,
`0F B1 /r`) at every width, into a register (every pair of registers an assembler accepts,
`ah`..`bh` included) or into every memory operand in scope at either address size.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Kraken's side -/

/-- Kraken's status flags after `xadd`: those of `a + b`. -/
def xaddFl {n} (a b : BitVec n) : StatusFlags :=
  .from_result (a + b) ⟨(a + b).unsigned != a.unsigned + b.unsigned,
    ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned,
    (a + b).signed != a.signed + b.signed⟩

/-- Kraken's status flags after `cmpxchg` with accumulator `acc` and destination `a`: those of
`acc - a`. -/
def cmpFl {n} (acc a : BitVec n) : StatusFlags :=
  .from_result (acc - a) ⟨(acc - a).unsigned != acc.unsigned - a.unsigned,
    ((acc - a).take 4).unsigned != (acc.take 4).unsigned - (a.take 4).unsigned,
    (acc - a).signed != acc.signed - a.signed⟩

theorem interp_xadd_rr [Labels] (w : Width) (d s : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.xadd (.reg d) s)) st p).All post ↔
      post ⟨({ st with status := xaddFl (st.regs.get d) (st.regs.get s) }.setReg s (st.regs.get d)).setReg d
        (st.regs.get d + st.regs.get s), p.upper⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All]
  rfl

/-- Kraken's state after `cmpxchg` into register `d` from `s`. -/
def cmpxchgRK {w} (d s : Reg w) (st : MachineData) (pc : Int64) : MachineState :=
  if st.regs.get d == st.regs.get (.low .rax w) then
    ⟨{ st with status := cmpFl (st.regs.get (.low .rax w)) (st.regs.get d) }.setReg d (st.regs.get s), pc⟩
  else
    ⟨{ st with status := cmpFl (st.regs.get (.low .rax w)) (st.regs.get d) }.setReg (.low .rax w) (st.regs.get d), pc⟩

theorem interp_cmpxchg_rr [Labels] (w : Width) (d s : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.cmpxchg (.reg d) s)) st p).All post ↔ post (cmpxchgRK d s st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.set, cmpxchgRK]
  split <;> rfl

/-- Kraken's state after `xadd` into the memory at `A`, which held `a`, from register `r`. -/
def xaddMK {w} (A : BitVec 64) (a : BitVec w.bits) (r : Reg w) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with
      dmem := Mem.storeInt s.dmem A w.bytes (a + s.regs.get r).toInt
      status := xaddFl a (s.regs.get r) }.setReg r a, pc⟩

theorem interp_xadd_mr [Labels] (aw w : Width) (m : AddrExpr) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.xadd (.mem m) r)) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (xaddMK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i) r st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Kraken.Effects.All_require_write_access, Kraken.Effects.All]
    rfl

/-- Kraken's state after `cmpxchg` into the memory at `A`, which held `a`, from register `r`. -/
def cmpxchgMK {w} (A : BitVec 64) (a : BitVec w.bits) (r : Reg w) (s : MachineData) (pc : Int64) : MachineState :=
  if a == s.regs.get (.low .rax w) then
    ⟨{ s with
        dmem := Mem.storeInt s.dmem A w.bytes (s.regs.get r).toInt
        status := cmpFl (s.regs.get (.low .rax w)) a }, pc⟩
  else
    ⟨{ s with
        dmem := Mem.storeInt s.dmem A w.bytes a.toInt
        status := cmpFl (s.regs.get (.low .rax w)) a }.setReg (.low .rax w) a, pc⟩

theorem interp_cmpxchg_mr [Labels] (aw w : Width) (m : AddrExpr) (r : Reg w) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.cmpxchg (.mem m) r)) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (cmpxchgMK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i) r st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load,
    MachineData.set, MachineData.store, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', cmpxchgMK]
    split
    · simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      rfl
    · simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
      rfl

/-! ## The spec's operations -/

/-- `RFLAGS` `r` after `xadd` of `b` into `a`. -/
def xaddFlags {n} (r : BitVec 64) (a b : BitVec n) : BitVec 64 :=
  aluFlags r (a + b) ((a + b).unsigned != a.unsigned + b.unsigned)
    (((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned) ((a + b).signed != a.signed + b.signed)

/-- `RFLAGS` `r` after `cmpxchg` with accumulator `acc` and destination `a`. -/
def cmpFlags {n} (r : BitVec 64) (acc a : BitVec n) : BitVec 64 :=
  aluFlags r (acc - a) ((acc - a).unsigned != acc.unsigned - a.unsigned)
    (((acc - a).take 4).unsigned != (acc.take 4).unsigned - (a.take 4).unsigned) ((acc - a).signed != acc.signed - a.signed)

theorem flagsOf_xaddFlags {n} (r : BitVec 64) (a b : BitVec n) : flagsOf (xaddFlags r a b) = xaddFl a b :=
  flagsOf_aluFlags _ _ _ _ _

theorem flagsOf_cmpFlags {n} (r : BitVec 64) (acc a : BitVec n) : flagsOf (cmpFlags r acc a) = cmpFl acc a :=
  flagsOf_aluFlags _ _ _ _ _

theorem Instr_XADD_run (n : Nat) (hn : 8 ≤ n) (a b : BitVec n) (σ : St) :
    (Instr_XADD n ⟨n, a⟩ ⟨n, b⟩).run σ =
      .ok ((⟨n, a + b⟩, ⟨n, a⟩), { σ with rflags := xaddFlags σ.rflags a b }) := by
  simp only [xaddFlags, BitVec.unsigned, BitVec.signed, BitVec.take, extractLsb'_zero, ← Int.natCast_add,
    bne_natCast]
  simp [Instr_XADD, Add_eq n (by omega), RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF]
  simp [aluFlags, setStatus, setFlag]

theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) :
    x &&& 18446744073709551360#64 ||| BitVec.setWidth 64 v = x.replaceLow v := by
  have hm : (18446744073709551360#64) = ~~~(BitVec.setWidth 64 (BitVec.allOnes 8)) := by decide
  rw [hm]
  simp only [BitVec.replaceLow, BitVec.drop]
  ext i hi
  rw [BitVec.getElem_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getElem_not,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes]
  by_cases h : i < 8
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v i (by omega)]
    rw [show 8 + (i - 8) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]; omega

/-- `Write_RAX` at every width, 8 bits included. -/
theorem Write_RAX_run' (σ : St) (w : Width) (v : BitVec w.bits) :
    (Write_RAX ⟨w.bits, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr Reg64.rax.fin (wr w (σ.gpr Reg64.rax.fin) v) }) := by
  cases w
  · simp [Write_RAX, RAX_write, RAX, gprRead, gprWrite, Merge_GPR, wr, replaceLow8]
    rfl
  · exact Write_RAX_run σ .W16 trivial v
  · exact Write_RAX_run σ .W32 trivial v
  · exact Write_RAX_run σ .W64 trivial v

theorem Instr_CMPXCHG_run_n (n : Nat) (hn : 8 ≤ n) (old src : BitVec n) (ism : Bool) (σ σ' : St)
    (hW : (Write_RAX ⟨n, old⟩).run σ = .ok ((), σ')) (hr : σ'.rflags = σ.rflags) :
    (Instr_CMPXCHG n ⟨n, old⟩ ⟨n, src⟩ ism).run σ =
      if old == (σ.gpr 0).setWidth n then
        .ok ((⟨n, src⟩, true), { σ with rflags := cmpFlags σ.rflags ((σ.gpr 0).setWidth n) old })
      else
        .ok ((⟨n, old⟩, ism), { σ' with rflags := cmpFlags σ.rflags ((σ.gpr 0).setWidth n) old }) := by
  by_cases h : old = (σ.gpr 0).setWidth n
  · subst h
    simp [Instr_CMPXCHG, RAX, gprRead, Subtract_eq n (by omega), RFLAGS_Type.set_OF, RFLAGS_Type.set_SF,
      RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF]
    simp [cmpFlags, aluFlags, setStatus, setFlag]
  · have h' : ((σ.gpr 0).setWidth n - old = 0#n) = False := by
      simp only [eq_iff_iff, iff_false]
      intro hc; exact h (by simpa [BitVec.sub_add_cancel] using (congrArg (· + old) hc).symm)
    simp [Instr_CMPXCHG, RAX, gprRead, Subtract_eq n (by omega), h, h', hW, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF,
      RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF]
    simp [cmpFlags, aluFlags, setStatus, setFlag, hr]

theorem Instr_CMPXCHG_run (w : Width) (old src : BitVec w.bits) (ism : Bool) (σ : St) :
    (Instr_CMPXCHG w.bits ⟨w.bits, old⟩ ⟨w.bits, src⟩ ism).run σ =
      if old == (σ.gpr 0).setWidth w.bits then
        .ok ((⟨w.bits, src⟩, true), { σ with rflags := cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) old })
      else
        .ok ((⟨w.bits, old⟩, ism), { σ with
          gpr := update σ.gpr Reg64.rax.fin (wr w (σ.gpr Reg64.rax.fin) old)
          rflags := cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) old }) :=
  Instr_CMPXCHG_run_n w.bits (by cases w <;> decide) old src ism σ _ (Write_RAX_run' σ w old) rfl

/-! ## Registers

The register forms read and write registers through `Read_GPR`/`Write_GPR` at 16, 32 and 64 bits
and `Read_GPR8`/`Write_GPR8` at 8 bits; `ReadsReg` and `WritesReg` say what both do, in Kraken's
terms, so that the rest of each proof is stated once for every width. -/

/-- The spec's registers `g` after Kraken writes `v` to `r`. -/
def setG {w} (r : Reg w) (g : Fin 32 → BitVec 64) (v : BitVec w.bits) : Fin 32 → BitVec 64 :=
  update g r.base.fin (updR r (g r.base.fin) v)

theorem setG_rel {w} (r : Reg w) (g : Fin 32 → BitVec 64) (regs : Reg64s) (hg : ∀ q : Reg64, g q.fin = regs.get64 q)
    (v : BitVec w.bits) : ∀ q : Reg64, setG r g v q.fin = (regs.set r v).get64 q := by
  intro q
  rw [setG, update_fin, set_get64, hg]
  split
  · subst_vars; rfl
  · exact hg q

theorem updR_low (w : Width) (r : Reg64) (old : BitVec 64) (v : BitVec w.bits) : updR (.low r w) old v = wr w old v := by
  cases w <;> rfl

/-- `RD` reads register `r`, whose value is Kraken's when the spec's registers are `regs`. -/
def ReadsReg {w} (RD : M Bits) (r : Reg w) : Prop :=
  ∀ (τ : St) (regs : Reg64s), τ.efer.getLsbD 10 → Cs64 τ.cs → (∀ q : Reg64, τ.gpr q.fin = regs.get64 q) →
    RD.run τ = .ok (⟨w.bits, regs.get r⟩, τ)

/-- `WR` writes register `r` as Kraken does. -/
def WritesReg {w} (WR : Bits → M Unit) (r : Reg w) : Prop :=
  ∀ (τ : St) (v : BitVec w.bits), τ.efer.getLsbD 10 → Cs64 τ.cs →
    (WR ⟨w.bits, v⟩).run τ = .ok ((), { τ with gpr := setG r τ.gpr v })

theorem readsReg_w (w : Width) (r : Reg64) : ReadsReg (Read_GPR (idx r) (w.bits : Int)) (.low r w) := by
  intro τ regs hl hc hg
  rw [Read_GPR_run τ hl hc, slice_low, hg, ← Reg64s.get_low]

/-- The bits that name an 8-bit register in `Read_GPR8` and `Write_GPR8`. -/
abbrev bits8 (r : Reg .W8) : Bits := (Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8)

theorem readsReg8 (r : Reg .W8) (rex : Bool) (h1 : (regNum r).2.1 → rex = true) (h2 : (regNum r).2.2 → rex = false) :
    ReadsReg (Read_GPR8 (bits8 r) rex) r :=
  fun τ regs hl hc hg => Read_GPR8_run τ hl hc r rex h1 h2 regs hg

theorem writesReg_w (w : Width) (hw : Wide w) (r : Reg64) : WritesReg (Write_GPR (idx r)) (.low r w) := by
  intro τ v hl hc
  rw [Write_GPR_run_w τ hl hc r w hw v, setG, updR_low]
  rfl

/-- Kraken's registers holding the spec's registers `g`. -/
def regsOf (g : Fin 32 → BitVec 64) : Reg64s :=
  { rax := ⟨g Reg64.rax.fin⟩, rbx := ⟨g Reg64.rbx.fin⟩, rcx := ⟨g Reg64.rcx.fin⟩, rdx := ⟨g Reg64.rdx.fin⟩,
    rsi := ⟨g Reg64.rsi.fin⟩, rdi := ⟨g Reg64.rdi.fin⟩, rsp := ⟨g Reg64.rsp.fin⟩, rbp := ⟨g Reg64.rbp.fin⟩,
    r8 := ⟨g Reg64.r8.fin⟩, r9 := ⟨g Reg64.r9.fin⟩, r10 := ⟨g Reg64.r10.fin⟩, r11 := ⟨g Reg64.r11.fin⟩,
    r12 := ⟨g Reg64.r12.fin⟩, r13 := ⟨g Reg64.r13.fin⟩, r14 := ⟨g Reg64.r14.fin⟩, r15 := ⟨g Reg64.r15.fin⟩ }

theorem regsOf_get64 (g : Fin 32 → BitVec 64) (q : Reg64) : g q.fin = (regsOf g).get64 q := by
  cases q <;> rfl

theorem writesReg8 (r : Reg .W8) (rex : Bool) (h1 : (regNum r).2.1 → rex = true) (h2 : (regNum r).2.2 → rex = false) :
    WritesReg (Write_GPR8 (bits8 r) rex) r := by
  intro τ v hl hc
  rw [Write_GPR8_run τ hl hc r rex h1 h2 _ (regsOf_get64 τ.gpr) v, setG, set_get64, ← regsOf_get64]
  simp only [↓reduceIte]

theorem writesRAX (w : Width) : WritesReg Write_RAX (.low .rax w) := by
  intro τ v _ _
  rw [Write_RAX_run' τ w v, setG, updR_low]
  rfl

/-- The state after a step that writes the registers `g`, memory `m` and `RFLAGS` `fl`, ending at
`nip`. -/
def xPost (σ : St) (g : Fin 32 → BitVec 64) (m : Mem 64) (fl nip : BitVec 64) : St :=
  { σ with gpr := g, mem := m, rflags := fl, rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem xPost_rel (σ : St) (g : Fin 32 → BitVec 64) (m : Mem 64) (fl nip : BitVec 64) (k : MachineState)
    (s : MachineData) (pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ)
    (hg : ∀ q : Reg64, g q.fin = k.data.regs.get64 q) (hz : k.data.zmms = s.zmms)
    (hfl : flagsOf fl = k.data.status) (hac : fl.getLsbD 18 = σ.rflags.getLsbD 18)
    (hdf : fl.getLsbD 10 = σ.rflags.getLsbD 10) (hdf' : k.data.df = s.df)
    (hpc : nip = k.pc.toBitVec) (hm : m = k.data.dmem) (hlow : ∀ a, a ∈ k.data.dmem → Low a) :
    Inv (xPost σ g m fl nip) ∧ (xPost σ g m fl nip).fixed = σ.fixed ∧ Rel k (xPost σ g m fl nip) :=
  ⟨hinv.congr rfl hac, rfl,
    { gpr := hg, zmm := fun r => by rw [hz]; exact hrel.zmm r, flags := hfl,
      df := hdf.trans (hrel.df.trans hdf'.symm), pc := hpc, mem := hm, memLow := hlow, mxcsr := hrel.mxcsr }⟩

theorem xaddFlags_ac {n} (r : BitVec 64) (a b : BitVec n) : (xaddFlags r a b).getLsbD 18 = r.getLsbD 18 := by
  simp only [xaddFlags, aluFlags, setStatus_ac]

theorem xaddFlags_df {n} (r : BitVec 64) (a b : BitVec n) : (xaddFlags r a b).getLsbD 10 = r.getLsbD 10 := by
  simp only [xaddFlags, aluFlags, setStatus_df]

theorem cmpFlags_ac {n} (r : BitVec 64) (a b : BitVec n) : (cmpFlags r a b).getLsbD 18 = r.getLsbD 18 := by
  simp only [cmpFlags, aluFlags, setStatus_ac]

theorem cmpFlags_df {n} (r : BitVec 64) (a b : BitVec n) : (cmpFlags r a b).getLsbD 10 = r.getLsbD 10 := by
  simp only [cmpFlags, aluFlags, setStatus_df]

/-! ## Register destinations -/

/-- The spec's `xadd r, r` once both registers are read, from `Next_IP` on: `WRs` writes the source
first, then `WRd` the destination. -/
def xaddRTail (n : Nat) (WRd WRs : Bits → M Unit) (nip : BitVec 64) (src1 src2 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let (new_src1, new_src2) := (← Instr_XADD (n : Int) src1 src2)
  WRs new_src2
  WRd new_src1
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem xaddRTail_run (w : Width) {d s : Reg w} {WRd WRs : Bits → M Unit} (hd : WritesReg WRd d)
    (hs : WritesReg WRs s) (σ : St) (h : Inv σ) (nip : BitVec 64) (a b : BitVec w.bits) :
    (xaddRTail w.bits WRd WRs nip ⟨w.bits, a⟩ ⟨w.bits, b⟩).run (resetStep σ) =
      .ok ((), xPost σ (setG d (setG s σ.gpr a) (a + b)) σ.mem (xaddFlags σ.rflags a b) nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have h8 : 8 ≤ w.bits := by cases w <;> decide
  simp only [xaddRTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_XADD_run w.bits h8]
  rw [hs]
  · simp only [Outcome.bind]
    rw [hd]
    · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
        run_RIP_write]
      rfl
    all_goals first | exact hlma | exact hcs
  all_goals first | exact hlma | exact hcs

/-- The spec's `cmpxchg r, r` once both registers are read, from `Next_IP` on. -/
def cmpxchgRTail (n : Nat) (WRd : Bits → M Unit) (nip : BitVec 64) (old_dest src : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let (result, write_result) := (← Instr_CMPXCHG (n : Int) old_dest src false)
  (if write_result then WRd result else pure () : M Unit)
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `cmpxchg` into register `d`, which held `a`, from a register holding `b`. -/
def cmpxchgRS {w} (d : Reg w) (a b : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  if a == (σ.gpr 0).setWidth w.bits then
    xPost σ (setG d σ.gpr b) σ.mem (cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) a) nip
  else
    xPost σ (setG (.low .rax w) σ.gpr a) σ.mem (cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) a) nip

theorem cmpxchgRTail_run (w : Width) {d : Reg w} {WRd : Bits → M Unit} (hd : WritesReg WRd d)
    (σ : St) (h : Inv σ) (nip : BitVec 64) (a b : BitVec w.bits) :
    (cmpxchgRTail w.bits WRd nip ⟨w.bits, a⟩ ⟨w.bits, b⟩).run (resetStep σ) = .ok ((), cmpxchgRS d a b σ nip) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  by_cases hc : (a == (σ.gpr 0).setWidth w.bits) = true
  · simp only [cmpxchgRTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_CMPXCHG_run, cmpxchgRS, resetStep,
      hc, ite_true]
    rw [hd]
    · simp only [Outcome.bind, run_Branch_Taken, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
        run_RIP_write]
      rfl
    all_goals first | exact hlma | exact hcs
  · simp only [cmpxchgRTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_CMPXCHG_run, cmpxchgRS, resetStep,
      hc, Bool.false_eq_true, ite_false, run_Branch_Taken, setG, updR_low]
    rfl

theorem XADD_RR_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, s.num % 8, d.num % 8)) (hR : e.fields.rexR = s.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.XADD_GPRv_GPRv (e.decode pc σ.ds))).run σ =
      (xaddRTail w.bits (Write_GPR (idx d)) (Write_GPR (idx s)) (pc + BitVec.ofNat 64 e.ipOffset)
        ⟨w.bits, regs.get (.low d w)⟩ ⟨w.bits, regs.get (.low s w)⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.XADD_GPRv_GPRv, hdr, hsr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [readsReg_w w d (resetStep σ) regs hlma hcs hg]; simp only [Outcome.bind]
  rw [readsReg_w w s (resetStep σ) regs hlma hcs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, xaddRTail, run_bind,
    Outcome.bind_assoc]

theorem XADD_RR8_run (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (Form.XADD_GPR8_GPR8 (e.decode pc σ.ds))).run σ =
      (xaddRTail Width.W8.bits (Write_GPR8 (bits8 d) e.rex) (Write_GPR8 (bits8 s) e.rex)
        (pc + BitVec.ofNat 64 e.ipOffset) ⟨8, regs.get d⟩ ⟨8, regs.get s⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      bits8 d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      bits8 s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.XADD_GPR8_GPR8, hdr, hsr, rexflag, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [readsReg8 d e.rex hd1 hd2 (resetStep σ) regs hlma hcs hg]; simp only [Outcome.bind]
  rw [readsReg8 s e.rex hs1 hs2 (resetStep σ) regs hlma hcs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, xaddRTail, run_bind,
    Outcome.bind_assoc]
  rfl

theorem CMPXCHG_RR_run (w : Width) (d s : Reg64) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, s.num % 8, d.num % 8)) (hR : e.fields.rexR = s.num / 8)
    (hB : e.fields.rexB = d.num / 8) (ho : e.operandSize = w.bits) :
    (step (Form.CMPXCHG_GPRv_GPRv (e.decode pc σ.ds))).run σ =
      (cmpxchgRTail w.bits (Write_GPR (idx d)) (pc + BitVec.ofNat 64 e.ipOffset)
        ⟨w.bits, regs.get (.low d w)⟩ ⟨w.bits, regs.get (.low s w)⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some, idx_bits]
  have hsr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.CMPXCHG_GPRv_GPRv, hdr, hsr, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [readsReg_w w d (resetStep σ) regs hlma hcs hg]; simp only [Outcome.bind]
  rw [readsReg_w w s (resetStep σ) regs hlma hcs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, cmpxchgRTail, run_bind,
    Outcome.bind_assoc]

theorem CMPXCHG_RR8_run (d s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8)) (hR : e.fields.rexR = (regNum s).1 / 8)
    (hB : e.fields.rexB = (regNum d).1 / 8)
    (hd1 : (regNum d).2.1 → e.rex = true) (hd2 : (regNum d).2.2 → e.rex = false)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) :
    (step (Form.CMPXCHG_GPR8_GPR8 (e.decode pc σ.ds))).run σ =
      (cmpxchgRTail Width.W8.bits (Write_GPR8 (bits8 d) e.rex)
        (pc + BitVec.ofNat 64 e.ipOffset) ⟨8, regs.get d⟩ ⟨8, regs.get s⟩).run (resetStep σ) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      bits8 d := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hsr : (e.decode pc σ.ds).context.rex_r4 ++ (e.decode pc σ.ds).context.rex_r3 ++ (e.decode pc σ.ds).reg =
      bits8 s := by
    simp only [Enc.decode, Enc.context, hrm, hR, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.CMPXCHG_GPR8_GPR8, hdr, hsr, rexflag, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  rw [readsReg8 d e.rex hd1 hd2 (resetStep σ) regs hlma hcs hg]; simp only [Outcome.bind]
  rw [readsReg8 s e.rex hs1 hs2 (resetStep σ) regs hlma hcs hg]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, cmpxchgRTail, run_bind,
    Outcome.bind_assoc]
  rfl

theorem encode_xadd_rr (c : Bool) (w : Width) (hw : Wide w) (d s : Reg64) (i : Instr)
    (hrows : ∀ v, rows i v = xaddRows c w (.reg (.low d w)) (.low s w)) (choice : Nat) (val : Val) (e : Enc)
    (he : encode i choice val = some e) :
    e.form = (if c then .CMPXCHG_GPRv_GPRv else .XADD_GPRv_GPRv) ∧ e.operandSize = w.bits ∧
      e.bytes.length = e.ipOffset ∧ e.fields.modrm = some (3, s.num % 8, d.num % 8) ∧ e.fields.rexR = s.num / 8 ∧
      e.fields.rexB = d.num / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hx : xaddRows c w (.reg (.low d w)) (.low s w) =
      [row w (if c then .CMPXCHG_GPRv_GPRv else .XADD_GPRv_GPRv) [.ofReg (.low s w), .ofRm (.reg (.low d w))]] := by
    cases c <;> cases w <;> first | exact absurd hw id | rfl
  rw [hrows, hx, List.mem_singleton] at hr
  subst hr
  cases w <;> try exact absurd hw id
  all_goals
    cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
  all_goals
    simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofReg, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, Fields.pre,
      List.foldlM] at hm
    subst hm
    simp (config := {decide := true})
    all_goals first | trivial | exact ⟨trivial, by omega⟩ | omega

theorem encode_xadd_rr8 (c : Bool) (d s : Reg .W8) (i : Instr) (hrows : ∀ v, rows i v = xaddRows c .W8 (.reg d) s)
    (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e) :
    e.form = (if c then .CMPXCHG_GPR8_GPR8 else .XADD_GPR8_GPR8) ∧ e.bytes.length = e.ipOffset ∧
    ((regNum d).2.1 → e.rex = true) ∧ ((regNum d).2.2 → e.rex = false) ∧
    ((regNum s).2.1 → e.rex = true) ∧ ((regNum s).2.2 → e.rex = false) ∧
    e.fields.modrm = some (3, (regNum s).1 % 8, (regNum d).1 % 8) ∧
    e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = (regNum d).1 / 8 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hrows] at hr
  cases c <;> simp only [xaddRows, show (Width.W8 == Width.W8) = true from rfl, isMem, List.mem_singleton] at hr
  all_goals
    subst hr
    simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Width.beq_eq, Place.ofReg, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, decide_false, ite_false, Bool.false_or,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some] at hm
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨rfl, by simp, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | simp

theorem xadd_r_finish [Labels] (w : Width) (d s : Reg w) {WRd WRs : Bits → M Unit} (hd : WritesReg WRd d)
    (hs : WritesReg WRs s) (p : Std.Rco Int64) (e : Enc) (s₀ : MachineData) (σ : St) (hinv : Inv σ)
    (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hrun : Sdm.runAt e p.lower.toBitVec σ = (xaddRTail w.bits WRd WRs p.upper.toBitVec ⟨w.bits, s₀.regs.get d⟩
      ⟨w.bits, s₀.regs.get s⟩).run (resetStep σ)) :
    DetStep (.regular .W64 w (.xadd (.reg d) s)) e s₀ p σ := by
  rw [xaddRTail_run w hd hs σ hinv] at hrun
  have hr := xPost_rel σ _ σ.mem _ p.upper.toBitVec
    ⟨({ s₀ with status := xaddFl (s₀.regs.get d) (s₀.regs.get s) }.setReg s (s₀.regs.get d)).setReg d
      (s₀.regs.get d + s₀.regs.get s), p.upper⟩
    s₀ p.lower hinv hrel (setG_rel d _ (s₀.regs.set s (s₀.regs.get d)) (setG_rel s _ _ hrel.gpr _) _) rfl
    (flagsOf_xaddFlags _ _ _) (xaddFlags_ac _ _ _) (xaddFlags_df _ _ _) rfl rfl hrel.mem hrel.memLow
  exact ⟨false, fun _ => _, fun _ => _, by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), _), fun _ => hr,
    fun post => interp_xadd_rr w d s s₀ p post⟩

theorem cmpxchg_r_finish [Labels] (w : Width) (d s : Reg w) {WRd : Bits → M Unit} (hd : WritesReg WRd d)
    (p : Std.Rco Int64) (e : Enc) (s₀ : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hrun : Sdm.runAt e p.lower.toBitVec σ = (cmpxchgRTail w.bits WRd p.upper.toBitVec ⟨w.bits, s₀.regs.get d⟩
      ⟨w.bits, s₀.regs.get s⟩).run (resetStep σ)) :
    DetStep (.regular .W64 w (.cmpxchg (.reg d) s)) e s₀ p σ := by
  rw [cmpxchgRTail_run w hd σ hinv] at hrun
  have hacc : (σ.gpr 0).setWidth w.bits = s₀.regs.get (.low .rax w) := by
    rw [Reg64s.get_low, ← hrel.gpr]; rfl
  refine ⟨false, fun _ => _, fun _ => _, by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), _), fun _ => ?_,
    fun post => interp_cmpxchg_rr w d s s₀ p post⟩
  simp only [cmpxchgRS, cmpxchgRK, hacc]
  by_cases hc : (s₀.regs.get d == s₀.regs.get (.low .rax w)) = true
  · simp only [hc, ite_true]
    exact xPost_rel σ _ _ _ _ _ s₀ p.lower hinv hrel (setG_rel d _ _ hrel.gpr _) rfl (flagsOf_cmpFlags _ _ _)
      (cmpFlags_ac _ _ _) (cmpFlags_df _ _ _) rfl rfl hrel.mem hrel.memLow
  · simp only [hc, Bool.false_eq_true, ite_false]
    exact xPost_rel σ _ _ _ _ _ s₀ p.lower hinv hrel (setG_rel (.low .rax w) _ _ hrel.gpr _) rfl
      (flagsOf_cmpFlags _ _ _) (cmpFlags_ac _ _ _) (cmpFlags_df _ _ _) rfl rfl hrel.mem hrel.memLow

/-- Kraken's `xadd r, r` matches Intel's spec at every width, for every pair of registers an
assembler accepts. -/
theorem xadd_rr_matches (w : Width) (d s : Reg w) : MatchesSDM (.regular .W64 w (.xadd (.reg d) s)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  by_cases h8 : w = .W8
  · subst h8
    obtain ⟨hf, hlen, hd1, hd2, hs1, hs2, hrm, hR, hB⟩ := encode_xadd_rr8 false d s _ (fun _ => rfl) choice _ e he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    refine xadd_r_finish _ d s (writesReg8 d e.rex hd1 hd2) (writesReg8 s e.rex hs1 hs2) p e s₀ σ hinv hrel ?_
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    rw [Sdm.runAt, hf, FormName.run_XADD_GPR8_GPR8, XADD_RR8_run d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2,
      hu]
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases d with | low d _ => ?_ | _ => exact absurd hw id
  cases s with | low s _ => ?_ | _ => exact absurd hw id
  obtain ⟨hf, ho, hlen, hrm, hR, hB⟩ := encode_xadd_rr false w hw d s _ (fun _ => rfl) choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  refine xadd_r_finish _ _ _ (writesReg_w w hw d) (writesReg_w w hw s) p e s₀ σ hinv hrel ?_
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  rw [Sdm.runAt, hf, FormName.run_XADD_GPRv_GPRv, XADD_RR_run w d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB ho, hu]

/-- Kraken's `cmpxchg r, r` matches Intel's spec at every width, for every pair of registers an
assembler accepts. -/
theorem cmpxchg_rr_matches (w : Width) (d s : Reg w) : MatchesSDM (.regular .W64 w (.cmpxchg (.reg d) s)) := by
  refine matches_of_step _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  by_cases h8 : w = .W8
  · subst h8
    obtain ⟨hf, hlen, hd1, hd2, hs1, hs2, hrm, hR, hB⟩ := encode_xadd_rr8 true d s _ (fun _ => rfl) choice _ e he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    refine cmpxchg_r_finish _ d s (writesReg8 d e.rex hd1 hd2) p e s₀ σ hinv hrel ?_
    simp only [↓reduceIte] at hf
    rw [Sdm.runAt, hf, FormName.run_CMPXCHG_GPR8_GPR8,
      CMPXCHG_RR8_run d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB hd1 hd2 hs1 hs2, hu]
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases d with | low d _ => ?_ | _ => exact absurd hw id
  cases s with | low s _ => ?_ | _ => exact absurd hw id
  obtain ⟨hf, ho, hlen, hrm, hR, hB⟩ := encode_xadd_rr true w hw d s _ (fun _ => rfl) choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  refine cmpxchg_r_finish _ _ _ (writesReg_w w hw d) p e s₀ σ hinv hrel ?_
  simp only [↓reduceIte] at hf
  rw [Sdm.runAt, hf, FormName.run_CMPXCHG_GPRv_GPRv, CMPXCHG_RR_run w d s σ hinv s₀.regs hrel.gpr _ e hrm hR hB ho, hu]

/-! ## Memory destinations -/

/-- The spec's `xadd m, r` once memory is read, from `Next_IP` on: memory gets the sum, then `WRs`
writes the old value to the source register. -/
def xaddMTail (w : Width) (WRs : Bits → M Unit) (seg : Segment) (addr nip : BitVec 64) (src2 src1 : Bits) :
    M Unit := do
  Next_IP_write ⟨64, nip⟩
  let (new_src1, new_src2) := (← Instr_XADD (w.bits : Int) src1 src2)
  Logical_Mem_Write seg ⟨64, addr⟩ new_src1
  WRs new_src2
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `xadd` into the memory at `addr`, which held `a`, from register `s`
holding `b`. -/
def xaddMS {w} (s : Reg w) (addr : BitVec 64) (a b : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  xPost σ (setG s σ.gpr a) (σ.mem.storeBytes addr (wbytes w.bytes (a + b))) (xaddFlags σ.rflags a b) nip

theorem xaddMTail_run (w : Width) {s : Reg w} {WRs : Bits → M Unit} (hs : WritesReg WRs s) (σ : St) (h : Inv σ)
    (dmem : Mem 64) (hm : σ.mem = dmem) (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (addr nip : BitVec 64) (b : BitVec w.bits) (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((xaddMTail w WRs seg addr nip ⟨w.bits, b⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).Det
      ((), xaddMS s addr (BitVec.ofInt w.bits i) b σ nip) := by
  have hσ := Inv_resetStep σ h
  have hlma := h.longMode.2; have hcs := h.cs64
  have h8 : 8 ≤ w.bits := by cases w <;> decide
  simp only [xaddMTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_XADD_run w.bits h8]
  generalize hτ : ({ resetStep σ with nextIp := nip, rflags := _ } : St) = τ
  have hτi : Inv τ := by subst hτ; exact hσ.congr rfl (xaddFlags_ac _ _ _)
  have hτm : τ.mem = dmem := by subst hτ; exact hm
  refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
  subst hτ
  rw [hs]
  · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
      run_RIP_write]
    exact Outcome.det_of_eq rfl
  all_goals first | exact hlma | exact hcs

/-- The spec's `cmpxchg m, r` once memory is read, from `Next_IP` on. -/
def cmpxchgMTail (w : Width) (seg : Segment) (addr nip : BitVec 64) (src old_dest : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let (result, write_result) := (← Instr_CMPXCHG (w.bits : Int) old_dest src true)
  (if write_result then Logical_Mem_Write seg ⟨64, addr⟩ result else pure () : M Unit)
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `cmpxchg` into the memory at `addr`, which held `a`, from a register
holding `b`: memory gets `b` or (unchanged) `a`. -/
def cmpxchgMS (w : Width) (addr : BitVec 64) (a b : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  if a == (σ.gpr 0).setWidth w.bits then
    xPost σ σ.gpr (σ.mem.storeBytes addr (wbytes w.bytes b)) (cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) a) nip
  else
    xPost σ (setG (.low .rax w) σ.gpr a) (σ.mem.storeBytes addr (wbytes w.bytes a))
      (cmpFlags σ.rflags ((σ.gpr 0).setWidth w.bits) a) nip

theorem cmpxchgMTail_run (w : Width) (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg) (addr nip : BitVec 64) (b : BitVec w.bits)
    (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((cmpxchgMTail w seg addr nip ⟨w.bits, b⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).Det
      ((), cmpxchgMS w addr (BitVec.ofInt w.bits i) b σ nip) := by
  have hσ := Inv_resetStep σ h
  have hrg : (resetStep σ).gpr = σ.gpr := rfl
  by_cases hc : (BitVec.ofInt w.bits i == (σ.gpr 0).setWidth w.bits) = true
  · simp only [cmpxchgMTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_CMPXCHG_run, cmpxchgMS,
      hrg, hc, ite_true]
    generalize hτ : ({ resetStep σ with
        gpr := σ.gpr
        rflags := cmpFlags (resetStep σ).rflags ((σ.gpr 0).setWidth w.bits) (BitVec.ofInt w.bits i)
        nextIp := nip } : St) = τ
    have hτi : Inv τ := by subst hτ; exact hσ.congr rfl (cmpFlags_ac _ _ _)
    have hτm : τ.mem = dmem := by subst hτ; exact hm
    refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
    subst hτ
    simp only [resetStep, run_Branch_Taken]
    exact Outcome.det_of_eq rfl
  · simp only [cmpxchgMTail, run_bind, run_Next_IP_write, Outcome.bind, Instr_CMPXCHG_run, cmpxchgMS,
      hrg, hc, Bool.false_eq_true, ite_false, ite_true]
    generalize hτ : ({ resetStep σ with
        gpr := update σ.gpr Reg64.rax.fin (wr w (σ.gpr Reg64.rax.fin) (BitVec.ofInt w.bits i))
        rflags := cmpFlags (resetStep σ).rflags ((σ.gpr 0).setWidth w.bits) (BitVec.ofInt w.bits i)
        nextIp := nip } : St) = τ
    have hτi : Inv τ := by subst hτ; exact hσ.congr rfl (cmpFlags_ac _ _ _)
    have hτm : τ.mem = dmem := by subst hτ; exact hm
    refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
    subst hτ
    simp only [resetStep, run_Branch_Taken, setG, updR_low]
    exact Outcome.det_of_eq rfl

theorem XADD_MR_step (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.XADD_MEMv_GPRv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (xaddMTail w (Write_GPR (idx s)) seg addr nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  simp only [step, Form.XADD_MEMv_GPRv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, xaddMTail, run_bind]
  rfl

theorem CMPXCHG_MR_step (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.CMPXCHG_MEMv_GPRv (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write).run (resetStep σ)).bind fun r =>
          (cmpxchgMTail w seg addr nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  simp only [step, Form.CMPXCHG_MEMv_GPRv, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, cmpxchgMTail, run_bind]
  rfl

theorem XADD_MR8_step (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.XADD_MEMb_GPR8 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int) .Memory_Read_Modify_Write).run
          (resetStep σ)).bind fun r =>
          (xaddMTail .W8 (Write_GPR8 (bits8 s) e.rex) seg addr nip ⟨8, regs.get s⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      bits8 s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  simp only [step, Form.XADD_MEMb_GPR8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [readsReg8 s e.rex hs1 hs2 (resetStep σ) regs hlma hcs hg']
  simp only [Outcome.bind, Outcome.bind_assoc, xaddMTail, run_bind]
  rfl

theorem CMPXCHG_MR8_step (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.CMPXCHG_MEMb_GPR8 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int) .Memory_Read_Modify_Write).run
          (resetStep σ)).bind fun r =>
          (cmpxchgMTail .W8 seg addr nip ⟨8, regs.get s⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      bits8 s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  simp only [step, Form.CMPXCHG_MEMb_GPR8, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [readsReg8 s e.rex hs1 hs2 (resetStep σ) regs hlma hcs hg']
  simp only [Outcome.bind, Outcome.bind_assoc, cmpxchgMTail, run_bind]
  rfl

theorem picks_of_det {α} {x : Outcome α} {a : α} (h : x.Det a) : x.Picks false (fun _ => a) := fun P => h.all P

/-- The rows of `xadd m, r` or `cmpxchg m, r` at address size `aw`: those at 64 bits, with a `67`
at 32. -/
theorem xadd_m_rows (c : Bool) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg w)
    (op : Operation w) (h64 : ∀ v, rows (.regular .W64 w op) v = xaddRows c w (.mem m) s)
    (h32 : ∀ v, rows (.regular .W32 w op) v = rows32 (some m) (xaddRows c w (.mem m) s)) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w op) val) :
    r ∈ (xaddRows c w (.mem m) s).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [h32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [h64] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok (xadd_rows_ok c w _ s r hr)⟩

theorem encode_xadd_mr (c : Bool) {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr)
    (op : Operation w) (h64 : ∀ v, rows (.regular .W64 w op) v = xaddRows c w (.mem m) (.low s w))
    (h32 : ∀ v, rows (.regular .W32 w op) v = rows32 (some m) (xaddRows c w (.mem m) (.low s w)))
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw w op) choice val = some e) :
    e.form = (if c then .CMPXCHG_MEMv_GPRv else .XADD_MEMv_GPRv) ∧ e.operandSize = w.bits ∧
    e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := xadd_m_rows c haw w m _ op h64 h32 val r hr
  have hx : xaddRows c w (.mem m) (.low s w) =
      [row w (if c then .CMPXCHG_MEMv_GPRv else .XADD_MEMv_GPRv) [.ofReg (.low s w), .ofRm (.mem m : Dst w)]] := by
    cases c <;> cases w <;> first | exact absurd hw id | rfl
  generalize (aw == .W32) = a at hr ⊢
  simp only [hx, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m []
      (pre_len_le _ _) (Or.inl ⟨by cases c <;> simp [Row.withAsz, row, formRow, FormName.digits, form_encoding,
        Place.ofRm], rfl⟩) e hm
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases c <;> cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

theorem encode_xadd_mr8 (c : Bool) {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr)
    (op : Operation .W8) (h64 : ∀ v, rows (.regular .W64 .W8 op) v = xaddRows c .W8 (.mem m) s)
    (h32 : ∀ v, rows (.regular .W32 .W8 op) v = rows32 (some m) (xaddRows c .W8 (.mem m) s))
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw .W8 op) choice val = some e) :
    e.form = (if c then .CMPXCHG_MEMb_GPR8 else .XADD_MEMb_GPR8) ∧ ((regNum s).2.1 → e.rex = true) ∧
      ((regNum s).2.2 → e.rex = false) ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum s).1 % 8, rm) ∧ e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := xadd_m_rows c haw .W8 m _ op h64 h32 val r hr
  have hx : xaddRows c .W8 (.mem m) s =
      [row .W8 (if c then .CMPXCHG_MEMb_GPR8 else .XADD_MEMb_GPR8) [.ofReg s, .ofRm (.mem m : Dst .W8)]] := by
    cases c <;> rfl
  generalize (aw == .W32) = a at hr ⊢
  simp only [hx, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m [] (pre_len_le _ _)
      (Or.inl ⟨by cases c <;> simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e hm
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by rw [hf]; rfl, h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hmf, by simp [hfl], by simp [hfl],
    by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- After a store of `v` at `A`, where Kraken's load succeeded, the spec's memory is Kraken's and
still lies below 2^47. -/
theorem store_rel (w : Width) (A : BitVec 64) (v : BitVec w.bits) (s : MachineData) (σ : St) {pc : Int64}
    (hrel : Rel ⟨s, pc⟩ σ) (i : Int) (hload : Mem.loadInt s.dmem A w.bytes = some i) :
    σ.mem.storeBytes A (wbytes w.bytes v) = Mem.storeInt s.dmem A w.bytes v.toInt ∧
      ∀ a, a ∈ Mem.storeInt s.dmem A w.bytes v.toInt → Low a := by
  have hmem : σ.mem.storeBytes A (wbytes w.bytes v) = Mem.storeInt s.dmem A w.bytes v.toInt := by
    simp only [Mem.storeInt, hrel.mem, wbytes_eq_w]
  refine ⟨hmem, ?_⟩
  rw [← hmem, hrel.mem]
  exact low_storeBytes s.dmem hrel.memLow A w.bytes i hload _ (by simp [wbytes])

theorem xaddM_rel {w} (r : Reg w) (A : BitVec 64) (a : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int) (hload : Mem.loadInt s.dmem A w.bytes = some i) :
    Inv (xaddMS r A a (s.regs.get r) σ pc.toBitVec) ∧ (xaddMS r A a (s.regs.get r) σ pc.toBitVec).fixed = σ.fixed ∧
      Rel (xaddMK A a r s pc) (xaddMS r A a (s.regs.get r) σ pc.toBitVec) :=
  have hm := store_rel w A (a + s.regs.get r) s σ hrel i hload
  xPost_rel σ _ _ _ _ _ s pc' hinv hrel (setG_rel r _ _ hrel.gpr _) rfl (flagsOf_xaddFlags _ _ _) (xaddFlags_ac _ _ _)
    (xaddFlags_df _ _ _) rfl rfl hm.1 hm.2

theorem cmpxchgM_rel {w} (r : Reg w) (A : BitVec 64) (a : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int) (hload : Mem.loadInt s.dmem A w.bytes = some i) :
    Inv (cmpxchgMS w A a (s.regs.get r) σ pc.toBitVec) ∧
      (cmpxchgMS w A a (s.regs.get r) σ pc.toBitVec).fixed = σ.fixed ∧
      Rel (cmpxchgMK A a r s pc) (cmpxchgMS w A a (s.regs.get r) σ pc.toBitVec) := by
  have hacc : (σ.gpr 0).setWidth w.bits = s.regs.get (.low .rax w) := by
    rw [Reg64s.get_low, ← hrel.gpr]; rfl
  simp only [cmpxchgMS, cmpxchgMK, hacc]
  by_cases hc : (a == s.regs.get (.low .rax w)) = true
  · simp only [hc, ite_true]
    have hm := store_rel w A (s.regs.get r) s σ hrel i hload
    exact xPost_rel σ _ _ _ _ _ s pc' hinv hrel hrel.gpr rfl (flagsOf_cmpFlags _ _ _) (cmpFlags_ac _ _ _)
      (cmpFlags_df _ _ _) rfl rfl hm.1 hm.2
  · simp only [hc, Bool.false_eq_true, ite_false]
    have hm := store_rel w A a s σ hrel i hload
    exact xPost_rel σ _ _ _ _ _ s pc' hinv hrel (setG_rel (.low .rax w) _ _ hrel.gpr _) rfl (flagsOf_cmpFlags _ _ _)
      (cmpFlags_ac _ _ _) (cmpFlags_df _ _ _) rfl rfl hm.1 hm.2

/-- Kraken's `xadd m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand in
scope, at either address size. -/
theorem xadd_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.xadd (.mem m) (.low s w))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xadd_mr false haw w hw s m _ (fun _ => rfl) (fun _ => rfl) choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := XADD_MR_step w s σ hinv _ e md rm hrm hR ho _ _ haw hasz hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [hx] at hstep
  exact ⟨resetStep σ, w, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => xaddMS (.low s w) (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v)
      (s₀.regs.get (.low s w)) σ p.upper.toBitVec,
    fun v _ => xaddMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v) (.low s w) s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, Bool.false_eq_true, ↓reduceIte, FormName.run_XADD_MEMv_GPRv]; exact hstep,
    fun post => interp_xadd_mr aw w m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (xaddMTail_run w (writesReg_w w hw s) σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg
      _ _ _ v hload), fun _ => xaddM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-- Kraken's 8-bit `xadd m, r8` matches Intel's spec, for every 8-bit register and memory operand
in scope, at either address size. -/
theorem xadd_mr8_matches {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.xadd (.mem m) s)) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hform, hs1, hs2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xadd_mr8 false haw s m _ (fun _ => rfl) (fun _ => rfl) choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := XADD_MR8_step s σ hinv s₀.regs hrel.gpr _ e md rm hrm hR hs1 hs2 _ _ haw hasz hEA
  exact ⟨resetStep σ, .W8, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => xaddMS s (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) (s₀.regs.get s) σ
      p.upper.toBitVec,
    fun v _ => xaddMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) s s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, Bool.false_eq_true, ↓reduceIte, FormName.run_XADD_MEMb_GPR8]; exact hstep,
    fun post => interp_xadd_mr aw .W8 m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (xaddMTail_run .W8 (writesReg8 s e.rex hs1 hs2) σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ v hload), fun _ => xaddM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-- Kraken's `cmpxchg m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand in
scope, at either address size. -/
theorem cmpxchg_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.cmpxchg (.mem m) (.low s w))) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xadd_mr true haw w hw s m _ (fun _ => rfl) (fun _ => rfl) choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := CMPXCHG_MR_step w s σ hinv _ e md rm hrm hR ho _ _ haw hasz hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [hx] at hstep
  exact ⟨resetStep σ, w, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => cmpxchgMS w (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v)
      (s₀.regs.get (.low s w)) σ p.upper.toBitVec,
    fun v _ => cmpxchgMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v) (.low s w) s₀
      p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, ↓reduceIte, FormName.run_CMPXCHG_MEMv_GPRv]; exact hstep,
    fun post => interp_cmpxchg_mr aw w m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (cmpxchgMTail_run w σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ v hload),
      fun _ => cmpxchgM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-- Kraken's 8-bit `cmpxchg m, r8` matches Intel's spec, for every 8-bit register and memory
operand in scope, at either address size. -/
theorem cmpxchg_mr8_matches {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.cmpxchg (.mem m) s)) := by
  refine matches_of_memA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => MemStepG.ofPicks ?_
  obtain ⟨hform, hs1, hs2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xadd_mr8 true haw s m _ (fun _ => rfl) (fun _ => rfl) choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := CMPXCHG_MR8_step s σ hinv s₀.regs hrel.gpr _ e md rm hrm hR hs1 hs2 _ _ haw hasz hEA
  exact ⟨resetStep σ, .W8, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => cmpxchgMS .W8 (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) (s₀.regs.get s) σ
      p.upper.toBitVec,
    fun v _ => cmpxchgMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) s s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, ↓reduceIte, FormName.run_CMPXCHG_MEMb_GPR8]; exact hstep,
    fun post => interp_cmpxchg_mr aw .W8 m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (cmpxchgMTail_run .W8 σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg _ _ _ v hload),
      fun _ => cmpxchgM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-! ## Every encodable `xadd` and `cmpxchg` -/

/-- The proof of `xadd` or `cmpxchg` (`mk`) at every shape, from its register and memory theorems:
`c` picks the rows (`xaddRows`). At a 64-bit address size every shape has its one row. -/
theorem xaddish_proved (c : Bool) (mk : ∀ {w}, Dst w → Reg w → Operation w)
    (hrows : ∀ w (dst : Dst w) (src : Reg w) v, rows (.regular .W64 w (mk dst src)) v = xaddRows c w dst src)
    (hrr : ∀ w (d s : Reg w), MatchesSDM (.regular .W64 w (mk (.reg d) s)))
    (hmr : ∀ {aw : Width}, AddrW aw → ∀ w, Wide w → ∀ (s : Reg64) (m : AddrExpr),
      MatchesSDM (.regular aw w (mk (.mem m) (.low s w))))
    (hmr8 : ∀ {aw : Width}, AddrW aw → ∀ (s : Reg .W8) (m : AddrExpr), MatchesSDM (.regular aw .W8 (mk (.mem m) s)))
    (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W64 w (mk dst src)) ∧ Placeable (.regular .W64 w (mk dst src)) := by
  refine ⟨?_, placeable_of_one_row _ _ fun val => (hrows w dst src val).trans rfl⟩
  rcases dst with d | m
  · exact hrr w d src
  by_cases h8 : w = .W8
  · subst h8; exact hmr8 (.inr rfl) src m
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases src with
  | low s _ => exact hmr (.inr rfl) w hw s m
  | _ => exact absurd hw id

/-- `xaddish_proved` at a 32-bit address size: a memory operand in scope there has the row at 64
bits with a `67`, and every other shape none. -/
theorem xaddish32_proved (c : Bool) (mk : ∀ {w}, Dst w → Reg w → Operation w)
    (hrows : ∀ w (dst : Dst w) (src : Reg w) v, rows (.regular .W32 w (mk dst src)) v =
      rows32 dst.mem? (xaddRows c w dst src))
    (hmr : ∀ {aw : Width}, AddrW aw → ∀ w, Wide w → ∀ (s : Reg64) (m : AddrExpr),
      MatchesSDM (.regular aw w (mk (.mem m) (.low s w))))
    (hmr8 : ∀ {aw : Width}, AddrW aw → ∀ (s : Reg .W8) (m : AddrExpr), MatchesSDM (.regular aw .W8 (mk (.mem m) s)))
    (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W32 w (mk dst src)) ∧ Placeable (.regular .W32 w (mk dst src)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  rcases dst with d | m
  · cases h
  refine ⟨?_, placeable_of_rows32_one _ (some m) _ (fun val => (hrows w _ src val).trans rfl) h⟩
  by_cases h8 : w = .W8
  · subst h8; exact hmr8 (.inl rfl) src m
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases src with
  | low s _ => exact hmr (.inl rfl) w hw s m
  | _ => exact absurd hw id

/-- Every `xadd` at a 64-bit address size has `MatchesSDM` and `Placeable`. -/
theorem xadd_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W64 w (.xadd dst src)) ∧ Placeable (.regular .W64 w (.xadd dst src)) :=
  xaddish_proved false .xadd (fun _ _ _ _ => rfl) xadd_rr_matches xadd_mr_matches xadd_mr8_matches w dst src

/-- Every `cmpxchg` at a 64-bit address size has `MatchesSDM` and `Placeable`. -/
theorem cmpxchg_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W64 w (.cmpxchg dst src)) ∧ Placeable (.regular .W64 w (.cmpxchg dst src)) :=
  xaddish_proved true .cmpxchg (fun _ _ _ _ => rfl) cmpxchg_rr_matches cmpxchg_mr_matches cmpxchg_mr8_matches w dst src

/-- Every `xadd` at a 32-bit address size has `MatchesSDM` and `Placeable`. -/
theorem xadd32_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W32 w (.xadd dst src)) ∧ Placeable (.regular .W32 w (.xadd dst src)) :=
  xaddish32_proved false .xadd (fun _ _ _ _ => rfl) xadd_mr_matches xadd_mr8_matches w dst src

/-- Every `cmpxchg` at a 32-bit address size has `MatchesSDM` and `Placeable`. -/
theorem cmpxchg32_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W32 w (.cmpxchg dst src)) ∧ Placeable (.regular .W32 w (.cmpxchg dst src)) :=
  xaddish32_proved true .cmpxchg (fun _ _ _ _ => rfl) cmpxchg_mr_matches cmpxchg_mr8_matches w dst src

end KrakenSDM.Spec
