module

public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.GrowRun
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s back edge (x86-64)

`.LBB484_856` (directive 5720): the pc (EDI) one more, the step count from its slot (`1232`) one
more, the lists' count, the `Run`, `ending_pc` and the `Mem` reloaded, then the loop's head
(`.LBB484_1`, 126). `back_step`: from `BackSt`, the head with the step counted (`Pieces.back`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (maxSteps)
open ProverX64V3Clmul.Execute.SegRun (runBytes)

set_option Elab.async false

sym_walk wBack := run ExecuteMem.code jt [126] 5720 (handlerS [] [] [] [])

public section

/-- The back edge's leaf: no store; the registers. -/
theorem back_leaf : wBack.S0.mem = [] ∧
    wBack.S0.reg .rdi = some (.bin .add .W32 (.reg .rdi) (.lit 1)) ∧
    wBack.S0.reg .rcx = some (.bin .add .W64 (.load 0 1240 8) (.lit 1)) ∧
    wBack.S0.reg .rax = some (.load 0 1000 8) ∧ wBack.S0.reg .r14 = some (.ptr 3 0) ∧
    wBack.S0.reg .rdx = some (.load 0 452 4) ∧ wBack.S0.reg .rbp = some (.ptr 2 0) ∧
    wBack.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- A frame slot's word, as the walk's load from region 0. -/
theorem load_slot {m : MachineData} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (c.slot o) n v) :
    (c.env m [] ro ret).load 0 (o + 8) n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  have hb : (c.env m [] ro ret).base 0 = c.R - 8#64 :=
    Env.base_eq (c.env_base_fixed m [] ro ret c.fixedRegs_frame)
  rw [hb, ← h.2]
  congr 2
  have := c.slot_add o 0
  simpa using this.symm

omit [Host] in
/-- `x + 1` in 32 bits, of a `u32` `x` below `2 ^ 32 - 1`. -/
theorem add32_one {x : Nat} (hx : x + 1 < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
    show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.mod_eq_of_lt hx]

/-- **The back edge**: from `BackSt`, the loop's head with the step counted. -/
theorem back_step {W : Prop} (hpl : Placed ExecuteMem.code k) {s0 : LS} {st : MachineState}
    (h : BackSt k c a L s0 st) :
    Eventually (step1 Host.exe)
      (fun st ↦ HeadSt k c a L (s0.r.steps + 1) st ∨ WStop W c a st) st := by
  obtain ⟨hpc, s, pass, rel, hon, acc, hrdi, hpc1, hfp, h1232, hcnt, hrows, hstr, hsz⟩ := h
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env st.data [] [] 0) (handlerS [] [] [] []) st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmem, hrdi', hrcx, hrax, hr14, hrdx, hrbp, hrsp⟩ := back_leaf
  have hfits : c.plan.prog.size < 2 ^ 32 :=
    (c.K.shared_plan _ _ _ _ _ hon.held.shared).fits
  refine walk_then hpl wBack hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hrsp' : rspOf st'.data = rspOf st.data :=
    (hm'.regs .rsp _ hrsp).trans (hm.regs .rsp _ rfl).symm
  have hdf : st'.data.df = st.data.df := hm'.df.trans hm.df.symm
  have hon' := hon.congr hd hrsp' hdf
  have hb : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r →
      (Sym.ptr j 0).eval (c.env st.data [] [] 0) = r.1 := fun hj ↦ by
    have := eval_ptr (c.env_base_fixed st.data [] [] 0 hj) 0
    simpa using this
  refine .done _ (.inl ⟨hpc', { s with r := { s.r with steps := s0.r.steps + 1 } },
    ⟨hon'.withSteps _, ?_, (acc.congr hd).withSteps _, rel, ?_, ?_, hfp, pass.wf, pass.ins, hcnt,
      hrows, pass.streams.of_size hstr, hsz⟩, rfl⟩)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hm'.regs .rdi _ hrdi').trans ?_
      show BinOp.apply .add .W32 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .rdi = reg st.data .rdi from rfl, hrdi, add32_one (by have := pass.pcLt; omega), ← hpc1]
    · refine (hm'.regs .rdx _ hrdx).trans ?_
      exact load_slot (hon.slot (w := (444, 4, c.plan.prog.size - 1)) (by simp [slotWords]))
    · refine (hm'.regs .rcx _ hrcx).trans ?_
      show BinOp.apply .add .W64 ((c.env st.data [] [] 0).load 0 (1232 + 8) 8) (BitVec.ofNat 64 1) = _
      rw [load_slot h1232]
      simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.ofNat_add]
    · refine (hm'.regs .rax _ hrax).trans ?_
      exact load_slot (hon.slot (w := (992, 8, c.ph.nLists)) (by simp [slotWords]))
    · exact (hm'.regs .rbp _ hrbp).trans (hb (j := 2) (r := (c.ma, memBytes)) rfl)
    · exact (hm'.regs .r14 _ hr14).trans (hb (j := 3) (r := (c.ra, runBytes)) rfl)
  · obtain ⟨hl1, hl2⟩ := pass.lim
    show maxSteps ≤ L ∧ s0.r.steps + 1 ≤ L ∧ (s0.r.steps + 1 < L → L = maxSteps)
    exact ⟨hl2 ▸ le_refl _, by omega, fun _ ↦ hl2⟩
  · show s.r.pc < 2 ^ 32
    have := pass.pcLt; omega

end

end ProverX64V3Clmul.Execute.WalkMem
