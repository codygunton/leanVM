module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Run
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
public import ProverX64V3Clmul.Execute.Word
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s back edge (x86-64)

`.LBB520_1545` (directive 9534): the step count (slot `1384`) one more, `ending_pc` (slot `520`)
into EDI, the segment (slot `0`) into R10, `fp` (slot `124`) into EAX, then the loop's head at
`.LBB520_1` (123) where the pc (EBP) is at least `ending_pc`, else at `.LBB520_4` (131).
`back_piece`: from `BackSt`, `HeadSt` with the step counted (`Pieces.back`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.Word (add64_eval ofNat_inj)
open ProverX64V3Clmul.Execute.SegRun (segBytes)
open ProverAsm.Model.Execute (maxSteps)

@[expose] public section

/-- The walk's branches: `jae .LBB520_1`, `jmp .LBB520_4`. -/
def backJt : List (Nat × Nat) := [(9540, 123), (9541, 131)]

/-- The step count, one more. -/
def backSteps : Sym := .bin .add .W64 (.load 0 1392 8) (.lit 1)

/-- The pc against `ending_pc`: `jae`, the pc not below it. -/
def backC : SBool := .not (.cmp .ult .W32 (.reg .rbp) (.load 0 528 4))

end

set_option Elab.async false

sym_walk wBack := run code backJt [123, 131] 9534 (handlerS [] [] [] [])

public section

/-- **The leaves**: the head at 123 where the pc is not below `ending_pc`, else at 131. -/
theorem back_leaves : run code backJt [123, 131] 9534 (handlerS [] [] [] []) =
    some [⟨[(backC, true)], wBack.S0, .at 123⟩, ⟨[(backC, false)], wBack.S0, .at 131⟩] := by
  rw [wBack]; rfl

/-- The leaves' state: the step count written; RAX `fp`, R10 the segment; RBP, RSP, R15 kept. -/
theorem back_leaf : wBack.S0.mem = [⟨0, 1392, 8, backSteps⟩] ∧
    wBack.S0.reg .rax = some (.load 0 132 4) ∧ wBack.S0.reg .r10 = some (.ptr 4 0) ∧
    wBack.S0.reg .rbp = some (.reg .rbp) ∧ wBack.S0.reg .rsp = some (.ptr 0 8) ∧
    wBack.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

theorem back_lim : writesWithin wBack.S0 [(0, 1392, 1400)] = true ∧
    frameFree false [] [(0, 1392, 1400)] = true := by
  decide +kernel

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {a : Start}

/-- **The back edge**: from `BackSt`, the loop's head with the step counted. -/
theorem back_piece (hR : E.Ok) (hCI : CallIn E c a) (hpl : Placed code k) {s0 : LS} {st : MachineState} (h : BackSt k c a s0 st) :
    Eventually E.tr
      (fun st ↦ HeadSt k c a (s0.r.steps + 1) st ∨ E.Stp st) st := by
  obtain ⟨hpc, s, pass, rel, hon, acc, hsteps, hrbp, hpclt, hfplt, hrows, hdr, hown, mem, hcnt, hroom⟩ := h
  have hL := hCI.loopIn hon acc.toAcc mem
  set env := c.env st.data [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env (handlerS [] [] [] []) st.data :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) :=
    LoopEnv.env_fixed c.loopRegs_frame
  have hslot : ∀ {o n v : Nat}, WordAt st.data.dmem (c.slot o) n v →
      env.load 0 (o + 8) n = BitVec.ofNat 64 v :=
    fun {o _ _} hw ↦ LoopEnv.load_of_wordAt hb0 (by rw [c.slot_eq]; exact hw)
  have hfits : c.plan.prog.size < 2 ^ 32 := hon.held.plan.fits
  have hne : 0 < c.plan.prog.size := hon.held.plan.nonempty
  have hlim : s0.r.steps < maxSteps := pass.lim
  have hmax : maxSteps ≤ 2 ^ 27 := by decide
  have w520 : WordAt st.data.dmem (c.slot 520) 4 (c.plan.prog.size - 1) :=
    hon.slot (w := (520, 4, c.plan.prog.size - 1)) (by simp [slotWords])
  obtain ⟨hmem, hrax, hr10, hrbp', hrsp, hr15⟩ := back_leaf
  -- The branch: the pc (EBP's low half) against `ending_pc`.
  have hC : backC.eval env = !decide (s.r.pc < c.plan.prog.size - 1) := by
    show (!CmpOp.apply .ult .W32 (st.data.regs.get64 .rbp) (env.load 0 (520 + 8) 4)) = _
    rw [hslot w520]
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (st.data.regs.get64 .rbp).toNat % 2 ^ 32 = s.r.pc from hrbp,
      Nat.mod_eq_of_lt (show c.plan.prog.size - 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.plan.prog.size - 1 < 2 ^ 32 by omega)]
  -- What both leaves reach: the loop's head's state, the step counted.
  have leaf : ∀ {st' : MachineState}, Match env wBack.S0 st'.data →
      ∃ s' : LS, LoopInv c a s' st'.data ∧ s'.r.steps = s0.r.steps + 1 ∧
        (reg st'.data .rbp).toNat % 2 ^ 32 = s'.r.pc ∧ reg st'.data .r10 = c.sa ∧
        s'.r.pc = s.r.pc ∧ s'.r.fp = s.r.fp ∧ reg st'.data .rax = BitVec.ofNat 64 s.r.fp := by
    intro st' hm'
    have hfw : ∀ j < 8, findWrite 0 (1392 + j) wBack.S0.mem = some (backSteps, j) := by
      intro j hj
      rw [hmem]
      have h1 : (0 = 0 ∧ 1392 ≤ 1392 + j ∧ 1392 + j < 1392 + 8) := ⟨rfl, by omega, by omega⟩
      simp only [findWrite, h1, and_self, ite_true, Nat.add_sub_cancel_left]
    have hb := hm'.bytesAt_write hr0 (o := 1392) (n := 8) (by decide) hfw
    rw [show (1392 : Nat) = 1384 + 8 from rfl, c.slot_eq] at hb
    have hv : (backSteps.eval env).toNat = s0.r.steps + 1 := by
      show (BinOp.apply .add .W64 (env.load 0 (1384 + 8) 8) (BitVec.ofNat 64 1)).toNat = _
      rw [hslot hon.held.steps, add64_eval, ← BitVec.ofNat_add, BitVec.toNat_ofNat, hsteps,
        Nat.mod_eq_of_lt (by omega)]
    have hst : WordAt st'.data.dmem (c.slot 1384) 8 (s0.r.steps + 1) :=
      hv ▸ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf hb
    obtain ⟨hon', hstep, -⟩ := hon.leafS hwf hm' hrsp hr15 back_lim.1 back_lim.2 hst
    refine ⟨s.withSteps (s0.r.steps + 1), ⟨hon',
        { toAcc := acc.toAcc.step hon hown hstep
          rows := acc.rows.keep (hon.leaf_rows hwf hm' back_lim.1 back_lim.2) fun _ _ ↦ rfl
          pcs := acc.pcs },
      ⟨rel, hown, mem.withRun rfl, hrows, hdr, hpclt, hfplt, hcnt, hroom, pass.ownPaged⟩⟩, rfl, ?_, ?_, rfl, rfl, ?_⟩
    · rw [show reg st'.data .rbp = _ from hm'.regs _ _ hrbp']; exact hrbp
    · rw [show reg st'.data .r10 = _ from hm'.regs _ _ hr10]
      have := LoopEnv.env_ptr (m := st.data) (ex := []) (ro := []) (ret := 0) (fixed := c.loopRegs)
        (j := 4) (r := (c.sa, segBytes)) rfl 0
      simp only [Nat.cast_zero] at this
      rw [show (Sym.ptr 4 0).eval env = c.sa + BitVec.ofNat 64 0 from this]
      simp
    · rw [show reg st'.data .rax = _ from hm'.regs _ _ hrax]
      exact hslot hon.held.fp
  refine (hL.fixed hR).walk hR hpl back_leaves hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, fun st' ⟨hm', ⟨hc, _⟩, hpc'⟩ ↦ ?_, trivial⟩
  · have hge : ¬ s.r.pc < c.plan.prog.size - 1 := by
      have := hC.symm.trans hc
      simpa using this
    obtain ⟨s', hinv, hn, hrbp'', hr10', hpc'', hfp'', hrax'⟩ := leaf hm'
    refine .done _ (.inl ⟨s', hinv, hn, hrbp'', hr10', .inl ⟨hpc', by omega, ?_⟩⟩)
    rw [hrax', BitVec.toNat_ofNat, hfp'']
    omega
  · have hlt : s.r.pc < c.plan.prog.size - 1 := by
      have := hC.symm.trans hc
      simpa using this
    obtain ⟨s', hinv, hn, hrbp'', hr10', hpc'', -, -⟩ := leaf hm'
    exact .done _ (.inl ⟨s', hinv, hn, hrbp'', hr10', .inr ⟨hpc', by omega⟩⟩)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.back_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
