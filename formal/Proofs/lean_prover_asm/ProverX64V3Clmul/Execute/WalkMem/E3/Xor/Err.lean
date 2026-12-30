module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): a cell out of range

At 3297, 3316 or 3333 (`xor_entry`'s leaves for `fp + a`, `fp + b`, `fp + c` past `MAX_CELLS`) the
handler calls `ExecError::new(144(%rsp), program, pc, &OutOfMemory)` (`wErrA`, `wErrB`, `wErrC`,
RSI the program the entry loaded), then copies the error to the walk's result and jumps to the
error exit (`wErrARet`, `wErrBRet`, `wErrCRet`, 7658): `oom_exit` (`WalkMem/ErrExit.lean`). The
model fails with `OutOfMemory` (`runArith_oomA`, `_oomB`, `_oomC`): `OpPost`'s error branch.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)
open ProverAsm.Model.Execute (Op maxCells Fault runOp)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **`ExecError::new`, then the error exit, as `OpPost`**: from a leaf of the entry (`EntSt`) at
`i0`, the error walks `hw1` (RSI and RDX kept) and `hw2`, the model failing with `f`. -/
theorem oom_post (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 i1 j : Nat} {S1 S3 S4 : SState}
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
      S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.reg .rsi) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 [(0, 0, 8), (0, 472, 476)] = true ∧
      frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧ S1.reg .rdx = some (.reg .rdx))
    (hw2 : run ExecuteMem.code jt [7658, j] i1 (handlerS [] [] [] []) =
      some [⟨[(nicheC, true)], S3, .at 7658⟩, ⟨[(nicheC, false)], S4, .at j⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 [(1, 0, 104)] = true ∧
      S3.reg .rsp = some (.ptr 0 8))
    {op : Op} {f : Fault} (hrun : runOp c.plan s.ks s.mem s.r op = .error f)
    {st0 : MachineState} (hE : EntSt c s L m st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htf : 6 = SegWalk.faultTag f := by rfl) :
    Eventually (step1 Host.exe) (OpPost c k s L op m) st0 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h1
  refine (oom_exitG hpl hS hbaby hw1 ⟨g1, g2, g3, g4, g5, g6, g7⟩ hw2 h3 hE.on hpc (rs := .reg .rsi)
    hE.rsi fun m1 hm1 ↦ ?_).mono ?_
  · have e : reg m1 .rdx = reg st0.data .rdx := hm1.regs .rdx _ g8
    have hx := hE.rdx
    unfold SegWalk.u32Arg at hx ⊢
    rwa [e]
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, -, -⟩ | hstop)
  · refine .inl ⟨fun p hp ↦ (kl p (.inl hp)).trans (by rw [hE.dmem]), .inr (.inr ⟨hpc3, s', eb, f,
      hon, hstep.congr hE.dmem.symm hE.rsp.symm, herr.congr htf, hfresh, hrun⟩)⟩
  · exact .inr (.of_alloc ⟨f, hrun⟩ hstop)

variable {isXor : Bool} {a b cc : Nat}

/-- **`fp + a` out of range** (3297). -/
theorem err_a (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3297)) (hge : maxCells ≤ s.r.fp + a) :
    Eventually (step1 Host.exe) (OpPost c k s L (arithOp isXor a b cc) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrA (err_leaves _ (by simp)) wErrARet (errRet_leaves _ (by simp))
    (by rw [runOp_arith, runArith_oomA _ _ _ _ _ _ hge]; rfl) hE hpc

/-- **`fp + b` out of range** (3316), `fp + a` in. -/
theorem err_b (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3316)) (ha : s.r.fp + a < maxCells)
    (hge : maxCells ≤ s.r.fp + b) :
    Eventually (step1 Host.exe) (OpPost c k s L (arithOp isXor a b cc) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrB (err_leaves _ (by simp)) wErrBRet (errRet_leaves _ (by simp))
    (by rw [runOp_arith, runArith_oomB _ _ _ _ _ _ ha hge]; rfl) hE hpc

/-- **`fp + c` out of range** (3333), `fp + a` and `fp + b` in. -/
theorem err_c (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3333)) (ha : s.r.fp + a < maxCells)
    (hb : s.r.fp + b < maxCells) (hge : maxCells ≤ s.r.fp + cc) :
    Eventually (step1 Host.exe) (OpPost c k s L (arithOp isXor a b cc) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrC (err_leaves _ (by simp)) wErrCRet (errRet_leaves _ (by simp))
    (by rw [runOp_arith, runArith_oomC _ _ _ _ _ _ ha hb hge]; rfl) hE hpc

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
