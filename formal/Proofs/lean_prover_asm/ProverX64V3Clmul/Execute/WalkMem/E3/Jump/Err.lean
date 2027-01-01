module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Err

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): a cell out of range

At 3597, 3615 or 3795 (`jump_entry`'s leaves for `fp + oc`, `fp + od`, `fp + of` past `MAX_CELLS`)
the handler calls `ExecError::new` for `OutOfMemory` (`wErrC`, `wErrD`, `wErrF`), then copies the
error to the result and jumps to the error exit (`wErrCRet`, `wErrDRet`, `wErrFRet`): `Xor.oom_post`.
The model fails with `OutOfMemory` (`runOp_jump_oomC`, `_oomD`, `_oomF`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (Op maxCells)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (EntSt oom_post)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData} {oc od of : Nat}

/-- **`fp + oc` out of range** (3597). -/
theorem err_c (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3597)) (hge : maxCells ≤ s.r.fp + oc) :
    Eventually (step1 Host.exe) (OpPost c k s L (.jump oc od of) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrC (err_leaves _ (by simp)) wErrCRet (errRet_leaves _ (by simp))
    (runOp_jump_oomC _ _ _ _ _ _ _ hge) hE hpc

/-- **`fp + od` out of range** (3615), `fp + oc` in. -/
theorem err_d (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3615)) (hc : s.r.fp + oc < maxCells)
    (hge : maxCells ≤ s.r.fp + od) :
    Eventually (step1 Host.exe) (OpPost c k s L (.jump oc od of) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrD (err_leaves _ (by simp)) wErrDRet (errRet_leaves _ (by simp))
    (runOp_jump_oomD _ _ _ _ _ _ _ hc hge) hE hpc

/-- **`fp + of` out of range** (3795), `fp + oc` and `fp + od` in. -/
theorem err_f (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hE : EntSt c s L m st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3795)) (hc : s.r.fp + oc < maxCells)
    (hd : s.r.fp + od < maxCells) (hge : maxCells ≤ s.r.fp + of) :
    Eventually (step1 Host.exe) (OpPost c k s L (.jump oc od of) m) st0 :=
  oom_post (f := .outOfMemory) hpl hS hbaby wErrF (err_leaves _ (by simp)) wErrFRet (errRet_leaves _ (by simp))
    (runOp_jump_oomF _ _ _ _ _ _ _ hc hd hge) hE hpc

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
