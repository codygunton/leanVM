module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.ErrPath

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): the value's cell past `MAX_CELLS`

At 491 the value's cell `fp + value` is at or past `MAX_CELLS`: `ExecError::new` makes the
`OutOfMemory` error into slot `144` (`wErr`), then the error is copied to the walk's result and the
handler jumps to the error exit (`wErrRet`, 7658): `oom_exit`. `err_step`: from `AtCell` at 491,
`HintPost`'s error branch, or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (oom_exit)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverAsm.Model.Execute (RHint maxCells runHint)

@[expose] public section

/-- **`wErr`'s leaf**: the call of `ExecError::new` into slot `144` (region `0`'s `152`) with the
fault at slot `464` (its tag `6`), the program from slot `72`; the return address pushed. -/
theorem err_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true := by decide +kernel

/-- **`wErrRet`'s error leaf** (7658): the result's 104 bytes copied from slot `144`; RSP back. -/
theorem errRet_leaf : copiesFrom wErrRet.S0.mem 1 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The cell past `MAX_CELLS`**: from `AtCell` at 491, the error exit with `ExecError::new`'s
`OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value : Nat} {bits : LeanVM.Prover.Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecompose value bits nbits) sid m) {st0 : MachineState}
    (hA : AtCell k m (s.r.fp + value) nbits st0) (hpc : st0.pc = Host.addrOf (k + 491))
    (hge : maxCells ≤ s.r.fp + value) :
    Eventually (step1 Host.exe) (HintPost c k s L (.bitDecompose value bits nbits) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.bitDecompose value bits nbits) sid = .error .outOfMemory := by
    rw [runHint_bitDecompose]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  refine (oom_exit hpl hS hbaby wErr err_leaf wErrRet errRet_leaf hon0 hpc (q := 72)
    (by rw [hd0]; exact H.iter.2.2.2.2.2.1)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
