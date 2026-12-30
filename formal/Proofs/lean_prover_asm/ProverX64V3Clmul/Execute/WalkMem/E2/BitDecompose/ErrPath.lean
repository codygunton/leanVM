module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.ErrPath
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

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
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint maxCells runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The cell past `MAX_CELLS`**: from `AtCell` at 491, the error exit with `ExecError::new`'s
`OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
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
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ := err_leaf
  refine (oom_exit hpl hS hbaby wErr ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ wErrRet
    errRet_leaf hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 80 8 = _
      rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)


#guard_axioms err_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
