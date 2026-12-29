module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the value's cell past `MAX_CELLS`

At 902 the value's cell `fp + value` is at or past `MAX_CELLS`: `ExecError::new` makes the
`OutOfMemory` error (its tag `6` at slot `464`) into slot `144` (`wErr`), then the error is copied
to the walk's result and the handler jumps to the error exit (`wErrRet`, 7658). `err_step`: from
`AtCell` at 902, `HintPost`'s error branch, or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec ErrNewPost NewErrAt errBytes faultBytes
  execErrorNewLabel)
open ProverX64V3Clmul.Execute.SegRun (ErrAt walkResBytes)
open ProverAsm.Model.Execute (RHint maxCells Fault runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The cell past `MAX_CELLS`**: from `AtCell` at 902, the error exit with `ExecError::new`'s
`OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value base len : Nat}
    (H : HintPre c s L i n hp sp (.fieldLimbs value base len) sid m) {st0 : MachineState}
    (hA : AtCell k m (s.r.fp + value) st0) (hpc : st0.pc = Host.addrOf (k + 902))
    (hge : maxCells ≤ s.r.fp + value) :
    Eventually (step1 Host.exe) (HintPost c k s L (.fieldLimbs value base len) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.fieldLimbs value base len) sid = .error .outOfMemory := by
    rw [runHint_fieldLimbs]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  obtain ⟨hmem1, hrdi1, hrcx1, hrsi1, -, hrsp1, hww1, hff1, hdx1⟩ := err_leaf
  obtain ⟨hcopy, hww3, hrsp3⟩ := errRet_leaf
  refine (oom_exit hpl hS hbaby wErr ⟨hmem1, hrdi1, hrcx1, hrsi1, hrsp1, hww1, hff1, hdx1⟩ wErrRet
    ⟨hcopy, hww3, hrsp3⟩ hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 80 8 = _
      rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
