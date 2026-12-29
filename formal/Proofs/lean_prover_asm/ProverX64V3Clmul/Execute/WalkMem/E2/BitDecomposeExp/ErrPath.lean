module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

/-!
# `walk::<Mem>`'s `BitDecomposeExp` handler (x86-64): the entry and the cell past `MAX_CELLS`

`entry_step`: from the handler's entry (`.LBB484_176`, 1055) in `HintPre`, `wEnt` checks the
value's cell `fp + value` (`E2.cell_entry`), to 1072 below `MAX_CELLS` or 1060 past it.
`err_step`: from 1060, `ExecError::new`'s `OutOfMemory` at the result and the error exit
(`WalkMem.oom_exit`), or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverAsm.Model.Execute (RHint maxCells runHint)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The entry**: from `HintPre` at 1055, `AtCellAt` of `fp + value`, at 1072 or 1060. -/
theorem entry_step (hpl : Placed ExecuteMem.code k) {value : Nat}
    {bits : LeanVM.Prover.Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecomposeExp value bits nbits) sid m) :
    Eventually (step1 Host.exe) (AtCellAt k 1072 1060 m (s.r.fp + value))
      ⟨m, Host.addrOf (k + 1055)⟩ :=
  cell_entry hpl wEnt_cell H H.hint.1.1

/-- **The cell past `MAX_CELLS`**: from `AtCellAt` at 1060, the error exit with
`ExecError::new`'s `OutOfMemory` at the result, or a stop. -/
theorem err_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {value : Nat} {bits : LeanVM.Prover.Exec.BitsDest} {nbits : Nat}
    (H : HintPre c s L i n hp sp (.bitDecomposeExp value bits nbits) sid m) {st0 : MachineState}
    (hA : AtCellAt k 1072 1060 m (s.r.fp + value) st0) (hpc : st0.pc = Host.addrOf (k + 1060))
    (hge : maxCells ≤ s.r.fp + value) :
    Eventually (step1 Host.exe) (HintPost c k s L (.bitDecomposeExp value bits nbits) sid m) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, -⟩ := hA
  have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
  have hrun : runHint s.mem s.r (.bitDecomposeExp value bits nbits) sid = .error .outOfMemory := by
    rw [E2.runHint_bitDecomposeExp]
    simp [show ¬ (s.r.fp + value < maxCells) by omega]
  refine (oom_exit hpl hS hbaby wErr err_leaf wErrRet errRet_leaf hon0 hpc (by
      show (c.env st0.data [] [] _).load 0 80 8 = _
      rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
        rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
      simp)).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
  · exact .inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
      hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩
  · exact .inr (.of_alloc ⟨_, hrun⟩ hstop)

#guard_axioms entry_step
#guard_axioms err_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp
