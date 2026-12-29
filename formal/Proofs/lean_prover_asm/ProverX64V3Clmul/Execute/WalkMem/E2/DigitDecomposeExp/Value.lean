module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Front
public import ProverX64V3Clmul.Execute.WalkMem.E2.GetWord

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the value's logarithm

From `HintPre` at the entry (343): the value's cell (past `MAX_CELLS`, `ExecError::new`'s
`OutOfMemory` and the error exit), `Mem::get`, `in_k` and `bounded_dlog(x, nbits)`: `HintPost` on
`NotInK`, or `AtDlogG` at 1465 (`value_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint maxCells runHint inK)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **The value's logarithm**: from `HintPre` at 343, `HintPost` (the cell past `MAX_CELLS`,
`NotInK`, a stop), or the cell below `MAX_CELLS`, its word in `K` (`x`) and `AtDlogG` at 1465 from
a machine of the entry's memory. -/
theorem value_step (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {Sd : Nat} (hSd : Sd + dlogFrame = c.S) (hD : DlogSpec c.rt Sd)
    {value : Nat} {dst : Exec.BitsDest} {nbits ndigits digitBits start : Nat}
    {startCell : Option Nat}
    (H : HintPre c s L i n hp sp (.digitDecomposeExp value dst nbits ndigits digitBits start
      startCell) sid m) :
    Eventually (step1 Host.exe) (fun st ↦
      HintPost c k s L (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid
        m st ∨
      (s.r.fp + value < maxCells ∧ ∃ x, inK (s.mem.word (s.r.fp + value)) = .ok x ∧
        ∃ d0 : MachineData, d0.dmem = m.dmem ∧
          AtDlogG c k 1465 s L m s (hintAt hp i) x nbits d0 st)) ⟨m, Host.addrOf (k + 343)⟩ := by
  have hF : digitDecomposeExpFields m.dmem (hintAt hp i) value dst nbits ndigits digitBits start
    startCell := H.hint.1
  have hnbLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  refine (cell_entry hpl wEnt_cell H hF.1).bind fun st0 h0 ↦ ?_
  obtain ⟨hd0, hrsp0, hdf0, -, -, -, -, hpc0⟩ := id h0
  rcases hpc0 with ⟨hpc0, hlt⟩ | ⟨hpc0, hge⟩
  · refine (get_word hpl get_walks H h0 hpc0 hlt).bind fun st1 h1 ↦ ?_
    rcases h1 with hstop | ⟨hpc1, hd1, hrsp1, hdf1, hrbp1, hr141, hwE, hok⟩
    · exact .done _ (.inl (.inr hstop))
    have hon1 : On c s L st1.data := H.on.congr hd1 hrsp1 hdf1
    have hst1 : Step c s s [] m st1.data := Step.of_fixed H.on (fun p hp ↦ by rw [hd1]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim)
    refine (dlog_call hpl hE hbaby hSd hD dlog1_walk H.on hpc1 hon1 hst1 (fun p _ ↦ by rw [hd1])
      ⟨rfl, rfl⟩ (hr141.trans H.r14) (hrbp1.trans H.rbp) (by rw [hd1]; exact H.hint_ok)
      (by rw [hd1]; exact hwE) (by rw [hd1]; exact hok) (fun _ ↦ load_of_wordAt (Env.base_eq rfl)
        (show WordAt st1.data.dmem _ _ _ by rw [hd1]; exact hF.2.1)) hnbLt).mono fun st2 h2 ↦ ?_
    rcases h2 with hstop | ⟨hik, hend⟩ | ⟨x, hx, hA⟩
    · exact .inl (.inr hstop)
    · refine .inl (hend.post ?_)
      rw [E2.runHint_digitDecomposeExp]
      simp only [hlt, ↓reduceIte, hik]
      rfl
    · exact .inr ⟨hlt, x, hx, st1.data, hd1, hA⟩
  · -- The cell past `MAX_CELLS`.
    have hon0 : On c s L st0.data := H.on.congr hd0 hrsp0 hdf0
    have hrun : runHint s.mem s.r (.digitDecomposeExp value dst nbits ndigits digitBits start
        startCell) sid = .error .outOfMemory := by
      rw [E2.runHint_digitDecomposeExp]
      simp [show ¬ (s.r.fp + value < maxCells) by omega]
    refine (oom_exit hpl hE hbaby wErr err_leaf wErrRet errRet_leaf hon0 hpc0 (by
        show (c.env st0.data [] [] _).load 0 80 8 = _
        rw [load_of_wordAt (o := 80) (b := c.R - 8#64) (Env.base_eq rfl) (by
          rw [slot_eq c 72]; show WordAt st0.data.dmem _ _ _; rw [hd0]; exact H.iter.2.2.2.2.2.1)]
        simp)).mono ?_
    rintro st (⟨hpc3, kl, s', eb, hon, hstep, herr, hfresh, hks, hes⟩ | hstop)
    · exact .inl (.inl ⟨KeepsLocals.congr kl hd0.symm, .inr ⟨hpc3, s', eb, .outOfMemory, hon,
        hstep.congr hd0.symm hrsp0.symm, herr, hfresh, hrun, hks, hes⟩⟩)
    · exact .inl (.inr (.of_alloc ⟨_, hrun⟩ hstop))

#guard_axioms value_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
