module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Exit
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Get

/-!
# `walk::<Mem>`'s faults (x86-64): to the error exit, from any `ExecError::new` call

`fault_exit_at`: `WalkMem.fault_exitG` with the error at slot `144`, the fault at slot `464`, the
program from slot `40`, and the walk from the call's return `i1` to the error exit (7658) from
`sNone` or with the `vmovaps` slots aligned (`BitDecompose.alignW`, `.LBB484_1092`); its leaf may
also write frame scratch `lim2` (`.LBB484_1098` stages the error at `464(%rsp)`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **A fault, `ExecError::new` into slot `144` with the fault at slot `464`, then the error
exit**: `fault_exitG`'s instance, the return walk from `sNone` or `BitDecompose.alignW`. -/
theorem fault_exit_at (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv : Sym}
    {ft i1 : Nat}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 48 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S1.mem == some (tv, t)) = true ∧ dxOk S1 = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat)
    {bd : List (Sym × Nat)} {S3 : SState} {lim2 : List (Nat × Nat × Nat)}
    (hbd : bd = [] ∨ bd = BitDecompose.alignW)
    (hw2 : run ExecuteMem.code jt [7658] i1 (handlerS [] [] [] [] [] [] bd) =
      some [⟨[], S3, .at 7658⟩])
    (h3 : copiesAt S3.mem 1 0 104 152 = true ∧ writesWithin S3 ((1, 0, 104) :: lim2) = true ∧
      frameFree true [] lim2 = true ∧ S3.reg .rsp = some (.ptr 0 8)) :
    Eventually (step1 Host.exe) (FaultPost c k s L ft st0.data) st0 :=
  fault_exitG hpl hS hbaby (oo := 144) (of := 464) (by decide) (by decide) (by decide) (by decide)
    hw1 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩ hon0 hpc
    (prog_load (op := 40) hprog) htv hft hft5
    (fun hon ↦ by
      rcases hbd with rfl | rfl
      · exact fun _ h ↦ absurd h List.not_mem_nil
      · exact BitDecompose.alignW_ok hon)
    hw2 (exitLeafOk_exit h3) fun _ hm ↦ hon0.pcIs_dx hm h1.2.2.2.2.2.2.2

#guard_axioms fault_exit_at

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
