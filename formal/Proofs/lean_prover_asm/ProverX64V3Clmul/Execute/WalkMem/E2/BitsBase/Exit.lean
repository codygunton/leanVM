module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.ErrPath
public import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `bits_base` failures (x86-64): to the error exit

`fault_exit`: from the loop at `s` (`On`), a walk that builds a fault of tag `ft` at slot `464`
and calls `ExecError::new` into slot `144`, returning to 7571 (`wRet`), which copies the error to
the result and jumps to the error exit (7658): `WalkMem.fault_exitG`'s instance, to `FaultPost`.

`oom_exit` (`wOom`, 7096) and `heapErr_exit` (`wHeapErr`, 7551) are its two instances.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- **A fault, `ExecError::new` returning to 7571, then the error exit** (`wRet`): from the loop
at `s` (`On`) at `i0`, a walk from `sNone` to the call of `ExecError::new` into slot `144` with the
fault at slot `464`, its tag `tv` (of value `ft`, not `Stop`'s `5`), the program from slot `40`,
its writes in `lim` (off the locals), the pc in EDX. `fault_exitG`'s instance. -/
theorem fault_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {i0 : Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {tv : Sym}
    {ft : Nat}
    (hw1 : run ExecuteMem.code jt [] i0 sNone = some [⟨[], S1, .call execErrorNewLabel 7571⟩])
    (h1 : S1.reg .rdi = some (.ptr 0 152) ∧ S1.reg .rcx = some (.ptr 0 472) ∧
      S1.reg .rsi = some (.load 0 48 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
      writesWithin S1 lim = true ∧ frameFree true [] lim = true ∧
      (List.range 4).all (fun t ↦ findWrite 0 (472 + t) S1.mem == some (tv, t)) = true ∧ dxOk S1 = true)
    {st0 : MachineState} (hon0 : On c s L st0.data) (hpc : st0.pc = Host.addrOf (k + i0))
    (htv : ∀ r, tv.eval (c.env st0.data [] [] r) = BitVec.ofNat 64 ft) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L ft st0.data) st0 :=
  fault_exitG hpl hS hbaby (oo := 144) (of := 464) (by decide) (by decide) (by decide) (by decide)
    hw1 ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩ hon0 hpc
    (prog_load (op := 40) hprog) htv hft hft5 (bd := []) (fun _ _ h ↦ absurd h List.not_mem_nil) wRet
    (exitLeafOk_exit ⟨ret_leaf.1, ret_leaf.2.1, rfl, ret_leaf.2.2⟩)
    fun _ hm ↦ hon0.pcIs_dx hm h1.2.2.2.2.2.2.2

/-- **The run past `MAX_CELLS`** (7096): `OutOfMemory`, then the error exit. -/
theorem oom_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hon0 : On c s L st0.data)
    (hpc : st0.pc = Host.addrOf (k + 7096))
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L 6 st0.data) st0 :=
  fault_exit hpl hS hbaby wOom oom_leaf hon0 hpc (fun _ ↦ rfl) (by decide) (by decide) hprog

/-- **`heap_base`'s error** (7551): its fault's tag `ft` in EAX, then the error exit. -/
theorem heapErr_exit (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (hon0 : On c s L st0.data)
    (hpc : st0.pc = Host.addrOf (k + 7551)) {ft : Nat}
    (hrax : (reg st0.data .rax).toNat % 2 ^ 32 = ft) (hft5 : ft ≠ 5)
    (hprog : WordAt st0.data.dmem (c.slot 40) 8 c.ph.program.toNat) :
    Eventually (step1 Host.exe) (FaultPost c k s L ft st0.data) st0 := by
  refine fault_exit hpl hS hbaby wHeapErr heapErr_leaf hon0 hpc (fun r ↦ ?_)
    (by rw [← hrax]; exact Nat.mod_lt _ (by decide)) hft5 hprog
  show UnOp.apply .trunc .W32 (st0.data.regs.get64 .rax) = _
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : ft < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt (a := _ % 2 ^ 32) (by omega), Nat.mod_eq_of_lt this]
  exact hrax


#guard_axioms oom_exit
#guard_axioms heapErr_exit
#guard_axioms fault_exit

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase
