module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Heavy

/-!
# `commit_keeping`'s `finish`, from its placed code

`commit_keeping`'s proof takes `FinishSpec` as a premise for the call of `MerkleBuilder::finish` at directive 3634. Here
it is proved (`finishSpec_placed`) from the pinned code of `finish` and of `drop_in_place::<Progress>`, placed in the
program, and the contracts of `realloc` and `free`, at the batch width `4` (x86v3's `Lane::WIDTH`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k kf kd : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {J : JRel}

/-- **`finish`'s contract at the batch width `4`** (placed at `kf`), its return with the direction flag clear, with
`drop_in_place::<Progress>` (`kd`) by its proof: `finish` takes 64 bytes above the allocator's `Sr`, which cover the 48
of the drop. -/
theorem finishSpecF_placed (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) : Finish.FinishSpecF rt (Sr + 64) 4 (· = false) :=
  Finish.finish_specF hpf hre le_rfl (Finish.drop_spec hpd hfree (by omega)) (by decide) (by decide)

/-- `finishSpecF_placed` without the direction flag. -/
theorem finishSpec_placed (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) : FinishSpec rt (Sr + 64) 4 :=
  (finishSpecF_placed hpf hpd hre hfree).spec

end

end

end ProverAsm.Commit.X64.Keep
