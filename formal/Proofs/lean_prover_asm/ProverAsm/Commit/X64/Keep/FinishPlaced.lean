module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Heavy

/-!
# `commit_keeping`'s `finish`, from its placed code

`cC_step` and `cC2_step` take `FinishSpec` as a premise for the call of `MerkleBuilder::finish` at directive 3634. Here
it is proved from the pinned code of `finish` and of `drop_in_place::<Progress>`, placed in the program, and the
contracts of `realloc` and `free`, at the batch width `4` (x86v3's `Lane::WIDTH`):

- `cC_step_placed`: the call where the codeword keeps the buffer (`cC` to `cX`);
- `cC2_step_placed`: the call where the plan keeps nothing (`cC2` to `cX2`).

What the sink's relation gives of the builder (`JFrame`, `JFinish`) stays a premise, and so do the entry (`CommitPre`)
and the facts at the cuts.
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

/-- **From `cC`: `finish`'s call**, the codeword keeping the buffer, to `cX` with `PXC`, or a stop, `finish` placed. The
bound `hS` is the call: its return address and `finish`'s 64 bytes, then the allocator's `Sr`. -/
theorem cC_step_placed (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hS : Sr + 72 ≤ S)
    (hJF : JFrame σ0 T sc m0 J) (hJX : JFinish σ0 T sc 4 m0 msg J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC (PC rt σ0 T pool wp cell sc m0 msg J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX
      (PXC rt S σ0 T pool wp cell sc m0 msg) g' s (relK σ0 T sc m0)) ∨ AtStop s) st :=
  cC_step hp h (by omega) (finishSpec_placed hpf hpd hre hfree) hJF hJX hA

/-- **From `cC2`: `finish`'s call**, the plan keeping nothing, to `cX2` with `PX2`, or a stop, `finish` placed; the
bound as `cC_step_placed`'s. -/
theorem cC2_step_placed (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hS : Sr + 72 ≤ S)
    (hJF : JFrame σ0 T sc m0 J) (hJX : JFinish σ0 T sc 4 m0 msg J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC2 (PC2 rt σ0 T pool wp cell sc m0 J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX2
      (PX2 rt S σ0 T pool wp cell sc m0 msg) g' s (relK σ0 T sc m0)) ∨ AtStop s) st :=
  cC2_step hp h (by omega) (finishSpec_placed hpf hpd hre hfree) hJF hJX hA

end

end

#guard_axioms cC_step_placed
#guard_axioms cC2_step_placed

end ProverAsm.Commit.X64.Keep
