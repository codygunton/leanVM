module

public import ProverAsm.Commit.X64.Keep.Finish
public import ProverAsm.Commit.X64.HoleHeld
public import ProverAsm.Commit.X64.Finish.DropSpec
public import ProverAsm.Commit.X64.Finish.FinSpec
import ProverAsm.Heavy

/-!
# `commit_keeping`'s `finish`, from its placed code

`commit_keeping`'s proof takes `FinishSpecH` as a premise for the call of `MerkleBuilder::finish` at directive 3634:
`FinishSpec`, with the direction flag clear at the return and the hole left alone. Here it is proved
(`finishSpecH_placed`) from the pinned code of `finish` and of `drop_in_place::<Progress>`, placed in the program, and
the contracts of `realloc` and `free`, at the batch width `4` (x86v3's `Lane::WIDTH`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution ProverAsm.Contract.Commit.Room

@[expose] public section

section
variable [Host] {k kf kd : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {J : JRel}

/-- **`finish`'s contract at the batch width `4`** (placed at `kf`), its return with the direction flag clear and the
hole left alone, with `drop_in_place::<Progress>` (`kd`) by its proof: `finish` takes 64 bytes above the allocator's
`Sr`, which cover the 48 of the drop. -/
theorem finishSpecH_placed (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) : FinishSpecH rt (Sr + 64) 4 (· = false) :=
  finishSpecH_of fun _ => Finish.finish_specF hpf hre.hold le_rfl (Finish.drop_spec hpd hfree.hold (by omega))
    (by decide) (by decide)

/-- **`finish` at the batch width `4` from the runtime `rt` to `rt'`**, for a builder with every flag set whose nodes
  from
the cut up are `n` bytes: it stops only if `realloc` fails, which only `Full` allows. -/
theorem finishSpecHIn_placed {rt' : Runtime} {Full : Prop} {n : Nat} (hw : Weaker rt rt')
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code kd)
    (hre : ReallocTo rt rt' Full Sr n) (hfree : FreeSpec rt' Sr) :
    FinishSpecHIn (fun s => AtStop s ∧ Full ∧ AllocStop s) rt rt' (Sr + 64) 4 n (· = false) :=
  finishSpecHIn_of fun _ => Finish.finish_specAt hw.hold hpf le_rfl (Finish.drop_spec hpd hfree.hold (by omega))
    (by decide) (by decide) hre.hold

end

end

end ProverAsm.Commit.X64.Keep
