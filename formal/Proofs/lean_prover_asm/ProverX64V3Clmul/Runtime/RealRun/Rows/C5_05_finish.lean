module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Contract.Commit.Merkle

/-!
# C5.05:finish: 

`Deployment.C5.Target.C505Finish`. The entry of `MerkleBuilder::finish`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2 + 64` (`Sr + 64 ≤ S`, a choice)
- `Sr : ℕ`: a stack size of the model: chosen by the row: `libStackW2`
- `lanes : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `st : Builder`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `np : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `up : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ups : List (BitVec 64)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `fp : Option (BitVec 64 × ℕ)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

@[expose] public section

/-- `S`: `Sr + 64` for `Sr = libStackW2`, the stack that `realloc` is given. -/
def c505S : Nat := libStackW2 + 64

def rowC5_05_finish : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code)
  let s_f := c_f
  { id := "C5.05:finish", thm := "Deployment.C5.Target.C505Finish", work := ["C5.05"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code),
      .notChecked "ReallocSpec" "a contract over all states",
      atStop s_f "le" (fun _ ↦ decide (libStackW2 + 64 ≤ c505S)) argsText s!"Sr = {libStackW2}, S = {c505S}",
      .notChecked "DropSpec" "a contract over all states",
      atStop s_f "lt" (fun _ ↦ decide (0 < tierLanes)) argsText "lanes = 4, the tier's batch width",
      atStop s_f "le#2" (fun _ ↦ decide (tierLanes ≤ 512)) argsText "lanes = 4, the tier's batch width",
      rtPreK s_f "pre.FinishPre.RtPre" 0 c505S,
      callRuleK s_f "pre.FinishPre.CallRule",
      builderAtK s_f "pre.FinishPre.BuilderAt" (·.reg .rsi),
      atStop s_f "pre.FinishPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rsi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.FinishPre.Mapped#2" (fun s ↦ mappedAtB s ((s.reg .rdi)) (cutTreeBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      regionsK s_f "pre.FinishPre.Regions" c505S (fun _ s ↦
        let v := bviewAt (·.reg .rsi) s
        (s.reg .rdi, cutTreeBytes) :: builderRegions (s.reg .rsi) v.np v.up v.ups v.fp v.st),
      builderLiveK s_f "pre.FinishPre.forall" (·.reg .rsi),
      builderPK s_f "pre.FinishPre.exists" (·.reg .rsi) fun s v ↦ flagsAtB s v,
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
