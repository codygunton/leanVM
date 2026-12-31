module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import ProverAsm.Contract.Commit.Merkle
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C5.05:finish: 

`Deployment.C5.Target.C505Finish`. The entry of `MerkleBuilder::finish`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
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

def rowC5_05_finish : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code)
  let s_f := c_f
  { id := "C5.05:finish", thm := "Deployment.C5.Target.C505Finish", work := ["C5.05"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code),
      .notChecked "ReallocSpec" "a contract over all states",
      .notChecked "le" "free: the stacks of the model (S, Sr): chosen, no run fixes them",
      .notChecked "DropSpec" "a contract over all states",
      .notChecked "lt" "open: 0 < lanes",
      .notChecked "le#2" "open: lanes ≤ 512",
      rtPreK s_f "pre.FinishPre.RtPre",
      dfK s_f "pre.FinishPre.df",
      .notChecked "pre.FinishPre.BuilderAt" "open: BuilderAt m.dmem (reg m rsi) lanes st np up ups fp",
      atStop s_f "pre.FinishPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rsi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.FinishPre.Mapped#2" (fun s ↦ mappedAtB s ((s.reg .rdi)) (cutTreeBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.FinishPre.Regions" "open: Regions σ m S ((reg m rdi, cutTreeBytes) :: builderRegions (reg m rsi)",
      .notChecked "pre.FinishPre.forall" "open: ∀ r ∈ (builderRegions (reg m rsi) np up ups fp st).tail, 0 < r.2 → r ∈",
      .notChecked "pre.FinishPre.exists" "open: ∃ done, FlagsAt m.dmem st fp done",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderFinish.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
