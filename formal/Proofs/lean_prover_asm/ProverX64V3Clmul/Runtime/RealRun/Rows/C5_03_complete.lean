module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Commit.X64.Complete.Cuts
public import ProverX64V3Clmul.Runtime.RealRun.RegionsParts

/-!
# C5.03:complete: 

`Deployment.C5.Target.C503Complete`. The entry of `MerkleBuilder::complete`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `S0 : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `S : ℕ`: the stack of `RtPre`: 8192, a choice
- `st : Builder`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `np : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `up : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ups : List (BitVec 64)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `fp : Option (BitVec 64 × ℕ)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `level : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `first : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `n : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

@[expose] public section

/-- `S`: a choice, for the text asks `fsz + hashManyStack S0 ≤ S`. -/
def c503cS : Nat := 8192

def rowC5_03_complete : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code)
  let s_f := c_f
  { id := "C5.03:complete", thm := "Deployment.C5.Target.C503Complete", work := ["C5.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code),
      .notChecked "HashManySpec" "a contract over all states",
      atStop s_f "le" (fun _ ↦ decide (ProverAsm.Commit.X64.Complete.fsz + hashManyStack libStackW2 ≤ c503cS)) argsText s!"S0 = {libStackW2}, S = {c503cS}",
      atStop s_f "pre.CompletePre.StackOk" (fun s ↦ stackB s c503cS) fun s ↦ s!"rsp {s.reg .rsp}",
      callRuleK s_f "pre.CompletePre.DataRule",
      .notChecked "+ the second part of DataRule: rt.DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)",
      builderAtK s_f "pre.CompletePre.BuilderAt" (·.reg .rdi),
      atStop s_f "pre.CompletePre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      builderPK s_f "pre.CompletePre.NodesBound" (·.reg .rdi) fun _ v ↦ nodesBoundB v.st,
      builderPK s_f "pre.CompletePre.forall" (·.reg .rdi) fun s v ↦ (builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st).all fun r ↦ noWrapB r.1 r.2 && apartB r.1 r.2 (s.reg .rsp - BitVec.ofNat 64 c503cS) (c503cS + 8),
      builderPK s_f "pre.CompletePre.Pairwise" (·.reg .rdi) fun s v ↦ allApartB (builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st),
      atStop s_f "pre.CompletePre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: level := (reg m rsi).toNat",
      atStop s_f "pre.CompletePre.toNat#2" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: first := (reg m rdx).toNat",
      atStop s_f "pre.CompletePre.toNat#3" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: n := (reg m rcx).toNat",
      builderPK s_f "pre.CompletePre.le" (·.reg .rdi) fun s v ↦ decide (v.st.cut ≤ (s.reg .rsi).toNat),
      atStop s_f "pre.CompletePre.exists" (fun s ↦ isPow2 (s.reg .rcx).toNat) argsText "n = RCX",
      atStop s_f "pre.CompletePre.eq_hMod" (fun s ↦ decide ((s.reg .rdx).toNat % (s.reg .rcx).toNat = 0)) fun s ↦ s!"rsp {s.reg .rsp}",
      builderPK s_f "pre.CompletePre.le#2" (·.reg .rdi) fun s v ↦ decide ((s.reg .rdx).toNat + (s.reg .rcx).toNat ≤ v.st.width (s.reg .rsi).toNat),
      builderPK s_f "pre.CompletePre.CompleteOk" (·.reg .rdi) fun s v ↦ completeOkB LeanVM.Semantics.keccakF1600 64 v.st (s.reg .rsi).toNat (s.reg .rdx).toNat (s.reg .rcx).toNat,
      atHost s_f "pre.CompletePre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s c503cS absorbTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.CompletePre.forall#2" (fun h s ↦ letI : Host := h
          let v := bviewAt (·.reg .rdi) s
          (builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st).all fun r ↦ apartTablesB r.1 r.2 absorbTables)
        (fun _ s ↦ s!"rsp {s.reg .rsp}") "the builder's ghosts, read off its words",
      gotAtK s_f "pre.CompletePre.GotAt" c503cS (fun s ↦
        let v := bviewAt (·.reg .rdi) s
        builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st) ["memcpy"],
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
