module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete
public import ProverAsm.Contract.Commit.Merkle
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C5.03:complete: 

`Deployment.C5.Target.C503Complete`. The entry of `MerkleBuilder::complete`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `S0 : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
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

def rowC5_03_complete : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code)
  let s_f := c_f
  { id := "C5.03:complete", thm := "Deployment.C5.Target.C503Complete", work := ["C5.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code),
      .notChecked "HashManySpec" "a contract over all states",
      .notChecked "le" "open: fsz + hashManyStack S0 ≤ S",
      atStop s_f "pre.CompletePre.StackOk" (fun s ↦ stackB s (libStackW2)) fun s ↦ s!"rsp {s.reg .rsp}",
      dfK s_f "pre.CompletePre.df",
      .notChecked "pre.CompletePre.BuilderAt" "open: BuilderAt m.dmem (reg m rdi) 4 st np up ups fp",
      atStop s_f "pre.CompletePre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.CompletePre.NodesBound" "open: NodesBound st",
      .notChecked "pre.CompletePre.forall" "open: ∀ r ∈ builderRegions (reg m rdi) np up ups fp st, OffStack m S r.1 r.2",
      .notChecked "pre.CompletePre.Pairwise" "open: Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) (builderRegions (reg m ",
      atStop s_f "pre.CompletePre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: level := (reg m rsi).toNat",
      atStop s_f "pre.CompletePre.toNat#2" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: first := (reg m rdx).toNat",
      atStop s_f "pre.CompletePre.toNat#3" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: n := (reg m rcx).toNat",
      .notChecked "pre.CompletePre.le" "open: st.cut ≤ level",
      .notChecked "pre.CompletePre.exists" "open: ∃ k, n = 2 ^ k",
      atStop s_f "pre.CompletePre.eq_hMod" (fun s ↦ decide ((s.reg .rdx).toNat % (s.reg .rcx).toNat = 0)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.CompletePre.le#2" "open: first + n ≤ st.width level",
      .notChecked "pre.CompletePre.CompleteOk" "open: CompleteOk keccakF1600 64 st level first n",
      atHost s_f "pre.CompletePre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (libStackW2) absorbTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.CompletePre.forall#2" "open: ∀ r ∈ builderRegions (reg m rdi) np up ups fp st, ApartTables r.1 r.2 ",
      .notChecked "pre.CompletePre.GotAt" "open: GotAt m S (builderRegions (reg m rdi) np up ups fp st) [\"memcpy\"]",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
