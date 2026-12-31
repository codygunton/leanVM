module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public import ProverAsm.Contract.Commit.Merkle
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C2.07:absorb: 

`Deployment.C2.Target.absorb_spec_stack`. The entry of `MerkleBuilder::absorb`.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `ki : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kc : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kl : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kh : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kf : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `km : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `S0 : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `st : Builder`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `np : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `up : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ups : List (BitVec 64)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `fp : Option (BitVec 64 × ℕ)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `done : ℕ → Bool`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `first : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `xs : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_07_absorb : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)
  let s_f := c_f
  { id := "C2.07:absorb", thm := "Deployment.C2.Target.absorb_spec_stack", work := ["C2.07"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code),
      placedPremise "Placed#4" (ProverX64V3Clmul.Commit.LeafHasherHash.code),
      placedPremise "Placed#5" (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code),
      placedPremise "Placed#6" (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code),
      placedPremise "Placed#7" (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code),
      .notChecked "OnceCallSpec" "a contract over all states",
      .notChecked "CallocSpec" "a contract over all states",
      .notChecked "MemsetSpec" "a contract over all states",
      .notChecked "MemcpySpec" "a contract over all states",
      rtPreK s_f "pre.AbsorbPre.RtPre",
      dfK s_f "pre.AbsorbPre.df",
      atStop s_f "pre.AbsorbPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.AbsorbPre.BuilderAt" "open: BuilderAt m.dmem (reg m rdi) 4 st np up ups fp",
      atStop s_f "pre.AbsorbPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.AbsorbPre.FlagsAt" "open: FlagsAt m.dmem st fp done",
      .notChecked "pre.AbsorbPre.LeafOk" "open: LeafOk st.leaves",
      .notChecked "pre.AbsorbPre.forall" "open: ∀ r ∈ (builderRegions (reg m rdi) np up ups fp st).tail, 0 < r.2 → r ∈",
      atStop s_f "pre.AbsorbPre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: first := (reg m rsi).toNat",
      .notChecked "pre.AbsorbPre.le" "open: first ≤ st.numLeaves",
      .notChecked "pre.AbsorbPre.toNat#2" "open: (reg m rcx).toNat = xs.length",
      .notChecked "pre.AbsorbPre.KsAt" "open: KsAt m.dmem (reg m rdx) xs",
      .notChecked "pre.AbsorbPre.lt" "open: 8 * xs.length < 2 ^ 63",
      .notChecked "pre.AbsorbPre.TablesAt" "open: TablesAt m (absorbStack S0) absorbTables",
      .notChecked "pre.AbsorbPre.ClaimOnceVtableAt" "open: ClaimOnceVtableAt m.dmem",
      .notChecked "pre.AbsorbPre.Regions" "open: Regions σ m (absorbStack S0) ((reg m rdx, 8 * xs.length) :: builderReg",
      .notChecked "pre.AbsorbPre.OnceErrnoOk" "open: OnceErrnoOk (absorbStack S0) m (off (reg m rdi) 304)",
      .notChecked "pre.AbsorbPre.forall#2" "open: ∀ i < 8, ¬σ.own (off (gotAddr \"__errno_location\") i)",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code)) s_f with name := "+ the code of placement 3 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.LeafHasherHash.code)) s_f with name := "+ the code of placement 4 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code)) s_f with name := "+ the code of placement 5 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code)) s_f with name := "+ the code of placement 6 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderComplete.code)) s_f with name := "+ the code of placement 7 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
