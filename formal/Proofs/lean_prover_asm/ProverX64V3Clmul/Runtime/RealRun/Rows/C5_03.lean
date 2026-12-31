module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public import ProverAsm.Contract.Commit.Merkle
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C5.03: 

`Deployment.C5.Target.C503`. The entry of `MerkleBuilder::absorb`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `lanes : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ki : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kc : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `So : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sl : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sh : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sm : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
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

def rowC5_03 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)
  let s_f := c_f
  { id := "C5.03", thm := "Deployment.C5.Target.C503", work := ["C5.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code),
      .notChecked "lt" "open: 0 < lanes",
      .notChecked "le" "open: lanes ≤ 512",
      placedPremise "Placed#2" (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code),
      .notChecked "OnceCallSpec" "a contract over all states",
      .notChecked "CallocSpec" "a contract over all states",
      .notChecked "le#2" "open: initStack So + fsz ≤ S",
      .notChecked "LeafHashSpec" "a contract over all states",
      .notChecked "le#3" "open: leafHashStack Sl + fsz ≤ S",
      .notChecked "HashManySpec" "a contract over all states",
      .notChecked "le#4" "open: hashManyStack Sh + fsz ≤ S",
      .notChecked "MemcpySpec" "a contract over all states",
      .notChecked "le#5" "open: Sm + fsz ≤ S",
      .notChecked "CompleteSpec" "a contract over all states",
      .notChecked "le#6" "open: Sc + fsz ≤ S",
      rtPreK s_f "pre.AbsorbPre.RtPre",
      dfK s_f "pre.AbsorbPre.df",
      atStop s_f "pre.AbsorbPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.AbsorbPre.BuilderAt" "open: BuilderAt m.dmem (reg m rdi) lanes st np up ups fp",
      atStop s_f "pre.AbsorbPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.AbsorbPre.FlagsAt" "open: FlagsAt m.dmem st fp done",
      .notChecked "pre.AbsorbPre.LeafOk" "open: LeafOk st.leaves",
      .notChecked "pre.AbsorbPre.forall" "open: ∀ r ∈ (builderRegions (reg m rdi) np up ups fp st).tail, 0 < r.2 → r ∈",
      atStop s_f "pre.AbsorbPre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: first := (reg m rsi).toNat",
      .notChecked "pre.AbsorbPre.le" "open: first ≤ st.numLeaves",
      .notChecked "pre.AbsorbPre.toNat#2" "open: (reg m rcx).toNat = xs.length",
      .notChecked "pre.AbsorbPre.KsAt" "open: KsAt m.dmem (reg m rdx) xs",
      .notChecked "pre.AbsorbPre.lt" "open: 8 * xs.length < 2 ^ 63",
      atHost s_f "pre.AbsorbPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (libStackW2) absorbTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.AbsorbPre.ClaimOnceVtableAt" "open: ClaimOnceVtableAt m.dmem",
      .notChecked "pre.AbsorbPre.Regions" "open: Regions σ m S ((reg m rdx, 8 * xs.length) :: builderRegions (reg m rdi",
      .notChecked "pre.AbsorbPre.OnceErrnoOk" "open: OnceErrnoOk S m (off (reg m rdi) 304)",
      .notChecked "pre.AbsorbPre.forall#2" "open: ∀ i < 8, ¬σ.own (off (gotAddr \"__errno_location\") i)",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code)) s_f with name := "+ the code of placement 3 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
