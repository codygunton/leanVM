module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure0
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressClosure02
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Commit.X64.Absorb.Placed
public import ProverAsm.Commit.X64.Absorb.Cuts
public import ProverAsm.Commit.X64.Absorb.ASpec

/-!
# C5.03: 

`Deployment.C5.Target.C503`. The entry of `MerkleBuilder::absorb`.

**No end theorem uses this theorem today**: it is C2.07:absorb with the contracts of the callees as premises.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: 32768, a choice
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

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak ProverAsm.Commit.X64.Absorb

@[expose] public section

/-- `S`: a choice, for the text asks `leafHashStack Sl + fsz ≤ S`. -/
def c503S : Nat := ProverAsm.Commit.X64.Absorb.absorbStack libStackW2

/-- What the row chooses for `So`, `Sl`, `Sh` and `Sm`, the library's stack (`libStackW2`); and for `Sc`, the stack of `complete`'s own row (C5.03:complete). -/
def c503Sm : Nat := libStackW2
def c503Sc : Nat := 8192

def rowC5_03 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)
  let s_f := c_f
  { id := "C5.03", thm := "Deployment.C5.Target.C503", work := ["C5.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code),
      atStop s_f "lt" (fun _ ↦ decide (0 < tierLanes)) argsText "lanes = 4, the tier's batch width",
      atStop s_f "le" (fun _ ↦ decide (tierLanes ≤ 512)) argsText "lanes = 4, the tier's batch width",
      placedPremise "Placed#2" (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code),
      .notChecked "OnceCallSpec" "a contract over all states",
      .notChecked "CallocSpec" "a contract over all states",
      atStop s_f "le#2" (fun _ ↦ decide (ProverAsm.Commit.X64.OnceInit.initStack c503Sm + ProverAsm.Commit.X64.Absorb.fsz ≤ c503S)) argsText s!"So = {c503Sm}, S = {c503S}",
      .notChecked "LeafHashSpec" "a contract over all states",
      atStop s_f "le#3" (fun _ ↦ decide (leafHashStack c503Sm + ProverAsm.Commit.X64.Absorb.fsz ≤ c503S)) argsText s!"Sl = {c503Sm}, S = {c503S}",
      .notChecked "HashManySpec" "a contract over all states",
      atStop s_f "le#4" (fun _ ↦ decide (hashManyStack c503Sm + ProverAsm.Commit.X64.Absorb.fsz ≤ c503S)) argsText s!"Sh = {c503Sm}, S = {c503S}",
      .notChecked "MemcpySpec" "a contract over all states",
      atStop s_f "le#5" (fun _ ↦ decide (c503Sm + ProverAsm.Commit.X64.Absorb.fsz ≤ c503S)) argsText s!"Sm = {c503Sm}, S = {c503S}",
      .notChecked "CompleteRuns" "a contract over all states",
      atStop s_f "le#6" (fun _ ↦ decide (c503Sc + ProverAsm.Commit.X64.Absorb.fsz ≤ c503S)) argsText s!"Sc = {c503Sc}, S = {c503S}",
      rtPreK s_f "pre.AbsorbPre.RtPre" 0 c503S,
      dfK s_f "pre.AbsorbPre.df",
      atStop s_f "pre.AbsorbPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
      builderAtK s_f "pre.AbsorbPre.BuilderAt" (·.reg .rdi),
      atStop s_f "pre.AbsorbPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      builderPK s_f "pre.AbsorbPre.FlagsAt" (·.reg .rdi) fun s v ↦ flagsAtB s v,
      builderPK s_f "pre.AbsorbPre.LeafOk" (·.reg .rdi) fun _ v ↦ leafOkB v.st.leaves,
      builderLiveK s_f "pre.AbsorbPre.forall" (·.reg .rdi),
      atStop s_f "pre.AbsorbPre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: first := (reg m rsi).toNat",
      builderPK s_f "pre.AbsorbPre.le" (·.reg .rdi) fun s v ↦ decide ((s.reg .rsi).toNat ≤ v.st.numLeaves),
      atStop s_f "pre.AbsorbPre.toNat#2" (fun _ ↦ true) argsText "chosen: xs := the RCX words at RDX",
      atStop s_f "pre.AbsorbPre.KsAt" (fun s ↦ ksAtB s (s.reg .rdx) (ksOf s (s.reg .rdx) (s.reg .rcx).toNat)) argsText "xs: the RCX words at RDX",
      atStop s_f "pre.AbsorbPre.lt" (fun s ↦ decide (8 * (s.reg .rcx).toNat < 2 ^ 63)) argsText,
      atHost s_f "pre.AbsorbPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s c503S absorbTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      claimOnceK s_f "pre.AbsorbPre.ClaimOnceVtableAt",
      regionsK s_f "pre.AbsorbPre.Regions" c503S (fun _ s ↦
        let v := bviewAt (·.reg .rdi) s
        (s.reg .rdx, 8 * (ksOf s (s.reg .rdx) (s.reg .rcx).toNat).length) :: builderRegions (s.reg .rdi) v.np v.up v.ups v.fp v.st
          ++ tableRegions absorbTables ++ [claimOnceSlot]),
      onceErrnoK s_f "pre.AbsorbPre.OnceErrnoOk" (·.reg .rdi) 304 c503S,
      errnoNotOwnedK s_f "pre.AbsorbPre.forall#2",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure0.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleProgressClosure02.code)) s_f with name := "+ the code of placement 3 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
