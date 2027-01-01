module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Commit.X64.Merkle.Frame

/-!
# C5.02: 

`Deployment.C5.Target.C502`. The entry of `MerkleBuilder::new`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `Srt : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `lanes : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `numLeaves : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `rowWords : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `dataWords : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `leafWords : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

@[expose] public section

/-- `S`: `608 + Sc Srt` for `Srt = libStackW2`, the stack that `malloc` and `calloc` are given. -/
def c502S : Nat := 608 + ProverAsm.Commit.X64.Merkle.Sc libStackW2

def rowC5_02 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.MerkleBuilderNew.code)
  let s_f := c_f
  { id := "C5.02", thm := "Deployment.C5.Target.C502", work := ["C5.02"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.MerkleBuilderNew.code),
      atHost s_f "label!" (fun h _ ↦ letI : Host := h
          match placeOf (ProverX64V3Clmul.Commit.MerkleBuilderNew.code) with
          | some k => decide (Kraken.label! newLabel = Host.addrOf k)
          | none => false) (fun _ s ↦ s!"pc = {s.pc}") "k: where the code is placed",
      atStop s_f "le" (fun _ ↦ decide (608 + ProverAsm.Commit.X64.Merkle.Sc libStackW2 ≤ c502S)) argsText s!"Srt = {libStackW2}, S = {c502S}",
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "CallocSpec" "a contract over all states",
      .notChecked "KeccakFSpec" "a contract over all states",
      rtPreK s_f "pre.NewPre.RtPre" 0 c502S,
      dfK s_f "pre.NewPre.df",
      atStop s_f "pre.NewPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.NewPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (builderBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.NewPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s c502S keccakFTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      regionsK s_f "pre.NewPre.Regions" c502S (fun h s ↦ letI : Host := h; (((s.reg .rdi), builderBytes) :: tableRegions keccakFTables)),
      atStop s_f "pre.NewPre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: numLeaves := (reg m rsi).toNat",
      atStop s_f "pre.NewPre.toNat#2" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: rowWords := (reg m rdx).toNat",
      atStop s_f "pre.NewPre.toNat#3" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: dataWords := (reg m rcx).toNat",
      atStop s_f "pre.NewPre.toNat#4" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: leafWords := (reg m r8).toNat",
      atStop s_f "pre.NewPre.lt" (fun s ↦ decide (8 * (s.reg .rdx).toNat < 2 ^ 64)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.NewPre.lt#2" (fun s ↦ decide (8 * (s.reg .rcx).toNat < 2 ^ 64)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.NewPre.lt#3" (fun s ↦ decide (8 * (s.reg .r8).toNat < 2 ^ 64)) fun s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Commit.MerkleBuilderNew.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
