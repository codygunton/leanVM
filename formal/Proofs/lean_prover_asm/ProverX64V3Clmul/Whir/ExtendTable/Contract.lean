module

public import ProverX64V3Clmul.Whir.Ends
public import ProverX64V3Clmul.Whir.Chunks.Contract
public import ProverAsm.Contract.Whir.Layout
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne3

/-!
# `stack_open::basis::extend_table`: its contract (x86-64)

`extend_table(out, factors)` appends the product table of `factors` to `out`: for each `y < 2 ^ n` the product of each factor at its bit of `y`, the first factor the lowest bit
(`ProverAsm.Model.Whir.StackOpen.extendTable`; `extendTable_eq` reads an entry as a product).

- `ExtendPre`: the entry. `ExtendPost`: the return, with the buffer grown or not.
- `ExtendSpec`: the contract. The ends besides the return are refused growths of the buffer. The three bounds checks of the loops hold.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement (TablesAt tableRegions)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt LiveSwap Moved)
open ProverAsm.Contract.Whir (FactorAt)
open ProverAsm.Model.Whir.StackOpen (Factor extendTable)

@[expose] public section

/-- The function's constants: the product table, loaded aligned, and the element one. -/
def tables : List (Label × List UInt8) :=
  [(".LCPI656_0", Chunks.shuffle), (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", E.toBytes 1)]

/-- The arguments: the `Vec<F192>` at `v`, its capacity and buffer `h`, its elements `out`; the factors `fs` at `f`. -/
structure Args where
  v : BitVec 64
  h : VecHdr
  out : List E
  f : BitVec 64
  fs : List Factor

/-- The regions of the arguments. -/
def Args.regions (a : Args) : List (BitVec 64 × Nat) := [(a.v, 24), (a.f, 32 * a.fs.length)] ++ a.h.block 24

/-- **The entry of `extend_table`**, with `S` bytes of stack: the calling rule, the runtime at `σ`; the vector, its buffer live; the factors, 32 bytes each; the constants; all
apart. `few`: the elements are so few that no growth overflows its layout, which would be a panic (the code grows only a vector with no room for them). -/
structure ExtendPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  rdi : reg m .rdi = a.v
  rsi : reg m .rsi = a.f
  rdx : reg m .rdx = BitVec.ofNat 64 a.fs.length
  vec : VecHdrAt m.dmem a.v a.h a.out.length
  al8 : a.h.ptr.toNat % 8 = 0
  vals : BytesAt m.dmem a.h.ptr (a.out.flatMap E.toBytes)
  live : ∀ b ∈ a.h.block 24, b ∈ σ.live
  factors : ∀ i (h : i < a.fs.length), FactorAt m.dmem (off a.f (32 * i)) a.fs[i]
  facMap : Mapped m.dmem a.f (32 * a.fs.length)
  len : a.fs.length < 64
  few : a.out.length + 2 ^ a.fs.length ≤ 2 ^ 51
  tables : TablesAt m S tables
  align : (addrOf ".LCPI656_0").toNat % 16 = 0
  apart : RegionsRo σ m S a.regions (tableRegions ExtendTable.tables)

/-- **The return of `extend_table`**: at `v` the vector with the table appended, in the buffer `h'`: the old one, or a new one in its place. No other block came or went; memory
changed in the vector, its old buffer and what the runtime may change. -/
def ExtendPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (m m' : MachineData) : Prop :=
  let xs := (extendTable a.out.toArray a.fs).toList
  ∃ σ' h', RtPostRel rt S σ σ' (fun p ↦ InRange a.v 24 p ∨ InRegions (a.h.block 24) p) (InRegions (a.h.block 24)) m m' ∧ (∀ p, InRange a.v 24 p → ¬ σ'.own p) ∧
    VecHdrAt m'.dmem a.v h' xs.length ∧ h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 ∧ NoWrap h'.ptr (24 * xs.length) ∧ BytesAt m'.dmem h'.ptr (xs.flatMap E.toBytes) ∧
    LiveSwap σ σ' (a.h.block 24) (h'.block 24) ∧ Moved S σ σ' m m' (a.h.block 24) (h'.block 24) ∧ m'.df = false

/-- **The function's calls that may be refused**: the growth of the vector for the table, for the first element, and for a factor. -/
def extendStage [Host] (k : Nat) : Stage := allocEnds Whir.BasisExtendTable.code k [Std.AllocGlobal2.entryLabel, Field.Gf264x3F192GrowOne3.entryLabel]

/-- **The contract of `extend_table`**, its code at `k`. -/
def ExtendSpec [Host] (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a, SpecOrStage (extendStage k) (Kraken.label! Whir.BasisExtendTable.entryLabel) (ExtendPre rt S σ a) (ExtendPost rt S σ a)

end

end ProverX64V3Clmul.Whir.ExtendTable
