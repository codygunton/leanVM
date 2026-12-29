module

public import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
public import ProverX64V3Clmul.Field.Inv.Ops
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public import ProverX64V3Clmul.Hints.IndexNewDef
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# Part of `Ends` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.Dlog.Ends`:
`blocks_pos`, `babyTable_inv`.
-/

namespace ProverX64V3Clmul.Hints.DlogProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.HintsBoundedDlog
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib

public section

/-- `babyTable` is sound. -/
theorem babyTable_inv : babyTable.Inv := by
  rw [babyTable_def]
  exact (GPow.dense_spec (by decide)).1

/-- The blocks of the table built hold bytes. -/
theorem _root_.ProverX64V3Clmul.Hints.TableBuilt.blocks_pos [Kraken.Labels] {σ : RtState}
    {d : DataMem} {g : GPowHdr} (h : TableBuilt σ d g) {b : Region} (hb : b ∈ g.blocks babyTable) :
    0 < b.2 :=
  h.1.blocks_pos babyTable_inv hb

end

end ProverX64V3Clmul.Hints.DlogProof
