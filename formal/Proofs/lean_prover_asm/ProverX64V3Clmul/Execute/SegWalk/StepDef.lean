module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# Part of `Step` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Step`:
`base_off`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A byte of a region is the region's base and its offset. -/
theorem base_off (b p : BitVec 64) : b + BitVec.ofNat 64 (p - b).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

end

end ProverX64V3Clmul.Execute.SegWalk
