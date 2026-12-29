module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# Part of `HeldAgree` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.HeldAgree`:
`static_ctrl`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

section held

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- An empty table's control bytes are its static group's, all `EMPTY`. -/
theorem static_ctrl {c : BitVec 64} {mask : Nat} {ctrlB : Nat → UInt8}
    (hbytes : BytesAt d c (List.replicate 16 0xFF))
    (hctrl : ∀ j < mask + 16, d.get? (c + BitVec.ofNat 64 j) = some (ctrlB j)) :
    ∀ j < 16, ctrlB j = 0xFF := fun j hj ↦ by
  have h1 := hctrl j (by omega)
  have h2 := hbytes j (by simpa using hj)
  rw [h1] at h2
  have : (List.replicate 16 (0xFF : UInt8))[j]'(by simpa using hj) = 0xFF := List.getElem_replicate ..
  exact Option.some.inj (h2.trans (congrArg some this))

end held

end

end ProverX64V3Clmul.Execute.SegWalk
