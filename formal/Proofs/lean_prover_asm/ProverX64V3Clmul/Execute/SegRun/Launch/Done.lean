module

public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove

/-!
# A segment's result where memory agrees (x86-64)

`SegRan.keep`: segment `c` ran (`SegRan`) in `d'` where `d'` agrees with `d` on what its facts read
(`SegFoot`): output `c`'s `outBytes` bytes, its blocks `bl`, the workers' kit's reads and read-only
data, and the cells the segment owns. A step that writes none of them (`IN_TASK`'s clear, the
pool's join) keeps it.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Plan WalkState GPowTable)

open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable segMachine segOut)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **Output `c`'s rows where memory agrees** on the output's bytes and its blocks. -/
theorem OutRowsRan.keep {plan : Plan} {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {base : BitVec 64} {bl : List Region} {d d' : DataMem} (h : OutRowsRan plan s p bs c (slot base c) bl d)
    (hag : ∀ q, InRange (slot base c) outBytes q ∨ InRegions bl q → d'.get? q = d.get? q) :
    OutRowsRan plan s p bs c (slot base c) bl d' := by
  refine RowsRan.move h (fun i hi ↦ ?_) fun q hq ↦ hag q (.inr hq)
  rw [show slot base c + 48#64 + BitVec.ofNat 64 i = slot base c + BitVec.ofNat 64 (48 + i) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off0 (by unfold outBytes; omega)))

end

end ProverX64V3Clmul.Execute.SegRun
