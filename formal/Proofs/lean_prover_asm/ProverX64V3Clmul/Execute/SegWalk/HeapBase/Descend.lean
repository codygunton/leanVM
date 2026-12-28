module

public import ProverX64V3Clmul.Execute.SegWalk.Glue

/-!
# Code on a segment's machine lower on its stack (x86-64)

A function on the segment's machine (`SegCallPre`) that pushes, reserves its frame and calls the
machine's callees runs, at its body and at each call, `j` bytes lower on the stack than at its
entry, its own writes in those `j` bytes. `SegOn.descend`: it is on the machine there, with `S`
of its entry's `S + j` bytes of stack. The window of the entry's stack holds the new one, so every
region apart from the one is apart from the other.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le not_inRange_of_apart')

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (SegMem)

public section

/-- **The window `j` bytes lower inside the entry's**: a region apart from the entry's `S + j`
bytes of stack and its return address is apart from the `S` bytes below `r - j` and the 8 above. -/
theorem apart_lower {a r : BitVec 64} {k S j : Nat} (hT : S + j ≤ r.toNat)
    (h : Apart a k (r - BitVec.ofNat 64 (S + j)) (S + j + 8)) :
    Apart a k (r - BitVec.ofNat 64 j - BitVec.ofNat 64 S) (S + 8) := by
  unfold Apart at *
  rw [toNat_sub_of_le hT] at h
  rw [toNat_sub_of_le (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
  omega

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

end

end ProverX64V3Clmul.Execute.SegWalk
