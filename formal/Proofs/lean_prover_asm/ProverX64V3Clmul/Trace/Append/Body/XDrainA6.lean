module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# A property that fails on each byte of a 4-byte range fails on a byte in it (x86-64)

Over an abstract address, so that no address term is unfolded.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

theorem not_range4 {P : BitVec 64 → Prop} {a q : BitVec 64} (h : ∀ j < 4, ¬ P (a + BitVec.ofNat 64 j))
    (hin : InRange a 4 q) : ¬ P q := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := addr_of_sub' a q
  rw [← e]
  exact h _ hin

end

#guard_axioms not_range4

end ProverX64V3Clmul.Trace.Append.Body
