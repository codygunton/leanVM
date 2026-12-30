module

public import ProverX64V3Clmul.Execute.SegRun.Frame

/-!
# Two 4-byte words are an 8-byte word

`wordOf_8`, `word_pair`: `u` at `a` and `v` at `a + 4` are `u + 2 ^ 32 * v` at `a`.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-- A word of 8 bytes is its two halves of 4. -/
theorem wordOf_8 (d : DataMem) (a : BitVec 64) :
    wordOf d a 8 = wordOf d a 4 + 2 ^ 32 * wordOf d (a + 4#64) 4 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, BitVec.add_assoc]
  simp only [show (4#64 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 4 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 1 = BitVec.ofNat 64 5 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 3 = BitVec.ofNat 64 7 from rfl]
  omega

/-- Two 4-byte words, `u` at `a` and `v` at `a + 4`, are the 8-byte word `u + 2³² v`. -/
theorem word_pair {d : DataMem} {a : BitVec 64} {u v : Nat} (hu : WordAt d a 4 u)
    (hv : WordAt d (a + 4#64) 4 v) : wordOf d a 8 = u + 2 ^ 32 * v := by
  rw [wordOf_8, hu.2, hv.2]

end

end ProverX64V3Clmul.Execute.SegRun
