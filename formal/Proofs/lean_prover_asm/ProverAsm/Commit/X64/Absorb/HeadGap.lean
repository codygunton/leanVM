module

public import ProverAsm.Runtime.WalkGap

/-!
# `MerkleBuilder::absorb`: the builder's header without its `OnceLock`

`absorb`'s cuts have the builder's header as region 1, of 328 bytes. Its bytes 288 to 311 are the `OnceLock`: the
flags' vector and the `Once` word at 304. Up to the word's load, `absorb` reads the header only at 8, 312 and 320.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64.Sym

/-- The builder's header (region 1) without its `OnceLock`, the frame the only region to write. -/
@[expose] public def headGap : Gap := ⟨1, 288, 312, 328, 3, [312, 320], [1, 2, 3]⟩

end ProverAsm.Commit.X64.Absorb
