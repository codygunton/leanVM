module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntryDef

/-!
# Part of `HeadStep` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep`:
`frame_add`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Kraken.Labels] {c : Ctx}

/-- The frame's offset `o` is region 0's `o + 8`. -/
theorem frame_add (c : Ctx) (o : Nat) :
    c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
