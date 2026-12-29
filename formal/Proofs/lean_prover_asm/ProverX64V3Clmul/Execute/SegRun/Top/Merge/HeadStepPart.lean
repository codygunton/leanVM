module

public import ProverX64V3Clmul.Execute.SegRun.Top.BridgePart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStepDef

/-!
# Part of `HeadStep` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep`:
`frame_load`, `wordAt8_lt`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverX64V3Clmul.Trace (eval_load)

public section

variable [Kraken.Labels] {c : Ctx}

/-- **A load of the frame's word `o`** at a template (region 0 at `R - 8`). -/
theorem frame_load {E : Env} (h0 : E.base 0 = c.R - 8#64) {o v : Nat}
    (h : WordAt E.mem0 (c.R + BitVec.ofNat 64 o) 8 v) : E.load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
  eval_load (by rw [h0, frame_add]; exact h)

omit [Kraken.Labels] in
/-- An 8-byte word's value is below `2 ^ 64`. -/
theorem wordAt8_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  exact (wordOf_lt_pow d a 8).trans_eq (by norm_num)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
