module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.Mem
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: the row's bytes

`row_bytes`: the row's bytes in the memory's low bytes, but the count's.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessRows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Witness (witLabels a_topo a_pool a_panic a_jt a_arm a_fixVt a_cntVt a_tlsld
  a_dtpoff a_tbl l_fixTr l_cntTr l_tblTr l_syms got_labels gotAddr_add gotApart gotApart1 wR wIt wCell wRs wSv
  wRows wrt not_stk stk_iff not_it statics_iff)
open ProverX64V3Clmul.Trace.Append (Tbl xorIt InLive Parts)
open ProverAsm.Model.Segments (Segment Over RawTable foldHash h2)

@[expose] public section

attribute [local instance] witLabels

/-- A word of the low bytes at a literal address. -/
local macro "w_at" : tactic => `(tactic| exact word (by decide) (by decide) (by decide) (by decide))

/-! ## The row after the two passes -/

/-- The row's count. -/
theorem count_at : WordAt mem 0x11508#64 4 4 := by w_at

/-- The row's bytes in the memory's low bytes, but the count's. -/
theorem row_bytes : ∀ b < 24, ¬ (8 ≤ b ∧ b < 12) →
    lowByte (0x1500 + b) = if b = 8 then 7 else if b = 20 then 1 else 0 := by decide

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
