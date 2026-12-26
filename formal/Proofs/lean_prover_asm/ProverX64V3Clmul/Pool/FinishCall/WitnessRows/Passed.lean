module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.RowAt
public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.OffAt
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: its row after the two passes

`passed_row`: in any memory the fixups and the count pass leave, the row's count is `7`, the offset `5`.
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

/-- **The row and the offset at `L731`**, in any memory the two passes leave. -/
theorem passed_row {m2 : DataMem} (h : Passed wR 368 wIt 2 σ tbs 0 lines fx 1 0x10E00#64 seg 1 mem m2) :
    (∀ b < 24, m2.get? (0x11500#64 + BitVec.ofNat 64 b) = some (if b = 8 then 7 else if b = 20 then 1 else 0)) ∧
      WordAt m2 0x11300#64 4 5 :=
  ⟨fun _ hb ↦ row_at h hb, off_at h⟩

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
