module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.FixGet
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: its row after the two passes

`row_at`: in any memory the fixups and the count pass leave, the row's count is `7`, the rest as before.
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

/-- The row's bytes at `L731`. -/
theorem row_at {m2 : DataMem} (h : Passed wR 368 wIt 2 σ tbs 0 lines fx 1 0x10E00#64 seg 1 mem m2) {b : Nat}
    (hb : b < 24) : m2.get? (0x11500#64 + BitVec.ofNat 64 b) = some (if b = 8 then 7 else if b = 20 then 1 else 0) := by
  obtain ⟨m1, hq, hw⟩ := h
  have eb : (0x11500#64 + BitVec.ofNat 64 b).toNat = 0x11500 + b := by bv_omega
  obtain ⟨h1, h2, h3⟩ := hq (0x11500#64 + BitVec.ofNat 64 b) (still (by omega) (by omega) (by omega) (by omega)
    (by omega) (by unfold InPool; omega))
  rw [h3 fun j hj hs ↦ by have := slotReg_iff hj hs; omega]
  by_cases hs : 8 ≤ b ∧ b < 12
  · have hin : InRange 0x11508#64 4 (0x11500#64 + BitVec.ofNat 64 b) := by unfold InRange; bv_omega
    rw [h1 0 (by decide) ⟨_, List.mem_singleton_self _, hin⟩, fix_get hin,
      show (0x11500#64 + BitVec.ofNat 64 b - 0x11508#64).toNat = b - 8 by bv_omega]
    obtain ⟨hs1, hs2⟩ := hs
    interval_cases b <;> decide
  · rw [h2 fun k _ hr ↦ by have := segReg_iff hr; omega, get_low (by omega) (by omega), eb,
      show 0x11500 + b - 0x10000 = 0x1500 + b by omega]
    rw [row_bytes b hb hs]

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
