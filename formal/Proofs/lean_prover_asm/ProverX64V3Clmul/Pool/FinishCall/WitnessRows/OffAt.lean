module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.Mem
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: its offset after the two passes

`off_at`: in any memory the fixups and the count pass leave, the offset is `5`.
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

/-- The offset at `L731`. -/
theorem off_at {m2 : DataMem} (h : Passed wR 368 wIt 2 σ tbs 0 lines fx 1 0x10E00#64 seg 1 mem m2) :
    WordAt m2 0x11300#64 4 5 := by
  obtain ⟨m1, hq, hw⟩ := h
  have hk : ∀ a : BitVec 64, a = 0x10E00#64 ∨ a = 0x11300#64 → wordOf m1 a 4 = wordOf mem a 4 := fun a ha ↦
    wordOf_congr fun i hi ↦ by
      have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by rcases ha with rfl | rfl <;> bv_omega
      have ea : a.toNat = 0x10E00 ∨ a.toNat = 0x11300 := by rcases ha with rfl | rfl <;> decide
      exact (hq _ (still (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold InPool; omega))).2.1
        fun k _ hr ↦ by have := segReg_iff hr; omega
  have h5 : wordOf m1 0x10E00#64 4 = 5 := (hk _ (.inl rfl)).trans (show WordAt mem 0x10E00#64 4 5 by w_at).2
  have h2 : wordOf m1 0x11300#64 4 = 2 := (hk _ (.inr rfl)).trans (show WordAt mem 0x11300#64 4 2 by w_at).2
  have hs := hw 0 (by decide) 1 (by decide)
  rw [addr1] at hs
  have e : (slotNew 0x10E00#64 seg 1 0 m1).getD 1 0 = 5 := by
    unfold slotNew countSlotVals
    simp only [List.range_one, List.map_cons, List.map_nil, addr0, Nat.zero_add, addr1, h5, h2,
      List.getD_cons_succ]
    rw [ProverX64V3Clmul.Pool.FinishCounts.scanCounts_getD 5 [2] 0 (by decide)]
    rfl
  rw [e] at hs
  exact hs

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
