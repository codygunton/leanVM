module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.Mem
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: its segment

`segFixups`: the memory holds the output's segment with its one fixup.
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

/-! ## The segment -/

theorem table_rep : table.Rep segment.overlay where
  full i hi hf := by
    by_cases h0 : i = 0
    · subst h0; rfl
    · exfalso
      revert hf
      show ¬ ((if i = 0 then (0 : UInt8) else 0xFF).toNat < 0x80)
      rw [ite_eq_right h0]; decide
  reach k v h := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨0, by decide, 0, by decide, ?_, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      have e : table.probeAt (foldHash 0) 0 = 0 := by show foldHash 0 &&& 1 = 0; decide
      rw [e]
      show (0 : UInt8) = h2 (foldHash 0)
      decide
    · exfalso
      revert h
      show ¬ ((if k = 0 then some over else none) = some v)
      rw [ite_eq_right hk]; simp
  items h := absurd (show (1 : Nat) = 0 from h) (by decide)

theorem segFixups : SegFixupsAt mem 0x11000#64 segment 0x11600#64 0x11800#64 table cp nch (fun _ ↦ 0x11508#64)
    (fx 0) where
  vecPtr := by w_at
  vecLen := by show WordAt mem _ 8 1; w_at
  fpLow := by show _ + 12 * 1 < _; decide
  fixup i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    exact ⟨by show WordAt mem 0x11600#64 4 0; w_at, by show WordAt mem 0x11604#64 4 0; w_at,
      by show WordAt mem 0x11608#64 1 0; w_at, by show WordAt mem 0x11609#64 1 0; w_at, by show 0 < 6; decide⟩
  table :=
    { ptr := by w_at
      mask := by show WordAt mem _ 8 1; w_at
      items := by show WordAt mem _ 8 1; w_at
      ctrlBytes := fun _ j hj ↦ by
        have hj' : j < 17 := hj
        rw [get_low (by bv_omega) (by bv_omega), show (0x11800#64 + BitVec.ofNat 64 j).toNat - 0x10000 = 0x1800 + j by bv_omega]
        congr 1
        show lowByte (0x1800 + j) = if j = 0 then 0 else 0xFF
        revert j
        decide
      emptyCtrl := fun h ↦ absurd (show (1 : Nat) = 0 from h) (by decide)
      key := fun j hj hf ↦ by
        by_cases h0 : j = 0
        · subst h0; show WordAt mem 0x117D0#64 4 0; w_at
        · exfalso
          revert hf
          show ¬ ((if j = 0 then (0 : UInt8) else 0xFF).toNat < 0x80)
          rw [ite_eq_right h0]; decide
      delta := fun j hj hf ↦ by
        by_cases h0 : j = 0
        · subst h0; show WordAt mem 0x117FC#64 4 3; w_at
        · exfalso
          revert hf
          show ¬ ((if j = 0 then (0 : UInt8) else 0xFF).toNat < 0x80)
          rw [ite_eq_right h0]; decide }
  rep := table_rep
  chunks t ht := by
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨word (by decide) (by decide) (by decide) (by decide), word (by decide) (by decide) (by decide) (by decide)⟩
  count i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    show CountAt mem 0x11400#64 1 ⟨0, 0, 0, 0⟩ 0x11508#64
    exact ⟨by decide, by unfold FieldOk; decide, 0x11500, 1, by show WordAt mem 0x11408#64 8 0x11500; w_at,
      by show WordAt mem 0x11410#64 8 1; w_at, by decide, by decide⟩
  cell i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rfl
  list := rfl

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
