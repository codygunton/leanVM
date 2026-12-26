module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessRows.RowBytes
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: the fixup's word

`fix_get`: the fixup leaves `7` at the row's count.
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

/-- One fixup is one read-modify-write. -/
theorem segFix_one {fx : Nat → List (BitVec 64 × Nat)} {k : Nat} {a : BitVec 64} {δ : Nat} (d : DataMem)
    (h : fx k = [(a, δ)]) : segFix fx k d = rmw32 a δ d := by
  unfold segFix
  rw [h, List.foldl_cons, List.foldl_nil]

/-- A read-modify-write's bytes from the word's value. -/
theorem rmw_get {d : DataMem} {a q : BitVec 64} {v δ w : Nat} (h : WordAt d a 4 v) (hw : v + δ = w)
    (hq : InRange a 4 q) : (rmw32 a δ d).get? q = some (u32Byte w (q - a).toNat) := by
  rw [get?_rmw32, ite_eq_left hq, h.2, hw]

theorem fix_get {q : BitVec 64} (hq : InRange 0x11508#64 4 q) :
    (segFix fx 0 mem).get? q = some (u32Byte 7 (q - 0x11508#64).toNat) :=
  (congrArg (fun d : DataMem ↦ d.get? q) (segFix_one mem rfl)).trans (rmw_get count_at rfl hq)

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
