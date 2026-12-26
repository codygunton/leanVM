module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentClosure17
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.States
import ProverAsm.Heavy

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the walks

Each cut's walk has the leaves `States` expects, decided in the kernel by running it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.Links (Exp chk)

public section

/-- A walk of the closure from cut `i` in state `S` has the leaves `es`. -/
@[expose] def Walk (i : Nat) (S : SState) (es : List Exp) : Prop :=
  chk (run SegmentClosure17.code (jumpTable SegmentClosure17.code) rkCuts i S) es = true

set_option Elab.async false

theorem ent_walk : Walk 0 entS entE := by unfold Walk; decide +kernel
theorem cov_walk : Walk 17 covS covE := by unfold Walk; decide +kernel
theorem slot_walk : Walk 37 slotS slotE := by unfold Walk; decide +kernel
theorem ovc_walk : Walk 40 (bodyS [] []) ovcE := by unfold Walk; decide +kernel
theorem ovr_walk : Walk 45 (bodyS [] []) ovrE := by unfold Walk; decide +kernel
theorem cell_walk : Walk 53 (atS [2] 32 .rax) cellE := by unfold Walk; decide +kernel
theorem own_walk : Walk 70 (bodyS [] []) ownE := by unfold Walk; decide +kernel
theorem page_walk : Walk 75 pageS pageE := by unfold Walk; decide +kernel
theorem cnt_walk : Walk 78 cntS cntE := by unfold Walk; decide +kernel
theorem ov2_walk : Walk 97 (bodyS [] []) ov2E := by unfold Walk; decide +kernel
theorem bmp_walk : Walk 104 (atS [] 32 .rax) bmpE := by unfold Walk; decide +kernel
theorem grw_walk : Walk 140 (bodyS [] []) grwE := by unfold Walk; decide +kernel
theorem gret_walk : Walk 143 (bodyS [] []) gretE := by unfold Walk; decide +kernel
theorem psh_walk : Walk 112 pshS pshE := by unfold Walk; decide +kernel
theorem err_walk : Walk 90 (atS [] 72 .rbx) (retE errW) := by unfold Walk; decide +kernel
theorem okr_walk : Walk 126 (atS [] 72 .rbx) (retE okW) := by unfold Walk; decide +kernel
theorem fail_walk : Walk 145 (bodyS [] []) failE := by unfold Walk; decide +kernel

#guard_axioms cov_walk
#guard_axioms cnt_walk

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
