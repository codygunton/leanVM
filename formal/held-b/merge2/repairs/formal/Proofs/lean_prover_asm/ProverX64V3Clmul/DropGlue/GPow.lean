module

public import ProverX64V3Clmul.DropGlue.OutLay
public import ProverAsm.Heavy

/-!
# `drop_glue::<GPow>` (x86-64)

`core::ptr::drop_glue::<cpu::hints::GPow>`, ingested as `Execute.HintsGPowGPow`: it pushes RBX, keeps
the value in it, and frees the buffers of its five `Vec`s, at `0`, `24`, `48`, `80` and `104`
(`cmpq $0, o(%rbx)`, `movq o + 8(%rbx), %rdi`), the last by a tail call. It reads 120 bytes.
-/

namespace ProverX64V3Clmul.DropGlue.GPow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.DropGlue.Obj
open ProverX64V3Clmul.DropGlue.RowSet (cz cz_eval wordOf_lt8)
open ProverX64V3Clmul.Execute.HintsGPowGPow (entryLabel label_2 label_4 label_6 label_8 label_9)

@[expose] public section

/-- A drop's frame of one push (RBX at `8`), no locals. -/
abbrev bF : Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- The function's code. -/
abbrev gCode : List Directive := ProverX64V3Clmul.Execute.HintsGPowGPow.code

/-- **What each block of the drop does.** -/
abbrev Chk : Prop :=
  gCode.length = 31 ∧ gCode[0]? = some (.label entryLabel) ∧ gCode[7]? = some (.label label_2) ∧
  gCode[12]? = some (.label label_4) ∧ gCode[17]? = some (.label label_6) ∧
  gCode[22]? = some (.label label_8) ∧ gCode[28]? = some (.label label_9) ∧
  Enter gCode bF 120 5 (cz 0) label_2 ∧ Call gCode bF 120 5 2 "free" (.load 1 8 8) ∧
  Test gCode bF 120 7 3 (cz 24) label_4 ∧ Call gCode bF 120 10 2 "free" (.load 1 32 8) ∧
  Test gCode bF 120 12 3 (cz 48) label_6 ∧ Call gCode bF 120 15 2 "free" (.load 1 56 8) ∧
  Test gCode bF 120 17 3 (cz 80) label_8 ∧ Call gCode bF 120 20 2 "free" (.load 1 88 8) ∧
  Test gCode bF 120 22 3 (cz 104) label_9 ∧ FreeTail gCode bF 120 25 3 (.load 1 112 8) ∧
  Ret gCode bF 120 28 3

end

public section

theorem chk : Chk := by and_intros <;> decide +kernel

theorem bF_ok : bF.Ok := ⟨by decide, by decide⟩

/-- **`drop_glue::<GPow>` meets its contract**, placed at `k`, using `free`'s contract with `Sf ≤ S - 16`
bytes of stack. -/
theorem gpowDropH_spec [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} (hp : Placed gCode k) (_hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : GPowDropSpecH rt S := by
  refine (glueE (seqCfg_acc rt) rfl (freeFn_seq hfree) (F := bF) bF_ok (by show 8 + 8 ≤ S; omega) fun σ bl m0 _ V G hA _ _ ↦ ?_).seq
  obtain ⟨hl, l0, l7, l12, l17, l22, l28, h0, h5, h7, h10, h12, h15, h17, h20, h22, h25, h28⟩ := chk
  refine enter hp V G (by show Sf ≤ S - (8 + 8); omega) (by decide) hA l0 h0 (by omega) (by decide)
    fun s1 C I1 _ p1 ↦ ?_
  obtain ⟨e1, e2, e3, e4, e5⟩ := pfx5 (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0))
    (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24)) (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48))
    (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 80)) (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 104))
  rw [cz_eval (eload V (by decide)) (wordOf_lt8 _ _)] at p1
  refine C.vecTail I1 (o := 0) h5 rfl rfl (by omega) (by decide) l7 (by decide) e1
    (by simpa only [fieldOf_off, decide_eq_true_eq] using p1) fun s2 I2 p2 ↦ ?_
  refine C.vec I2 (o := 24) h7 h10 rfl rfl (by decide) rfl (by omega) (by decide) l12 (by decide) e2 p2
    fun s3 I3 p3 ↦ ?_
  refine C.vec I3 (o := 48) h12 h15 rfl rfl (by decide) rfl (by omega) (by decide) l17 (by decide) e3 p3
    fun s4 I4 p4 ↦ ?_
  refine C.vec I4 (o := 80) h17 h20 rfl rfl (by decide) rfl (by omega) (by decide) l22 (by decide) e4 p4
    fun s5 I5 p5 ↦ ?_
  exact C.vecEnd I5 (o := 104) h22 h25 h28 rfl rfl (by decide) (by omega) (by decide) l28 (by omega) (by decide)
    (by decide) e5 p5

end

#guard_axioms gpowDropH_spec

end ProverX64V3Clmul.DropGlue.GPow
