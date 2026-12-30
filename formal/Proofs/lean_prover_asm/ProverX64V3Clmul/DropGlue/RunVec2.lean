module

public import ProverX64V3Clmul.DropGlue.Segment
public import ProverX64V3Clmul.DropGlue.GPow
public import ProverAsm.Heavy

/-!
# `drop_glue::<(Run, Segment, Vec<[u64; 25]>)>` (x86-64)

A segment worker's output (584 bytes), ingested as `Execute.ExecuteRunVec2`. The drop pushes RBX and
keeps the value in it (`GPow.bF`). It drops the `Run` in line (the `Vec`s at `0` and `24`, the `RowSet`
at `48` by its drop, the `Option<Vec>` at `240`), the `Segment` at `288` by its drop, and the `Vec` at
`560` by a tail call of `free`.

- `runVec2DropE_spec`: the contract in a run `ρ`, from the two callees' contracts; `runVec2DropE_placed`: with the
  three drops placed; `runVec2DropH_placed`: the program's own run.
-/

namespace ProverX64V3Clmul.DropGlue.RunVec2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverX64V3Clmul.DropGlue.Obj
open ProverX64V3Clmul.DropGlue.GPow (bF bF_ok)
open ProverX64V3Clmul.DropGlue.RowSet (cz cz_eval wordOf_lt8)
open ProverX64V3Clmul.Execute.ExecuteRunVec2 (entryLabel label_2 label_4 label_6 label_7)

@[expose] public section

/-- The function's code. -/
abbrev oCode : List Directive := ProverX64V3Clmul.Execute.ExecuteRunVec2.code

/-- **What each block of the drop does.** -/
abbrev Chk : Prop :=
  oCode.length = 30 ∧ oCode[0]? = some (.label entryLabel) ∧ oCode[7]? = some (.label label_2) ∧
  oCode[12]? = some (.label label_4) ∧ oCode[19]? = some (.label label_6) ∧ oCode[27]? = some (.label label_7) ∧
  Enter oCode bF 584 5 (cz 0) label_2 ∧ Call oCode bF 584 5 2 "free" (.load 1 8 8) ∧
  Test oCode bF 584 7 3 (cz 24) label_4 ∧ Call oCode bF 584 10 2 "free" (.load 1 32 8) ∧
  Call oCode bF 584 12 3 ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel (.ptr 1 48) ∧
  Test oCode bF 584 15 2 (sle 240) label_6 ∧ Call oCode bF 584 17 2 "free" (.load 1 248 8) ∧
  Call oCode bF 584 19 3 ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel (.ptr 1 288) ∧
  Test oCode bF 584 22 2 (cz 560) label_7 ∧ FreeTail oCode bF 584 24 3 (.load 1 568 8) ∧
  Ret oCode bF 584 27 3

end

public section

theorem chk : Chk := by and_intros <;> decide +kernel

/-! ## The contract -/

variable [Host] {ρ : RunCfg} {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`drop_glue::<(Run, Segment, Vec<[u64; 25]>)>` meets its contract**, placed at `k`, using `free`'s
contract with `Sf ≤ S - 16` bytes of stack and the `RowSet`'s and the segment's drops' with `Sc + 8`,
`Sc + 24 ≤ S`. -/
theorem runVec2DropE_spec (hp : Placed oCode k) (hρ : ρ.Acc) (hrt : rt = ρ.rt) (hfree : ∀ σ n, FreeFn ρ rt Sf σ n) (hSf : Sf + 16 ≤ S) {Sc : Nat}
    (hrs : GlueSpecE ρ ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel 184 RowSetOk rowSetFree rowSetReads rt (Sc + 8))
    (hsg : GlueSpecE ρ ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel 208 SegOk segFree segReads rt (Sc + 8)) (hSc : Sc + 24 ≤ S) :
    GlueSpecE ρ entryLabel 584 RunVec2Ok runVec2Free runVec2Reads rt S := by
  refine glueE hρ hrt hfree (F := bF) bF_ok (by show 8 + 8 ≤ S; omega) fun σ bl m0 hok V G hA hpos hreads ↦ ?_
  obtain ⟨hl, l0, l7, l12, l19, l27, h0, h5, h7, h10, h12, h15, h17, h19, h22, h24, h27⟩ := chk
  have hS' : Sc + 8 ≤ S - (bF.P + 8) := by show Sc + 8 ≤ S - (8 + 8); omega
  refine enter hp V G (by show Sf ≤ S - (8 + 8); omega) (by decide) hA l0 h0 (by omega) (by decide)
    fun s1 C I1 _ p1 ↦ ?_
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pfx6 (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0))
    (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 24)) (rowSetFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 48))
    (optVecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 240)) (segFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 288))
    (vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 560))
  rw [cz_eval (eload V (by decide)) (wordOf_lt8 _ _)] at p1
  refine C.vecTail I1 (o := 0) h5 rfl rfl (by omega) (by decide) l7 (by decide) e1
    (by simpa only [fieldOf_off, decide_eq_true_eq] using p1) fun s2 I2 p2 ↦ ?_
  refine C.vec I2 (o := 24) h7 h10 rfl rfl (by decide) rfl (by omega) (by decide) l12 (by decide) e2 p2
    fun s3 I3 p3 ↦ ?_
  refine C.glue I3 rowSetLay hrs hS' (o := 48) h12 rfl (by omega) (by decide) (by decide) (by decide) hpos hok.1
    (fun r hr ↦ hreads r (List.mem_append_left _ hr)) e3 p3 fun s4 I4 p4 ↦ ?_
  refine C.optVec I4 (o := 240) h15 h17 rfl rfl (by decide) rfl (by omega) (by decide) l19 (by decide) e4 p4
    fun s5 I5 p5 ↦ ?_
  refine C.glue I5 Seg.segLay hsg hS' (o := 288) h19 rfl (by omega) (by decide) (by decide) (by decide) hpos hok.2
    (fun r hr ↦ hreads r (List.mem_append_right _ hr)) e5 p5 fun s6 I6 p6 ↦ ?_
  exact C.vecEnd I6 (o := 560) h22 h24 h27 rfl rfl (by decide) (by omega) (by decide) l27 (by omega) (by decide)
    (by decide) e6 p6

/-- **The output's drop with its two callees placed**, using `free`'s contract with `Sf ≤ S - 80` bytes of
stack. -/
theorem runVec2DropE_placed (hp : Placed oCode k) {kr ks : Nat} (hr : Placed RowSet.rsCode kr) (hs : Placed Seg.sCode ks) (hρ : ρ.Acc)
    (hrt : rt = ρ.rt) (hfree : ∀ σ n, FreeFn ρ rt Sf σ n) (hS : Sf + 80 ≤ S) : GlueSpecE ρ entryLabel 584 RunVec2Ok runVec2Free runVec2Reads rt S :=
  runVec2DropE_spec hp hρ hrt hfree (by omega) (Sc := S - 24) (RowSet.rowSetDropE_spec hr hρ hrt hfree (by omega))
    (Seg.segDropE_spec hs hρ hrt hfree (by omega)) (by omega)

/-- **The same for the program's own run.** -/
theorem runVec2DropH_placed (hp : Placed oCode k) {kr ks : Nat} (hr : Placed RowSet.rsCode kr)
    (hs : Placed Seg.sCode ks) (_hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S) :
    RunVec2DropSpecH rt S :=
  (runVec2DropE_placed hp hr hs (seqCfg_acc rt) rfl (freeFn_seq hfree) hS).seq

end

#guard_axioms runVec2DropE_placed
#guard_axioms runVec2DropH_placed

end ProverX64V3Clmul.DropGlue.RunVec2
