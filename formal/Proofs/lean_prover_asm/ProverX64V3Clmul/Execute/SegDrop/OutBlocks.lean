module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import ProverX64V3Clmul.Shim.Drop.Run
public import ProverX64V3Clmul.DropGlue.Run.Spec

/-!
# `drop_glue::<(Run, Segment, Vec<Lanes>)>` (x86-64): the blocks' runs

Ingested as `Execute.ExecuteRunVec2`, 11 blocks. It pushes RBX and keeps the out in it.

- `b0`, `b1`: the streams' `Vec` at `0`; `b2`, `b3`: the counts' `Vec` at `24`;
- `b4`: the call of `drop_glue::<RowSet>` on the `RowSet` at `48`;
- `b5`, `b6`: the profile at `240`, `None` (`-1`) skipping the call;
- `b7`: the call of `drop_glue::<Segment>` on the segment at `288`;
- `b8`: the steps' `Vec` at `560`; `b9`: its buffer by a tail call of `free`; `b10`: the return.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteRunVec2

@[expose] public section

/-- The drop's frame: one push (RBX at `8`), no locals. -/
abbrev oF : Shim.Drop.Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- The callee-saved registers the drop does not push. -/
abbrev oRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- The entry: region 0 the frame, 1 the out, 2 `free`'s GOT slot. -/
def oE : SState := init [24, 584, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]

/-- After the push: the out at RBX. -/
def oT : SState :=
  (init [24, 584, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

end

set_option Elab.async false

sym_part u0 := exec b0 oE
sym_part u1 := exec b1 oT
sym_part u2 := exec b2 oT
sym_part u3 := exec b3 oT
sym_part u4 := exec b4 oT
sym_part u5 := exec b5 oT
sym_part u7 := exec b7 oT
sym_part u8 := exec b8 oT
sym_part u9 := exec b9 oT
sym_part u10 := exec b10 oT

public section

theorem oT_known : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, (oT.reg r).isSome = true := by decide

theorem u0_exit : u0.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_2 := by decide +kernel
theorem u0_find : ∀ x ∈ oF.saved, ∀ j < 8, findWrite 0 (x.2 + j) u0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem u0_written : ∀ w ∈ u0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ oF.P + 8 := by decide +kernel
theorem u0_regs : u0.out.reg .rsp = some (.ptr 0 8) ∧ u0.out.reg .rbx = some (.ptr 1 0) ∧
    ∀ r ∈ oRegs, u0.out.reg r = some (.reg r) := by decide +kernel

theorem u2_exit : u2.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_4 := by decide +kernel
theorem u5_exit : u5.exit = .cond ProverX64V3Clmul.DropGlue.Run.sle label_6 := by decide +kernel
theorem u8_exit : u8.exit = .cond (.cmp .eq .W64 (.load 1 560 8) (.lit 0)) label_7 := by decide +kernel
theorem u2_mem : u2.out.mem = [] := by decide +kernel
theorem u5_mem : u5.out.mem = [] := by decide +kernel
theorem u8_mem : u8.out.mem = [] := by decide +kernel
theorem u2_regs : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, u2.out.reg r = oT.reg r := by decide +kernel
theorem u5_regs : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, u5.out.reg r = oT.reg r := by decide +kernel
theorem u8_regs : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, u8.out.reg r = oT.reg r := by decide +kernel

theorem u1_exit : u1.exit = .call "free" := by decide +kernel
theorem u3_exit : u3.exit = .call "free" := by decide +kernel
theorem u4_exit : u4.exit = .call ProverX64V3Clmul.Execute.TraceRowSetRowSet.entryLabel := by decide +kernel
theorem u7_exit : u7.exit = .call ProverX64V3Clmul.Execute.SegmentsSegmentSegment.entryLabel := by
  decide +kernel
theorem u1_mem : u1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u3_mem : u3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u4_mem : u4.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u7_mem : u7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem u1_regs : u1.out.reg .rsp = some (.ptr 0 0) ∧ u1.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem u3_regs : u3.out.reg .rsp = some (.ptr 0 0) ∧ u3.out.reg .rdi = some (.load 1 32 8) := by
  decide +kernel
theorem u4_regs : u4.out.reg .rsp = some (.ptr 0 0) ∧ u4.out.reg .rdi = some (.ptr 1 48) := by
  decide +kernel
theorem u7_regs : u7.out.reg .rsp = some (.ptr 0 0) ∧ u7.out.reg .rdi = some (.ptr 1 288) := by
  decide +kernel
theorem u1_keeps : keeps oT u1.out = true := by decide +kernel
theorem u3_keeps : keeps oT u3.out = true := by decide +kernel
theorem u4_keeps : keeps oT u4.out = true := by decide +kernel
theorem u7_keeps : keeps oT u7.out = true := by decide +kernel

theorem u9_exit : u9.exit = .jump "free" := by decide +kernel
theorem u9_mem : u9.out.mem = [] := by decide +kernel
theorem u9_regs : u9.out.reg .rsp = some (.ptr 0 ((oF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ oF.saved, u9.out.reg x.1 = some (.load 0 x.2 8)) ∧
    (∀ r ∈ oRegs, u9.out.reg r = some (.reg r)) ∧ u9.out.reg .rdi = some (.load 1 568 8) := by
  decide +kernel

theorem u10_exit : u10.exit = .ret (.load 0 (oF.P + 8) 8) := by decide +kernel
theorem u10_mem : u10.out.mem = [] := by decide +kernel
theorem u10_regs : u10.out.reg .rsp = some (.ptr 0 ((oF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ oF.saved, u10.out.reg x.1 = some (.load 0 x.2 8)) ∧
    ∀ r ∈ oRegs, u10.out.reg r = some (.reg r) := by decide +kernel

theorem oentry_eq : entryOffset = b0Offset := by decide +kernel
theorem olabel_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem olabel_4_eq : label_4Offset = b4Offset := by decide +kernel
theorem olabel_6_eq : label_6Offset = b7Offset := by decide +kernel
theorem olabel_7_eq : label_7Offset = b10Offset := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegDrop
