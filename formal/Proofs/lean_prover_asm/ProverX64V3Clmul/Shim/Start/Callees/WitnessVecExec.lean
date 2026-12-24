module

public import ProverX64V3Clmul.Shim.Drop.Prog.Outer
public meta import ProverX64V3Clmul.Shim.Drop.Prog.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec4
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec4

/-!
# The witness's drop: its blocks, run by the symbolic executor (x86-64)

`drop_glue::<Vec<(String, Vec<Vec<F192>>)>>` (`Field.Gf264x3F192Vec4`, `.Lfunc_begin10`). Its frame
is the `Program` drop's (`Prog.pF`: six pushes, 24 bytes of locals): the buffer at `(%rsp)`, the
`Vec`'s address at `8(%rsp)`, its length at `16(%rsp)` (frame offsets `8`, `16`, `24`). Each element
is 48 bytes: the name `String` at `0`, the columns `Vec<Vec<F192>>` at `24`. The blocks:

- `b0`: the prologue, the locals written, the length tested; `b1`: the index R13 `0`, RBP `free`;
- `b3`: the index moved on, compared with the length (the end, `b17`); `b4`: element R13's address
  in R14 (`wAddr`), its name's capacity tested; `b5`: the name's buffer freed;
- `b6`: the columns' buffer in R15, their length in R12, tested; `b7`: the cursor RBX eight bytes
  into the first column; the inner loop (`b10`, `b11`, `b12`, `b9`, a `Loop` 24 bytes apart);
- `b14`: the columns' capacity tested; `b15`: their buffer freed; `b16`: on to `b3`;
- `b17`: the outer capacity tested; `b18`: the buffer freed by a tail call; `b19`: the return;
- `b2`, `b8`, `b13`: padding.

The states each block starts in, and the facts of each run, checked by the kernel.
-/

namespace ProverX64V3Clmul.Shim.Start.WitnessVecDrop

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Prog (pF nS gS bS withGot cz tz dz)
open ProverX64V3Clmul.Field.Gf264x3F192Vec4

@[expose] public section

/-- The entry: region 0 the frame, region 1 the `Vec`'s 24 bytes. -/
def eS : SState := init [88, 24] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]

/-- Element R13's address, `(%rsp) + 48 R13`, as `b4` computes it. -/
abbrev wAddr : Sym :=
  .bin .add .W64 (.load 0 8 8)
    (.bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 4))

/-- Element R13 (48 bytes), region 1, at `wAddr`. -/
def wS : SState := init [88, 48] [(.rsp, .ptr 0 8)] [] [] [(wAddr, 1, 0)]

/-- The element (48 bytes), region 1, at R14; RBP `free`. -/
def xS : SState := init [88, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbp, .label "free")]

/-- The end: region 1 the `Vec`, its address at `8(%rsp)`, region 2 `free`'s GOT slot. -/
def tS : SState :=
  withGot (init [88, 24, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0), (.label "free@GOTPCREL", 2, 0)]) 2

/-- The registers the outer loop keeps. -/
abbrev oRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

end

set_option Elab.async false

sym_part wq0 := exec b0 eS
sym_part wq1 := exec b1 gS
sym_part wq2 := exec b2 nS
sym_part wq3 := exec b3 nS
sym_part wq4 := exec b4 wS
sym_part wq5 := exec b5 xS
sym_part wq6 := exec b6 xS
sym_part wq7 := exec b7 nS
sym_part wq8 := exec b8 nS
sym_part wq9 := exec b9 nS
sym_part wq10 := exec b10 (curS 88 .rbx .rbp)
sym_part wq11 := exec b11 (curS 88 .rbx .rbp)
sym_part wq12 := exec b12 nS
sym_part wq13 := exec b13 nS
sym_part wq14 := exec b14 xS
sym_part wq15 := exec b15 bS
sym_part wq16 := exec b16 nS
sym_part wq17 := exec b17 tS
sym_part wq18 := exec b18 wq17.out
sym_part wq19 := exec b19 nS

public section

/-! ## The prologue -/

theorem wq0_exit : wq0.exit = .cond (tz 1 16) label_12 := by decide +kernel
theorem wq0_find : ∀ x ∈ pF.saved, ∀ j < 8, findWrite 0 (x.2 + j) wq0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem wq0_written : ∀ w ∈ wq0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ pF.P + 8 := by decide +kernel
theorem wq0_find8 : ∀ j < 8, findWrite 0 (8 + j) wq0.out.mem = some (.load 1 8 8, j) := by decide +kernel
theorem wq0_find16 : ∀ j < 8, findWrite 0 (16 + j) wq0.out.mem = some (.ptr 1 0, j) := by decide +kernel
theorem wq0_find24 : ∀ j < 8, findWrite 0 (24 + j) wq0.out.mem = some (.load 1 16 8, j) := by decide +kernel
theorem wq0_rsp : wq0.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem wq1_exit : wq1.exit = .jump label_2 := by decide +kernel
theorem wq1_mem : wq1.out.mem = [] := by decide +kernel
theorem wq1_regs : wq1.out.reg .rsp = some (.ptr 0 8) ∧ wq1.out.reg .r13 = some (.lit 0) ∧
    wq1.out.reg .rbp = some (.label "free") := by decide +kernel

/-! ## The outer loop -/

theorem wq3_exit : wq3.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 24 8))
    label_12 := by decide +kernel
theorem wq3_mem : wq3.out.mem = [] := by decide +kernel
theorem wq3_regs : wq3.out.reg .rsp = some (.ptr 0 8) ∧
    wq3.out.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    wq3.out.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem wq4_exit : wq4.exit = .cond (cz 1 0) label_4 := by decide +kernel
theorem wq4_mem : wq4.out.mem = [] := by decide +kernel
theorem wq4_regs : wq4.out.reg .rsp = some (.ptr 0 8) ∧ wq4.out.reg .r14 = some wAddr ∧
    ∀ r ∈ [Reg64.rbp, .r13], wq4.out.reg r = some (.reg r) := by decide +kernel

theorem wq5_exit : wq5.exit = .call "free" := by decide +kernel
theorem wq5_mem : wq5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem wq5_regs : wq5.out.reg .rsp = some (.ptr 0 0) ∧ wq5.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem wq5_keeps : keeps xS wq5.out = true := by decide +kernel

theorem wq6_exit : wq6.exit = .cond (tz 1 40) label_9 := by decide +kernel
theorem wq6_mem : wq6.out.mem = [] := by decide +kernel
theorem wq6_regs : wq6.out.reg .rsp = some (.ptr 0 8) ∧ wq6.out.reg .r15 = some (.load 1 32 8) ∧
    wq6.out.reg .r12 = some (.load 1 40 8) ∧ wq6.out.reg .rbp = some (.label "free") ∧
    wq6.out.reg .r13 = some (.reg .r13) ∧ wq6.out.reg .r14 = some (.ptr 1 0) := by decide +kernel

theorem wq7_exit : wq7.exit = .jump label_6 := by decide +kernel
theorem wq7_mem : wq7.out.mem = [] := by decide +kernel
theorem wq7_regs : wq7.out.reg .rsp = some (.ptr 0 8) ∧
    wq7.out.reg .rbx = some (.bin .add .W64 (.reg .r15) (.lit 8)) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wq7.out.reg r = some (.reg r) := by decide +kernel

/-! ## The inner loop -/

theorem wq9_exit : wq9.exit = .cond (dz .r12) label_9 := by decide +kernel
theorem wq9_mem : wq9.out.mem = [] := by decide +kernel
theorem wq9_regs : wq9.out.reg .rbx = some (.bin .add .W64 (.lit 24) (.reg .rbx)) ∧
    wq9.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) := by decide +kernel
theorem wq9_keep : ∀ r ∈ [Reg64.rsp, .rbp, .r13, .r14, .r15, .rbp], wq9.out.reg r = nS.reg r ∧
    (nS.reg r).isSome = true := by decide +kernel

theorem wq10_exit : wq10.exit = .cond capZ label_8 := by decide +kernel
theorem wq10_mem : wq10.out.mem = [] := by decide +kernel
theorem wq10_keep : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .rbp, .r13, .r14, .r15, .rbp],
    wq10.out.reg r = (curS 88 .rbx .rbp).reg r ∧ ((curS 88 .rbx .rbp).reg r).isSome = true := by
  decide +kernel

theorem wq11_exit : wq11.exit = .call "free" := by decide +kernel
theorem wq11_mem : wq11.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem wq11_regs : wq11.out.reg .rsp = some (.ptr 0 0) ∧ wq11.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem wq11_keeps : keeps (curS 88 .rbx .rbp) wq11.out = true := by decide +kernel

theorem wq12_exit : wq12.exit = .jump label_8 := by decide +kernel
theorem wq12_mem : wq12.out.mem = [] := by decide +kernel
theorem wq12_keep : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .rbp, .r13, .r14, .r15, .rbp],
    wq12.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by decide +kernel

/-! ## The columns' buffer -/

theorem wq14_exit : wq14.exit = .cond (cz 1 24) label_11 := by decide +kernel
theorem wq14_mem : wq14.out.mem = [] := by decide +kernel
theorem wq14_regs : wq14.out.reg .rsp = some (.ptr 0 8) ∧ wq14.out.reg .rbp = some (.label "free") ∧
    ∀ r ∈ [Reg64.r13, .r15], wq14.out.reg r = some (.reg r) := by decide +kernel

theorem wq15_exit : wq15.exit = .call "free" := by decide +kernel
theorem wq15_mem : wq15.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem wq15_regs : wq15.out.reg .rsp = some (.ptr 0 0) ∧ wq15.out.reg .rdi = some (.reg .r15) := by
  decide +kernel
theorem wq15_keeps : keeps bS wq15.out = true := by decide +kernel

theorem wq16_exit : wq16.exit = .jump label_11 := by decide +kernel
theorem wq16_mem : wq16.out.mem = [] := by decide +kernel
theorem wq16_regs : ∀ r ∈ oRegs, wq16.out.reg r = nS.reg r := by decide +kernel

/-! ## The end -/

theorem wq17_exit : wq17.exit = .cond (cz 1 0) label_13 := by decide +kernel
theorem wq17_mem : wq17.out.mem = [] := by decide +kernel
theorem wq17_rsp : wq17.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem wq18_exit : wq18.exit = .jump "free" := by decide +kernel
theorem wq18_mem : wq18.out.mem = [] := by decide +kernel
theorem wq18_regs : wq18.out.reg .rsp = some (.ptr 0 ((pF.P + 8 + 0 : Nat) : Int)) ∧
    wq18.out.reg .rdi = some (.load 0 8 8) ∧ ∀ x ∈ pF.saved, wq18.out.reg x.1 = some (.load 0 x.2 8) := by
  decide +kernel

theorem wq19_exit : wq19.exit = .ret (.load 0 (pF.P + 8) 8) := by decide +kernel
theorem wq19_mem : wq19.out.mem = [] := by decide +kernel
theorem wq19_regs : wq19.out.reg .rsp = some (.ptr 0 ((pF.P + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ pF.saved, wq19.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

/-! ## The labels' blocks -/

theorem w_entry_eq : entryOffset = b0Offset := by decide +kernel
theorem w_label_2_eq : label_2Offset = b4Offset := by decide +kernel
theorem w_label_4_eq : label_4Offset = b6Offset := by decide +kernel
theorem w_label_6_eq : label_6Offset = b10Offset := by decide +kernel
theorem w_label_8_eq : label_8Offset = b9Offset := by decide +kernel
theorem w_label_9_eq : label_9Offset = b14Offset := by decide +kernel
theorem w_label_11_eq : label_11Offset = b3Offset := by decide +kernel
theorem w_label_12_eq : label_12Offset = b17Offset := by decide +kernel
theorem w_label_13_eq : label_13Offset = b19Offset := by decide +kernel

end

end ProverX64V3Clmul.Shim.Start.WitnessVecDrop
