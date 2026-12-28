module

public import ProverX64V3Clmul.Shim.Drop.Hints.Exec
public meta import ProverX64V3Clmul.Shim.Drop.Hints.Exec
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaCompiledProgramCompiledProgram
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaCompiledProgramCompiledProgram

/-!
# The `CompiledProgram` drop: its blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<isa::CompiledProgram>`, ingested as
`ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram`, with the hint map's drop inlined. Its frame
is the hint map's drop's (`Hints.hF`): six pushes and 40 bytes of locals: the program's address at RSP
(frame offset `8`), a bucket's `Vec`'s buffer at `16`, the mask at `24`, the bucket's end at `32`, the
full buckets left at `40`. The blocks (`b5`, `b19`, `b27` are padding after a jump):

- `b0`, `b1`: the prologue, `prog`'s buffer freed if its capacity is not zero, the program in R13;
- `b2`, `b3`: the hint map's mask and items; an empty singleton goes on to `b25`, no item to the
  table's block (`b23`);
- `b4`: group `0`'s mask of full buckets in R15, the jump table's address in RBX;
- `b7` (`b8`, `b9`): a full bucket left in the group (`b10`), else the next groups;
- `b10`, `b11`: the lowest full bucket's end, its `Vec`, the first `RHint`;
- `b16`: the jump on the `RHint`'s tag through `.LJTI191_0`, to `b12` (`Print`), `b17` (`AllocArm`,
  `WitnessStack`, `WitnessHeap`) or `b15` (the next `RHint`); `b13` frees the `String` or `Vec`;
- `b20` to `b22`: the `Vec`'s buffer; `b6`: the bucket's bit cleared, the next (`b7`) or the end;
- `b23`, `b24`: the table's block freed;
- `b25`, `b32`, `b34`, `b36`: `fn_ranges` and `src_lines` own no block (`Repr.CompiledAt`: capacities and
  length zero), so their loop (`b26` to `b31`) and frees (`b33`, `b35`) do not run; the return.

The states each block starts in, and the facts of each run, checked by the kernel.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram
open ProverX64V3Clmul.Shim.Drop.Hints (hF nS g7S bkS kS fS grpMsk)

@[expose] public section

/-- The entry: region 0 the frame, region 1 the program's 128 bytes. -/
def eS : SState := init [104, 128] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]

/-- The program at R13. -/
def pS : SState := init [104, 128] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

/-- The program at R13, region 2 `free`'s GOT slot. -/
def pgS : SState :=
  (init [104, 128, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- Group `0`: region 1 the program, its address at RSP, region 2 the first 16 control bytes, aligned. -/
def gS0 : SState :=
  init [104, 128, 16] [(.rsp, .ptr 0 8)] [] [alignFact 2 16] [(.load 0 8 8, 1, 0), (.load 1 72 8, 2, 0)]

/-- An `RHint`: region 1 its 40 bytes, R14 sixteen bytes into it, region 2 the jump table, at RBX,
the tag below 16; region 3 `free`'s GOT slot. -/
def rhS : SState :=
  (init [104, 40, 64, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 16), (.rbx, .ptr 2 0)] [(".LJTI191_0", 2)]
    [(.load 1 0 4, 16)] [(.label "free@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8 (.label "free")

/-- The table's end: region 1 the program, its address at RSP, region 2 `free`'s GOT slot. -/
def tS : SState :=
  (init [104, 128, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0), (.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The test of the program's word at `o` against zero, by `cmpq $0`. -/
abbrev cz (o : Nat) : SBool := .cmp .eq .W64 (.load 1 o 8) (.lit 0)

/-- The test of the program's word at `o` against zero, by `testq x, x`. -/
abbrev tz (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 o 8) (.load 1 o 8)) (.lit 0)

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 pgS
sym_part q2 := exec b2 pS
sym_part q3 := exec b3 pS
sym_part q4 := exec b4 gS0
sym_part q6 := exec b6 nS
sym_part q7 := exec b7 nS
sym_part q8 := exec b8 nS
sym_part q9 := exec b9 g7S
sym_part q10a := exec (b10.take 5) nS
sym_part q10b := exec (b10.drop 5) bkS
sym_part q11 := exec b11 nS
sym_part q12 := exec b12 rhS
sym_part q13a := exec b13 q12.out
sym_part q14 := exec b14 nS
sym_part q15 := exec b15 nS
sym_part q16 := exec b16.dropLast rhS
sym_part q17 := exec b17 rhS
sym_part q13b := exec b13 q17.out
sym_part q18 := exec b18 nS
sym_part q20 := exec b20 kS
sym_part q21 := exec b21 fS
sym_part q22 := exec b22 nS
sym_part q23 := exec b23 tS
sym_part q24 := exec b24 q23.out
sym_part q25 := exec b25 pS
sym_part q32 := exec b32 pS
sym_part q34 := exec b34 pS
sym_part q36 := exec b36 nS

public section

/-! ## The prologue, `prog`'s buffer -/

theorem q0_exit : q0.exit = .cond (cz 0) label_2 := by decide +kernel
theorem q0_find : ∀ x ∈ hF.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ hF.P + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .r13 = some (.ptr 1 0) := by decide +kernel

theorem q1_exit : q1.exit = .call "free" := by decide +kernel
theorem q1_mem : q1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 0) ∧ q1.out.reg .rdi = some (.load 1 8 8) := by decide +kernel
theorem q1_keeps : keeps pgS q1.out = true := by decide +kernel

/-! ## The hint map -/

theorem q2_exit : q2.exit = .cond (tz 80) label_19 := by decide +kernel
theorem q2_mem : q2.out.mem = [] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 8) ∧ q2.out.reg .r13 = some (.ptr 1 0) ∧
    q2.out.reg .rax = some (.load 1 80 8) := by decide +kernel

theorem q3_exit : q3.exit = .cond (tz 96) label_17 := by decide +kernel
theorem q3_written : ∀ w ∈ q3.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 8 + hF.L := by decide +kernel
theorem q3_find8 : ∀ j < 8, findWrite 0 (8 + j) q3.out.mem = some (.ptr 1 0, j) := by decide +kernel
theorem q3_find24 : ∀ j < 8, findWrite 0 (24 + j) q3.out.mem = some (.reg .rax, j) := by decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 8) ∧ q3.out.reg .rcx = some (.load 1 96 8) := by
  decide +kernel

theorem q4_exit : q4.exit = .jump label_5 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 8) ∧ q4.out.reg .r13 = some (.load 1 72 8) ∧
    q4.out.reg .rbp = some (.bin .add .W64 (.load 1 72 8) (.lit 16)) ∧
    q4.out.reg .rbx = some (.label ".LJTI191_0") ∧ q4.out.reg .rcx = some (.reg .rcx) ∧
    q4.out.reg .r15 = some (.un .not .W32 (grpMsk 2)) := by decide +kernel

/-! ## The scan of the groups -/

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.load 0 40 8) (.lit 1)) (.lit 0)) label_17 := by
  decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 8) ∧
    q6.out.reg .r15 = some (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 18446744073709551615)))
      (.reg .r15)) ∧
    q6.out.reg .rcx = some (.bin .sub .W64 (.load 0 40 8) (.lit 1)) ∧
    ∀ r ∈ [Reg64.r13, .rbx, .rbp], q6.out.reg r = some (.reg r) := by decide +kernel

theorem q7_exit : q7.exit = .cond (.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r15) (.reg .r15)) (.lit 0)))
    label_7 := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 40, 8, .reg .rcx⟩] := by decide +kernel
theorem q7_regs : ∀ r ∈ [Reg64.rsp, .rbx, .rcx, .r13, .r15, .rbp], q7.out.reg r = nS.reg r := by
  decide +kernel

theorem q8_exit : q8.exit = .fall := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q8.out.reg r = nS.reg r := by
  decide +kernel

theorem q9_exit : q9.exit = .cond (.cmp .eq .W16 (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615)) (.lit 0))
    label_6 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 8) ∧ q9.out.reg .rbp = some (.ptr 1 16) ∧
    q9.out.reg .r13 = some (.bin .add .W64 (.lit 18446744073709551104) (.reg .r13)) ∧
    q9.out.reg .r15 = some (.bin .merge .W16 (grpMsk 1) (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615))) ∧
    q9.out.reg .rbx = some (.reg .rbx) := by decide +kernel

/-! ## A full bucket -/

theorem q10a_exit : q10a.exit = .fall := by decide +kernel
theorem q10a_mem : q10a.out.mem = [] := by decide +kernel
theorem q10a_regs : q10a.out.reg .rsp = some (.ptr 0 8) ∧
    q10a.out.reg .rcx = some (.bin .sub .W64 (.reg .r13) (.bin .shl .W32 (.un .ctz .W32 (.reg .r15)) (.lit 5))) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q10a.out.reg r = some (.reg r) := by decide +kernel

theorem q10b_exit : q10b.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 24 8) (.load 1 24 8)) (.lit 0))
    label_14 := by decide +kernel
theorem q10b_mem : q10b.out.mem = [⟨0, 32, 8, .ptr 1 32⟩, ⟨0, 16, 8, .load 1 16 8⟩] := by decide +kernel
theorem q10b_regs : q10b.out.reg .rsp = some (.ptr 0 8) ∧ q10b.out.reg .r12 = some (.load 1 24 8) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q10b.out.reg r = some (.reg r) := by decide +kernel

theorem q11_exit : q11.exit = .jump label_9 := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : q11.out.reg .rsp = some (.ptr 0 8) ∧
    q11.out.reg .r14 = some (.bin .add .W64 (.load 0 16 8) (.lit 16)) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15, .rbp], q11.out.reg r = some (.reg r) := by decide +kernel

/-! ## An `RHint` -/

theorem q12_exit : q12.exit = .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 0)) label_13 := by decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q13a_exit : q13a.exit = .call "free" := by decide +kernel
theorem q13a_mem : q13a.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q13a_regs : q13a.out.reg .rsp = some (.ptr 0 0) ∧ q13a.out.reg .rdi = some (.load 1 16 8) := by
  decide +kernel
theorem q13a_keeps : keeps q12.out q13a.out = true := by decide +kernel

theorem q14_exit : q14.exit = .fall := by decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel

theorem q15_exit : q15.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0)) label_14 := by
  decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q15_regs : q15.out.reg .rsp = some (.ptr 0 8) ∧
    q15.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) ∧
    q15.out.reg .r14 = some (.bin .add .W64 (.lit 40) (.reg .r14)) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r15, .rbp], q15.out.reg r = some (.reg r) := by decide +kernel

/-- The jump's target: the table's address plus its entry at the tag. -/
abbrev jtTarget : Sym := .bin .add .W64 (.ptr 2 0) (.un (.sext .W32) .W64 (.loadx 2 0 (.bin .mul .W64 (.load 1 0 4) (.lit 4)) 4))

theorem q16_exit : q16.exit = .fall := by decide +kernel
theorem q16_mem : q16.out.mem = [] := by decide +kernel
theorem q16_regs : q16.out.reg .rax = some jtTarget ∧ q16.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], q16.out.reg r = rhS.reg r := by decide +kernel
theorem q16_jmp : stepJmpVal ⸨dir| jmp *%rax⸩ q16.out = some jtTarget := by decide +kernel
theorem b16_ne : b16.dropLast ≠ [] := by decide +kernel
theorem b16_last : b16.drop b16.dropLast.length = [⸨dir| jmp *%rax⸩] := by decide +kernel

theorem q17_exit : q17.exit = .cond (.not (.cmp .eq .W64 (.load 1 16 8) (.lit 0))) label_12 := by decide +kernel
theorem q17_mem : q17.out.mem = [] := by decide +kernel
theorem q13b_exit : q13b.exit = .call "free" := by decide +kernel
theorem q13b_mem : q13b.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q13b_regs : q13b.out.reg .rsp = some (.ptr 0 0) ∧ q13b.out.reg .rdi = some (.load 1 24 8) := by
  decide +kernel
theorem q13b_keeps : keeps q17.out q13b.out = true := by decide +kernel
theorem q12_17_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
    q12.out.reg r = rhS.reg r ∧ q17.out.reg r = rhS.reg r := by decide +kernel

theorem q18_exit : q18.exit = .jump label_13 := by decide +kernel
theorem q18_mem : q18.out.mem = [] := by decide +kernel
theorem q14_18_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp],
    q14.out.reg r = nS.reg r ∧ q18.out.reg r = nS.reg r := by decide +kernel

/-! ## A bucket's `Vec`'s buffer -/

theorem q20_exit : q20.exit = .cond (.cmp .eq .W64 (.load 1 8 8) (.lit 0)) label_16 := by decide +kernel
theorem q20_mem : q20.out.mem = [] := by decide +kernel
theorem q20_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q20.out.reg r = kS.reg r := by decide +kernel

theorem q21_exit : q21.exit = .call "free" := by decide +kernel
theorem q21_mem : q21.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q21_regs : q21.out.reg .rsp = some (.ptr 0 0) ∧ q21.out.reg .rdi = some (.load 0 16 8) := by
  decide +kernel
theorem q21_keeps : keeps fS q21.out = true := by decide +kernel

theorem q22_exit : q22.exit = .jump label_16 := by decide +kernel
theorem q22_mem : q22.out.mem = [] := by decide +kernel
theorem q22_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r13, .r15, .rbp], q22.out.reg r = nS.reg r := by decide +kernel

/-! ## The table's block -/

theorem q23_exit : q23.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 24 8) (.lit 5))
    (.load 0 24 8)) (.lit 18446744073709551567)) label_19 := by decide +kernel
theorem q23_mem : q23.out.mem = [] := by decide +kernel
theorem q23_regs : q23.out.reg .rsp = some (.ptr 0 8) ∧ q23.out.reg .r13 = some (.load 0 8 8) := by
  decide +kernel
theorem q24_exit : q24.exit = .call "free" := by decide +kernel
theorem q24_mem : q24.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q24_regs : q24.out.reg .rsp = some (.ptr 0 0) ∧
    q24.out.reg .rdi = some (.bin .add .W64 (.lit 18446744073709551584)
      (.bin .sub .W64 (.load 1 72 8) (.bin .shl .W64 (.load 0 24 8) (.lit 5)))) := by decide +kernel
theorem q24_keeps : keeps q23.out q24.out = true := by decide +kernel

/-! ## The end: `fn_ranges` and `src_lines` own no block -/

theorem q25_exit : q25.exit = .cond (tz 40) label_24 := by decide +kernel
theorem q32_exit : q32.exit = .cond (cz 24) label_26 := by decide +kernel
theorem q34_exit : q34.exit = .cond (cz 48) label_27 := by decide +kernel
theorem q25_34_mem : q25.out.mem = [] ∧ q32.out.mem = [] ∧ q34.out.mem = [] := by decide +kernel
theorem q25_34_regs : ∀ r ∈ [Reg64.rsp, .r13], q25.out.reg r = pS.reg r ∧ q32.out.reg r = pS.reg r ∧
    q34.out.reg r = pS.reg r := by decide +kernel

theorem q36_exit : q36.exit = .ret (.load 0 (hF.P + 8) 8) := by decide +kernel
theorem q36_mem : q36.out.mem = [] := by decide +kernel
theorem q36_regs : q36.out.reg .rsp = some (.ptr 0 ((hF.P + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ hF.saved, q36.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

/-! ## The labels' blocks -/

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b7Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b9Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b10Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b16Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b12Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b17Offset := by decide +kernel
theorem label_12_eq : label_12Offset = b13Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b15Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b20Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b6Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b23Offset := by decide +kernel
theorem label_19_eq : label_19Offset = b25Offset := by decide +kernel
theorem label_24_eq : label_24Offset = b32Offset := by decide +kernel
theorem label_26_eq : label_26Offset = b34Offset := by decide +kernel
theorem label_27_eq : label_27Offset = b36Offset := by decide +kernel

end

end ProverX64V3Clmul.Shim.Drop.Compiled
