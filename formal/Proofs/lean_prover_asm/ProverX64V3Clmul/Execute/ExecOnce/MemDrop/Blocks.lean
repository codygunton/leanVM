module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem

/-!
# `drop_glue::<Mem>` (x86-64): the blocks' runs

`core::ptr::drop_glue::<cpu::execute::Mem>`, ingested as `ProverX64V3Clmul.Execute.ExecuteMemMem`,
30 blocks. The `Mem` at RDI (768 bytes) is in RBX from `b0` on; `free` is called through its GOT
slot, R13 (the pages) or RBP (the links).

- `b0`: the pushes (RBP, R15, R14, R13, R12, RBX, RAX), the page table's pointer (R14) and length
  (R15); none, on to `b4`. `b1`: R12 `0`, R13 `free`; on to `b2`.
- `b2`: page `R12`'s pointer (at `R14 + 8 R12`) freed, R12 one more; `b3`: the next page, else `b4`.
- `b4`, `b5`: the page table's buffer freed if its capacity is not `0`.
- `b6`: the links' `bucket_mask` (RAX); `0` (the empty table) on to `b17`. `b7`: the mask saved at
  `(RSP)`, the items (R15); none on to `b15`. `b8`: the first group (R12 the control bytes, R13 the
  next group, R14 the complemented mask of its top bits, RBP `free`); on to `b10`.
- `b10`: a full bucket left in the group (R14's low 16 bits): `b12`; else `b11`, the next groups
  until one has a full bucket (R12 down 512, R13 up 16), then `b12`.
- `b12`: the bucket (`R12 - 32 tzcnt(R14)`, in RAX), its `Vec`'s capacity; `0` on to `b9`, else `b13`
  frees its buffer and `b14` jumps to `b9`. `b9`: the bucket's bit cleared, one item fewer; none
  left on to `b15`, else `b10`.
- `b15`, `b16`: the links' block freed (at `ctrl - 32 (mask + 1)`) unless its size is `0`.
- `b17` to `b26`: the unwritten reads' buffer (`24`) and the g-power table's five (`48`, `72`,
  `96`, `128`), each freed if its capacity is not `0`; `b27`: the last (`152`): `b28` pops and tail
  calls `free`, else `b29` pops and returns.

The states: the entry's (`eS`: region 0 the frame, the 64 bytes below RSP and the return address;
1 the `Mem`; 2 `free`'s GOT slot), the `Mem`'s (`tS`, RSP 56 below the entry's), a page's (`pS`:
region 1 the page pointer's 8 bytes at `R14 + 8 R12`), the first group's (`g0S`: region 3 the 16
control bytes at the `Mem`'s word `696`), a group's (`gS`: region 0 the 16 at R13), the bucket's
(`bkS`: region 0 its `Vec`'s capacity and pointer, `R12 - 32 tzcnt(R14) - 24`), the bucket's call
(`bcS`, RAX the bucket), and registers only (`nS`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMemMem

@[expose] public section

/-- The entry: region 0 the frame, 1 the `Mem`, 2 `free`'s GOT slot. -/
def eS : SState :=
  (init [72, 768, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- After the pushes: RSP 56 below the entry's, RBX the `Mem`. -/
def tS : SState :=
  (init [72, 768, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- Page `R12`'s pointer's address, `R14 + 8 R12`, as the executor forms it. -/
def pageAddr : Sym := mkAdd64 (mkAdd64 (.reg .r14) (mkBin .mul .W64 (.reg .r12) (.lit 8))) (.lit 0)

/-- At a page: region 1 its pointer's 8 bytes, R13 `free`. -/
def pS : SState := init [72, 8] [(.rsp, .ptr 0 8), (.r13, .label "free")] [] [] [(pageAddr, 1, 0)]

/-- At the first group: region 3 the 16 control bytes at the `Mem`'s word `696`. -/
def g0S : SState :=
  (init [72, 768, 8, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [alignFact 3 16]
    [(.label "free@GOTPCREL", 2, 0), (.load 1 696 8, 3, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- At a group: region 0 the 16 control bytes at R13. -/
def gS : SState := init [16] [] [] [alignFact 0 16] [(.reg .r13, 0, 0)]

/-- The bucket's address, `R12 - 32 tzcnt(R14)`, as the executor forms it. -/
def bucketKey : Sym := mkBin .sub .W64 (.reg .r12) (mkBin .shl .W32 (mkUn .ctz .W32 (.reg .r14)) (.lit 5))

/-- At the bucket's test: region 0 its `Vec`'s capacity and pointer, 24 bytes below it. -/
def bkS : SState := init [16] [] [] [] [(bucketKey, 0, 24)]

/-- At the bucket's call: region 1 its `Vec`'s capacity and pointer, 24 bytes below RAX; RBP
`free`. -/
def bcS : SState :=
  init [72, 16] [(.rsp, .ptr 0 8), (.rbp, .label "free")] [] [] [(.reg .rax, 1, 24)]

/-- Registers only. -/
def nS : SState := init []

/-- At `b1`: region 0 the frame, region 1 `free`'s GOT slot. -/
def b1S : SState :=
  (init [72, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "free")

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 b1S
sym_part q2 := exec b2 pS
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 tS
sym_part q5 := exec b5 tS
sym_part q6 := exec b6 tS
sym_part q7 := exec b7 tS
sym_part q8 := exec b8 g0S
sym_part q9 := exec b9 nS
sym_part q10 := exec b10 nS
sym_part q11 := exec b11 gS
sym_part q12 := exec b12 bkS
sym_part q13 := exec b13 bcS
sym_part q14 := exec b14 nS
sym_part q15 := exec b15 tS
sym_part q16 := exec b16 tS
sym_part q17 := exec b17 tS
sym_part q18 := exec b18 tS
sym_part q19 := exec b19 tS
sym_part q20 := exec b20 tS
sym_part q21 := exec b21 tS
sym_part q22 := exec b22 tS
sym_part q23 := exec b23 tS
sym_part q24 := exec b24 tS
sym_part q25 := exec b25 tS
sym_part q26 := exec b26 tS
sym_part q27 := exec b27 tS
sym_part q28 := exec b28 tS
sym_part q29 := exec b29 tS

public section

/-- The registers the pushes save, and their offsets above the frame's base. -/
abbrev savedAt : List (Reg64 × Nat) :=
  [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

theorem eS_regs : eS.reg .rsp = some (.ptr 0 64) ∧ eS.reg .rdi = some (.ptr 1 0) := by decide
theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0))
    label_3 := by decide +kernel
theorem q0_find : ∀ x ∈ savedAt, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 56 + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .rbx = some (.ptr 1 0) ∧
    q0.out.reg .r14 = some (.load 1 8 8) ∧ q0.out.reg .r15 = some (.load 1 16 8) := by decide +kernel

theorem q1_exit : q1.exit = .fall := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg .r12 = some (.lit 0) ∧
    q1.out.reg .r13 = some (.label "free") ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15], q1.out.reg r = some (.reg r) := by decide +kernel
theorem b1S_rsp : b1S.reg .rsp = some (.ptr 0 8) := by decide

theorem q2_exit : q2.exit = .call "free" := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧ q2.out.reg .rdi = some (.load 1 0 8) ∧
    q2.out.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) := by decide +kernel

theorem q2_keep : (∀ r ∈ [Reg64.rbx, .r14, .r15], q2.out.reg r = some (.reg r)) ∧
    q2.out.reg .r13 = some (.label "free") := by decide +kernel
theorem pageAddr_eq : pageAddr = .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r12) (.lit 8)) := by
  decide +kernel

theorem q3_exit : q3.exit = .cond (.not (.cmp .eq .W64 (.reg .r15) (.reg .r12))) label_2 := by
  decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15], q3.out.reg r = some (.reg r) := by
  decide +kernel

theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_5 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_rsp : q4.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q4_keep : ∀ r ∈ [Reg64.rbx, .r14], q4.out.reg r = (tS.reg r) := by decide +kernel

theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.reg .r14) := by
  decide +kernel
theorem q5_keeps : keeps tS q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 704 8) (.load 1 704 8)) (.lit 0))
    label_15 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 8) ∧ q6.out.reg .rax = some (.load 1 704 8) := by
  decide +kernel

theorem q7_exit : q7.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 720 8) (.load 1 720 8)) (.lit 0))
    label_13 := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 8, 8, .reg .rax⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 8) ∧ q7.out.reg .r15 = some (.load 1 720 8) := by
  decide +kernel

theorem q8_exit : q8.exit = .jump label_8 := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 8) ∧ q8.out.reg .r12 = some (.load 1 696 8) ∧
    q8.out.reg .r13 = some (.bin .add .W64 (.load 1 696 8) (.lit 16)) ∧
    q8.out.reg .r14 = some (.un .not .W32 (movmskB 16 [.load 3 0 8, .load 3 8 8])) ∧
    q8.out.reg .r15 = some (.reg .r15) ∧ q8.out.reg .rbp = some (.label "free") := by decide +kernel

theorem q9_exit : q9.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))
    label_13 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_regs : q9.out.reg .r14 = some (.bin .and .W32 (.reg .r14) (.bin .sub .W32 (.reg .r14) (.lit 1))) ∧
    q9.out.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], q9.out.reg r = some (.reg r) := by decide +kernel

theorem q10_exit : q10.exit = .cond (.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r14) (.reg .r14)) (.lit 0)))
    label_10 := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q10_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q10.out.reg r = some (.reg r) := by
  decide +kernel

theorem q11_exit : q11.exit = .cond (.cmp .eq .W16
    (.bin .xor .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8]) (.lit 18446744073709551615)) (.lit 0)) label_9 := by
  decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : q11.out.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551104) (.reg .r12)) ∧
    q11.out.reg .r13 = some (.bin .add .W64 (.lit 16) (.reg .r13)) ∧
    q11.out.reg .r14 = some (.bin .merge .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8])
      (.bin .xor .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8]) (.lit 18446744073709551615))) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r15, .rbp], q11.out.reg r = some (.reg r) := by decide +kernel

theorem q12_exit : q12.exit = .cond (.cmp .eq .W64 (.load 0 0 8) (.lit 0)) label_12 := by decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q12_regs : q12.out.reg .rax = some bucketKey ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q12.out.reg r = some (.reg r) := by
  decide +kernel

theorem q13_exit : q13.exit = .call "free" := by decide +kernel
theorem q13_mem : q13.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q13_regs : q13.out.reg .rsp = some (.ptr 0 0) ∧ q13.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q13_keeps : keeps bcS q13.out = true := by decide +kernel

theorem q14_exit : q14.exit = .jump label_12 := by decide +kernel
theorem q14_mem : q14.out.mem = [] := by decide +kernel
theorem q14_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q14.out.reg r = some (.reg r) := by
  decide +kernel

theorem q15_exit : q15.exit = .cond (.cmp .eq .W64
    (.bin .add .W64 (.bin .shl .W64 (.load 0 8 8) (.lit 5)) (.load 0 8 8)) (.lit 18446744073709551567))
    label_15 := by decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q15_regs : q15.out.reg .rsp = some (.ptr 0 8) ∧
    q15.out.reg .rax = some (.bin .shl .W64 (.load 0 8 8) (.lit 5)) := by decide +kernel

theorem q16_exit : q16.exit = .call "free" := by decide +kernel
theorem q16_mem : q16.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q16_regs : q16.out.reg .rsp = some (.ptr 0 0) ∧ q16.out.reg .rdi =
    some (.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.load 1 696 8) (.reg .rax))) := by
  decide +kernel
theorem q16_keeps : keeps tS q16.out = true := by decide +kernel

/-- The tests of the tail's capacities: `(block, offset, label)`. -/
theorem q17_exit : q17.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_17 := by decide +kernel
theorem q19_exit : q19.exit = .cond (.cmp .eq .W64 (.load 1 48 8) (.lit 0)) label_19 := by decide +kernel
theorem q21_exit : q21.exit = .cond (.cmp .eq .W64 (.load 1 72 8) (.lit 0)) label_21 := by decide +kernel
theorem q23_exit : q23.exit = .cond (.cmp .eq .W64 (.load 1 96 8) (.lit 0)) label_23 := by decide +kernel
theorem q25_exit : q25.exit = .cond (.cmp .eq .W64 (.load 1 128 8) (.lit 0)) label_25 := by decide +kernel
theorem q27_exit : q27.exit = .cond (.cmp .eq .W64 (.load 1 152 8) (.lit 0)) label_26 := by decide +kernel
theorem qt_mem : q17.out.mem = [] ∧ q19.out.mem = [] ∧ q21.out.mem = [] ∧ q23.out.mem = [] ∧
    q25.out.mem = [] ∧ q27.out.mem = [] := by decide +kernel
theorem qt_rbx : q17.out.reg .rbx = some (.ptr 1 0) ∧ q19.out.reg .rbx = some (.ptr 1 0) ∧
    q21.out.reg .rbx = some (.ptr 1 0) ∧ q23.out.reg .rbx = some (.ptr 1 0) ∧
    q25.out.reg .rbx = some (.ptr 1 0) ∧ q27.out.reg .rbx = some (.ptr 1 0) := by decide
theorem qt_rsp : q17.out.reg .rsp = some (.ptr 0 8) ∧ q19.out.reg .rsp = some (.ptr 0 8) ∧
    q21.out.reg .rsp = some (.ptr 0 8) ∧ q23.out.reg .rsp = some (.ptr 0 8) ∧
    q25.out.reg .rsp = some (.ptr 0 8) ∧ q27.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem q18_exit : q18.exit = .call "free" := by decide +kernel
theorem q20_exit : q20.exit = .call "free" := by decide +kernel
theorem q22_exit : q22.exit = .call "free" := by decide +kernel
theorem q24_exit : q24.exit = .call "free" := by decide +kernel
theorem q26_exit : q26.exit = .call "free" := by decide +kernel
theorem qc_mem : q18.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧ q20.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    q22.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧ q24.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    q26.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem qc_rsp : q18.out.reg .rsp = some (.ptr 0 0) ∧ q20.out.reg .rsp = some (.ptr 0 0) ∧
    q22.out.reg .rsp = some (.ptr 0 0) ∧ q24.out.reg .rsp = some (.ptr 0 0) ∧
    q26.out.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem qc_rdi : q18.out.reg .rdi = some (.load 1 32 8) ∧ q20.out.reg .rdi = some (.load 1 56 8) ∧
    q22.out.reg .rdi = some (.load 1 80 8) ∧ q24.out.reg .rdi = some (.load 1 104 8) ∧
    q26.out.reg .rdi = some (.load 1 136 8) := by decide +kernel
theorem qc_keeps : keeps tS q18.out = true ∧ keeps tS q20.out = true ∧ keeps tS q22.out = true ∧
    keeps tS q24.out = true ∧ keeps tS q26.out = true := by decide +kernel

theorem q28_exit : q28.exit = .jump "free" := by decide +kernel
theorem q28_mem : q28.out.mem = [] := by decide +kernel
theorem q28_regs : q28.out.reg .rsp = some (.ptr 0 ((56 + 8 + 0 : Nat) : Int)) ∧
    q28.out.reg .rdi = some (.load 1 160 8) ∧ ∀ x ∈ savedAt, q28.out.reg x.1 = some (.load 0 x.2 8) := by
  decide +kernel

theorem q29_exit : q29.exit = .ret (.load 0 (56 + 8) 8) := by decide +kernel
theorem q29_mem : q29.out.mem = [] := by decide +kernel
theorem q29_regs : q29.out.reg .rsp = some (.ptr 0 ((56 + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ savedAt, q29.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

theorem bucketKey_eq :
    bucketKey = .bin .sub .W64 (.reg .r12) (.bin .shl .W32 (.un .ctz .W32 (.reg .r14)) (.lit 5)) := by
  decide
theorem tS_rsp : tS.reg .rsp = some (.ptr 0 8) := by decide
theorem q7_find : ∀ j < 8, findWrite 0 (8 + j) q7.out.mem = some (.reg .rax, j) := by
  rw [q7_mem]; decide
theorem q7_rbx : q7.out.reg .rbx = some (.ptr 1 0) := by decide
theorem tS_rbx : tS.reg .rbx = some (.ptr 1 0) := by decide
theorem q8_keep : q8.out.reg .rbx = some (.ptr 1 0) := by decide
theorem q6_rbx : q6.out.reg .rbx = some (.ptr 1 0) := by decide
theorem q15_rbx : q15.out.reg .rbx = some (.ptr 1 0) := by decide

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b4Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b6Offset := by decide +kernel
theorem label_12_eq : label_12Offset = b9Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b10Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b11Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b12Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b15Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b17Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b19Offset := by decide +kernel
theorem label_19_eq : label_19Offset = b21Offset := by decide +kernel
theorem label_21_eq : label_21Offset = b23Offset := by decide +kernel
theorem label_23_eq : label_23Offset = b25Offset := by decide +kernel
theorem label_25_eq : label_25Offset = b27Offset := by decide +kernel
theorem label_26_eq : label_26Offset = b29Offset := by decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
