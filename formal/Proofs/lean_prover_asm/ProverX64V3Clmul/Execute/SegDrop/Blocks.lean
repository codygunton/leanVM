module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Blocks
public meta import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Blocks

/-!
# `drop_glue::<Segment>` (x86-64): the blocks' runs

`core::ptr::drop_glue::<cpu::segments::Segment>`, ingested as `Execute.SegmentsSegmentSegment`, 28
blocks. The segment is in RBX from `b0` on.

- `b0` to `b2`: the seeds' table (`88`, 40 bytes a bucket), freed unless its mask is `0`; `b3` to `b5`:
  the overlay's (`120`, 48 bytes);
- `b6` to `b17`: the links' table (`152`), the code of `drop_glue::<Mem>` (`ExecOnce.MemDrop.Blocks`,
  its block numbers from `b10` on one lower; `b9` is padding no jump reaches): `b10` to `b15` the scan of
  its full buckets, `b16`, `b17` its block;
- `b18` to `b23`: the `Vec`s at `0`, `24` and `48`;
- `b24`, `b25`: the cache's table (`192`, 16 bytes); `b26` frees it by a tail call; `b27` returns.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (gS bucketKey bkS bcS nS savedAt)

@[expose] public section

/-- The entry: region 0 the frame, 1 the segment, 2 `free`'s GOT slot. -/
def eS : SState := init [72, 208, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]

/-- After the pushes: RSP 56 below the entry's, RBX the segment. -/
def tS : SState :=
  (init [72, 208, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- At the first group: region 3 the 16 control bytes at the segment's word `152`. -/
def g0S : SState :=
  (init [72, 208, 8, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [alignFact 3 16]
    [(.label "free@GOTPCREL", 2, 0), (.load 1 152 8, 3, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The seeds' buckets' bytes less 48, `40 mask` rounded down to 16, as the code computes it. -/
abbrev seedZ : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.lit 4))) (.lit 18446744073709551600)

/-- The overlay's buckets' bytes less 48, `48 mask`. -/
abbrev overZ : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.reg .rax) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rax) (.lit 4)) (.lit 2))

/-- The cache's buckets' bytes less 16, `16 mask`. -/
abbrev cacheZ : Sym := .bin .shl .W64 (.reg .rcx) (.lit 4)

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 tS
sym_part q2 := exec b2 tS
sym_part q3 := exec b3 tS
sym_part q4 := exec b4 tS
sym_part q5 := exec b5 tS
sym_part q6 := exec b6 tS
sym_part q7 := exec b7 tS
sym_part q8 := exec b8 g0S
sym_part q10 := exec b10 nS
sym_part q11 := exec b11 nS
sym_part q12 := exec b12 gS
sym_part q13 := exec b13 bkS
sym_part q14 := exec b14 bcS
sym_part q15 := exec b15 nS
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

public section

theorem q0_exit : q0.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 96 8) (.load 1 96 8)) (.lit 0))
    label_3 := by decide +kernel
theorem q0_find : ∀ x ∈ savedAt, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 56 + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .rbx = some (.ptr 1 0) ∧
    q0.out.reg .rcx = some (.load 1 96 8) := by decide +kernel

theorem q1_exit : q1.exit = .cond (.cmp .eq .W64 (.bin .add .W64 seedZ (.reg .rcx))
    (.lit 18446744073709551551)) label_3 := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 8) ∧ q1.out.reg .rbx = some (.ptr 1 0) ∧
    q1.out.reg .rax = some seedZ := by decide +kernel
theorem q2_exit : q2.exit = .call "free" := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧ q2.out.reg .rdi =
    some (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.load 1 88 8) (.reg .rax))) := by
  decide +kernel
theorem q2_keeps : keeps tS q2.out = true := by decide +kernel

theorem q3_exit : q3.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 128 8) (.load 1 128 8)) (.lit 0))
    label_6 := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 8) ∧ q3.out.reg .rbx = some (.ptr 1 0) ∧
    q3.out.reg .rax = some (.load 1 128 8) := by decide +kernel
theorem q4_exit : q4.exit = .cond (.cmp .eq .W64 (.bin .add .W64 overZ (.reg .rax))
    (.lit 18446744073709551551)) label_6 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 8) ∧ q4.out.reg .rbx = some (.ptr 1 0) ∧
    q4.out.reg .rcx = some overZ := by decide +kernel
theorem q5_exit : q5.exit = .call "free" := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi =
    some (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.load 1 120 8) (.reg .rcx))) := by
  decide +kernel
theorem q5_keeps : keeps tS q5.out = true := by decide +kernel

theorem q6_exit : q6.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 160 8) (.load 1 160 8)) (.lit 0))
    label_16 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 8) ∧ q6.out.reg .rax = some (.load 1 160 8) := by
  decide +kernel

theorem q7_exit : q7.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 176 8) (.load 1 176 8)) (.lit 0))
    label_14 := by decide +kernel
theorem q7_mem : q7.out.mem = [⟨0, 8, 8, .reg .rax⟩] := by decide +kernel
theorem q7_regs : q7.out.reg .rsp = some (.ptr 0 8) ∧ q7.out.reg .r15 = some (.load 1 176 8) := by
  decide +kernel

theorem q8_exit : q8.exit = .jump label_9 := by decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 8) ∧ q8.out.reg .r12 = some (.load 1 152 8) ∧
    q8.out.reg .r13 = some (.bin .add .W64 (.load 1 152 8) (.lit 16)) ∧
    q8.out.reg .r14 = some (.un .not .W32 (movmskB 16 [.load 3 0 8, .load 3 8 8])) ∧
    q8.out.reg .r15 = some (.reg .r15) ∧ q8.out.reg .rbp = some (.label "free") := by decide +kernel

theorem q10_exit : q10.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0))
    label_14 := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel
theorem q10_regs : q10.out.reg .r14 = some (.bin .and .W32 (.reg .r14) (.bin .sub .W32 (.reg .r14) (.lit 1))) ∧
    q10.out.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .rbp], q10.out.reg r = some (.reg r) := by decide +kernel

theorem q11_exit : q11.exit = .cond (.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r14) (.reg .r14)) (.lit 0)))
    label_11 := by decide +kernel
theorem q11_mem : q11.out.mem = [] := by decide +kernel
theorem q11_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q11.out.reg r = some (.reg r) := by
  decide +kernel

theorem q12_exit : q12.exit = .cond (.cmp .eq .W16
    (.bin .xor .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8]) (.lit 18446744073709551615)) (.lit 0)) label_10 := by
  decide +kernel
theorem q12_mem : q12.out.mem = [] := by decide +kernel
theorem q12_regs : q12.out.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551104) (.reg .r12)) ∧
    q12.out.reg .r13 = some (.bin .add .W64 (.lit 16) (.reg .r13)) ∧
    q12.out.reg .r14 = some (.bin .merge .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8])
      (.bin .xor .W16 (movmskB 16 [.load 0 0 8, .load 0 8 8]) (.lit 18446744073709551615))) ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r15, .rbp], q12.out.reg r = some (.reg r) := by decide +kernel

theorem q13_exit : q13.exit = .cond (.cmp .eq .W64 (.load 0 0 8) (.lit 0)) label_13 := by decide +kernel
theorem q13_mem : q13.out.mem = [] := by decide +kernel
theorem q13_regs : q13.out.reg .rax = some bucketKey ∧
    ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q13.out.reg r = some (.reg r) := by
  decide +kernel

theorem q14_exit : q14.exit = .call "free" := by decide +kernel
theorem q14_mem : q14.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q14_regs : q14.out.reg .rsp = some (.ptr 0 0) ∧ q14.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q14_keeps : keeps bcS q14.out = true := by decide +kernel

theorem q15_exit : q15.exit = .jump label_13 := by decide +kernel
theorem q15_mem : q15.out.mem = [] := by decide +kernel
theorem q15_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], q15.out.reg r = some (.reg r) := by
  decide +kernel

theorem q16_exit : q16.exit = .cond (.cmp .eq .W64
    (.bin .add .W64 (.bin .shl .W64 (.load 0 8 8) (.lit 5)) (.load 0 8 8)) (.lit 18446744073709551567))
    label_16 := by decide +kernel
theorem q16_mem : q16.out.mem = [] := by decide +kernel
theorem q16_regs : q16.out.reg .rsp = some (.ptr 0 8) ∧
    q16.out.reg .rax = some (.bin .shl .W64 (.load 0 8 8) (.lit 5)) := by decide +kernel

theorem q17_exit : q17.exit = .call "free" := by decide +kernel
theorem q17_mem : q17.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q17_regs : q17.out.reg .rsp = some (.ptr 0 0) ∧ q17.out.reg .rdi =
    some (.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.load 1 152 8) (.reg .rax))) := by
  decide +kernel
theorem q17_keeps : keeps tS q17.out = true := by decide +kernel

theorem q18_exit : q18.exit = .cond (.cmp .eq .W64 (.load 1 0 8) (.lit 0)) label_18 := by decide +kernel
theorem q18_mem : q18.out.mem = [] := by decide +kernel
theorem q18_regs : q18.out.reg .rsp = some (.ptr 0 8) ∧ q18.out.reg .rbx = some (.ptr 1 0) := by
  decide +kernel
theorem q19_exit : q19.exit = .call "free" := by decide +kernel
theorem q19_mem : q19.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q19_regs : q19.out.reg .rsp = some (.ptr 0 0) ∧ q19.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q19_keeps : keeps tS q19.out = true := by decide +kernel

theorem q20_exit : q20.exit = .cond (.cmp .eq .W64 (.load 1 24 8) (.lit 0)) label_20 := by decide +kernel
theorem q20_mem : q20.out.mem = [] := by decide +kernel
theorem q20_regs : q20.out.reg .rsp = some (.ptr 0 8) ∧ q20.out.reg .rbx = some (.ptr 1 0) := by
  decide +kernel
theorem q21_exit : q21.exit = .call "free" := by decide +kernel
theorem q21_mem : q21.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q21_regs : q21.out.reg .rsp = some (.ptr 0 0) ∧ q21.out.reg .rdi = some (.load 1 32 8) := by
  decide +kernel
theorem q21_keeps : keeps tS q21.out = true := by decide +kernel

theorem q22_exit : q22.exit = .cond (.cmp .eq .W64 (.load 1 48 8) (.lit 0)) label_22 := by decide +kernel
theorem q22_mem : q22.out.mem = [] := by decide +kernel
theorem q22_regs : q22.out.reg .rsp = some (.ptr 0 8) ∧ q22.out.reg .rbx = some (.ptr 1 0) := by
  decide +kernel
theorem q23_exit : q23.exit = .call "free" := by decide +kernel
theorem q23_mem : q23.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q23_regs : q23.out.reg .rsp = some (.ptr 0 0) ∧ q23.out.reg .rdi = some (.load 1 56 8) := by
  decide +kernel
theorem q23_keeps : keeps tS q23.out = true := by decide +kernel

theorem q24_exit : q24.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 200 8) (.load 1 200 8)) (.lit 0))
    label_24 := by decide +kernel
theorem q24_mem : q24.out.mem = [] := by decide +kernel
theorem q24_regs : q24.out.reg .rsp = some (.ptr 0 8) ∧ q24.out.reg .rbx = some (.ptr 1 0) ∧
    q24.out.reg .rcx = some (.load 1 200 8) := by decide +kernel
theorem q25_exit : q25.exit = .cond (.cmp .eq .W64 (.bin .add .W64 cacheZ (.reg .rcx))
    (.lit 18446744073709551583)) label_24 := by decide +kernel
theorem q25_mem : q25.out.mem = [] := by decide +kernel
theorem q25_regs : q25.out.reg .rsp = some (.ptr 0 8) ∧ q25.out.reg .rbx = some (.ptr 1 0) ∧
    q25.out.reg .rax = some cacheZ := by decide +kernel
theorem q26_exit : q26.exit = .jump "free" := by decide +kernel
theorem q26_mem : q26.out.mem = [] := by decide +kernel
theorem q26_regs : q26.out.reg .rsp = some (.ptr 0 ((56 + 8 + 0 : Nat) : Int)) ∧ q26.out.reg .rdi =
    some (.bin .add .W64 (.lit 18446744073709551600) (.bin .sub .W64 (.load 1 192 8) (.reg .rax))) ∧
    ∀ x ∈ savedAt, q26.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel
theorem q27_exit : q27.exit = .ret (.load 0 (56 + 8) 8) := by decide +kernel
theorem q27_mem : q27.out.mem = [] := by decide +kernel
theorem q27_regs : q27.out.reg .rsp = some (.ptr 0 ((56 + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ savedAt, q27.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

theorem tS_rsp : tS.reg .rsp = some (.ptr 0 8) := by decide
theorem q7_find : ∀ j < 8, findWrite 0 (8 + j) q7.out.mem = some (.reg .rax, j) := by
  rw [q7_mem]; decide
theorem q7_rbx : q7.out.reg .rbx = some (.ptr 1 0) := by decide
theorem tS_rbx : tS.reg .rbx = some (.ptr 1 0) := by decide
theorem q8_keep : q8.out.reg .rbx = some (.ptr 1 0) := by decide
theorem q6_rbx : q6.out.reg .rbx = some (.ptr 1 0) := by decide
theorem q16_rbx : q16.out.reg .rbx = some (.ptr 1 0) := by decide

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b3Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b6Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b10Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b11Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b12Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b13Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b16Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b18Offset := by decide +kernel
theorem label_18_eq : label_18Offset = b20Offset := by decide +kernel
theorem label_20_eq : label_20Offset = b22Offset := by decide +kernel
theorem label_22_eq : label_22Offset = b24Offset := by decide +kernel
theorem label_24_eq : label_24Offset = b27Offset := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegDrop
