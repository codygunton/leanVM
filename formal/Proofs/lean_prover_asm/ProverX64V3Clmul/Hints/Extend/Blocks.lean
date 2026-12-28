module

public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Field.Inv.Ops
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
public meta import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend

/-!
# `GPow::extend`'s blocks, run symbolically

`GPow::extend(self, upto)`, ingested as `ProverX64V3Clmul.Execute.GPowExtend`. Its blocks:

- `b0`: six pushes, 56 bytes of locals, the assertion `upto < MAX_INDEX` (`b11` panics);
- `b1`: `U = upto >> 6` (RBX), `self` (R14), the strides' length `len`; past `U`, to `b2`;
- `b2`: the locals released, the pops, `ret`;
- `b3`: the step `g^64` as `1 · 27` by the inlined product, spilled at the frame's `24`, and `27`
  at `40`; `j - 1 = len - 1` (R12), `&coarse` (R13), `64 len` (R15D); to the loop's head `b7`;
- `b7`: the strides' length (RBP), the bounds check of `strides[j - 1]` (`b12` panics);
- `b8`: `strides[j - 1]` in XMM0; with room, to `b5`; full, `b9`: XMM0 spilled at the frame's
  `8`, `grow_one(self)`; `b10`: XMM0 reloaded, the strides' pointer, to `b5`;
- `b5`: `p = strides[j - 1] · step` by the inlined product, stored at `strides[len]`, the length
  `len + 1`, `Index::insert(&coarse, p, 64 len)`; run from the head with room (`roomS`: `b7`,
  `b8`, `b5`) or after `grow_one` (`grownS`: `b10`, `b5`);
- `b6`: `j - 1 + 1`, `64 (len + 1)`; at `U`, to `b2`, else on to `b7`.

The states name region 0 the frame, the 120 bytes from 112 below the entry's RSP (the return slot
of the calls, the locals, the pushes, the return address); region 1 the `GPow`; the lookup
`.LCPI498_0` its own region; and a strides element its own region (an alias of its address).
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.GPowExtend ProverX64V3Clmul.Field.Inv

@[expose] public section

/-- The inlined product's lookup, `G_SPILL`'s first 16 bytes. -/
def lookupLabel : Label := ".LCPI498_0"

/-- The frame's 16-aligned slots: the spill at `8`, the step at `24`, `27` at `40`. -/
def frameBounds : List (Sym × Nat) := [alignFactAt 0 8 16, alignFactAt 0 24 16, alignFactAt 0 40 16]

/-- **The inlined product** of `a` and `b`, the reduction's constant `c` (`27`) and the lookup's
lanes `ls`, as the executor writes it. -/
def mulTG (ls : List Sym) (a b c : Sym) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64 (.bin .clmul .W64 a b) (.bin .clmul .W64 (.bin .clmulhi .W64 a b) c))
    (shufLaneSym ls [maskT (.bin .clmulhi .W64 (.bin .clmulhi .W64 a b) c),
      maskT (.bin .clmulhi .W64 (.bin .clmulhi .W64 a b) c)] 0)

/-- The address of a strides element: the strides' pointer and the index. -/
def eltA (i : Sym) : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 i (.lit 8))

/-- At entry: the frame, the `GPow`, the lookup. -/
def entS : SState :=
  init [120, 648, 16] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)] [(lookupLabel, 2)]
    (frameBounds ++ [alignFact 2 16])

/-- At the loop's head: the frame, the `GPow`, `strides[j - 1]` (R12). -/
def headS : SState :=
  init [120, 648, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] frameBounds [(eltA (.reg .r12), 2, 0)]

/-- At the loop's head with room for the stride (path A): the frame, the `GPow`,
`strides[j - 1]` (R12), `strides[len]`, the lookup. -/
def roomS : SState :=
  init [120, 648, 8, 8, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [(lookupLabel, 4)]
    (frameBounds ++ [alignFact 4 16]) [(eltA (.reg .r12), 2, 0), (eltA (.load 1 16 8), 3, 0)]

/-- After `grow_one` (path B): the frame, the `GPow`, `strides[len]` (RBP the length), the
lookup. -/
def grownS : SState :=
  init [120, 648, 8, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [(lookupLabel, 3)]
    (frameBounds ++ [alignFact 3 16]) [(eltA (.reg .rbp), 2, 0)]

/-- After `insert`, and at the return: the frame. -/
def frS : SState := init [120] [(.rsp, .ptr 0 8)]

/-- The step `1 · 27`. -/
def stepT : Sym := mulTG [.load 2 0 8, .load 2 8 8] (.lit 1) (.lit 27) (.lit 27)

/-- The product `strides[j - 1] · step`, with room (A) and after `grow_one` (B, `strides[j - 1]`
spilled at the frame's `8`). -/
def prodA : Sym := mulTG [.load 4 0 8, .load 4 8 8] (.load 2 0 8) (.load 0 24 8) (.load 0 40 8)
def prodB : Sym := mulTG [.load 3 0 8, .load 3 8 8] (.load 0 8 8) (.load 0 24 8) (.load 0 40 8)

/-- `RawVec<F64>::grow_one`, `Index::insert`, the panics. -/
def growOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64E8grow_oneCs1Q7I9Pn6ABD_14pcs_x86v3clmul"
def insertSym : Label :=
  "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB2_5Index6insert"
def panicFmt : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"
def panicBounds : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- The pushed registers, by their offsets in the frame. -/
def saved : List (Nat × Reg64) :=
  [(64, .rbx), (72, .r12), (80, .r13), (88, .r14), (96, .r15), (104, .rbp)]

end

set_option Elab.async false

sym_part q0 := exec b0 entS
sym_part q1 := exec b1 q0.out
sym_part q2e := exec b2 q1.out
sym_part q3 := exec b3 q1.out
sym_part q11 := exec b11 q0.out
sym_part q7 := exec b7 headS
sym_part q8 := exec b8 q7.out
sym_part q9 := exec b9 q8.out
sym_part q12 := exec b12 q7.out
sym_part a7 := exec b7 roomS
sym_part a8 := exec b8 a7.out
sym_part a5 := exec b5 a8.out
sym_part q10 := exec b10 grownS
sym_part q5 := exec b5 q10.out
sym_part q6 := exec b6 frS
sym_part q2 := exec b2 frS

public section

/-! ### The blocks with the lookup store nothing in it -/

theorem q0_ro : exec b0 { entS with roRegions := [2] } = some ({ q0.out with roRegions := [2] }, q0.exit) ∧
    q0.out.roRegions = [] := by
  decide +kernel
theorem q1_ro : exec b1 { q0.out with roRegions := [2] } = some ({ q1.out with roRegions := [2] }, q1.exit) ∧
    q1.out.roRegions = [] := by
  decide +kernel
theorem q3_ro : exec b3 { q1.out with roRegions := [2] } = some ({ q3.out with roRegions := [2] }, q3.exit) ∧
    q3.out.roRegions = [] := by
  decide +kernel
theorem q11_ro : exec b11 { q0.out with roRegions := [2] } = some ({ q11.out with roRegions := [2] }, q11.exit) ∧
    q11.out.roRegions = [] := by
  decide +kernel
theorem a7_ro : exec b7 { roomS with roRegions := [4] } = some ({ a7.out with roRegions := [4] }, a7.exit) ∧
    a7.out.roRegions = [] := by
  decide +kernel
theorem a8_ro : exec b8 { a7.out with roRegions := [4] } = some ({ a8.out with roRegions := [4] }, a8.exit) ∧
    a8.out.roRegions = [] := by
  decide +kernel
theorem a5_ro : exec b5 { a8.out with roRegions := [4] } = some ({ a5.out with roRegions := [4] }, a5.exit) ∧
    a5.out.roRegions = [] := by
  decide +kernel
theorem q10_ro : exec b10 { grownS with roRegions := [3] } = some ({ q10.out with roRegions := [3] }, q10.exit) ∧
    q10.out.roRegions = [] := by
  decide +kernel
theorem q5_ro : exec b5 { q10.out with roRegions := [3] } = some ({ q5.out with roRegions := [3] }, q5.exit) ∧
    q5.out.roRegions = [] := by
  decide +kernel
theorem a7_mem : a7.out.mem = [] := by decide +kernel
theorem a8_mem : a8.out.mem = [] := by decide +kernel
theorem q10_mem : q10.out.mem = [] := by decide +kernel

theorem q0_exit : q0.exit = .cond (SBool.cmp .ult .W64 (.reg .rsi) (.lit 1073741824)).not label_9 := by
  decide +kernel
theorem q0_mem : q0.out.mem = [⟨0, 64, 8, .reg .rbx⟩, ⟨0, 72, 8, .reg .r12⟩, ⟨0, 80, 8, .reg .r13⟩,
    ⟨0, 88, 8, .reg .r14⟩, ⟨0, 96, 8, .reg .r15⟩, ⟨0, 104, 8, .reg .rbp⟩] := by decide +kernel

theorem q1_exit : q1.exit = .cond ((SBool.cmp .ult .W64 (.load 1 16 8)
    (.bin .shr .W64 (.reg .rsi) (.lit 6))).or (SBool.cmp .eq .W64 (.load 1 16 8)
    (.bin .shr .W64 (.reg .rsi) (.lit 6)))) label_2 := by decide +kernel
theorem q1_mem : q1.out.mem = q0.out.mem := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem q1_saves : ∀ x ∈ saved, ∀ i < 8, findWrite 0 (x.1 + i) q1.out.mem = some (.reg x.2, i) := by
  decide +kernel
theorem q1_where : ∀ w ∈ q1.out.mem, w.r = 0 ∧ w.off + w.n ≤ 112 := by decide +kernel
theorem q3_where' : ∀ w ∈ q3.out.mem, w.r = 0 ∧ w.off + w.n ≤ 112 := by decide +kernel

theorem q2e_exit : q2e.exit = .ret (.load 0 112 8) := by decide +kernel
theorem q2e_mem : q2e.out.mem = q0.out.mem := by decide +kernel
theorem q2e_regs : q2e.out.reg .rsp = some (.ptr 0 120) ∧
    ∀ x ∈ saved, q2e.out.reg x.2 = some (.reg x.2) := by decide +kernel

theorem q3_exit : q3.exit = .jump label_3 := by decide +kernel
theorem q3_where : q3.out.mem.map (fun w ↦ (w.r, w.off, w.n)) =
    [(0, 32, 8), (0, 24, 8), (0, 48, 8), (0, 40, 8), (0, 64, 8), (0, 72, 8), (0, 80, 8), (0, 88, 8),
      (0, 96, 8), (0, 104, 8)] := by decide +kernel
theorem q3_w : (∀ i < 8, findWrite 0 (24 + i) q3.out.mem = some (stepT, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) q3.out.mem = some (.lit 27, i)) ∧
    ∀ x ∈ saved, ∀ i < 8, findWrite 0 (x.1 + i) q3.out.mem = some (.reg x.2, i) := by
  decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 8) ∧ q3.out.reg .r14 = some (.ptr 1 0) ∧
    q3.out.reg .r13 = some (.ptr 1 80) ∧
    q3.out.reg .r12 = some (.bin .add .W64 (.load 1 16 8) (.lit 18446744073709551615)) ∧
    q3.out.reg .r15 = some (.bin .shl .W32 (.load 1 16 8) (.lit 6)) ∧
    q3.out.reg .rbx = some (.bin .shr .W64 (.reg .rsi) (.lit 6)) := by decide +kernel

theorem q11_exit : q11.exit = .call panicFmt := by decide +kernel

theorem q7_exit : q7.exit = .cond (SBool.cmp .ult .W64 (.reg .r12) (.load 1 16 8)).not label_8 := by
  decide +kernel
theorem q7_mem : q7.out.mem = [] := by decide +kernel

theorem q8_exit : q8.exit = .cond (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not label_6 := by
  decide +kernel
theorem q8_mem : q8.out.mem = [] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 8) ∧ q8.out.reg .r14 = some (.ptr 1 0) ∧
    q8.out.reg .rax = some (.load 1 8 8) ∧ q8.out.reg .rbp = some (.load 1 16 8) ∧
    q8.out.vregs = [(.mm0, [.load 2 0 8])] ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], q8.out.reg r = some (.reg r) := by decide +kernel

theorem q9_exit : q9.exit = .call growOneSym := by decide +kernel
theorem q9_mem : q9.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .lit 0⟩, ⟨0, 8, 8, .load 2 0 8⟩] := by
  decide +kernel
theorem q9_regs : q9.out.reg .rsp = some (.ptr 0 0) ∧ q9.out.reg .rdi = some (.ptr 1 0) ∧
    q9.out.reg .rbp = some (.load 1 16 8) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], q9.out.reg r = (q8.out.reg r) := by decide +kernel

theorem q12_exit : q12.exit = .call panicBounds := by decide +kernel

theorem a7_exit : a7.exit = .cond (SBool.cmp .ult .W64 (.reg .r12) (.load 1 16 8)).not label_8 := by
  decide +kernel
theorem a8_exit : a8.exit = .cond (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not label_6 := by
  decide +kernel
theorem a5_exit : a5.exit = .call insertSym := by decide +kernel
theorem a5_mem : a5.out.mem = [⟨0, 0, 8, .retAddr⟩,
    ⟨1, 16, 8, .bin .add .W64 (.load 1 16 8) (.lit 1)⟩, ⟨3, 0, 8, prodA⟩] := by decide +kernel
theorem a5_regs : a5.out.reg .rsp = some (.ptr 0 0) ∧ a5.out.reg .rdi = some (.reg .r13) ∧
    a5.out.reg .rsi = some prodA ∧ a5.out.reg .rdx = some (.un .trunc .W32 (.reg .r15)) ∧
    a5.out.reg .r14 = some (.ptr 1 0) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], a5.out.reg r = some (.reg r) := by decide +kernel

theorem q10_exit : q10.exit = .jump label_6 := by decide +kernel
theorem q5_exit : q5.exit = .call insertSym := by decide +kernel
theorem q5_mem : q5.out.mem = [⟨0, 0, 8, .retAddr⟩,
    ⟨1, 16, 8, .bin .add .W64 (.reg .rbp) (.lit 1)⟩, ⟨2, 0, 8, prodB⟩] := by decide +kernel
theorem q5_regs : q5.out.reg .rsp = some (.ptr 0 0) ∧ q5.out.reg .rdi = some (.reg .r13) ∧
    q5.out.reg .rsi = some prodB ∧ q5.out.reg .rdx = some (.un .trunc .W32 (.reg .r15)) ∧
    q5.out.reg .r14 = some (.ptr 1 0) ∧
    ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], q5.out.reg r = some (.reg r) := by decide +kernel

theorem q6_exit : q6.exit =
    .cond (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r12) (.lit 1))) label_7 := by
  decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : q6.out.reg .rsp = some (.ptr 0 8) ∧
    q6.out.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧
    q6.out.reg .r15 = some (.bin .add .W32 (.lit 64) (.reg .r15)) ∧
    ∀ r ∈ [Reg64.rbx, .r13, .r14], q6.out.reg r = some (.reg r) := by decide +kernel

theorem q2_exit : q2.exit = .ret (.load 0 112 8) := by decide +kernel
theorem q2_mem : q2.out.mem = [] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 120) ∧
    ∀ x ∈ saved, q2.out.reg x.2 = some (.load 0 x.1 8) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b11Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b3Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b7Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b12Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b5Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b2Offset := by decide +kernel

end

end ProverX64V3Clmul.Hints.ExtendProof
