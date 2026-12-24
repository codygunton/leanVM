module

public import ProverX64V3Clmul.KeccakGkr.Skip.EntryExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.EntryExec
public import ProverX64V3Clmul.KeccakGkr.Skip.AddMulExec

/-!
# An empty slot's weights, run by the symbolic executor (x86-64)

On an empty slot Closure1 builds `SkipBlock::new(weights)` (`skip_clmul.rs`): it checks that the
weights have `1600` entries (`b7`, else the panic `b158`), and copies word `c` of each entry into a
new vector of `1600` words, for `c < 3` (`malloc(12800)`, `b8`, `b17`, `b26`; a null block to
`handle_error`, `b165` to `b168`). A copy whose block is apart from the weights (`b10`, `b19`, `b28`)
runs `99` vector iterations of `16` entries (`b13`, `b22`, `b31`: `v13`, `v22`, `v31`) and then
`4` scalar ones of `4` (`b16`, `b25`, `b34`: `s16`, `s25`, `s34`).

Region 0 is the frame where a block uses it (as in `EntryExec`). A vector iteration's source
is region 0, its `384` bytes of entries, and its destination region 1, its `128` bytes of the new
vector; a scalar iteration's are `80` and `32` bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- A state with a C function's GOT slot: regions `rs` and the slot (read-only, at its label's
`@GOTPCREL`), holding the function's address. -/
def gotS (f : Label) (rs ro : List Nat) (known : List (Reg64 × Sym)) : SState :=
  (initRo (rs.length :: ro) (rs ++ [8]) known [] [] [(.label (f ++ "@GOTPCREL"), rs.length, 0)]).withKnownBytes
    rs.length 0 8 (.label f)

/-- At `b7`: the frame, `run` (RCX) and `|| SkipBlock::new(weights)`'s closure `initS` (`run`'s word
`0`), both read-only. -/
def i7S : SState :=
  initRo [1, 2] [33896, 24, 16] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]

/-- At `b8`: the frame and `initS` (RAX). -/
def i8S : SState := gotS "malloc" [33896, 16] [1] [(.rax, .ptr 1 0), (.rsp, .ptr 0 8)]

/-- The frame and the GOT slot of the C function `f`. -/
def callS (f : Label) : SState := gotS f [33896] [] [(.rsp, .ptr 0 8)]

/-- The frame and `malloc`'s GOT slot. -/
def mallocS : SState := callS "malloc"

/-- No region. -/
def noS : SState := init []

/-- The destination of a copy's stores: RAX plus eight times its index register. -/
def dstS (r : Reg64) : Sym := mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg r) (.lit 8))

/-- A vector iteration: the entries at `ptr` (RDX for `b13`, RCX for `b22`, `b31`), the new
vector's `128` bytes `96` below RAX plus eight times `idx`. -/
def vecS (ptr idx : Reg64) : SState :=
  (initRo [0] [384, 128] [(ptr, .ptr 0 0)] [] [] [(dstS idx, 1, 96)]).setVReg .mm0
    (mkLanes 8 (.vreg .mm0))

/-- A scalar iteration: the entries at RDX (`72` below it for `b25`, `b34`), the new vector's `32`
bytes `24` below RAX plus eight times RCX. -/
def scaS (o : Int) : SState := initRo [0] [80, 32] [(.rdx, .ptr 0 o)] [] [] [(dstS .rcx, 1, 24)]

end

set_option Elab.async false

sym_part i7 := exec b7 i7S
sym_part i8 := exec b8 i8S
sym_part i9 := exec b9 noS
sym_part i10 := exec b10 noS
sym_part i11 := exec b11 noS
sym_part i12 := exec b12 noS
sym_part v13 := exec b13 (vecS .rdx .rcx)
sym_part i14 := exec b14 noS
sym_part i15 := exec b15 noS
sym_part s16 := exec b16 (scaS 0)
sym_part i17 := exec b17 mallocS
sym_part i18 := exec b18 noS
sym_part i19 := exec b19 noS
sym_part i20 := exec b20 noS
sym_part i21 := exec b21 noS
sym_part v22 := exec b22 (vecS .rcx .rdx)
sym_part i23 := exec b23 noS
sym_part i24 := exec b24 noS
sym_part s25 := exec b25 (scaS 72)
sym_part i26 := exec b26 mallocS
sym_part i27 := exec b27 noS
sym_part i28 := exec b28 noS
sym_part i29 := exec b29 noS
sym_part i30 := exec b30 noS
sym_part v31 := exec b31 (vecS .rcx .rdx)
sym_part i32 := exec b32 noS
sym_part i33 := exec b33 noS
sym_part s34 := exec b34 (scaS 72)
sym_part p158 := exec b158 fS
sym_part p165 := exec b165 noS
sym_part p166 := exec b166 noS
sym_part p167 := exec b167 noS
sym_part p168 := exec b168 fS

@[expose] public section

/-- The fallback write. -/
def noWr : Write := ⟨0, 0, 0, .lit 0⟩

/-- Word `t` of a vector iteration's stores, entry `t`'s word `c` up to `vpblendd`'s dword lanes. -/
def vv (t : Nat) : Sym := (v13.out.mem.getD (15 - t) noWr).v

end

public section

theorem v13_find : ∀ t < 16, ∀ i < 8, findWrite 1 (8 * t + i) v13.out.mem = some (vv t, i) := by
  decide +kernel

theorem vv_form : ∀ t < 16, vv t = .load 0 (24 * t) 8 ∨ vv t = AM.sp (.load 0 (24 * t) 8) ∨
    vv t = AM.sp (AM.sp (.load 0 (24 * t) 8)) := by
  decide +kernel

theorem v13_written : ∀ w ∈ v13.out.mem, w.r = 1 ∧ w.off + w.n ≤ 128 := by decide +kernel

theorem v22_mem : v22.out.mem = v13.out.mem := by decide +kernel
theorem v31_mem : v31.out.mem = v13.out.mem := by decide +kernel

theorem v13_out : v13.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rcx))
      (.lit 1596))) ".LSkipClmulSkipBlockClosure1_13" ∧
    v13.out.reg .rdx = some (.ptr 0 384) ∧ v13.out.reg .rcx = some (.bin .add .W64 (.lit 16) (.reg .rcx)) ∧
    ∀ r ∈ allRegs, r ≠ .rdx → r ≠ .rcx → v13.out.reg r = (vecS .rdx .rcx).reg r := by
  decide +kernel

theorem v22_out : v22.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rdx))
      (.lit 1596))) ".LSkipClmulSkipBlockClosure1_22" ∧
    v22.out.reg .rcx = some (.ptr 0 384) ∧ v22.out.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → v22.out.reg r = (vecS .rcx .rdx).reg r := by
  decide +kernel

theorem v31_out : v31.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rdx))
      (.lit 1596))) ".LSkipClmulSkipBlockClosure1_31" ∧
    v31.out.reg .rcx = some (.ptr 0 384) ∧ v31.out.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → v31.out.reg r = (vecS .rcx .rdx).reg r := by
  decide +kernel

theorem vecS_reg (ptr idx : Reg64) : (vecS ptr idx).reg ptr = some (.ptr 0 0) ∧
    ∀ r, r ≠ ptr → (vecS ptr idx).reg r = some (.reg r) := by
  refine ⟨by cases ptr <;> rfl, fun r hr ↦ ?_⟩
  cases ptr <;> cases r <;> first | rfl | exact absurd rfl hr

theorem s16_find : ∀ t < 4, ∀ i < 8,
    findWrite 1 (8 * t + i) s16.out.mem = some (.load 0 (24 * t) 8, i) := by
  decide +kernel

theorem s16_written : ∀ w ∈ s16.out.mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by decide +kernel

theorem s25_mem : s25.out.mem = s16.out.mem := by decide +kernel
theorem s34_mem : s34.out.mem = s16.out.mem := by decide +kernel

/-- A scalar iteration's registers: RCX four on, RDX `96` on, RSI clobbered. -/
abbrev ScaOut (o : Int) (S : SState) : Prop :=
  S.reg .rcx = some (.bin .add .W64 (.lit 4) (.reg .rcx)) ∧ S.reg .rdx = some (.ptr 0 (o + 96)) ∧
    ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → S.reg r = (scaS o).reg r

theorem s16_out : s16.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rcx))
    (.lit 1603))) ".LSkipClmulSkipBlockClosure1_16" ∧ ScaOut 0 s16.out := by decide +kernel
theorem s25_out : s25.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rcx))
    (.lit 1603))) ".LSkipClmulSkipBlockClosure1_25" ∧ ScaOut 72 s25.out := by decide +kernel
theorem s34_out : s34.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rcx))
    (.lit 1603))) ".LSkipClmulSkipBlockClosure1_34" ∧ ScaOut 72 s34.out := by decide +kernel

theorem scaS_reg (o : Int) : (scaS o).reg .rdx = some (.ptr 0 o) ∧
    ∀ r, r ≠ .rdx → (scaS o).reg r = some (.reg r) := by
  refine ⟨rfl, fun r hr ↦ ?_⟩
  cases r <;> first | rfl | exact absurd rfl hr

/-- The registers but `rs` as the state found them. -/
abbrev KeepsBut (S : SState) (rs : List Reg64) : Prop :=
  ∀ r ∈ allRegs, rs.all (· != r) = true → S.reg r = some (.reg r)

/-- `b10`'s test of the new block (RAX, `12800` bytes) against the weights from RBX plus `o` to
their end: `setb`s of the two comparisons, and'ed. -/
@[expose] def overlapC (o : Nat) : SBool :=
  .cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 (.bin .add .W64 (.reg .rbx) (.lit (38384 + o)))
      (.ite (.cmp .ult .W64 (.reg .rax) (.bin .add .W64 (.reg .rbx) (.lit (38384 + o)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .add .W64 (.reg .rax) (.lit 12800))
      (.ite (.cmp .ult .W64 (if o = 0 then .reg .rbx else .bin .add .W64 (.reg .rbx) (.lit o))
        (.bin .add .W64 (.reg .rax) (.lit 12800))) (.lit 1) (.lit 0)))) (.lit 0)

theorem i9_out : i9.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    ".LSkipClmulSkipBlockClosure1_8" ∧ i9.out.mem = [] ∧ KeepsBut i9.out [] := by decide +kernel
theorem i10_out : i10.exit = .cond (overlapC 0) ".LSkipClmulSkipBlockClosure1_12" ∧
    i10.out.mem = [] ∧ KeepsBut i10.out [.rcx, .rdx] := by decide +kernel
theorem i12_out : i12.exit = .fall ∧ i12.out.mem = [] ∧ i12.out.reg .rcx = some (.lit 12) ∧
    i12.out.reg .rdx = some (.reg .rbx) ∧ KeepsBut i12.out [.rcx, .rdx] := by decide +kernel
theorem i14_out : i14.exit = .fall ∧ i14.out.mem = [] ∧ i14.out.reg .rcx = some (.lit 1584) ∧
    KeepsBut i14.out [.rcx] := by decide +kernel
theorem i15_out : i15.exit = .fall ∧ i15.out.mem = [] ∧
    i15.out.reg .rcx = some (.bin .add .W64 (.lit 3) (.reg .rcx)) ∧
    i15.out.reg .rdx = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8))) ∧
    KeepsBut i15.out [.rcx, .rdx] := by decide +kernel
theorem i17_out : i17.exit = .call "malloc" ∧
    i17.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 560, 8, .lit 1600⟩, ⟨0, 552, 8, .reg .rax⟩,
      ⟨0, 544, 8, .lit 1600⟩] ∧
    i17.out.reg .rdi = some (.lit 12800) ∧ i17.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut i17.out [.rdi, .rsp] := by decide +kernel
theorem p165_out : p165.exit = .jump ".LSkipClmulSkipBlockClosure1_9" ∧ p165.out.mem = [] ∧
    KeepsBut p165.out [.rbx] := by decide +kernel
theorem p168_out : p168.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" ∧
    p168.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p158_out : p158.exit = .call "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail" ∧
    p158.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem i7_out : i7.exit = .cond ((SBool.cmp .ult .W64 (.load 2 8 8) (.lit 1599)).or
      (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 1599))) ".LSkipClmulSkipBlockClosure1_5" ∧
    i7.out.mem = [] ∧ i7.out.reg .rax = some (.load 1 0 8) ∧ i7.out.reg .rdx = some (.load 2 8 8) ∧
    i7.out.reg .rsp = some (.ptr 0 8) ∧ i7.out.reg .rcx = some (.ptr 1 0) ∧
    KeepsBut i7.out [.rax, .rdx, .rsp, .rcx] := by decide +kernel
theorem i8_out : i8.exit = .call "malloc" ∧ i8.out.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    i8.out.reg .rbx = some (.load 1 0 8) ∧ i8.out.reg .rdi = some (.lit 12800) ∧
    i8.out.reg .rsp = some (.ptr 0 0) ∧ i8.out.reg .rax = some (.ptr 1 0) ∧
    KeepsBut i8.out [.rbx, .rdi, .rsp, .rax] := by decide +kernel

theorem i18_out : i18.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    ".LSkipClmulSkipBlockClosure1_18" ∧ i18.out.mem = [] ∧ KeepsBut i18.out [] := by decide +kernel
theorem i19_out : i19.exit = .cond (overlapC 8) ".LSkipClmulSkipBlockClosure1_21" ∧
    i19.out.mem = [] ∧ i19.out.reg .rcx = some (.bin .add .W64 (.reg .rbx) (.lit 8)) ∧
    KeepsBut i19.out [.rcx, .rdx, .rsi] := by decide +kernel
theorem i21_out : i21.exit = .fall ∧ i21.out.mem = [] ∧ i21.out.reg .rdx = some (.lit 12) ∧
    KeepsBut i21.out [.rdx] := by decide +kernel
theorem i23_out : i23.exit = .fall ∧ i23.out.mem = [] ∧ i23.out.reg .rcx = some (.lit 1584) ∧
    KeepsBut i23.out [.rcx] := by decide +kernel
theorem i24_out : i24.exit = .fall ∧ i24.out.mem = [] ∧
    i24.out.reg .rcx = some (.bin .add .W64 (.lit 3) (.reg .rcx)) ∧
    i24.out.reg .rdx = some (.bin .add .W64 (.lit 80) (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8)))) ∧
    KeepsBut i24.out [.rcx, .rdx] := by decide +kernel
theorem i26_out : i26.exit = .call "malloc" ∧
    i26.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 584, 8, .lit 1600⟩, ⟨0, 576, 8, .reg .rax⟩,
      ⟨0, 568, 8, .lit 1600⟩] ∧
    i26.out.reg .rdi = some (.lit 12800) ∧ i26.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut i26.out [.rdi, .rsp] := by decide +kernel
theorem i27_out : i27.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    ".LSkipClmulSkipBlockClosure1_27" ∧ i27.out.mem = [] ∧ KeepsBut i27.out [] := by decide +kernel
theorem i28_out : i28.exit = .cond (overlapC 16) ".LSkipClmulSkipBlockClosure1_30" ∧
    i28.out.mem = [] ∧ i28.out.reg .rcx = some (.bin .add .W64 (.reg .rbx) (.lit 16)) ∧
    KeepsBut i28.out [.rcx, .rdx, .rsi] := by decide +kernel
theorem i30_out : i30.exit = .fall ∧ i30.out.mem = [] ∧ i30.out.reg .rdx = some (.lit 12) ∧
    KeepsBut i30.out [.rdx] := by decide +kernel
theorem i32_out : i32.exit = .fall ∧ i32.out.mem = [] ∧ i32.out.reg .rcx = some (.lit 1584) ∧
    KeepsBut i32.out [.rcx] := by decide +kernel
theorem i33_out : i33.exit = .fall ∧ i33.out.mem = [] ∧
    i33.out.reg .rcx = some (.bin .add .W64 (.lit 3) (.reg .rcx)) ∧
    i33.out.reg .rdx = some (.bin .add .W64 (.lit 88) (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
      (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8)))) ∧
    KeepsBut i33.out [.rcx, .rdx] := by decide +kernel
theorem p166_out : p166.exit = .jump ".LSkipClmulSkipBlockClosure1_9" ∧ p166.out.mem = [] ∧
    KeepsBut p166.out [.rbx] := by decide +kernel
theorem p167_out : p167.exit = .fall ∧ p167.out.mem = [] ∧ KeepsBut p167.out [.rbx] := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Skip
