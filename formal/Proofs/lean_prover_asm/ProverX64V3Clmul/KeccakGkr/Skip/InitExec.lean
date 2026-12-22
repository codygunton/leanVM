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

/-- The frame and `malloc`'s GOT slot. -/
def mallocS : SState := gotS "malloc" [33896] [] [(.rsp, .ptr 0 8)]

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

end

end ProverX64V3Clmul.KeccakGkr.Skip
