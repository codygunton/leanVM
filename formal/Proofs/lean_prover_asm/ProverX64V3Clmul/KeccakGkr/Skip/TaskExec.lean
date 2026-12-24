module

public import ProverX64V3Clmul.KeccakGkr.Skip.BoxExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.BoxExec
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public meta import ProverX64V3Clmul.Pool.GPowers.Exec

/-!
# A claim's task head, run by the symbolic executor (x86-64)

The claim loop's blocks before `SkipBlock::run`: `b43` (the masks at `RSP + 3680`, `3712` from
`.LCPI236_10`, `.LCPI236_5`; the slot and the task closure saved), and per task `b44` to `b50`:
`written` against zero (`b44`), `t / written` and `t % written` by a 32- or 64-bit `div` (`b45`, then
`b47` or `b46`, `step_div` between the executor's slices), the segment against the rounds' count
(`b48`), the row and the call of `Witness::layer` (`b49`), the block's address saved and the
`memset` of the sums (`b50`).

`b44` to `b49` run in one environment (`t44S`): region 0 the frame (`8` below RSP), read-only the
task closure, `written`, the slot, the layer, `n_blocks` and the round, variables `0` and `1` the
quotient and the remainder.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (slice)

@[expose] public section

/-- At `b43`: the frame, and the masks' constants `.LCPI236_5`, `.LCPI236_10`, read-only. -/
def t43S : SState :=
  ((initRo [1, 2] [33896, 2, 2] [(.rsp, .ptr 0 8)] [(".LCPI236_5", 1), (".LCPI236_10", 2)]).withBound
    (alignFactAt 0 3720 32).1 (alignFactAt 0 3720 32).2).withBound
    (alignFactAt 0 3688 32).1 (alignFactAt 0 3688 32).2

/-- The round's address, `rounds + 8 seg`, `seg` the quotient (variable `0`). -/
def roundS : Sym := mkAdd64 (.load 4 8 8) (mkBin .mul .W64 (.var 0) (.lit 8))

/-- At `b44`: region 0 the frame; read-only, region 1 the task closure `fold` (R13), 2 the word
`written` at its word `0`, 3 the slot (R12), 4 the layer at `fold`'s word `2`, 5 `n_blocks` at its
word `1`, 6 the round `rounds[seg]`. -/
def t44S : SState :=
  initRo [1, 2, 3, 4, 5, 6] [33896, 32, 8, 32, 32, 8, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.r12, .ptr 3 0)]
    [] [] [(.load 1 0 8, 2, 0), (.load 1 16 8, 4, 0), (.load 1 8 8, 5, 0), (roundS, 6, 0)]

end

set_option Elab.async false

sym_part t43 := exec b43 t43S
sym_part t44 := exec b44 t44S
sym_part t45 := exec b45 t44.out
sym_part t46a := exec (slice b46 0 2) t45.out
sym_part t46b := exec (slice b46 3 1) (ProverX64V3Clmul.Pool.GPowers.divS t46a.out)
sym_part t47a := exec (slice b47 0 3) t45.out
sym_part t48 := exec b48 t46b.out
sym_part t49 := exec b49 t48.out
sym_part t50 := exec b50 (callS "memset")

@[expose] public section

/-- `b43`'s broadcast of the two bytes at region `r` to a word. -/
def bcS (r : Nat) : Sym :=
  let x : Sym := .bin .or .W64 (.un .trunc .W16 (.load r 0 2))
    (.bin .shl .W64 (.un .trunc .W16 (.load r 0 2)) (.lit 16))
  .bin .or .W64 x (.bin .shl .W64 x (.lit 32))

theorem t43_out : t43.exit = .fall ∧
    (∀ w ∈ t43.out.mem, w.r = 0 ∧ (w.off = 248 ∧ w.n = 8 ∨ w.off = 472 ∧ w.n = 8 ∨
      3688 ≤ w.off ∧ w.off + w.n ≤ 3752)) ∧
    (∀ i < 8, findWrite 0 (248 + i) t43.out.mem = some (.reg .r13, i) ∧
      findWrite 0 (472 + i) t43.out.mem = some (.reg .r12, i)) ∧
    (∀ q < 4, ∀ b < 8, findWrite 0 (3688 + 8 * q + b) t43.out.mem = some (bcS 2, b) ∧
      findWrite 0 (3720 + 8 * q + b) t43.out.mem = some (bcS 1, b)) ∧
    t43.out.reg .r14 = some (.ptr 0 3824) ∧ t43.out.reg .rsp = some (.ptr 0 8) ∧
    KeepsBut t43.out [.r14, .rsp] := by decide +kernel
theorem t44_out : t44.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0))
      ".LSkipClmulSkipBlockClosure1_160" ∧ t44.out.mem = [] ∧
    t44.out.reg .rcx = some (.load 2 0 8) := by decide +kernel
theorem t45_out : t45.exit = .cond (.cmp .eq .W64
      (.bin .shr .W64 (.bin .or .W64 (.reg .rdi) (.load 2 0 8)) (.lit 32)) (.lit 0))
      ".LSkipClmulSkipBlockClosure1_48" ∧
    t46a.exit = .fall ∧ t46a.out.reg .rax = some (.reg .rdi) ∧ t46a.out.reg .rdx = some (.lit 0) ∧
    t46a.out.reg .rcx = some (.load 2 0 8) ∧
    t46b.exit = .jump ".LSkipClmulSkipBlockClosure1_50" ∧
    t47a.exit = .fall ∧ t47a.out.reg .rax = some (.un .trunc .W32 (.reg .rdi)) ∧
    t47a.out.reg .rdx = some (.lit 0) ∧ t47a.out.reg .rcx = some (.load 2 0 8) ∧
    ProverX64V3Clmul.Pool.GPowers.divS t47a.out = t46b.out := by decide +kernel
theorem t48_out : t48.exit = .cond (.not (.cmp .ult .W64 (.var 0) (.load 4 16 8)))
    ".LSkipClmulSkipBlockClosure1_149" := by decide +kernel
theorem t49_out : t49.exit = .call layerLabel ∧
    t49.out.mem = [⟨0, 0, 8, .retAddr⟩,
      ⟨0, 480, 8, .bin .add .W64 (.var 1) (.bin .mul .W64 (.load 5 0 8) (.var 0))⟩,
      ⟨0, 488, 8, .bin .add .W64 (.reg .rdi) (.lit 1)⟩, ⟨0, 496, 8, .load 3 24 8⟩,
      ⟨0, 24, 8, .load 3 16 8⟩] ∧
    t49.out.reg .rdi = some (.load 4 24 8) ∧ t49.out.reg .rsi = some (.load 6 0 8) ∧
    t49.out.reg .rdx = some (.var 1) ∧ t49.out.reg .rsp = some (.ptr 0 0) ∧
    t49.out.reg .r15 = some (.load 3 0 8) ∧ t49.out.reg .r12 = some (.ptr 3 0) ∧
    t49.out.reg .r13 = some (.ptr 1 0) ∧
    KeepsBut t49.out [.rax, .rcx, .rdx, .rsi, .rdi, .r15, .rsp, .r12, .r13] := by decide +kernel
/-- `b45` and `b49`'s stores in the frame: the totals' buffer, the row, the next task, the totals'
length. -/
theorem t49_find : ∀ i < 8, findWrite 0 (24 + i) t49.out.mem = some (.load 3 16 8, i) ∧
    findWrite 0 (480 + i) t49.out.mem =
      some (.bin .add .W64 (.var 1) (.bin .mul .W64 (.load 5 0 8) (.var 0)), i) ∧
    findWrite 0 (488 + i) t49.out.mem = some (.bin .add .W64 (.reg .rdi) (.lit 1), i) ∧
    findWrite 0 (496 + i) t49.out.mem = some (.load 3 24 8, i) := by decide +kernel
theorem t50_find : ∀ i < 8, findWrite 0 (536 + i) t50.out.mem = some (.reg .rax, i) := by
  decide +kernel
theorem t50_out : t50.exit = .call "memset" ∧
    t50.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 536, 8, .reg .rax⟩] ∧
    t50.out.reg .rdi = some (.reg .r15) ∧ t50.out.reg .rsi = some (.lit 0) ∧
    t50.out.reg .rdx = some (.lit 16640) ∧ t50.out.reg .rsp = some (.ptr 0 0) ∧
    KeepsBut t50.out [.rdi, .rsi, .rdx, .rsp] := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Skip
