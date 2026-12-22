module

public import Elf.X64.Sym
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1

/-!
# Closure1's entry, run by the symbolic executor (x86-64)

The blocks of `skip_sums`' claim closure from its entry to the worker's slot:

- `b0` (`q0`): the six pushes, RSP aligned down to `32` and `32` lower, a probe of the stack;
- `b1` (`l0` to `l7`): the stack probe's eight pages of `4096` bytes;
- `b2` (`q2`): `1088` bytes more (the frame), the claim's end at `RSP + 248`, the claim's start in
  R14, the closure in R15, its view in RBX, the call of `__tls_get_addr` on `WORKER_ID`'s
  `tls_index`;
- `b3` (`q3`): `Chunks::get(WORKER_ID)`, its chunk's length, `0` to the panic (`b158`);
- `b4` (`q4`): the worker's slot in R12, the task closure in R13, an empty slot (capacity
  `-1`) to its initialization (`b7`);
- `b5`, `b6` (`q5`, `q6`): the claim's start against its end, to the task loop (`b43`) or the
  return (`b157`).

The frame is region 0 from `b1` on: the `33888` bytes from the frame's base `F` (RSP after `b2`)
and the `8` below it, where a call leaves its return address; frame offset `o` (`o(%rsp)`) is region
offset `o + 8`. At `b0`, region 0 is the pushes' `48` bytes, region 1 the
frame, whose base `F - 8` is the aligned RSP's `frS` less `33864`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- `-32`: the mask that aligns down to `32`. -/
abbrev M32 : Nat := 18446744073709551584

/-- `WORKER_ID`'s `tls_index` and its offset in the thread's block. -/
def tlsldL : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"
def dtpoffL : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- RSP after `b0`'s pushes, its alignment and `subq $32`. -/
def frS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit M32)) (.lit 32)

/-- At the entry: region 0 the pushes (RSP at its end, `48`), region 1 the frame. -/
def e0S : SState := init [48, 33896] [(.rsp, .ptr 0 48)] [] [] [(frS, 1, 33864)]

/-- At page `j` of the probe: the frame, RSP `4096 j` below the probe's start, R11 its end. -/
def lS (j : Nat) : SState := init [33896] [(.rsp, .ptr 0 (33864 - 4096 * j)), (.r11, .ptr 0 1096)]

/-- At `b2`: the frame (RSP `1088` above its base), region 1 the closure's two words (RDI). -/
def b2S : SState := initRo [1] [33896, 16] [(.rsp, .ptr 0 1096), (.rdi, .ptr 1 0)]

/-- At `b3`: the frame, region 1 the view `[slots, 1, T]` (RBX), region 2 the thread's `WORKER_ID`
(RAX plus its `@DTPOFF`). -/
def b3S : SState :=
  initRo [1, 2] [33896, 24, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.bin .add .W64 (.reg .rax) (.label dtpoffL), 2, 0)]

/-- The worker's slot: `slots + (RAX << 7)`, RAX the worker. -/
def slotA : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rax) (.lit 7))

/-- At `b4`: the frame, the view (RBX), the closure (R15), the task's `map_reduce` closure `run`
(its word `8`), the worker's slot's first `32` bytes. -/
def b4S : SState :=
  initRo [1, 2, 3, 4] [33896, 24, 16, 24, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)] [] []
    [(.load 2 8 8, 3, 0), (slotA, 4, 0)]

/-- The frame alone. -/
def fS : SState := init [33896] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_part q0 := exec b0 e0S
sym_part l0 := exec b1 (lS 0)
sym_part l1 := exec b1 (lS 1)
sym_part l2 := exec b1 (lS 2)
sym_part l3 := exec b1 (lS 3)
sym_part l4 := exec b1 (lS 4)
sym_part l5 := exec b1 (lS 5)
sym_part l6 := exec b1 (lS 6)
sym_part l7 := exec b1 (lS 7)
sym_part q2 := exec b2 b2S
sym_part q3 := exec b3 b3S
sym_part q4 := exec b4 b4S
sym_part q5 := exec b5 fS
sym_part q6 := exec b6 fS

@[expose] public section

/-- The worker's chunk: `T - WORKER_ID`, at most `1` (`min`), as `b3` computes it. -/
def remS : Sym := .bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8))
def minS : Sym := .ite (.not (.cmp .ult .W64 remS (.load 1 8 8))) (.load 1 8 8) remS

end

public section

theorem q0_out : q0.exit = .fall ∧
    q0.out.mem = [⟨1, 33864, 8, .lit 0⟩, ⟨0, 0, 8, .reg .rbx⟩, ⟨0, 8, 8, .reg .r12⟩,
      ⟨0, 16, 8, .reg .r13⟩, ⟨0, 24, 8, .reg .r14⟩, ⟨0, 32, 8, .reg .r15⟩, ⟨0, 40, 8, .reg .rbp⟩] ∧
    q0.out.reg .rsp = some frS ∧ q0.out.reg .r11 = some (.bin .sub .W64 frS (.lit 32768)) ∧
    q0.out.reg .rbp = some (.ptr 0 40) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → r ≠ .r11 → r ≠ .rbp → q0.out.reg r = some (.reg r) := by
  decide +kernel

/-- Page `j` of the probe: RSP `4096` lower, a zero stored at it, back to `b1` but after the last. -/
abbrev ProbeOut (j : Nat) (S : SState) (x : Exit) : Prop :=
  x = .cond (.lit (decide (j < 7))) ".LSkipClmulSkipBlockClosure1_1" ∧
    S.mem = [⟨0, 33864 - 4096 * (j + 1), 8, .lit 0⟩] ∧ S.reg .rsp = some (.ptr 0 (33864 - 4096 * (j + 1))) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → S.reg r = (lS j).reg r

theorem probe_run : ∀ j < 8, ∃ S x, exec b1 (lS j) = some (S, x) ∧ ProbeOut j S x := by
  intro j hj
  match j, hj with
  | 0, _ => exact ⟨_, _, l0.run, by decide +kernel⟩
  | 1, _ => exact ⟨_, _, l1.run, by decide +kernel⟩
  | 2, _ => exact ⟨_, _, l2.run, by decide +kernel⟩
  | 3, _ => exact ⟨_, _, l3.run, by decide +kernel⟩
  | 4, _ => exact ⟨_, _, l4.run, by decide +kernel⟩
  | 5, _ => exact ⟨_, _, l5.run, by decide +kernel⟩
  | 6, _ => exact ⟨_, _, l6.run, by decide +kernel⟩
  | 7, _ => exact ⟨_, _, l7.run, by decide +kernel⟩

theorem lS_reg (j : Nat) : (lS j).reg .rsp = some (.ptr 0 (33864 - 4096 * j)) ∧
    (lS j).reg .r11 = some (.ptr 0 1096) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → r ≠ .r11 → (lS j).reg r = some (.reg r) := by
  refine ⟨rfl, rfl, fun r _ h1 h2 ↦ ?_⟩
  cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem q2_out : q2.exit = .call "__tls_get_addr@PLT" ∧
    q2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 256, 8, .reg .rdx⟩] ∧
    q2.out.reg .rsp = some (.ptr 0 0) ∧ q2.out.reg .rbx = some (.load 1 0 8) ∧
    q2.out.reg .rdi = some (.label tlsldL) ∧ q2.out.reg .r14 = some (.reg .rsi) ∧
    q2.out.reg .r15 = some (.ptr 1 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → r ≠ .rbx → r ≠ .rdi → r ≠ .r14 → r ≠ .r15 →
      q2.out.reg r = some (.reg r) := by
  decide +kernel

theorem q3_out : q3.exit = .cond (.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0))
      ".LSkipClmulSkipBlockClosure1_158" ∧ q3.out.mem = [] ∧
    q3.out.reg .rax = some (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8)) ∧
    q3.out.reg .rbx = some (.ptr 1 0) ∧ q3.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rsp →
      q3.out.reg r = some (.reg r) := by
  decide +kernel

theorem q4_out : q4.exit = .cond (.cmp .eq .W64 (.load 4 8 8) (.lit 18446744073709551615))
      ".LSkipClmulSkipBlockClosure1_4" ∧ q4.out.mem = [] ∧
    q4.out.reg .rcx = some (.load 2 8 8) ∧ q4.out.reg .rdi = some (.reg .r14) ∧
    q4.out.reg .r12 = some slotA ∧ q4.out.reg .r13 = some (.load 3 16 8) ∧
    q4.out.reg .rbx = some (.ptr 1 0) ∧ q4.out.reg .rsp = some (.ptr 0 8) ∧
    q4.out.reg .r15 = some (.ptr 2 0) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .rsp → r ≠ .r12 →
      r ≠ .r13 → r ≠ .r15 → q4.out.reg r = some (.reg r) := by
  decide +kernel

theorem q5_out : q5.exit = .cond (.cmp .ult .W64 (.reg .rdi) (.load 0 256 8))
      ".LSkipClmulSkipBlockClosure1_45" ∧ q5.out.mem = [] ∧
    ∀ r ∈ allRegs, q5.out.reg r = fS.reg r := by
  decide +kernel

theorem q6_out : q6.exit = .jump ".LSkipClmulSkipBlockClosure1_157" ∧ q6.out.mem = [] ∧
    ∀ r ∈ allRegs, q6.out.reg r = fS.reg r := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Skip
