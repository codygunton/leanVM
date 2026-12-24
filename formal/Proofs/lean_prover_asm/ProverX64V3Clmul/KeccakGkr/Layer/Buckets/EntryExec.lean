module

public import ProverX64V3Clmul.KeccakGkr.Skip.EntryExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.EntryExec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1

/-!
# The closure's entry, run by the symbolic executor (x86-64)

The blocks of `pack_products_buckets`' claim closure from its entry to the worker's slot:

- `b0` (`q0`): the six pushes, RSP aligned down to `32`, then `4064`, `4096` and `2592` lower with
  a probe of the stack after the first two; the claim's end in R12, its start in R14, the closure
  in R15, its view in RBX, and the call of `__tls_get_addr` on `WORKER_ID`'s `tls_index`;
- `b1` (`q1`): `Chunks::get(WORKER_ID)`, its chunk's length, `0` to the panic (`b108`);
- `b2` (`q2`): the worker's slot in RBX, the task closure in R13, an empty slot (capacity `-1`) to
  its initialization (`b5`);
- `b3`, `b4` (`q3`, `q4`): the claim's start against its end, to the task loop (`b12`) or the
  return (`b92`).

The frame is region 0 from `b1` on: the `10752` bytes from the frame's base `F` (RSP after `b0`)
and the `8` below it, where a call leaves its return address; frame offset `o` (`o(%rsp)`) is region
offset `o + 8`. At `b0`, region 0 is the pushes' `48` bytes, region 1 the frame, region 2 the
closure's two words (read-only).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverX64V3Clmul.KeccakGkr.Skip (M32 tlsldL dtpoffL)

@[expose] public section

/-- RSP after `b0`'s pushes, its alignment and the first `subq`. -/
def fr1 : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit M32)) (.lit 4064)
/-- After the second `subq`. -/
def fr2 : Sym := .bin .sub .W64 fr1 (.lit 4096)
/-- After the third: the frame's base. -/
def fr3 : Sym := .bin .sub .W64 fr2 (.lit 2592)
/-- The call's return address' slot. -/
def fr4 : Sym := .bin .sub .W64 fr3 (.lit 8)

/-- At the entry: region 0 the pushes (RSP at its end, `48`), region 1 the frame, region 2 the
closure's two words (RDI). -/
def e0S : SState :=
  initRo [2] [48, 10760, 16] [(.rsp, .ptr 0 48), (.rdi, .ptr 2 0)] [] []
    [(fr1, 1, 6696), (fr2, 1, 2600), (fr3, 1, 8), (fr4, 1, 0)]

/-- At `b1`: the frame, region 1 the view `[slots, 1, T]` (RBX), region 2 the thread's
`WORKER_ID` (RAX plus its `@DTPOFF`). -/
def b1S : SState :=
  initRo [1, 2] [10760, 24, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.bin .add .W64 (.reg .rax) (.label dtpoffL), 2, 0)]

/-- The worker's slot: `slots + (RAX << 7)`, RAX the worker. -/
def slotA : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .rax) (.lit 7))

/-- At `b2`: the frame, the view (RBX), the closure (R15), the `map_reduce` closure `run` (its
word `8`), the worker's slot's `72` bytes. -/
def b2S : SState :=
  initRo [1, 2, 3, 4] [10760, 24, 16, 24, 72] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)]
    [] [] [(.load 2 8 8, 3, 0), (slotA, 4, 0)]

/-- The frame alone. -/
def fS : SState := init [10760] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_part q0 := exec b0 e0S
sym_part q1 := exec b1 b1S
sym_part q2 := exec b2 b2S
sym_part q3 := exec b3 fS
sym_part q4 := exec b4 fS

@[expose] public section

/-- The worker's chunk: `T - WORKER_ID`, at most `1` (`min`), as `b1` computes it. -/
def remS : Sym := .bin .sub .W64 (.load 1 16 8) (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8))
def minS : Sym := .ite (.not (.cmp .ult .W64 remS (.load 1 8 8))) (.load 1 8 8) remS

end

public section

theorem q0_out : q0.exit = .call "__tls_get_addr@PLT" ∧
    q0.out.mem = [⟨1, 0, 8, .retAddr⟩, ⟨1, 2600, 8, .lit 0⟩, ⟨1, 6696, 8, .lit 0⟩,
      ⟨0, 0, 8, .reg .rbx⟩, ⟨0, 8, 8, .reg .r12⟩, ⟨0, 16, 8, .reg .r13⟩, ⟨0, 24, 8, .reg .r14⟩,
      ⟨0, 32, 8, .reg .r15⟩, ⟨0, 40, 8, .reg .rbp⟩] ∧
    q0.out.reg .rsp = some fr4 ∧ q0.out.reg .rbx = some (.load 2 0 8) ∧
    q0.out.reg .rdi = some (.label tlsldL) ∧ q0.out.reg .rbp = some (.ptr 0 40) ∧
    q0.out.reg .r12 = some (.reg .rdx) ∧ q0.out.reg .r14 = some (.reg .rsi) ∧
    q0.out.reg .r15 = some (.ptr 2 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → r ≠ .rbx → r ≠ .rdi → r ≠ .rbp → r ≠ .r12 → r ≠ .r14 → r ≠ .r15 →
      q0.out.reg r = some (.reg r) := by
  decide +kernel

theorem q1_out : q1.exit = .cond (.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0))
      ".LProverPartClosure1_95" ∧ q1.out.mem = [] ∧
    q1.out.reg .rax = some (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8)) ∧
    q1.out.reg .rbx = some (.ptr 1 0) ∧ q1.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rsp →
      q1.out.reg r = some (.reg r) := by
  decide +kernel

theorem q2_out : q2.exit = .cond (.cmp .eq .W64 (.load 4 0 8) (.lit 18446744073709551615))
      ".LProverPartClosure1_3" ∧ q2.out.mem = [] ∧
    q2.out.reg .rcx = some (.load 2 8 8) ∧ q2.out.reg .rbx = some slotA ∧
    q2.out.reg .r13 = some (.load 3 16 8) ∧ q2.out.reg .rsp = some (.ptr 0 8) ∧
    q2.out.reg .r15 = some (.ptr 2 0) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rbx → r ≠ .rcx → r ≠ .rdx → r ≠ .rsp → r ≠ .r13 → r ≠ .r15 →
      q2.out.reg r = some (.reg r) := by
  decide +kernel

theorem q3_out : q3.exit = .cond (.cmp .ult .W64 (.reg .r14) (.reg .r12))
      ".LProverPartClosure1_7" ∧ q3.out.mem = [] ∧
    ∀ r ∈ allRegs, q3.out.reg r = fS.reg r := by
  decide +kernel

theorem q4_out : q4.exit = .jump ".LProverPartClosure1_82" ∧ q4.out.mem = [] ∧
    ∀ r ∈ allRegs, q4.out.reg r = fS.reg r := by
  decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
