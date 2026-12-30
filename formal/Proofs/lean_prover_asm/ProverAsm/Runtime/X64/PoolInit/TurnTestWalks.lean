module

public import ProverAsm.Runtime.X64.PoolInit.TurnRun
public import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.Walks
public meta import ProverAsm.Runtime.X64.PoolInit.TurnRun

/-!
# The walks around the zero-byte test of `"RUST_MIN_STACK"` (x86-64)

Region `0` the closure's frame:

- `wZ1`: the name written at `248`, to the test (directives `153` to `164`);
- `wZ2`: the test's answer, taken both ways, to `getenv`'s closure or to `213`;
- `wZ3`: the answer "no such variable", `io::Error`'s constant message, whose drop runs no code, to `227`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- The frame, R14 at the buffer. -/
def nameS : SState := init [744] [(.rsp, .ptr 0 8), (.r14, .ptr 0 248)]

/-- The frame alone. -/
def errS : SState := init [744] [(.rsp, .ptr 0 8)]

/-- The offsets of the frame's words that hold the turn's own values from the thread's name to `Thread::new`: the
thread's number and the name, a `String`. -/
def nameOs : List Nat := [184, 656, 664, 672]

/-- The constant message of the error "file name contained an unexpected NUL byte". -/
def nulErrorLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.74"

/-- The variable's name, with its end: `RUST_MIN_STACK`. -/
def minStackKey : List UInt8 := [82, 85, 83, 84, 95, 77, 73, 78, 95, 83, 84, 65, 67, 75, 0]

/-- Byte `j` of the name, as the code writes it: the word written and the byte's place in it. -/
def keyNum (j : Nat) : Nat × Nat :=
  if j < 8 then (5641125080090236242, j) else if j < 14 then (5423250206716022345, j - 6) else (0, 0)

sym_walk wZ1 := run code jumpTargets [164] 153 nameS
sym_walk wZ2 := run code jumpTargets [213] 176 nameS
/-- After `getenv`'s closure, which found no value: the tag `2 ^ 64 - 1` at `56`. -/
def unsetS : SState := (init [744] [(.rsp, .ptr 0 8)]).withKnownBytes 0 56 8 (.lit 18446744073709551615)

sym_walk wZ4 := run code jumpTargets [227] 189 unsetS
sym_walk wZ3 := run code jumpTargets [227] 213 errS

end

public section

theorem name_le {o : Nat} (h : o ∈ nameOs) : o + 8 ≤ 744 := by
  have : ∀ o ∈ nameOs, o + 8 ≤ 744 := by decide
  exact this o h

theorem wZ1_ok : statesOk [] nameOs [wZ1.S0] = true := by decide +kernel
theorem wZ1_regs : wZ1.S0.reg .rsp = some (.ptr 0 8) ∧ wZ1.S0.reg .r14 = some (.ptr 0 248) ∧
    wZ1.S0.reg .r13 = some (.reg .r13) := by decide +kernel
theorem wZ1_key : ∀ j < 15, findWrite 0 (248 + j) wZ1.S0.mem = some (.lit (keyNum j).1, (keyNum j).2) := by decide +kernel
theorem keyNum_byte : ∀ j < 15, minStackKey[j]? = some (byteOf (BitVec.ofNat 64 (keyNum j).1) (keyNum j).2) := by
  decide +kernel

theorem wZ2_ok : statesOk [] nameOs [wZ2.S0, wZ2.S1, wZ2.S2, wZ2.S3] = true := by decide +kernel
theorem wZ2_regs : (wZ2.S0.reg .rsp = some (.ptr 0 8) ∧ wZ2.S0.reg .r13 = some (.reg .r13)) ∧
    (wZ2.S1.reg .rsp = some (.ptr 0 8) ∧ wZ2.S1.reg .r13 = some (.reg .r13)) ∧
    (wZ2.S2.reg .rsp = some (.ptr 0 8) ∧ wZ2.S2.reg .r13 = some (.reg .r13)) := by decide +kernel
theorem wZ2_call : wZ2.S3.reg .rsp = some (.ptr 0 0) ∧ wZ2.S3.reg .rdi = some (.ptr 0 56) ∧
    wZ2.S3.reg .rsi = some (.ptr 0 248) ∧ wZ2.S3.reg .r14 = some (.ptr 0 248) ∧
    wZ2.S3.reg .r13 = some (.reg .r13) := by decide +kernel
theorem wZ2_key : ∀ j < 15, findWrite 0 (248 + j) wZ2.S3.mem = none := by decide +kernel

theorem wZ4_ok : statesOk [] nameOs [wZ4.S0] = true := by decide +kernel
theorem wZ4_regs : wZ4.S0.reg .rsp = some (.ptr 0 8) ∧ wZ4.S0.reg .r13 = some (.reg .r13) ∧
    wZ4.S0.reg .r8 = some (.lit 2097152) := by decide +kernel

theorem wZ3_ok : statesOk [] nameOs [wZ3.S0, wZ3.S1, wZ3.S2] = true := by decide +kernel
theorem wZ3_regs : (wZ3.S0.reg .rsp = some (.ptr 0 8) ∧ wZ3.S0.reg .r13 = some (.reg .r13) ∧
      wZ3.S0.reg .r8 = some (.lit 2097152)) ∧
    (wZ3.S1.reg .rsp = some (.ptr 0 8) ∧ wZ3.S1.reg .r13 = some (.reg .r13) ∧
      wZ3.S1.reg .r8 = some (.lit 2097152)) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
