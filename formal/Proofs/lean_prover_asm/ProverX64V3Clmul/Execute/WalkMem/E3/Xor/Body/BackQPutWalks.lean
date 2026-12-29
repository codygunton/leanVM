module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the quotient's put, the walks

`Mul`'s back-solve puts the quotient at the unknown operand `t` (`.LBB484_912`, 6292): R12 (`ab`)
spilled to `448(%rsp)` (`qSp`, to 6294), then the handler's copy of the inlined `Machine::put`
(`qPut`): the lookup at 6294 (`t` from `48(%rsp)`, the `Mem` loaded and not kept, the word at
`1024(%rsp)` compared with `720(%rsp)`, `728(%rsp)` and RBX), the store's cut `.LBB484_918`
(6327, AL the old state's `linked`), `Mem::conflict` at `.LBB484_1005` (6844), `Mem::spread` at
`.LBB484_1012` (6891), the error tail `.LBB484_1157` (7935) and `.LBB484_1163` (7991). Its
continuations: 6331 (R12 reloaded from `448(%rsp)`, `ld`), and 6901, then 6902 (`qR12`, the
reload). From 6331 or 6902, `aa`'s cover test (`qE`, `qE2`) to `Mem::grow` (`rGA`, 6335) or the
first read past its test (5403).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

/-- **The quotient's put** (`E2`'s `PutCode`). -/
@[expose] public def qPut : E2.PutCode where
  iG := 6886
  jG := 6890
  iL := 6294
  jP := 8090
  iA := 6327
  iC := 6844
  jC := 6850
  iCok := 6327
  iSt := 7935
  iE := 7991
  jS := 6898
  iN := 6331
  iN2 := 6901
  q := 1024
  r := .load 0 56 8
  mr := .rsi
  rr := .load 0 104 4
  lk := .rax
  ra := .rcx
  rb := .rax
  e0 := .load 0 728 8
  e8 := .load 0 736 8
  e16 := .reg .rbx
  rs := [.rbx, .rbp, .r13, .r14, .r15]
  rl := []
  rm := []
  mrPre := false
  al := [728, 1032]
  ld := [(.r12, 448)]
  mrKept := false

set_option Elab.async false

sym_walk qpL := run code jt [6327, 6844] 6294 qPut.lookS
sym_walk qpC := run code jt [] 6844 E2.putS0
sym_walk qpCR := run code jt [6327, 7935] 6850 E2.putS0
sym_walk qpSt := run code jt [7991] 7935 E2.putS0
sym_walk qpX := run code jt [7658] 7991 E2.putS0
sym_walk qpA := run code jt [6331] 6327 E2.putS0
sym_walk qpSR := run code jt [7991, 6901] 6898 E2.putS0

/-- **The quotient's put's walks meet `put_cell`'s checks.** -/
public theorem qPut_walks : E2.PutLookWalks qPut false where
  wf := by decide +kernel
  look := ⟨_, qpL, by decide +kernel⟩
  conf := ⟨_, qpC, by decide +kernel⟩
  confRet := ⟨_, qpCR, by decide +kernel⟩
  after := ⟨_, qpA, by decide +kernel⟩
  spreadRet := ⟨_, qpSR, by decide +kernel⟩
  stage := ⟨_, qpSt, by decide +kernel⟩
  exit := ⟨_, qpX, by decide +kernel⟩

/-! ## Around the put -/

sym_walk qSp := run code jt [6294] 6292 sNone
sym_walk qR12 := run code jt [6902] 6901 sNone
sym_walk qE := run code jt [5403, 6335] 6331 sNone
sym_walk qE2 := run code jt [5403, 6335] 6902 sNone

/-- **R12's spill** (6292): `448(%rsp)` R12, nothing else written; RSP `R`, the rest kept. -/
public theorem qSp_leaf : writesWithin qSp.S0 [(0, 456, 464)] = true ∧
    (∀ i < 8, findWrite 0 (456 + i) qSp.S0.mem = some (.reg .r12, i)) ∧
    qSp.S0.reg .rsp = some (.ptr 0 8) ∧
    ∀ x ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], qSp.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **R12's reload** (6901): nothing written, R12 from `448(%rsp)`, the rest kept. -/
public theorem qR12_leaf : qR12.S0.mem = [] ∧ qR12.S0.reg .rsp = some (.ptr 0 8) ∧
    qR12.S0.reg .r12 = some (.load 0 456 8) ∧
    ∀ x ∈ [Reg64.rbp, .r13, .r14, .r15], qR12.S0.reg x = some (.reg x) := by
  decide +kernel

/-- **`aa`'s cover test** from the continuations (6331, 6902): `Mem::grow` (6335) when `used ≤ aa`
(RBP), else 5403; nothing written, R12 to R15 and RBP kept. -/
public theorem qE_leaves : ∀ S ∈ [qE.S0, qE2.S0],
    (S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbp = some (.reg .rbp) ∧
      ∀ x ∈ [Reg64.r12, .r13, .r14, .r15], S.reg x = some (.reg x)) := by
  decide +kernel


end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
