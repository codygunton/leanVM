module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public import ProverX64V3Clmul.Field.Powers.Exec
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public meta import ProverX64V3Clmul.Field.Powers.Exec

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the value's walks
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- The value's lookup `.LCPI484_0` (`G_SPILL`) in region `5`. -/
def gWords : List Write :=
  [⟨5, 0, 8, .lit Field.Powers.gSpillLo⟩, ⟨5, 8, 8, .lit Field.Powers.gSpillHi⟩]

/-- At the value (`5484`): region `5` the lookup (16-aligned, read-only); the slots `96`, `48`
and `1936` 16-aligned. -/
def sVal : SState :=
  handlerS [16] [5] [] gWords [] [(lcpi0Label, 5)]
    [alignFact 5 16, alignFactAt 0 104 16, alignFactAt 0 56 16, alignFactAt 0 1944 16]

end

set_option Elab.async false

sym_walk vW := run code jt [5549, 6683] 5484 sVal

/-- **The `Xor` value** (`vW.S0`, R15's low byte `0`): the sum's lanes, `xor`s of the operands'
lanes (`96(%rsp)`/`48(%rsp)`, `104(%rsp)`/`56(%rsp)`, RBP/RBX), written to `96(%rsp)`, `104(%rsp)`,
`1936(%rsp)`, `1944(%rsp)`, `1952(%rsp)` and RBX; RAX the `Mem`, RCX `128(%rsp)`. -/
public theorem xorVal_leaf :
    writesWithin vW.S0 [(0, 104, 120), (0, 1944, 1968)] = true ∧
    (∀ i < 8, findWrite 0 (104 + i) vW.S0.mem =
      some (.bin .xor .W64 (.load 0 56 8) (.load 0 104 8), i)) ∧
    (∀ i < 8, findWrite 0 (112 + i) vW.S0.mem =
      some (.bin .xor .W64 (.load 0 64 8) (.load 0 112 8), i)) ∧
    (∀ i < 8, findWrite 0 (1944 + i) vW.S0.mem =
      some (.bin .xor .W64 (.load 0 56 8) (.load 0 104 8), i)) ∧
    (∀ i < 8, findWrite 0 (1952 + i) vW.S0.mem =
      some (.bin .xor .W64 (.load 0 64 8) (.load 0 112 8), i)) ∧
    (∀ i < 8, findWrite 0 (1960 + i) vW.S0.mem =
      some (.bin .xor .W64 (.reg .rbx) (.reg .rbp), i)) ∧
    vW.S0.reg .rbx = some (.bin .xor .W64 (.reg .rbx) (.reg .rbp)) ∧
    vW.S0.reg .rsp = some (.ptr 0 8) ∧ vW.S0.reg .rax = some (.ptr 2 0) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], vW.S0.reg r = some (.reg r) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
