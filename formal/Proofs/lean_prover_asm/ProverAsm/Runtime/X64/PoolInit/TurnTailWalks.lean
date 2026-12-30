module

public import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks
public meta import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks

/-!
# The walks from `pthread_create`'s return to the loop's test (x86-64)

- `tC1` (`491`): the result tested; to `pthread_attr_destroy`'s call, or at `675` where no thread was made;
- `tC2` (`496`): its result tested; to `pthread_detach`'s call, or at `694`, the assertion of its failure (`s694`);
- `tC3` (`503`): the creator's references dropped: the `Thread`'s count, region `1`, was `var 0`, the packet's, region `2`,
  `var 1`; to `123`, or, where a count was `1`, to a `drop_slow` (the `Thread`'s at `506`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

def c3S : SState :=
  (((init [744, 8, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] []).withKnownBytes 0 24 8 (.ptr 1 0)).withKnownBytes 1 0 8
    (.var 0)).withKnownBytes 2 0 8 (.var 1)

sym_walk tC1 := run code jumpTargets [675] 491 (slotS "pthread_attr_destroy" [(.rax, .var 0), (.r15, .ptr 0 248)])
sym_walk tC2 := run code jumpTargets [694] 496 (slotS "pthread_detach" [(.rax, .var 0), (.r15, .ptr 0 248)])
sym_walk tC3 := run code jumpTargets [123, 506] 503 c3S
sym_walk s694 := run code jumpTargets [] 694 stopS

end

public section

theorem tC1_ok : statesOk [] attrOs [tC1.S0, tC1.S1] = true := by decide +kernel
theorem tC1_keep : ∀ S ∈ [tC1.S0, tC1.S1], ∀ r ∈ [Reg64.r13, .rbx, .r12, .r14], r ≠ .r12 ∨ S = tC1.S0 →
    S.reg r = some (.reg r) := by decide +kernel
theorem tC1_regs : tC1.S0.reg .rsp = some (.ptr 0 8) ∧ tC1.S1.reg .rsp = some (.ptr 0 0) ∧
    tC1.S1.reg .rdi = some (.ptr 0 248) ∧ tC1.S1.reg .r15 = some (.ptr 0 248) := by decide +kernel

theorem tC2_ok : statesOk [] attrOs [tC2.S0, tC2.S1] = true := by decide +kernel
theorem tC2_keep : ∀ S ∈ [tC2.S0, tC2.S1], S.reg .r13 = some (.reg .r13) ∧ S.reg .rbx = some (.reg .rbx) := by
  decide +kernel
theorem tC2_regs : tC2.S0.reg .rsp = some (.ptr 0 8) ∧ tC2.S1.reg .rsp = some (.ptr 0 0) ∧
    tC2.S1.reg .r14 = some (.ptr 0 248) := by decide +kernel

/-- The handle at `32` of the frame, kept in R12 across `pthread_attr_destroy`, is `pthread_detach`'s argument. -/
theorem tC1_handle : tC1.S1.reg .r12 = some (.load 0 32 8) := by decide +kernel
theorem tC2_handle : tC2.S1.reg .rdi = some (.reg .r12) := by decide +kernel

theorem tC3_ok : statesOk [8, 8] [] [tC3.S0] = true := by decide +kernel
theorem tC3_regs : tC3.S0.reg .rsp = some (.ptr 0 8) ∧ tC3.S0.reg .r13 = some (.reg .r13) ∧
    tC3.S0.reg .r14 = some (.reg .r14) := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
