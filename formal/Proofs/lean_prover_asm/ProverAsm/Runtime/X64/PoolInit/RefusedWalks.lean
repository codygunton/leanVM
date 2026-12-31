module

public import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks
public import ProverAsm.Runtime.X64.PoolInit.RefusedEnd
public meta import ProverAsm.Runtime.X64.PoolInit.TurnAttrWalks

/-!
# The walks from a refused thread to `process::abort` (x86-64)

Region `0` is the closure's frame, `744` bytes from `fb`.

- From `pthread_create`'s refusal: `rA1` (`675`) to the drop of the start block; `rA2` (`680`) sets `OS_FUNCTIONS`, region `1`, and goes to
  `pthread_attr_destroy`; `rA3` (`687`) tests its result, and std's assertion on it stops the run;
- from the second refusal of a stack size: `rB1` (`700`) to `pthread_attr_destroy`; `rB2` (`703`) tests its result and goes to the drop of
  the start block; `rB3` (`708`);
- from `709`, where both meet: `rC1` drops the last reference to the packet (region `1`), `rC2` (`714`) the last one to the `Thread` (region
  `1`), each to its `drop_slow`; `rC3` (`720`) makes the message and goes to `__eprint`; `rC4` (`733`) goes to `process::abort`.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- `OS_FUNCTIONS`, region `1`, holds `var 0`; `pthread_attr_destroy`'s slot is region `2`. -/
def osS : SState :=
  ((initRo [2] [744, 8, 8] [(.rsp, .ptr 0 8)] [(hrkOsFunctions, 1), (gotLabel "pthread_attr_destroy", 2)]).withKnownBytes 1 0 8
    (.var 0)).withKnownBytes 2 0 8 (.label "pthread_attr_destroy")
/-- The packet, region `1`, has one reference. -/
def packetS : SState := (init [744, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withKnownBytes 1 0 8 (.lit 1)
/-- The `Thread`, region `1`, has one reference; its address is at `24` of the frame. -/
def innerS : SState :=
  ((init [744, 48] [(.rsp, .ptr 0 8)]).withKnownBytes 0 24 8 (.ptr 1 0)).withKnownBytes 1 0 8 (.lit 1)

sym_walk rA1 := run code jumpTargets [] 675 (init [744] [(.rsp, .ptr 0 8)])
sym_walk rA2 := run code jumpTargets [] 680 osS
sym_walk rA3 := run code jumpTargets [709] 687 raxS
sym_walk rB1 := run code jumpTargets [] 700 (slotS "pthread_attr_destroy" [])
sym_walk rB2 := run code jumpTargets [] 703 raxS
sym_walk rB3 := run code jumpTargets [709] 708 (init [744] [(.rsp, .ptr 0 8)])
sym_walk rC1 := run code jumpTargets [714] 709 packetS
sym_walk rC2 := run code jumpTargets [720] 714 innerS
sym_walk rC3 := run code jumpTargets [] 720 (init [744] [(.rsp, .ptr 0 8)])
sym_walk rC4 := run code jumpTargets [] 733 (init [744] [(.rsp, .ptr 0 8)])

end

public section

theorem rA1_ok : rA1.S0.reg .rsp = some (.ptr 0 0) ∧ rA1.S0.reg .rdi = some (.reg .r12) ∧ rA1.S0.reg .rbx = some (.reg .rbx) ∧
    rA1.S0.reg .r15 = some (.reg .rax) := by decide +kernel
theorem rA1_off : ∀ t < 8, findWrite 0 (24 + t) rA1.S0.mem = none := by decide +kernel
theorem rA2_ok : ∀ S ∈ [rA2.S0, rA2.S1], S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 248) ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .r15 = some (.reg .r15) := by decide +kernel
theorem rA2_off : ∀ S ∈ [rA2.S0, rA2.S1], ∀ o ∈ attrOs, ∀ t < 8, findWrite 0 (o + t) S.mem = none := by decide +kernel
theorem rA3_ok : rA3.S1.reg .rsp = some (.ptr 0 8) ∧ rA3.S1.reg .rbx = some (.reg .rbx) ∧
    rA3.S1.reg .r14 = some (.bin .or .W64 (.bin .shl .W64 (.reg .r15) (.lit 32)) (.lit 2)) := by decide +kernel
theorem rA3_off : ∀ t < 8, findWrite 0 (24 + t) rA3.S1.mem = none := by decide +kernel
theorem rB1_ok : rB1.S0.reg .rsp = some (.ptr 0 0) ∧ rB1.S0.reg .rdi = some (.ptr 0 248) ∧ rB1.S0.reg .rbx = some (.reg .rbx) ∧
    rB1.S0.reg .r12 = some (.reg .r12) := by decide +kernel
theorem rB1_off : ∀ o ∈ attrOs, ∀ t < 8, findWrite 0 (o + t) rB1.S0.mem = none := by decide +kernel
theorem rB2_ok : rB2.S1.reg .rsp = some (.ptr 0 0) ∧ rB2.S1.reg .rdi = some (.reg .r12) ∧ rB2.S1.reg .rbx = some (.reg .rbx) := by
  decide +kernel
theorem rB2_off : ∀ t < 8, findWrite 0 (24 + t) rB2.S1.mem = none := by decide +kernel
theorem rB3_ok : rB3.S0.reg .rsp = some (.ptr 0 8) ∧ rB3.S0.reg .rbx = some (.reg .rbx) ∧
    rB3.S0.reg .r14 = some (.label sizeErrorLabel) := by decide +kernel
theorem rB3_off : ∀ t < 8, findWrite 0 (24 + t) rB3.S0.mem = none := by decide +kernel
theorem rC1_ok : rC1.S0.reg .rsp = some (.ptr 0 0) ∧ rC1.S0.reg .rdi = some (.ptr 1 0) ∧ rC1.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel
theorem rC1_off : (∀ t < 8, findWrite 0 (24 + t) rC1.S0.mem = none) ∧ (∀ t < 8, findWrite 1 (0 + t) rC1.S0.mem = some (.lit 0, t)) ∧
    ∀ t < 24, findWrite 1 (8 + t) rC1.S0.mem = none := by decide +kernel
theorem rC2_ok : rC2.S0.reg .rsp = some (.ptr 0 0) ∧ rC2.S0.reg .rdi = some (.ptr 1 0) ∧ rC2.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel
theorem rC2_off : (∀ t < 8, findWrite 1 (0 + t) rC2.S0.mem = some (.lit 0, t)) ∧
    ∀ t < 32, findWrite 1 (8 + t) rC2.S0.mem = none := by decide +kernel
theorem rC3_ok : rC3.S0.reg .rsp = some (.ptr 0 0) ∧ rC3.S0.reg .rdi = some (.label refusedTemplateLabel) ∧
    rC3.S0.reg .rsi = some (.ptr 0 248) := by decide +kernel
theorem rC3_mem : ∀ x ∈ [(56, Sym.reg .r14), (248, .ptr 0 48), (256, .label numberFmtLabel), (264, .ptr 0 56), (272, .label errorFmtLabel)],
    ∀ t < 8, findWrite 0 (x.1 + t) rC3.S0.mem = some (x.2, t) := by decide +kernel
theorem refused_leaves : (∀ S ∈ [rA1.S0, rA3.S0, rA3.S1, rB1.S0, rB2.S0, rB2.S1, rB3.S0, rC3.S0, rC4.S0], refusedOk [] S.mem = true) ∧
    (∀ S ∈ [rA2.S0, rA2.S1], refusedOk [8] S.mem = true) ∧ ∀ S ∈ [rC1.S0, rC2.S0], refusedOk [48] S.mem = true := by decide +kernel

end

end ProverAsm.Runtime.X64.PoolInit
