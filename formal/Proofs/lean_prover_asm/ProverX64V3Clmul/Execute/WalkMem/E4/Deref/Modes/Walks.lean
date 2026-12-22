module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' walks (`Modes.States`)

`w<i>` runs from directive `i` (a cut or a call's return) to the next cuts and exits (the bumps
`5262`, the error exit `7658`). Every call and the joins before `panic_bounds_check` (`8085`,
`8376`) are cuts, so that a walk has no call (its environment has one return address); `wC<i>` runs
from the call (or the join) `i` to it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

/-! ## The dispatch -/

sym_walk w4854 := run code jt [4870, 4926, 4981, 5190, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4854 sNone

/-! ## `Cell` -/

sym_walk w4981 := run code jt [5007, 5190, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4981 (sRead .r13)
sym_walk w5190 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5190 (sRead .r15)
sym_walk w6938 := run code jt [5007, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6938 sNone
sym_walk w6950 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6950 sNone
sym_walk w5007 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5007 (sPut .r15)
sym_walk w5216 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5216 (sPut .r13)
sym_walk w6869 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6869 sNone
sym_walk w6914 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6914 sNone
sym_walk w6970 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6970 sNone
sym_walk w5260 := run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5260 sNone

/-! ## `Pc` -/

sym_walk w6817 := run code jt [4870, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6817 sNone
sym_walk w4870 := run code jt [4899, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4870 (sPowK (kLoOf (.un .trunc .W32 (.reg .r13))))
sym_walk w4899 := run code jt [4907, 5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4899 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4907 := run code jt [4907, 5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4907 (sSlotM .rdx .rdi)
sym_walk w5051 := run code jt [5053, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5051 sNone
sym_walk w5053 := run code jt [5074, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5053 sPowB
sym_walk w6837 := run code jt [5074, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6837 sNone
sym_walk w5074 := run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5074 sPutA2
sym_walk w6776 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6776 sNone
sym_walk w5113 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5113 sNone

/-! ## `Fp` -/

sym_walk w6827 := run code jt [4926, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6827 sNone
sym_walk w4926 := run code jt [4956, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4926 (sPowK (kLoOf (.load 0 56 8)))
sym_walk w4956 := run code jt [4964, 5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4956 (sTag .r9 .rdi [(.r11, .ptr 2 0)])
sym_walk w4964 := run code jt [4964, 5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4964 (sSlotM .rdx .rdi)
sym_walk w5120 := run code jt [5122, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5120 sNone
sym_walk w5122 := run code jt [5143, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5122 sPowB
sym_walk w6843 := run code jt [5143, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6843 sNone
sym_walk w5143 := run code jt [5262, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5143 sPutA2
sym_walk w6797 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6797 sNone
sym_walk w5182 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5182 sNone

/-! ## The calls and the panics: one walk each, from the call (or the panic's join) -/

sym_walk wC5043 := run code jt [] 5043 sNone
sym_walk wC5050 := run code jt [] 5050 sNone
sym_walk wC5112 := run code jt [] 5112 sNone
sym_walk wC5119 := run code jt [] 5119 sNone
sym_walk wC5181 := run code jt [] 5181 sNone
sym_walk wC5259 := run code jt [] 5259 sNone
sym_walk wC6775 := run code jt [] 6775 sNone
sym_walk wC6796 := run code jt [] 6796 sNone
sym_walk wC6816 := run code jt [] 6816 sNone
sym_walk wC6826 := run code jt [] 6826 sNone
sym_walk wC6836 := run code jt [] 6836 sNone
sym_walk wC6842 := run code jt [] 6842 sNone
sym_walk wC6868 := run code jt [] 6868 sNone
sym_walk wC6913 := run code jt [] 6913 sNone
sym_walk wC6937 := run code jt [] 6937 sNone
sym_walk wC6949 := run code jt [] 6949 sNone
sym_walk wC6969 := run code jt [] 6969 sNone
sym_walk wC8085 := run code jt [] 8085 sNone
sym_walk wC8376 := run code jt [] 8376 sNone

/-! ## The leaves' facts -/

public theorem call_leaves : ∀ S ∈ [wC5043.S0, wC5050.S0, wC5112.S0, wC5119.S0, wC5181.S0,
    wC5259.S0, wC6775.S0, wC6796.S0, wC6816.S0, wC6826.S0, wC6836.S0, wC6842.S0, wC6868.S0,
    wC6913.S0, wC6937.S0, wC6949.S0, wC6969.S0], callLeaf S = true := by
  decide +kernel

/-- Past `Mem::link` (`5260`): RSI the `Mem`, R13 and R15 kept, no store. -/
public theorem w5260_leaf : w5260.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w5260.S0 [] = true ∧
    w5260.S0.reg .rsi = some (.ptr 2 0) ∧ w5260.S0.reg .r13 = some (.reg .r13) ∧
    w5260.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

/-- The dispatch's leaves: RSP at `R`; no store but the panic's `960(%rsp)`. -/
public theorem d_leaves : (∀ S ∈ [w4854.S0, w4854.S1, w4854.S2, w4854.S3, w4854.S4, w4854.S5,
      w4854.S6, w4854.S7, w4854.S8], S.reg .rsp = some (.ptr 0 8)) ∧
    (∀ S ∈ [w4854.S0, w4854.S2, w4854.S3, w4854.S4, w4854.S5, w4854.S6, w4854.S8],
      writesWithin S [] = true) ∧
    writesWithin w4854.S1 [(0, 968, 976)] = true ∧ writesWithin w4854.S7 [(0, 968, 976)] = true := by
  decide +kernel

/-- `Cell`'s leaves of the dispatch (`5259`, `5190`, `4981`): R11 the `Mem`, R13 `a2` (R14's low 32
bits), R15 `a3` (R10's), RBX R10; at `Mem::link`'s call RDI the `Mem`, ESI `a2`, EDX `a3`. -/
public theorem d_cell : (∀ S ∈ [w4854.S3, w4854.S4, w4854.S5], S.reg .r11 = some (.ptr 2 0) ∧
      S.reg .r13 = some (.un .trunc .W32 (.reg .r14)) ∧ S.reg .r14 = some (.reg .r14) ∧
      S.reg .r15 = some (.un .trunc .W32 (.reg .r10)) ∧ S.reg .r10 = some (.reg .r10) ∧
      S.reg .rbx = some (.reg .r10) ∧ S.reg .rax = some (.load 2 736 8)) ∧
    w4854.S3.reg .rdi = some (.ptr 2 0) ∧ w4854.S3.reg .rsi = some (.un .trunc .W32 (.reg .r14)) ∧
    w4854.S3.reg .rdx = some (.un .trunc .W32 (.reg .r10)) := by
  decide +kernel

/-- Back from `GPow::extend` (`6817`, `6827`): at the start (`S0`) R11 the `Mem`, the registers but
R11, RSI and RSP kept, no store; at the panic (`S1`) the panic's slot at `960(%rsp)`. -/
public theorem ret_leaves :
    (w6817.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6817.S0 [] = true ∧
      w6817.S0.reg .r11 = some (.ptr 2 0) ∧
      ∀ r, r ≠ .r11 → r ≠ .rsi → r ≠ .rsp → w6817.S0.reg r = some (.reg r)) ∧
    (w6817.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6817.S1 [(0, 968, 976)] = true) ∧
    (w6827.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6827.S0 [] = true ∧
      w6827.S0.reg .r11 = some (.ptr 2 0) ∧
      ∀ r, r ≠ .r11 → r ≠ .rsi → r ≠ .rsp → w6827.S0.reg r = some (.reg r)) ∧
    (w6827.S1.reg .rsp = some (.ptr 0 8) ∧ writesWithin w6827.S1 [(0, 968, 976)] = true) := by
  refine ⟨⟨?_, ?_, ?_, fun r h1 h2 h3 ↦ ?_⟩, ?_, ⟨?_, ?_, ?_, fun r h1 h2 h3 ↦ ?_⟩, ?_⟩
  all_goals first
    | decide +kernel
    | (cases r <;> first | exact absurd rfl ‹_› | decide +kernel)

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
