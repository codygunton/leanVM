module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public import Elf.X64.Sym.Div
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# A task's head and end, run by the symbolic executor (x86-64)

- `wTsk` (`84 → 104`, `112`): `held`, and which division. `wR64`, `wR32`: after the division, the round and the task's words in the frame. `wLay`: the call of `Witness::layer`.
- `wSlt` (`124 → 128`): the payloads' pointer. `wFin` (`1863 → 84`, `1869`): the next task, or the claim's end.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.ProverPartClosure1

@[expose] public section

/-- At `84`: the frame; the closure's words, the layer, the witness, the slot. -/
def tskT : Tp where
  f0 := 320
  sz := [24, 32, 88, 72]
  ro := [1, 2, 3, 4]
  regs := [(.rdx, .lit 1)]
  aliases := [(.reg .r13, 1, 0), (.load 1 0 8, 2, 0), (.load 2 24 8, 3, 0), (.reg .rbx, 4, 0)]

/-- After the division, RAX the quotient: the frame; the layer, the round. -/
def rndT : Tp where
  f0 := 320
  sz := [32, 8]
  ro := [1, 2]
  aliases := [(.reg .rcx, 1, 0), (adS (.load 1 8 8) (.bin .mul .W64 (.reg .rax) (.lit 8)), 2, 0)]

/-- At `1863`: the frame's first words. -/
def smT2 : Tp where
  f0 := 320

/-- At `124`: the slot. -/
def sltT : Tp where
  f0 := 32
  sz := [72]
  ro := [1]
  aliases := [(.reg .rbx, 1, 0)]

end

set_option Elab.async false

sym_walk wTsk := runZ code jumps [104, 112, 1966] 0 84 tskT.tpl.S
sym_walk wR64 := runZ code jumps [123, 1961] 0 105 rndT.tpl.S
sym_walk wR32 := runZ code jumps [123, 1961] 0 113 rndT.tpl.S
sym_walk wLay := run code jumps [] 123 callS
sym_walk wSlt := runZ code jumps [128] 0 124 sltT.tpl.S
sym_walk wFin := runZ code jumps [84, 1869] 0 1863 smT2.tpl.S

public section

/-- `Layer::held` as the code computes it. -/
@[expose] def heldS : Sym := adS (.load 3 80 8) (.ite (.cmp .ult .W64 (.load 3 80 8) (.bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 3 64 1))) (.lit 9))) (.lit 1) (.lit 0))

theorem tsk_regs : (∀ S ∈ [wTsk.S1, wTsk.S2], keepBut S [.rax, .rcx, .rdx, .rsi, .rdi] = true ∧ S.reg .rcx = some (.load 1 0 8) ∧ S.reg .rdx = some (.lit 0) ∧ S.reg .rsi = some heldS ∧
    S.reg .rdi = some (.load 2 24 8) ∧ writesWithin S [(0, 0, 8), (0, 24, 32)] = true ∧ loadSym S.mem 0 0 8 = .load 4 56 8 ∧ loadSym S.mem 0 24 8 = .load 4 64 8) ∧
    wTsk.S1.reg .rax = some (.un .trunc .W32 (.reg .r14)) ∧ wTsk.S2.reg .rax = some (.reg .r14) := by heavy_decide

theorem rnd_regs : ∀ S ∈ [wR64.S0, wR32.S1], keepBut S [.rcx, .rsi] = true ∧ S.reg .rsi = some (.load 2 0 8) ∧ writesWithin S [(0, 304, 320)] = true ∧
    loadSym S.mem 0 304 8 = adS (.reg .r14) (.lit 1) ∧ loadSym S.mem 0 312 8 = .reg .r14 := by heavy_decide

theorem lay_ok : callOk wLay.S0 = true := by heavy_decide

theorem slt_regs : keepBut wSlt.S0 [.rax, .r12, .r13, .r14] = true ∧ wSlt.S0.mem = [] ∧ wSlt.S0.reg .rax = some (.lit 0) ∧ wSlt.S0.reg .r12 = some (.load 1 8 8) ∧
    wSlt.S0.reg .r13 = some (.reg .rax) ∧ wSlt.S0.reg .r14 = some (.load 1 16 8) := by heavy_decide

theorem fin_regs : keepBut wFin.S0 [.rax, .rbx, .rdx, .r14] = true ∧ wFin.S0.mem = [] ∧ wFin.S0.reg .rbx = some (.load 0 16 8) ∧ wFin.S0.reg .rdx = some (.lit 1) ∧
    wFin.S0.reg .r14 = some (.load 0 304 8) := by heavy_decide

theorem div64_at : ProverPartClosure1.code[104]? = some (divDir .W64 .rsi) ∧ ProverPartClosure1.code[112]? = some (divDir .W32 .rsi) := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
