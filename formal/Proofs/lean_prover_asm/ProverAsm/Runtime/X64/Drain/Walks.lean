module

public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain

/-!
# The walks of the pinned `parallel::drain`

Runs of the symbolic executor over `drain`'s code (`Pool.ParallelDrain.code`), between its divisions and its calls of
the trampoline. The code has two copies of its loop's body: the first range of tasks, and each range after it.

- `headW`: from the entry to the first division (directive 34 with 64 bits, 39 with 32 bits), or with no task left to
the epilogue (96);
- `firstW`: from the first quotient (40) to the first call, which returns to 57;
- `backW1`, `backW2`: from the return of a call (57, 93) to the next division (70, 76) or the epilogue;
- `nextW`: from that quotient (77) to the next call, which returns to 93;
- `leaveW`: the epilogue.

`hop1_eq` and `hop2_eq` go from a 64-bit division to the code that both divisions of a loop's copy reach.
-/

namespace ProverAsm.Runtime.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- The entry: region 0 the 80 bytes below RSP and the return address, 1 the `Pool`, 2 `TOPOLOGY` (read only). -/
def sHead : SState :=
  { init [88, 640, 20] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)] [(topologyLabel, 2)] with roRegions := [2] }

/-- After the first division: region 2 the trampoline's slot in the vtable (read only). -/
def sFirst : SState :=
  { init [88, 640, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r13, .ptr 2 (-40))] with roRegions := [2] }

/-- At the return of a call, and after a later division. -/
def sLoop : SState := init [88, 640] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- At the epilogue. -/
def sLeave : SState := init [88] [(.rsp, .ptr 0 8)]

/-- The walks stop at the divisions, at the epilogue, and at the code of the three cases that no dispatch has: no job
(105), `TOPOLOGY` not initialized (110), no thread (113). -/
def drainCuts : List Nat := [34, 39, 70, 76, 96, 105, 110, 113]

end

set_option Elab.async false

sym_walk headW := run ParallelDrain.code ParallelDrain.jumpTargets drainCuts 0 sHead
sym_walk firstW := run ParallelDrain.code ParallelDrain.jumpTargets drainCuts 40 sFirst
sym_walk backW1 := run ParallelDrain.code ParallelDrain.jumpTargets drainCuts 57 sLoop
sym_walk backW2 := run ParallelDrain.code ParallelDrain.jumpTargets drainCuts 93 sLoop
sym_walk nextW := run ParallelDrain.code ParallelDrain.jumpTargets drainCuts 77 sLoop
sym_walk leaveW := run ParallelDrain.code ParallelDrain.jumpTargets [] 96 sLeave

public section

/-- The 64-bit divisions jump to the code after the 32-bit ones. -/
theorem hop1_eq : run ParallelDrain.code ParallelDrain.jumpTargets [40] 35 sFirst = some [⟨[], sFirst, .at 40⟩] := by
  decide +kernel

theorem hop2_eq : run ParallelDrain.code ParallelDrain.jumpTargets [77] 71 sLoop = some [⟨[], sLoop, .at 77⟩] := by
  decide +kernel

/-- The state `S` has the six callee-saved registers of its walk's start in the frame. -/
@[expose] def pushes (S : SState) : Prop := ∀ i < 8, findWrite 0 (32 + i) S.mem = some (.reg .rbx, i) ∧
  findWrite 0 (40 + i) S.mem = some (.reg .r12, i) ∧ findWrite 0 (48 + i) S.mem = some (.reg .r13, i) ∧
  findWrite 0 (56 + i) S.mem = some (.reg .r14, i) ∧ findWrite 0 (64 + i) S.mem = some (.reg .r15, i) ∧
  findWrite 0 (72 + i) S.mem = some (.reg .rbp, i)

instance (S : SState) : Decidable (pushes S) := by unfold pushes; infer_instance

/-- Every write of `S` is in the first `n` bytes of region 0, or in the counter. -/
@[expose] def writes (n : Nat) (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ n)) || (w.r == 1 && w.off == 128 && w.n == 8)

/-- Every write of `S` is in the 80 bytes of the frame. -/
@[expose] def framed (S : SState) : Bool := S.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 80)

theorem entry_zero : ParallelDrain.entryOffset = 0 := by decide +kernel

theorem div_at : ParallelDrain.code[34]? = some (divDir .W64 .r12) ∧ ParallelDrain.code[39]? = some (divDir .W32 .r12) ∧
    ParallelDrain.code[70]? = some (divDir .W64 .r12) ∧ ParallelDrain.code[76]? = some (divDir .W32 .r12) := by
  decide +kernel

end

end ProverAsm.Runtime.DrainWalk
