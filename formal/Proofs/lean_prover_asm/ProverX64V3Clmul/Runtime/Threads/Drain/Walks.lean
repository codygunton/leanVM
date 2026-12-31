module

public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain

/-!
# The walks of `parallel::drain` that leave the counter out (threads, step 1c)

`Runtime/X64/Drain/Walks.lean` walks `drain` with the whole `Pool` as one region, so each walk reads the counter, which
the other threads write, and its region holds `Pool::entry` and `Pool::exited`, which joining and leaving workers write
while `drain` runs. Here the `Pool`'s only region is the job's three words (offset 512, 24 bytes, read only), in the
walk from the entry alone, the one that reads them; RDI and RBX point 512 bytes below it, so the counter's first load
(directive 20) leaves the region. The later walks have the frame alone and RBX unknown. The walks stop before the
counter's five accesses (20, 48, 57, 84, 93), and each of those is stepped alone, with the counter's word as its only
region (`ctr20` to `ctr93`).

The leaves: `headT` stops at 20 (or 105, 110: no job, `TOPOLOGY` not set); `loadT` at a division (34, 39) or the
epilogue (96; or 113, no thread); `firstT` at 48; `claimT` at the call returning to 57 (or 96); `backT1`, `backT2` at
a division of the loop (70, 76) or 96; `nextT` at 84; `claim2T` at the call returning to 93 (or 96); `leaveT` at the
return; `hop1_eq`, `hop2_eq` from a 64-bit division to the code after the 32-bit one (40, 77), the state unchanged.
No walk is stuck, so no instruction but those five reaches the `Pool` outside the job's words.
-/

namespace ProverAsm.Threads.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- The entry: region 0 the 80 bytes below RSP and the return address, 1 the job's words, 2 `TOPOLOGY` (1 and 2 read
only). -/
def tHead : SState :=
  { init [88, 24, 20] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 (-512))] [(topologyLabel, 2)] with roRegions := [1, 2] }

/-- After a load of the counter, after a division of the loop, and at the epilogue: the frame alone. -/
def tLoop : SState := init [88] [(.rsp, .ptr 0 8)]

/-- After the first `lock xadd`: region 1 the trampoline's slot in the vtable (read only). -/
def tFirst : SState := { init [88, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 (-40))] with roRegions := [1] }

/-- At an access of the counter: the counter's word alone, RBX 128 bytes below it. -/
def tCtr : SState := init [8] [(.rbx, .ptr 0 (-128))]

/-- The cuts: the counter's five accesses, the divisions, the epilogue, and the three cases with no dispatch. -/
def tCuts : List Nat := [20, 34, 39, 48, 57, 70, 76, 84, 93, 96, 105, 110, 113]

end

set_option Elab.async false

sym_walk headT := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 0 tHead
sym_walk loadT := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 21 tLoop
sym_walk firstT := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 40 tLoop
sym_walk claimT := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 49 tFirst
sym_walk backT1 := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 58 tLoop
sym_walk nextT := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 77 tLoop
sym_walk claim2T := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 85 tLoop
sym_walk backT2 := run ParallelDrain.code ParallelDrain.jumpTargets tCuts 94 tLoop
sym_walk leaveT := run ParallelDrain.code ParallelDrain.jumpTargets [] 96 tLoop

/-- The 64-bit divisions jump to the code after the 32-bit ones, the state as it was. -/
public theorem hop1_eq : run ParallelDrain.code ParallelDrain.jumpTargets [40] 35 tLoop = some [⟨[], tLoop, .at 40⟩] := by
  decide +kernel

public theorem hop2_eq : run ParallelDrain.code ParallelDrain.jumpTargets [77] 71 tLoop = some [⟨[], tLoop, .at 77⟩] := by
  decide +kernel

/-! The five accesses of the counter, each one instruction: the loads at 20, 57 and 93, the `lock xadd` at 48 and 84. -/

sym_walk ctr20 := run ParallelDrain.code ParallelDrain.jumpTargets [21] 20 tCtr
sym_walk ctr48 := run ParallelDrain.code ParallelDrain.jumpTargets [49] 48 tCtr
sym_walk ctr57 := run ParallelDrain.code ParallelDrain.jumpTargets [58] 57 tCtr
sym_walk ctr84 := run ParallelDrain.code ParallelDrain.jumpTargets [85] 84 tCtr
sym_walk ctr93 := run ParallelDrain.code ParallelDrain.jumpTargets [94] 93 tCtr

end ProverAsm.Threads.DrainWalk
