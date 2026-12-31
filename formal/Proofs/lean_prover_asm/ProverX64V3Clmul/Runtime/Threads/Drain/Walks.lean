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
the other threads write. Here the `Pool` region starts after the counter (offset 136; `drain` reads nothing of the
`Pool` below it but the counter), and RBX and RDI point 136 bytes below its base, so every access to the counter
(directives 20, 48, 57, 84, 93) leaves the region: the walks stop before them, and each of those five instructions is
stepped alone, from whatever memory it finds (`ctr20` to `ctr93`, the whole `Pool` as one region).

The leaves: `headT` stops at 20 (or 105, 110: no job, `TOPOLOGY` not set); `loadT` at a division (34, 39) or the
epilogue (96; or 113, no thread); `firstT` at 48; `claimT` at the call returning to 57 (or 96); `backT1`, `backT2` at
a division of the loop (70, 76) or 96; `nextT` at 84; `claim2T` at the call returning to 93 (or 96). No walk is stuck,
so no instruction but those five reaches the `Pool` below offset 136.
-/

namespace ProverAsm.Threads.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- The entry: region 0 the 80 bytes below RSP and the return address, 1 the `Pool` from offset 136, 2 `TOPOLOGY`. -/
def tHead : SState :=
  { init [88, 504, 20] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 (-136))] [(topologyLabel, 2)] with roRegions := [2] }

/-- After a load of the counter, and after a division of the loop. -/
def tLoop : SState := init [88, 504] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-136))]

/-- After the first `lock xadd`: region 2 the trampoline's slot in the vtable (read only). -/
def tFirst : SState :=
  { init [88, 504, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-136)), (.r13, .ptr 2 (-40))] with roRegions := [2] }

/-- At an access of the counter: the whole `Pool` as region 1, RBX at its base. -/
def tCtr : SState := init [88, 640] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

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

/-! The five accesses of the counter, each one instruction: the loads at 20, 57 and 93, the `lock xadd` at 48 and 84. -/

sym_walk ctr20 := run ParallelDrain.code ParallelDrain.jumpTargets [21] 20 tCtr
sym_walk ctr48 := run ParallelDrain.code ParallelDrain.jumpTargets [49] 48 tCtr
sym_walk ctr57 := run ParallelDrain.code ParallelDrain.jumpTargets [58] 57 tCtr
sym_walk ctr84 := run ParallelDrain.code ParallelDrain.jumpTargets [85] 84 tCtr
sym_walk ctr93 := run ParallelDrain.code ParallelDrain.jumpTargets [94] 93 tCtr

end ProverAsm.Threads.DrainWalk
