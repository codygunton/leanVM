module

public import ProverAsm.Runtime.X64.Topology.HashSet.State
public meta import ProverAsm.Runtime.X64.Topology.HashSet.State
public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit
public import Bridge.Elf.X64.Basic
public meta import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `find_mountpoint`: the walks that only read

The searches for a line feed, a space or a comma, and the steps between them that touch registers only (`roS` of
`PerfCores/ScanKit.lean`). A walk that reads has region `0`, one or 16 bytes at the address the code computes; the
16-byte loops also have the three constants of the comparison.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The cuts. -/
def scuts : List Nat := [95, 139, 143, 150, 163, 182, 192, 211, 217, 227, 242, 249, 255, 258, 260, 265, 270, 278, 310,
  343, 353, 371, 377, 382, 397, 406, 413, 415, 428, 437, 453, 466, 475, 491, 509, 518, 531, 551, 560, 573, 585, 619,
  633, 643, 656, 677, 687, 717, 727, 733, 736, 743, 750, 758]

end

set_option Elab.async false

sym_walk s192 := run code jumpTargets scuts 192 (roS [1] [] [] [((.bin .add .W64 (.reg .r13) (.reg .rcx)), 0, 0)] [])
sym_walk s211 := run code jumpTargets scuts 211 (roS [1] [] [] [((.bin .add .W64 (.reg .r13) (.reg .rcx)), 0, 0)] [])
sym_walk s217 := run code jumpTargets scuts 217 (roS [] [] [] [] [])
sym_walk s227 := run code jumpTargets scuts 227 (roS [16, 16, 16, 16] [(".LCPI1115_0", 1), (".LCPI1115_1", 2),
  (".LCPI1115_2", 3)] [] [((.bin .add .W64 (.reg .r13) (.reg .rax)), 0, 0)] [])
sym_walk s242 := run code jumpTargets scuts 242 (roS [] [] [] [] [])
sym_walk s249 := run code jumpTargets scuts 249 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rcx)), 0, 0)] [])
sym_walk s258 := run code jumpTargets scuts 258 (roS [] [] [] [] [])
sym_walk s343 := run code jumpTargets scuts 343 (roS [] [] [] [] [])
sym_walk s353 := run code jumpTargets scuts 353 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])
sym_walk s371 := run code jumpTargets scuts 371 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])
sym_walk s377 := run code jumpTargets scuts 377 (roS [] [] [] [] [])
sym_walk s382 := run code jumpTargets scuts 382 (roS [16, 16, 16, 16] [(".LCPI1115_3", 1), (".LCPI1115_4", 2),
  (".LCPI1115_2", 3)] [] [((.bin .add .W64 (.reg .rcx) (.reg .rsi)), 0, 0)] [])
sym_walk s397 := run code jumpTargets scuts 397 (roS [] [] [] [] [])
sym_walk s406 := run code jumpTargets scuts 406 (roS [1] [] [] [((.bin .add .W64 (.reg .rdx) (.reg .rdi)), 0, 0)] [])
sym_walk s413 := run code jumpTargets scuts 413 (roS [] [] [] [] [])
sym_walk s415 := run code jumpTargets scuts 415 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])
sym_walk s437 := run code jumpTargets scuts 437 (roS [1] [] [] [((.bin .add .W64 (.reg .r15) (.reg .rdx)), 0, 0)] [])
sym_walk s453 := run code jumpTargets scuts 453 (roS [1] [] [] [((.bin .add .W64 (.reg .r15) (.reg .rdx)), 0, 0)] [])
sym_walk s475 := run code jumpTargets scuts 475 (roS [1] [] [] [((.bin .add .W64 (.reg .r15) (.reg .rdx)), 0, 0)] [])
sym_walk s518 := run code jumpTargets scuts 518 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rcx)), 0, 0)] [])
sym_walk s560 := run code jumpTargets scuts 560 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rcx)), 0, 0)] [])
sym_walk s643 := run code jumpTargets scuts 643 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rcx)), 0, 0)] [])

end ProverAsm.Runtime.Topo.Mount
