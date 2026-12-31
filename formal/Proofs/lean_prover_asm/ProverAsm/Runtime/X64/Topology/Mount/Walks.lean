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
# `find_mountpoint`: the walks on its frame

Region `0` is the frame, `656` bytes below the entry's RSP and the return address, with RSP `8` above its base at a
directive and RBP `648`, so that the slot `-n(%rbp)` of the assembly is the offset `648 - n`. The other regions: a GOT
slot, the result (40 bytes, through the slot that holds its address), `OS_FUNCTIONS`, std's error table, `errno`, a byte
of the line.

The cuts are the loops' heads and the points where paths join. The names are those of the directive a walk starts at.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [95, 139, 143, 150, 163, 182, 192, 211, 217, 227, 242, 249, 255, 258, 260, 265, 270, 278, 310,
  343, 353, 371, 377, 382, 397, 406, 413, 415, 428, 437, 453, 466, 475, 491, 509, 518, 531, 551, 560, 573, 585, 619,
  633, 643, 656, 677, 687, 717, 727, 733, 736, 743, 750, 758]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets cuts 0 (wst [664, 8] [1] [(.rsp, .ptr 0 656)] [(gotLabel "malloc", 1)] [⟨1, 0, 8,
  .label "malloc"⟩])
sym_walk w14 := run code jumpTargets cuts 14 (wst [664, 16] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)]
  [(".Lanon.d74135bdccc798679365a46b1d65ca28.476", 1)] [⟨1, 0, 8, .lit 7310238724270485551⟩, ⟨1, 8, 8, .lit
  8389772277271455340⟩] [] [((.bin .and .W64 (.ptr 0 8) (.lit 15)), 1)])
sym_walk w86 := run code jumpTargets [88, 117] 86 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w88 := run code jumpTargets cuts 88 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "free", 1)] [⟨1, 0, 8, .label "free"⟩])
sym_walk w117 := run code jumpTargets cuts 117 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "malloc", 1)] [⟨1, 0, 8, .label "malloc"⟩])
sym_walk w95 := run code jumpTargets cuts 95 (wst [664, 40] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648), (.r14, .ptr 1
  0)])
sym_walk w128 := run code jumpTargets cuts 128 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w139 := run code jumpTargets cuts 139 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w143 := run code jumpTargets cuts 143 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "read", 1)] [⟨1, 0, 8, .label "read"⟩])
sym_walk w150 := run code jumpTargets cuts 150 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "read", 1)] [⟨1, 0, 8, .label "read"⟩])
sym_walk w155 := run code jumpTargets cuts 155 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "__errno_location", 1)] [⟨1, 0, 8, .label "__errno_location"⟩])
sym_walk w158 := run code jumpTargets cuts 158 (wst [664, 8, 24, 4] [2, 3] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648),
  (.rax, .ptr 3 0)] [("_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS", 1),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.71", 2)])
sym_walk w163 := run code jumpTargets cuts 163 (wst [664, 8, 24] [1, 2] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648), (.r13,
  .ptr 0 448)] [("_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS", 1),
  (".Lanon.d74135bdccc798679365a46b1d65ca28.71", 2)] [⟨1, 0, 8, .label ".Lanon.d74135bdccc798679365a46b1d65ca28.71"⟩,
  ⟨2, 16, 8, .label "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix14is_interrupted"⟩])
sym_walk w169 := run code jumpTargets cuts 169 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w182 := run code jumpTargets cuts 182 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w255 := run code jumpTargets cuts 255 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w260 := run code jumpTargets cuts 260 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w265 := run code jumpTargets cuts 265 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w299 := run code jumpTargets cuts 299 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w270 := run code jumpTargets cuts 270 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "memcpy", 1)] [⟨1, 0, 8, .label "memcpy"⟩])
sym_walk w276 := run code jumpTargets cuts 276 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w278 := run code jumpTargets cuts 278 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w310 := run code jumpTargets cuts 310 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w316 := run code jumpTargets cuts 316 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w717 := run code jumpTargets cuts 717 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w326 := run code jumpTargets cuts 326 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w428 := run code jumpTargets cuts 428 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w450 := run code jumpTargets cuts 450 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w466 := run code jumpTargets cuts 466 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w488 := run code jumpTargets cuts 488 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w509 := run code jumpTargets cuts 509 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w528 := run code jumpTargets cuts 528 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w551 := run code jumpTargets cuts 551 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w570 := run code jumpTargets cuts 570 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w585 := run code jumpTargets cuts 585 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w594 := run code jumpTargets cuts 594 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w600 := run code jumpTargets cuts 600 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w604 := run code jumpTargets cuts 604 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "bcmp", 1)] [⟨1, 0, 8, .label "bcmp"⟩])
sym_walk w612 := run code jumpTargets cuts 612 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w619 := run code jumpTargets cuts 619 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w633 := run code jumpTargets cuts 633 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w653 := run code jumpTargets cuts 653 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w674 := run code jumpTargets cuts 674 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w677 := run code jumpTargets cuts 677 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "bcmp", 1)] [⟨1, 0, 8, .label "bcmp"⟩])
sym_walk w685 := run code jumpTargets cuts 685 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w687 := run code jumpTargets cuts 687 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w693 := run code jumpTargets cuts 693 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w702 := run code jumpTargets cuts 702 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w758 := run code jumpTargets cuts 758 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w764 := run code jumpTargets cuts 764 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w774 := run code jumpTargets cuts 774 (wst [664, 40] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] []
  [((.load 0 592 8), 1, 0)])
sym_walk w727 := run code jumpTargets cuts 727 (wst [664, 40] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] []
  [((.load 0 592 8), 1, 0)])
sym_walk w743 := run code jumpTargets cuts 743 (wst [664, 40, 8] [2] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)]
  [(gotLabel "free", 2)] [⟨2, 0, 8, .label "free"⟩] [((.load 0 592 8), 1, 0)])
sym_walk w733 := run code jumpTargets cuts 733 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "free", 1)] [⟨1, 0, 8, .label "free"⟩])
sym_walk w736 := run code jumpTargets cuts 736 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "free", 1)] [⟨1, 0, 8, .label "free"⟩])
sym_walk w740 := run code jumpTargets cuts 740 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "close", 1)] [⟨1, 0, 8, .label "close"⟩])
sym_walk w750 := run code jumpTargets cuts 750 (wst [664, 8] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [(gotLabel
  "free", 1)] [⟨1, 0, 8, .label "free"⟩])
sym_walk w742 := run code jumpTargets cuts 742 (wst [664] [] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)])
sym_walk w491 := run code jumpTargets cuts 491 (wst [664, 1] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] [] [((.bin
  .add .W64 (.reg .r15) (.reg .rdx)), 1, 0)])
sym_walk w531 := run code jumpTargets cuts 531 (wst [664, 1] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] [] [((.bin
  .add .W64 (.reg .r15) (.bin .add .W64 (.reg .rcx) (.reg .r14))), 1, 0)])
sym_walk w573 := run code jumpTargets cuts 573 (wst [664, 1] [1] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)] [] [] [((.bin
  .add .W64 (.reg .r15) (.bin .add .W64 (.reg .rcx) (.reg .r14))), 1, 0)])
sym_walk w656 := run code jumpTargets cuts 656 (wst [664, 8, 1] [1, 2] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 648)]
  [(gotLabel "bcmp", 1)] [⟨1, 0, 8, .label "bcmp"⟩] [((.bin .add .W64 (.load 0 560 8) (.bin .add .W64 (.reg .rcx)
  (.reg .r14))), 2, 0)])

end ProverAsm.Runtime.Topo.Mount
