module

public import ProverAsm.Prove.Exec.G6.Base
public meta import ProverAsm.Prove.Exec.G6.Base
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Prove.Exec.G8.Open
public meta import ProverAsm.Prove.Exec.G8.Open

/-!
# `cpu::prove_execution`, piece G9a: `GrindFailed`, the drops and the return

From `pcs::open`'s return (directive 6457, assembly line 106847) to the return (`.LBB325_12`, 60, and `retq`, 68):
`pcs::open` failed a grind (AL `0`'s other side, `.LBB325_983` is G9b's): `Err(ProveError::GrindFailed)` (the tag
`2^63 + 4`) written at the result, then the drops every path shares: the ring-switch claims at `848(%rsp)` (each
claim's point and `s_hat` buffers, `into_pcs_claims`' block), the `StackClaim`s at `296` (each claim's point), the
point at `136` (when RBP, its length, is not `0`), the output weights at `88`, the input weights at `472`, the table
claims at `816` (each table's point and values), the bus's claims at `344`, its forms at `368`
(`drop_glue::<[Vec<BusForm>; 3]>`) and their block at `96`, four more buffers (`1264`, `1288`, `1312`, `1200`), the
`Vec<Vec<_>>` at `1224`, then (the tail G9b joins at `.LBB325_1065`, 6769) the pair at `1848` and the layout at `1896`
(their drop glues), and the epilogue.

Every `free` returns to a cut; each loop over a `Vec`'s elements has its head and its `free`s' returns as cuts, its
element a region (`15`, `loopT`). The edge checks are `leafOk`'s: each leaf against the cut its stop names
(`tpl`), the ghosts read off the leaf (`autoσ`).

Ghosts: `99` `pcs::open`'s result, `103` RBP; the loops' element, count and buffer: the ring-switch claims `100`
to `102`, the `StackClaim`s `104` to `106`, the table claims `107` to `109`, the `Vec<Vec<_>>` at `1224` `111` to
`113`; `110` the forms' block (`96(%rsp)`).
-/

namespace ProverAsm.Prove.Exec.G9

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec.G6

set_option Elab.async false

@[expose] public section

/-- RBP, `72(%rsp)`: the point at `136`'s length. -/
def rbpR : List (Reg64 × Sym) := [(.rbp, .var 103)]

/-- A loop over a `Vec`'s elements of `sz` bytes: R15 `o` bytes into the element (region `15`, ghost `g`), R14 the
elements left (`cnt`), RBX the buffer (`buf`). -/
def loopT (i o sz g cnt buf : Nat) (more : List (Reg64 × Sym)) (ret : Nat) : Cut2 :=
  mk i ([(.r15, .ptr 15 o), (.r14, .var cnt), (.rbx, .var buf)] ++ more) [(g, sz)] (born := [15]) (ret := ret)

def c6457 : Cut2 := G8.c6457

def c6472 : Cut2 := loopT 6472 32 48 100 101 102 rbpR 6477
def c6477 : Cut2 := loopT 6477 32 48 100 101 102 rbpR 6482
def c6482 : Cut2 := loopT 6482 32 48 100 101 102 rbpR 0
def c6542 : Cut2 := mk 6542 ((.rbx, .var 102) :: rbpR) (ret := 6547)
def c6547 : Cut2 := mk 6547 (rbpR) (ret := 0)
def c6558 : Cut2 := loopT 6558 8 56 104 105 106 rbpR 6563
def c6563 : Cut2 := loopT 6563 8 56 104 105 106 rbpR 0
def c6564 : Cut2 := mk 6564 ((.rbx, .var 106) :: rbpR) (ret := 6569)
def c6569 : Cut2 := mk 6569 (rbpR) (ret := 6574)
def c6574 : Cut2 := mk 6574 ([]) (ret := 6579)
def c6579 : Cut2 := mk 6579 ([]) (ret := 6584)
def c6584 : Cut2 := mk 6584 ([]) (ret := 0)
def c6595 : Cut2 := loopT 6595 32 48 107 108 109 [] 6600
def c6600 : Cut2 := loopT 6600 32 48 107 108 109 [] 6605
def c6605 : Cut2 := loopT 6605 32 48 107 108 109 [] 0
def c6606 : Cut2 := mk 6606 ([(.rbx, .var 109)]) (ret := 6611)
def c6611 : Cut2 := mk 6611 ([]) (ret := 6617)
def c6617 : Cut2 := mk 6617 ([(.rbx, .var 110)]) (ret := 6620)
def c6620 : Cut2 := mk 6620 ([(.rbx, .var 110)]) (ret := 6622)
def c6622 : Cut2 := mk 6622 ([]) (ret := 6626)
def c6626 : Cut2 := mk 6626 ([]) (ret := 6631)
def c6631 : Cut2 := mk 6631 ([]) (ret := 6636)
def c6636 : Cut2 := mk 6636 ([]) (ret := 6641)
def c6641 : Cut2 := mk 6641 ([]) (ret := 0)
def c6652 : Cut2 := loopT 6652 8 24 111 112 113 [] 6657
def c6657 : Cut2 := loopT 6657 8 24 111 112 113 [] 0
def c6658 : Cut2 := mk 6658 ([(.rbx, .var 113)]) (ret := 6769)
def c6769 : Cut2 := mk 6769 ([]) (ret := 6772)
def c6772 : Cut2 := mk 6772 ([]) (ret := 6774)
def c6774 : Cut2 := mk 6774 ([]) (ret := 0)
def c60 : Cut2 := mk 60 ([]) (ret := 0)

def c6489 : Cut2 := mk 6489 (rbpR) (ret := 6492)

/-- What a callee writes, by the directive it returns to: `memcpy` the `ProverState`'s copy at `480`, `into_proof`
that copy and its result at `1344`, the drop glues their objects (`368`, `1848`, `1896`); `free` none. -/
def clim : Nat → List (Nat × Nat × Nat)
  | 6489 => [(0, 488, 776)]
  | 6492 => [(0, 488, 776), (0, 1352, 1376)]
  | 6620 => [(0, 376, 448)]
  | 6752 => [(0, 376, 448)]
  | 6772 => [(0, 1856, 1904)]
  | 6774 => [(0, 1904, 2112)]
  | _ => []

/-- The jumps G9a's walks take. -/
def jt : List (Nat × Nat) := [(6458, 6483), (6465, 6542), (6467, 6472), (6471, 6542), (6474, 6477), (6479, 6468), (6482, 6468), (6544, 6547), (6551, 6564), (6553, 6558), (6557, 6564), (6560, 6554), (6563, 6554), (6566, 6569), (6572, 6574), (6576, 6579), (6581, 6584), (6588, 6606), (6590, 6595), (6594, 6606), (6597, 6600), (6602, 6591), (6605, 6591), (6608, 6611), (6614, 6617), (6623, 6626), (6628, 6631), (6633, 6636), (6638, 6641), (6645, 6658), (6647, 6652), (6651, 6658), (6654, 6648), (6657, 6648), (6660, 6769), (6662, 6767), (6774, 60)]

def cuts : List Nat := [6457, 6472, 6477, 6482, 6542, 6547, 6558, 6563, 6564, 6569, 6574, 6579, 6584, 6595, 6600, 6605, 6606, 6611, 6617, 6620, 6622, 6626, 6631, 6636, 6641, 6652, 6657, 6658, 6769, 6772, 6774, 60]

def tpl : Nat → Option Cut2
  | 6489 => some c6489
  | 6457 => some c6457
  | 6472 => some c6472
  | 6477 => some c6477
  | 6482 => some c6482
  | 6542 => some c6542
  | 6547 => some c6547
  | 6558 => some c6558
  | 6563 => some c6563
  | 6564 => some c6564
  | 6569 => some c6569
  | 6574 => some c6574
  | 6579 => some c6579
  | 6584 => some c6584
  | 6595 => some c6595
  | 6600 => some c6600
  | 6605 => some c6605
  | 6606 => some c6606
  | 6611 => some c6611
  | 6617 => some c6617
  | 6620 => some c6620
  | 6622 => some c6622
  | 6626 => some c6626
  | 6631 => some c6631
  | 6636 => some c6636
  | 6641 => some c6641
  | 6652 => some c6652
  | 6657 => some c6657
  | 6658 => some c6658
  | 6769 => some c6769
  | 6772 => some c6772
  | 6774 => some c6774
  | 60 => some c60
  | _ => none

/-- The loops' heads: a leaf there is at the next element. -/
def heads : List Nat := [6472, 6558, 6595, 6652]

/-! ## The walks -/

sym_walk w6457 := run code jt cuts c6457.i c6457.S
sym_walk w6472 := run code jt cuts c6472.i c6472.S
sym_walk w6477 := run code jt cuts c6477.i c6477.S
sym_walk w6482 := run code jt cuts c6482.i c6482.S
sym_walk w6542 := run code jt cuts c6542.i c6542.S
sym_walk w6547 := run code jt cuts c6547.i c6547.S
sym_walk w6558 := run code jt cuts c6558.i c6558.S
sym_walk w6563 := run code jt cuts c6563.i c6563.S
sym_walk w6564 := run code jt cuts c6564.i c6564.S
sym_walk w6569 := run code jt cuts c6569.i c6569.S
sym_walk w6574 := run code jt cuts c6574.i c6574.S
sym_walk w6579 := run code jt cuts c6579.i c6579.S
sym_walk w6584 := run code jt cuts c6584.i c6584.S
sym_walk w6595 := run code jt cuts c6595.i c6595.S
sym_walk w6600 := run code jt cuts c6600.i c6600.S
sym_walk w6605 := run code jt cuts c6605.i c6605.S
sym_walk w6606 := run code jt cuts c6606.i c6606.S
sym_walk w6611 := run code jt cuts c6611.i c6611.S
sym_walk w6617 := run code jt cuts c6617.i c6617.S
sym_walk w6620 := run code jt cuts c6620.i c6620.S
sym_walk w6622 := run code jt cuts c6622.i c6622.S
sym_walk w6626 := run code jt cuts c6626.i c6626.S
sym_walk w6631 := run code jt cuts c6631.i c6631.S
sym_walk w6636 := run code jt cuts c6636.i c6636.S
sym_walk w6641 := run code jt cuts c6641.i c6641.S
sym_walk w6652 := run code jt cuts c6652.i c6652.S
sym_walk w6657 := run code jt cuts c6657.i c6657.S
sym_walk w6658 := run code jt cuts c6658.i c6658.S
sym_walk w6769 := run code jt cuts c6769.i c6769.S
sym_walk w6772 := run code jt cuts c6772.i c6772.S
sym_walk w6774 := run code jt cuts c6774.i c6774.S
sym_walk w60 := run code jt cuts c60.i c60.S

/-! ## The edge checks -/

theorem w6457_ok : (leavesOf w6457).all (leafOk c6457 tpl heads clim) = true := by
  decide +kernel

theorem w6472_ok : (leavesOf w6472).all (leafOk c6472 tpl heads clim) = true := by
  decide +kernel

theorem w6477_ok : (leavesOf w6477).all (leafOk c6477 tpl heads clim) = true := by
  decide +kernel

theorem w6482_ok : (leavesOf w6482).all (leafOk c6482 tpl heads clim) = true := by
  decide +kernel

theorem w6542_ok : (leavesOf w6542).all (leafOk c6542 tpl heads clim) = true := by
  decide +kernel

theorem w6547_ok : (leavesOf w6547).all (leafOk c6547 tpl heads clim) = true := by
  decide +kernel

theorem w6558_ok : (leavesOf w6558).all (leafOk c6558 tpl heads clim) = true := by
  decide +kernel

theorem w6563_ok : (leavesOf w6563).all (leafOk c6563 tpl heads clim) = true := by
  decide +kernel

theorem w6564_ok : (leavesOf w6564).all (leafOk c6564 tpl heads clim) = true := by
  decide +kernel

theorem w6569_ok : (leavesOf w6569).all (leafOk c6569 tpl heads clim) = true := by
  decide +kernel

theorem w6574_ok : (leavesOf w6574).all (leafOk c6574 tpl heads clim) = true := by
  decide +kernel

theorem w6579_ok : (leavesOf w6579).all (leafOk c6579 tpl heads clim) = true := by
  decide +kernel

theorem w6584_ok : (leavesOf w6584).all (leafOk c6584 tpl heads clim) = true := by
  decide +kernel

theorem w6595_ok : (leavesOf w6595).all (leafOk c6595 tpl heads clim) = true := by
  decide +kernel

theorem w6600_ok : (leavesOf w6600).all (leafOk c6600 tpl heads clim) = true := by
  decide +kernel

theorem w6605_ok : (leavesOf w6605).all (leafOk c6605 tpl heads clim) = true := by
  decide +kernel

theorem w6606_ok : (leavesOf w6606).all (leafOk c6606 tpl heads clim) = true := by
  decide +kernel

theorem w6611_ok : (leavesOf w6611).all (leafOk c6611 tpl heads clim) = true := by
  decide +kernel

theorem w6617_ok : (leavesOf w6617).all (leafOk c6617 tpl heads clim) = true := by
  decide +kernel

theorem w6620_ok : (leavesOf w6620).all (leafOk c6620 tpl heads clim) = true := by
  decide +kernel

theorem w6622_ok : (leavesOf w6622).all (leafOk c6622 tpl heads clim) = true := by
  decide +kernel

theorem w6626_ok : (leavesOf w6626).all (leafOk c6626 tpl heads clim) = true := by
  decide +kernel

theorem w6631_ok : (leavesOf w6631).all (leafOk c6631 tpl heads clim) = true := by
  decide +kernel

theorem w6636_ok : (leavesOf w6636).all (leafOk c6636 tpl heads clim) = true := by
  decide +kernel

theorem w6641_ok : (leavesOf w6641).all (leafOk c6641 tpl heads clim) = true := by
  decide +kernel

theorem w6652_ok : (leavesOf w6652).all (leafOk c6652 tpl heads clim) = true := by
  decide +kernel

theorem w6657_ok : (leavesOf w6657).all (leafOk c6657 tpl heads clim) = true := by
  decide +kernel

theorem w6658_ok : (leavesOf w6658).all (leafOk c6658 tpl heads clim) = true := by
  decide +kernel

theorem w6769_ok : (leavesOf w6769).all (leafOk c6769 tpl heads clim) = true := by
  decide +kernel

theorem w6772_ok : (leavesOf w6772).all (leafOk c6772 tpl heads clim) = true := by
  decide +kernel

theorem w6774_ok : (leavesOf w6774).all (leafOk c6774 tpl heads clim) = true := by
  decide +kernel

/-- **The return**. -/
theorem w60_exit : exitOk G0.frameSize c60.toCut w60.S0 (.var 16) [] = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G9
