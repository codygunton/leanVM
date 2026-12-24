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
public import ProverAsm.Prove.Exec.G9.Grind
public meta import ProverAsm.Prove.Exec.G9.Grind

/-!
# `cpu::prove_execution`, piece G9b: the proof

From `.LBB325_983` (directive 6483, assembly line 106873, `pcs::open` returned AL `0`: no grind failed) to the drops'
shared tail (`.LBB325_1065`, 6769, G9a's): the `ProverState` copied to `480` (`memcpy`, 288 bytes),
`ProverState::into_proof(1344, 480)`, `Ok((proof, Stats))` written at the result (the proof's `Vec` at `8`, the
stats from the frame, the tag `-1` at `0`), then the same drops as G9a's, in a copy of their code.

| directive | callee | back at |
| --- | --- | --- |
| 6488 | `memcpy(480, 960, 288)` | 6489 |
| 6491 | `ProverState::into_proof(1344, 480)` | 6492 |
| 6534 … 6768 | `free`, the drops' buffers; `drop_glue::<[Vec<BusForm>; 3]>` at 6751 | the next cut |

The cuts, ghosts and checks are G9a's (`loopT`, `leafOk`); the walk from G9a's `c6457` takes this path at its first
branch (its leaf at `memcpy`'s return, 6489).
-/

namespace ProverAsm.Prove.Exec.G9.Ok

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec.G6 ProverAsm.Prove.Exec.G9

set_option Elab.async false

@[expose] public section

def c6492 : Cut2 := mk 6492 (rbpR) (ret := 0)
def c6529 : Cut2 := loopT 6529 32 48 100 101 102 rbpR 6535
def c6535 : Cut2 := loopT 6535 32 48 100 101 102 rbpR 6541
def c6541 : Cut2 := loopT 6541 32 48 100 101 102 rbpR 0
def c6663 : Cut2 := mk 6663 ((.rbx, .var 102) :: rbpR) (ret := 6669)
def c6669 : Cut2 := mk 6669 (rbpR) (ret := 0)
def c6680 : Cut2 := loopT 6680 8 56 104 105 106 rbpR 6686
def c6686 : Cut2 := loopT 6686 8 56 104 105 106 rbpR 0
def c6687 : Cut2 := mk 6687 ((.rbx, .var 106) :: rbpR) (ret := 6693)
def c6693 : Cut2 := mk 6693 (rbpR) (ret := 6699)
def c6699 : Cut2 := mk 6699 ([]) (ret := 6705)
def c6705 : Cut2 := mk 6705 ([]) (ret := 6711)
def c6711 : Cut2 := mk 6711 ([]) (ret := 0)
def c6722 : Cut2 := loopT 6722 32 48 107 108 109 [] 6728
def c6728 : Cut2 := loopT 6728 32 48 107 108 109 [] 6734
def c6734 : Cut2 := loopT 6734 32 48 107 108 109 [] 0
def c6735 : Cut2 := mk 6735 ([(.rbx, .var 109)]) (ret := 6741)
def c6741 : Cut2 := mk 6741 ([]) (ret := 6748)
def c6748 : Cut2 := mk 6748 ([(.rbx, .var 110)]) (ret := 6752)
def c6752 : Cut2 := mk 6752 ([(.rbx, .var 110)]) (ret := 6754)
def c6754 : Cut2 := mk 6754 ([]) (ret := 6758)
def c6758 : Cut2 := mk 6758 ([]) (ret := 6763)
def c6763 : Cut2 := mk 6763 ([]) (ret := 6769)

/-- The jumps G9b's walks take. -/
def jt : List (Nat × Nat) := [(6522, 6663), (6524, 6529), (6528, 6663), (6531, 6535), (6537, 6525), (6541, 6525), (6665, 6669), (6673, 6687), (6675, 6680), (6679, 6687), (6682, 6676), (6686, 6676), (6689, 6693), (6696, 6699), (6701, 6705), (6707, 6711), (6715, 6735), (6717, 6722), (6721, 6735), (6724, 6728), (6730, 6718), (6734, 6718), (6737, 6741), (6744, 6748), (6755, 6758), (6760, 6763), (6765, 6769)]

def cuts : List Nat := [6489, 6492, 6529, 6535, 6541, 6663, 6669, 6680, 6686, 6687, 6693, 6699, 6705, 6711, 6722, 6728, 6734, 6735, 6741, 6748, 6752, 6754, 6758, 6763] ++ [6769]

def tpl : Nat → Option Cut2
  | 6489 => some G9.c6489
  | 6492 => some c6492
  | 6529 => some c6529
  | 6535 => some c6535
  | 6541 => some c6541
  | 6663 => some c6663
  | 6669 => some c6669
  | 6680 => some c6680
  | 6686 => some c6686
  | 6687 => some c6687
  | 6693 => some c6693
  | 6699 => some c6699
  | 6705 => some c6705
  | 6711 => some c6711
  | 6722 => some c6722
  | 6728 => some c6728
  | 6734 => some c6734
  | 6735 => some c6735
  | 6741 => some c6741
  | 6748 => some c6748
  | 6752 => some c6752
  | 6754 => some c6754
  | 6758 => some c6758
  | 6763 => some c6763
  | 6769 => some G9.c6769
  | _ => none

def heads : List Nat := [6529, 6680, 6722]

/-! ## The walks -/

sym_walk w6489 := run code jt cuts G9.c6489.i G9.c6489.S
sym_walk w6492 := run code jt cuts c6492.i c6492.S
sym_walk w6529 := run code jt cuts c6529.i c6529.S
sym_walk w6535 := run code jt cuts c6535.i c6535.S
sym_walk w6541 := run code jt cuts c6541.i c6541.S
sym_walk w6663 := run code jt cuts c6663.i c6663.S
sym_walk w6669 := run code jt cuts c6669.i c6669.S
sym_walk w6680 := run code jt cuts c6680.i c6680.S
sym_walk w6686 := run code jt cuts c6686.i c6686.S
sym_walk w6687 := run code jt cuts c6687.i c6687.S
sym_walk w6693 := run code jt cuts c6693.i c6693.S
sym_walk w6699 := run code jt cuts c6699.i c6699.S
sym_walk w6705 := run code jt cuts c6705.i c6705.S
sym_walk w6711 := run code jt cuts c6711.i c6711.S
sym_walk w6722 := run code jt cuts c6722.i c6722.S
sym_walk w6728 := run code jt cuts c6728.i c6728.S
sym_walk w6734 := run code jt cuts c6734.i c6734.S
sym_walk w6735 := run code jt cuts c6735.i c6735.S
sym_walk w6741 := run code jt cuts c6741.i c6741.S
sym_walk w6748 := run code jt cuts c6748.i c6748.S
sym_walk w6752 := run code jt cuts c6752.i c6752.S
sym_walk w6754 := run code jt cuts c6754.i c6754.S
sym_walk w6758 := run code jt cuts c6758.i c6758.S
sym_walk w6763 := run code jt cuts c6763.i c6763.S

/-! ## The edge checks -/

theorem w6489_ok : (leavesOf w6489).all (leafOk G9.c6489 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6492_ok : (leavesOf w6492).all (leafOk c6492 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6529_ok : (leavesOf w6529).all (leafOk c6529 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6535_ok : (leavesOf w6535).all (leafOk c6535 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6541_ok : (leavesOf w6541).all (leafOk c6541 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6663_ok : (leavesOf w6663).all (leafOk c6663 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6669_ok : (leavesOf w6669).all (leafOk c6669 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6680_ok : (leavesOf w6680).all (leafOk c6680 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6686_ok : (leavesOf w6686).all (leafOk c6686 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6687_ok : (leavesOf w6687).all (leafOk c6687 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6693_ok : (leavesOf w6693).all (leafOk c6693 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6699_ok : (leavesOf w6699).all (leafOk c6699 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6705_ok : (leavesOf w6705).all (leafOk c6705 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6711_ok : (leavesOf w6711).all (leafOk c6711 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6722_ok : (leavesOf w6722).all (leafOk c6722 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6728_ok : (leavesOf w6728).all (leafOk c6728 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6734_ok : (leavesOf w6734).all (leafOk c6734 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6735_ok : (leavesOf w6735).all (leafOk c6735 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6741_ok : (leavesOf w6741).all (leafOk c6741 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6748_ok : (leavesOf w6748).all (leafOk c6748 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6752_ok : (leavesOf w6752).all (leafOk c6752 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6754_ok : (leavesOf w6754).all (leafOk c6754 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6758_ok : (leavesOf w6758).all (leafOk c6758 tpl heads G9.clim) = true := by
  decide +kernel

theorem w6763_ok : (leavesOf w6763).all (leafOk c6763 tpl heads G9.clim) = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G9.Ok
