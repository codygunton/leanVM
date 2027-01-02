module

public import ProverAsm.Bus.X64.Balance.Share.Cuts
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public meta import ProverAsm.Bus.X64.Balance.Share.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The bytecode's share in `leaf::prove_balance`: the walks (x86-64)

From the templates of `Share/Cuts.lean`. The products are checked by `foldOk` in the files that use them.
-/

namespace ProverAsm.Bus.X64.Balance.Share

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(5322, 5348), (5339, 5344), (5342, 5337), (5343, 5435), (5347, 5328), (5438, 5981), (5444, 5988), (5450, 5465), (5452, 5465), (5455, 5993), (5464, 5469), (5478, 5448), (5483, 5998),
  (5551, 5493), (5585, 5820), (5640, 5589), (5709, 5646), (5818, 5713), (5819, 5827), (5888, 5891), (5893, 5896), (5906, 5576)]

def cuts : List Nat := [5328, 5337, 5340, 5348, 5435, 5981, 5448, 5469, 5493, 5552, 5576, 5589, 5646, 5713, 5820, 5827, 5835, 5891, 5896, 5907, 5988, 5993, 5998]

sym_walk wH := run code jt cuts atH.i atH.S
sym_walk wP0 := run code jt cuts atP0.i atP0.S
sym_walk wP1 := run code jt cuts atP1.i atP1.S
sym_walk wP2 := run code jt cuts atP2.i atP2.S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk wF0 := run code jt cuts atF0.i atF0.S
sym_walk wF1 := run code jt cuts atF1.i atF1.S
sym_walk wG0 := run code jt cuts atG0.i atG0.S
sym_walk wG1 := run code jt cuts atG1.i atG1.S
sym_walk wN := run code jt cuts atN.i atN.S
sym_walk wB := run code jt cuts atB.i atB.S
sym_walk wB0 := run code jt cuts atB0.i atB0.S
sym_walk wS0 := run code jt cuts atS0.i atS0.S
sym_walk wS1 := run code jt cuts atS1.i atS1.S
sym_walk wK := run code jt cuts atK.i atK.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wZ := run code jt cuts atZ.i atZ.S
sym_walk wQ := run code jt cuts atQ.i atQ.S
sym_walk wR := run code jt cuts atR.i atR.S
sym_walk wV := run code jt cuts atV.i atV.S
sym_walk wA := run code jt cuts atA.i atA.S
sym_walk wT0 := run code jt cuts atT0.i atT0.S
sym_walk wT := run code jt cuts atT.i atT.S
sym_walk wE := run code jt cuts atE.i atE.S
sym_walk wX0 := run code jt cuts (atX 5988 5992).i (atX 5988 5992).S
sym_walk wX1 := run code jt cuts (atX 5998 6002).i (atX 5998 6002).S

end

end ProverAsm.Bus.X64.Balance.Share
