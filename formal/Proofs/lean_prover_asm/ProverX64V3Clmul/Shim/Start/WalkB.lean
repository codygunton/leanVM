module

public import ProverX64V3Clmul.Shim.Start.PhaseA
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.EntryCuts

/-!
# `start`'s phase B: the names' walks

The walks of phase B (`Shim/Start/EntryCuts.lean`'s cuts `a39`, `fgR`, `l44`, `u8R`).
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

sym_walk wB39 := run code jt cutsB a39.i a39.S
sym_walk wFgR := run code jt cutsB fgR.i fgR.S
sym_walk wL44 := run code jt cutsB l44.i l44.S
sym_walk wU8R := run code jt cutsB u8R.i u8R.S

#print wB39
#print wFgR
#print wL44
#print wU8R
#print wB39.S0
#print wB39.S1
#print wFgR.S0
#print wFgR.S1
#print wL44.S0
#print wL44.S1
#print wU8R.S0
#print wU8R.S1
#print wU8R.S2
#print wU8R.S3

end

end ProverX64V3Clmul.Shim.Start
