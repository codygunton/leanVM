module

public import ProverX64V3Clmul.Whir.LigeroOpen.Cuts
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the walks of the opened rows

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

sym_walk w27 := run code (jumpTable code) cutsA c27.i c27.S

sym_walk w48 := run code (jumpTable code) cutsA c48.i c48.S

sym_walk w97m := run code (jumpTable code) cutsA c97m.i c97m.S

sym_walk w97q := run code (jumpTable code) cutsA c97q.i c97q.S

sym_walk w116 := run code (jumpTable code) cutsA c116.i c116.S

sym_walk w125 := run code (jumpTable code) cutsA c125.i c125.S

sym_walk w159 := run code (jumpTable code) cutsA c159.i c159.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
