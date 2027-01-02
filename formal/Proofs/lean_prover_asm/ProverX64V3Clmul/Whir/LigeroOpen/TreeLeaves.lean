module

public import ProverX64V3Clmul.Whir.LigeroOpen.TreeCuts
public meta import ProverX64V3Clmul.Whir.LigeroOpen.TreeCuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `LigeroWitness::open`: the walk from `malloc`'s return to the hasher's state
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

@[expose] public section

sym_walk w242 := run code (jumpTable code) cutsT c242.i c242.S

end

end ProverX64V3Clmul.Whir.LigeroOpen
