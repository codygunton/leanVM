module

public import ProverX64V3Clmul.Whir.Open.AddOpening.Cuts
public meta import ProverX64V3Clmul.Whir.Open.AddOpening.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `ProverState::add_merkle_opening`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.Open.AddOpening

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.ProverStateAddMerkleOpening (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w11 := run code (jumpTable code) cuts c11.i c11.S

sym_walk w13 := run code (jumpTable code) cuts c13.i c13.S

end

end ProverX64V3Clmul.Whir.Open.AddOpening
