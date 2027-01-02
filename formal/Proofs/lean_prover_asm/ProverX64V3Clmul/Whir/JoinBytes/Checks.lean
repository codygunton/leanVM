module

public import ProverX64V3Clmul.Whir.JoinBytes.Cuts
public meta import ProverX64V3Clmul.Whir.JoinBytes.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `Vec<u8>::from_iter` of the opening's tokens: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.JoinBytes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.SpecFromIterNestedFromIter (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w120 := run code (jumpTable code) cuts c120.i c120.S

sym_walk w122 := run code (jumpTable code) cuts c122.i c122.S

sym_walk w160 := run code (jumpTable code) cuts c160.i c160.S

sym_walk w217 := run code (jumpTable code) cuts c217.i c217.S

sym_walk w259 := run code (jumpTable code) cuts c259.i c259.S

sym_walk w152 := run code (jumpTable code) cuts c152.i c152.S

sym_walk w175 := run code (jumpTable code) cuts c175.i c175.S

sym_walk w178 := run code (jumpTable code) cuts c178.i c178.S

sym_walk w194 := run code (jumpTable code) cuts c194.i c194.S

sym_walk w421 := run code (jumpTable code) cuts c421.i c421.S

end

end ProverX64V3Clmul.Whir.JoinBytes
