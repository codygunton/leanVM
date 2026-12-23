module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the walks
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEnds := run code jt [mu.i] ends.i ends.S

sym_walk wAfterErr := run code jt [exitErr.i, mu.i] afterErr.i afterErr.S

sym_walk wMu := run code jt [powH.i, powD.i] mu.i mu.S

sym_walk wPowH := run code jt [powH.i, powD.i] powH.i powH.S

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
