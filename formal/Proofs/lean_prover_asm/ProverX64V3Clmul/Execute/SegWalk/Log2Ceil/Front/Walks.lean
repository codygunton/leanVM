module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), to the read loop: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [errB.i, head.i, ends.i] entry.i entry.S

sym_walk wAfterHB := run code jt [errB.i, head.i, ends.i] afterHB.i afterHB.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front
