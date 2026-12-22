module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the walks from the cuts

One walk per cut (`Back.Put.Cuts`), as `Arith/Put/Walks.lean`'s; the edges' checks come with the
steps.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [ens.i] entry.i entry.S

sym_walk wN := run code jt [pgSlot.i, 9665] ens.i ens.S

sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S

sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S

sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S

sym_walk wG := run code jt [evSlot.i] grow.i grow.S

sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S

sym_walk wL := run code jt [exit.i] linked.i linked.S

sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S


end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
