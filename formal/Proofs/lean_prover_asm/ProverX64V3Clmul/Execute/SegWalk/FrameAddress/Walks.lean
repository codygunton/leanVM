module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the walks from the cuts (`FrameAddress.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt entryCuts entry.i entry.S

sym_walk wCov := run code jt exits cov.i cov.S

sym_walk wAfterErr := run code jt errCuts afterErr.i afterErr.S

sym_walk wAfterIns := run code jt exits afterIns.i afterIns.S

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
