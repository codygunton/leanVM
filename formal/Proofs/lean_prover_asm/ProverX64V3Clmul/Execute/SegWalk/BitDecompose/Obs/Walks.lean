module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i] entry.i entry.S

sym_walk wAfterErr := run code jt [exitErr.i, own1.i] afterErr.i afterErr.S

sym_walk wOwn1 := run code jt [pgO.i, pg2.i, overR.i, 9665] own1.i own1.S

sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S

sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S

sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S

sym_walk wOverR := run code jt [cell.i] overR.i overR.S

sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S

sym_walk wEv := run code jt [evR.i] ev.i ev.S

sym_walk wEvR := run code jt [evS.i] evR.i evR.S

sym_walk wEvS := run code jt [obs.i] evS.i evS.S

sym_walk wObs := run code jt [hintR.i] obs.i obs.S

sym_walk wHintR := run code jt [250, 2953] hintR.i hintR.S

sym_walk wAfterHB := run code jt [250, 2953] afterHB.i afterHB.S

sym_walk wAfterErr2 := run code jt [exitErr2.i] afterErr2.i afterErr2.S

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
