module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), to the loop: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i] entry.i entry.S

sym_walk wAfterErr := run code jt [exitErr.i, own1.i] afterErr.i afterErr.S

sym_walk wOwn1 := run code jt [pgO.i, pg2.i, 9665] own1.i own1.S

sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S

sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S

sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S

sym_walk wOverR := run code jt [cell.i] overR.i overR.S

sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S

sym_walk wEv := run code jt [evR.i] ev.i ev.S

sym_walk wEvR := run code jt [evS.i] evR.i evR.S

sym_walk wEvS := run code jt [obs.i] evS.i evS.S

sym_walk wObs := run code jt [errK.i] obs.i obs.S

sym_walk wErrK := run code jt [] errK.i errK.S

sym_walk wAfterErrK := run code jt [exitErrK.i] afterErrK.i afterErrK.S

sym_walk wAfterDlog := run code jt [errD.i, errB.i, 250, 3579] afterDlog.i afterDlog.S

sym_walk wErrD := run code jt [] errD.i errD.S

sym_walk wAfterErrD := run code jt [exitErrD.i] afterErrD.i afterErrD.S

sym_walk wAfterHB := run code jt [errB.i, 250, 3579] afterHB.i afterHB.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
