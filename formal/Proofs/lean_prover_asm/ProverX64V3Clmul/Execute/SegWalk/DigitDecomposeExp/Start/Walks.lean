module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the start: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (hintS exitErr rg offT flagE σPg
  errRes errClim limErr limErrK limErrD limCall climSeg limAb limEv σW σO σV dlogWords dirtyRs)

set_option Elab.async false

sym_walk wHintS := run code jt [bitsC.i, own1.i] hintS.i hintS.S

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

sym_walk wAfterDlog := run code jt [errD.i, bitsC.i] afterDlog.i afterDlog.S

sym_walk wErrD := run code jt [] errD.i errD.S

@[expose] public section

/-- The start cell `fp + start_cell` as the code computes it, from the hint (region 2). -/
abbrev cellS : Sym := .bin .add .W64 (.var 55) (.load 2 36 4)

/-- To `own1`: the start cell, the logarithm's lanes into the piece's ghosts `70`, `71`. -/
def σT : List (Nat × Sym) := [(33, rg wHintS.S1 .rbx), (70, .var 18), (71, .var 19)]

/-- No start cell: the start, from the hint. -/
def σN : List (Nat × Sym) := [(24, rg wHintS.S0 .rbp)]

/-- To `bitsC` from the start cell's logarithm: the start (EBP), the value's cell, the
logarithm's lanes back into ghosts `18`, `19`. -/
def σB : List (Nat × Sym) :=
  [(24, rg wAfterDlog.S1 .rbp), (33, Obs.cellT), (18, .var 70), (19, .var 71)]

end

public section

/-! ## The hint: the start cell -/

theorem ok_hintSN : edgeOk2 σN hintS bitsC 3 wHintS.S0 [] = true ∧
    hintS.dirty.all (covered σN [] hintS bitsC) = true ∧
    rg wHintS.S0 .rbp = .load 2 20 4 := by decide +kernel

theorem ok_hintSOwn : edgeOk2 σT hintS own1N 2 wHintS.S1 [] = true ∧
    hintS.dirty.all (covered σT [] hintS own1N) = true ∧
    rg wHintS.S1 .rbx = cellS := by decide +kernel

theorem ok_hintSErr : callOk2 [] [] errRes hintS afterErr 2 wHintS.S2 limErr errClim [] = true ∧
    writesWithin wHintS.S2 limErr = true ∧
    (hintS.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) hintS afterErr) = true ∧
    wHintS.S2.reg .rsp = some (.ptr 0 0) ∧ wHintS.S2.reg .rdi = some (.ptr 0 200) ∧
    wHintS.S2.reg .rcx = some (.ptr 0 536) ∧ wHintS.S2.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wHintS.S2.mem = some (.lit 6, i)) := by
  decide +kernel

theorem ok_afterErr : edgeOk2 [] afterErr exitErr 2 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-! ## The own test and the slot -/

theorem ok_own1Pg2 : edgeOk2 (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx))
      own1 pg2 2 wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax)
      (rg wOwn1.S1 .rcx)) [] own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offT ∧
    rg wOwn1.S1 .rcx = .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16) := by decide +kernel

theorem ok_own1PgO : edgeOk2 (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] =
      true ∧
    own1.dirty.all (covered (σPg (.lit 0) offT (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16) := by decide +kernel

theorem ok_own1Over : callOk2 [(34, rg wOwn1.S2 .rbp)] [(.rax, 22)] [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧
    writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .rbp)] (exOf [(.rax, 22)] []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_own1Flag : rg wOwn1.S1 .rbp = flagE ∧ rg wOwn1.S2 .rbp = flagE := by decide +kernel

theorem ok_own1Panic : wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel


/-! ## The slot's cell -/

theorem ok_pgOCellO : edgeOk2 ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) pgO cellO 2 wPgO.S0
      [] = true ∧
    pgO.dirty.all (covered ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) [] pgO cellO) =
      true ∧
    cellO.aliases = [(.bin .add .W64 (.var 48) (.var 36), 2, 0)] := by decide +kernel

theorem ok_overRCell : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by decide +kernel

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S1 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cellO obs) = true := by decide +kernel

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S0 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by decide +kernel

/-! ## The cell's state -/

theorem ok_cellKeep : edgeOk2 σW cell obs 2 wCell.S0 [] = true ∧
    edgeOk2 σW cell obs 2 wCell.S1 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cell obs) = true := by decide +kernel

theorem ok_cellAb : edgeOk2 σW cell obs 2 wCell.S2 ([] ++ limAb) = true ∧
    edgeOk2 σW cell obs 2 wCell.S5 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S5.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_cellEv : edgeOk2 σW cell ev 2 wCell.S0 [] = true ∧
    edgeOk2 σW cell ev 2 wCell.S3 [] = true ∧ edgeOk2 σW cell ev 2 wCell.S4 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cell ev) = true := by decide +kernel

/-! ## The event -/

theorem ok_evRoom : edgeOk2 [(38, .load 1 16 8)] ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered [(38, .load 1 16 8)] [] ev evR) = true := by decide +kernel

theorem ok_evGrow : callOk2 [(38, .load 1 16 8)] [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] ev evR) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by decide +kernel

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

/-! ## `NotInK` -/

theorem ok_obsErrK : edgeOk2 [] obs errK 2 wObs.S0 [] = true ∧
    obs.dirty.all (covered [] [] obs errK) = true := by decide +kernel

theorem ok_errK : callOk2 [] [] errRes errK exitK 2 wErrK.S0 limErrK errClim [] = true ∧
    writesWithin wErrK.S0 limErrK = true ∧
    (errK.dirty ++ limErrK ++ errClim).all (covered [] (exOf [] errRes) errK exitK) = true ∧
    wErrK.S0.reg .rsp = some (.ptr 0 0) ∧ wErrK.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrK.S0.reg .rcx = some (.ptr 0 536) ∧ wErrK.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrK.S0.mem = some (.lit 2, i)) := by
  decide +kernel

theorem ok_exitK : edgeOk2 [] exitK exitK 2 exitK.S [] = true ∧
    exitK.dirty.all (covered [] [] exitK exitK) = true := by decide +kernel

/-! ## The start cell's logarithm -/

theorem ok_dlog : callOk2 [] [] (ObsKit.resD 856) obs afterDlog 2 wObs.S1 limCall
      (ObsKit.climD 856) [] = true ∧
    writesWithin wObs.S1 limCall = true ∧
    (obs.dirty ++ limCall ++ ObsKit.climD 856).all
      (covered [] (exOf [] (ObsKit.resD 856)) obs afterDlog) = true ∧
    wObs.S1.reg .rsp = some (.ptr 0 0) ∧ wObs.S1.reg .rdi = some (.ptr 0 856) ∧
    wObs.S1.reg .rsi = some (.var 24) ∧ wObs.S1.reg .rdx = some (.lit 7) := by
  decide +kernel

theorem ok_dlogErrD : edgeOk2 [] afterDlog errD 2 wAfterDlog.S0 [] = true ∧
    afterDlog.dirty.all (covered [] [] afterDlog errD) = true := by decide +kernel

theorem ok_errD : callOk2 [] [] errRes errD exitD 2 wErrD.S0 limErrD errClim [] = true ∧
    writesWithin wErrD.S0 limErrD = true ∧
    (errD.dirty ++ limErrD ++ errClim).all (covered [] (exOf [] errRes) errD exitD) = true ∧
    wErrD.S0.reg .rsp = some (.ptr 0 0) ∧ wErrD.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrD.S0.reg .rcx = some (.ptr 0 536) ∧ wErrD.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrD.S0.mem = some (.lit 3, i)) := by
  decide +kernel

theorem ok_exitD : edgeOk2 [] exitD exitD 2 exitD.S [] = true ∧
    exitD.dirty.all (covered [] [] exitD exitD) = true := by decide +kernel

theorem ok_dlogBits : edgeOk2 σB afterDlog bitsC 2 wAfterDlog.S1 [] = true ∧
    afterDlog.dirty.all (covered σB [] afterDlog bitsC) = true ∧
    rg wAfterDlog.S1 .rbp = .un (.bytes 0 4) .W64 (.var 28) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
