module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Dlog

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

sym_walk wObs := run code jt [errK.i, hintD.i] obs.i obs.S

sym_walk wHintD := run code jt [] hintD.i hintD.S

sym_walk wErrK := run code jt [] errK.i errK.S

sym_walk wAfterErrK := run code jt [exitErrK.i] afterErrK.i afterErrK.S

sym_walk wAfterDlog := run code jt [errD.i, hintH.i] afterDlog.i afterDlog.S

sym_walk wHintH := run code jt [errB.i, exitNext.i, headO.i] hintH.i hintH.S

sym_walk wErrD := run code jt [] errD.i errD.S

sym_walk wAfterErrD := run code jt [exitErrD.i] afterErrD.i afterErrD.S

sym_walk wAfterHB := run code jt [errB.i, reHB.i] afterHB.i afterHB.S

sym_walk wReHB := run code jt [exitNext.i, headO.i] reHB.i reHB.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S


@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The cell's offset in its page, `32 (t mod 2^16)`, as `put`'s copies compute it. -/
abbrev offT : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The cell `fp + value` as the code computes it. -/
abbrev cellT : Sym := .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))

/-- The second own range's not-own flag in BPL (rustc's `setae`, `setb`, `orb`). -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp)
    (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .rbp)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
        (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The new ghosts at the page's slot (`PutKit.σPg`). -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

/-- To `own1`: the cell `fp + value`. -/
def σT : List (Nat × Sym) := [(33, rg wEntry.S0 .rbx)]

/-- The error's result words after `ExecError::new`, the call's range in the frame. -/
def errRes : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]
def errClim : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- A call's return slot and the fault's tag; the segment, a callee's range. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

/-- `NotInK`'s fault (`528(%rsp)`, 48 bytes), `NotAGPower`'s (32 bytes), the bits' (72 bytes). -/
def limErrK : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 584)]
def limErrD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 568)]
def limErrB : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 608)]
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- The flag `abandoned`; the event's push. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- The slot's word read into ghosts `24`, `25`, `26` (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the first range's own cell: the page's pointer (ghost 48), the cell's offset (ghost 36). -/
def σO : List (Nat × Sym) := [(48, .load 2 0 8), (36, offT)]

/-- The new event's place and the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

end

public section

/-! ## The entry -/

theorem ok_entryOwn : edgeOk2 σT entry own1 2 wEntry.S0 [] = true ∧
    entry.dirty.all (covered σT [] entry own1) = true ∧
    wEntry.S0.reg .rbx = some (.bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))) := by
  decide +kernel

theorem ok_entry_rbx : rg wEntry.S0 .rbx = cellT := by decide +kernel

theorem ok_entryErr : callOk2 [] [] errRes entry afterErr 2 wEntry.S1 limErr errClim [] = true ∧
    writesWithin wEntry.S1 limErr = true ∧
    (entry.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) entry afterErr) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S1.reg .rcx = some (.ptr 0 536) ∧ wEntry.S1.reg .rsi = some (.var 56) := by
  decide +kernel

theorem ok_entryErr_tag : ∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i) := by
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

theorem ok_errK : callOk2 [] [] errRes errK afterErrK 2 wErrK.S0 limErrK errClim [] = true ∧
    writesWithin wErrK.S0 limErrK = true ∧
    (errK.dirty ++ limErrK ++ errClim).all (covered [] (exOf [] errRes) errK afterErrK) = true ∧
    wErrK.S0.reg .rsp = some (.ptr 0 0) ∧ wErrK.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrK.S0.reg .rcx = some (.ptr 0 536) ∧ wErrK.S0.reg .rsi = some (.var 56) := by
  decide +kernel

theorem ok_errK_tag : ∀ i < 4, findWrite 0 (536 + i) wErrK.S0.mem = some (.lit 2, i) := by
  decide +kernel

theorem ok_afterErrK : edgeOk2 [] afterErrK exitErrK 2 wAfterErrK.S0 [] = true ∧
    afterErrK.dirty.all (covered [] [] afterErrK exitErrK) = true := by decide +kernel

end

@[expose] public section

/-- The logarithm's lanes at `24(%rsp)` and `48(%rsp)`. -/
def limN : List (Nat × Nat × Nat) := [(0, 32, 40), (0, 56, 64)]

/-- The bits' base at `1136(%rsp)`; with `nbits` at `32(%rsp)`. -/
def limBB : List (Nat × Nat × Nat) := [(0, 1144, 1152)]
def limHd : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 1144, 1152)]

/-- `heap_base`'s fault copied to `848(%rsp)`, the bits' base's slot. -/
def limHBE : List (Nat × Nat × Nat) := [(0, 856, 920), (0, 1144, 1152)]

/-- The hint's offset, `fp + offset` (stack) or the pointer's cell (heap). -/
def offH : Sym := .bin .add .W64 (.var 55) (.load 2 16 4)

/-- To the loop's head: `nbits` (ghost 35), the bits' base (ghost 49), from the hint or from
`heap_base`'s base. -/
def σHS : List (Nat × Sym) := [(35, .load 2 8 4), (49, .un .trunc .W32 offH)]
def σHH : List (Nat × Sym) := [(35, .load 2 8 4), (49, .un .trunc .W32 (.var 49))]

/-- To the hint read again after `heap_base`: the heap's base, the high `u32` of its result's
word. -/
def σBR : List (Nat × Sym) := [(49, .un (.bytes 4 4) .W64 (.var 27))]

/-- `OutOfMemory`'s tag (`6`) or `heap_base`'s fault's, to `errB`. -/
def σOom : List (Nat × Sym) := [(49, .lit 6)]
def σHBF : List (Nat × Sym) := [(49, .un (.bytes 0 4) .W64 (.var 27))]

end

public section

/-! ## The word in `K`: `bounded_dlog` -/

theorem ok_obsHintD : edgeOk2 [] obs hintD 2 wObs.S1 [] = true ∧
    obs.dirty.all (covered [] [] obs hintD) = true := by decide +kernel

theorem ok_dlog : callOk2 [] [] (ObsKit.resD 856) hintD afterDlog 2 wHintD.S0 limCall
      (ObsKit.climD 856) [] = true ∧
    writesWithin wHintD.S0 limCall = true ∧
    (hintD.dirty ++ limCall ++ ObsKit.climD 856).all
      (covered [] (exOf [] (ObsKit.resD 856)) hintD afterDlog) = true ∧
    wHintD.S0.reg .rsp = some (.ptr 0 0) ∧ wHintD.S0.reg .rdi = some (.ptr 0 856) ∧
    wHintD.S0.reg .rsi = some (.var 24) ∧ wHintD.S0.reg .rdx = some (.load 2 8 4) := by
  decide +kernel

/-! ## `NotAGPower` -/

theorem ok_dlogErrD : edgeOk2 [] afterDlog errD 2 wAfterDlog.S0 [] = true ∧
    afterDlog.dirty.all (covered [] [] afterDlog errD) = true := by decide +kernel

theorem ok_errD : callOk2 [] [] errRes errD afterErrD 2 wErrD.S0 limErrD errClim [] = true ∧
    writesWithin wErrD.S0 limErrD = true ∧
    (errD.dirty ++ limErrD ++ errClim).all (covered [] (exOf [] errRes) errD afterErrD) = true ∧
    wErrD.S0.reg .rsp = some (.ptr 0 0) ∧ wErrD.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrD.S0.reg .rcx = some (.ptr 0 536) ∧ wErrD.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrD.S0.mem = some (.lit 3, i)) := by
  decide +kernel

theorem ok_afterErrD : edgeOk2 [] afterErrD exitErrD 2 wAfterErrD.S0 [] = true ∧
    afterErrD.dirty.all (covered [] [] afterErrD exitErrD) = true := by decide +kernel

/-! ## The bits' base -/

theorem ok_dlogHintH : edgeOk2 [] afterDlog hintH 2 wAfterDlog.S1 limN = true ∧
    (afterDlog.dirty ++ limN).all (covered [] [] afterDlog hintH) = true := by decide +kernel

theorem ok_HE : edgeOk2 σOom hintH errB 2 wHintH.S0 [] = true ∧
    edgeOk2 σOom hintH errB 2 wHintH.S3 [] = true ∧
    hintH.dirty.all (covered σOom [] hintH errB) = true := by decide +kernel

theorem ok_HX : edgeOk2 [] hintH exitNext 2 wHintH.S1 limBB = true ∧
    (hintH.dirty ++ limBB).all (covered [] [] hintH exitNext) = true := by decide +kernel

theorem ok_HH : edgeOk2 σHS hintH headO 2 wHintH.S2 limHd = true ∧
    (hintH.dirty ++ limHd).all (covered σHS [] hintH headO) = true := by decide +kernel

theorem ok_HB : callOk2 [(35, .load 2 8 4)] [] ObsKit.resHB hintH afterHB 2 wHintH.S4 limCall
      ObsKit.climHB [] = true ∧ writesWithin wHintH.S4 limCall = true ∧
    (hintH.dirty ++ limCall ++ ObsKit.climHB).all
      (covered [(35, .load 2 8 4)] (exOf [] ObsKit.resHB) hintH afterHB) = true ∧
    wHintH.S4.reg .rsp = some (.ptr 0 0) ∧ wHintH.S4.reg .rdi = some (.ptr 0 200) ∧
    wHintH.S4.reg .rsi = some (.ptr 1 0) ∧ wHintH.S4.reg .rdx = some offH := by decide +kernel

theorem ok_BErr : edgeOk2 σHBF afterHB errB 2 wAfterHB.S0 limHBE = true ∧
    (afterHB.dirty ++ limHBE).all (covered σHBF [] afterHB errB) = true := by decide +kernel

theorem ok_BRun : edgeOk2 σOom afterHB errB 2 wAfterHB.S1 [] = true ∧
    afterHB.dirty.all (covered σOom [] afterHB errB) = true := by decide +kernel

theorem ok_BR : edgeOk2 σBR afterHB reHB 2 wAfterHB.S2 [] = true ∧
    afterHB.dirty.all (covered σBR [] afterHB reHB) = true := by decide +kernel

theorem ok_RX : edgeOk2 [] reHB exitNext 2 wReHB.S0 limBB = true ∧
    (reHB.dirty ++ limBB).all (covered [] [] reHB exitNext) = true := by decide +kernel

theorem ok_RH : edgeOk2 σHH reHB headO 2 wReHB.S1 limHd = true ∧
    (reHB.dirty ++ limHd).all (covered σHH [] reHB headO) = true := by decide +kernel

theorem ok_errB : callOk2 [] [] errRes errB afterErrB 2 wErrB.S0 limErrB errClim [] = true ∧
    writesWithin wErrB.S0 limErrB = true ∧
    (errB.dirty ++ limErrB ++ errClim).all (covered [] (exOf [] errRes) errB afterErrB) = true ∧
    wErrB.S0.reg .rsp = some (.ptr 0 0) ∧ wErrB.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrB.S0.reg .rcx = some (.ptr 0 536) ∧ wErrB.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrB.S0.mem = some (.un .trunc .W32 (.var 49), i)) := by
  decide +kernel

theorem ok_afterErrB : edgeOk2 [] afterErrB exitErrB 2 wAfterErrB.S0 [] = true ∧
    afterErrB.dirty.all (covered [] [] afterErrB exitErrB) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
