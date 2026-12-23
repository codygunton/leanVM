module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Leaves
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the walks from the cuts

One walk per cut (`Obs.Cuts`), then the edges' checks (`decide +kernel`, here, next to the walks'
states) and the leaves' values the proofs evaluate.
-/


namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i, panicE.i] entry.i entry.S

sym_walk wPanicE := run code jt [] panicE.i panicE.S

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

sym_walk wHintR := run code jt [exitNext.i, headO.i, errH.i] hintR.i hintR.S

sym_walk wAfterHB := run code jt [reHB.i, errH.i] afterHB.i afterHB.S

sym_walk wReHB := run code jt [exitNext.i, headO.i] reHB.i reHB.S

sym_walk wErrH := run code jt [] errH.i errH.S

sym_walk wAfterErr2 := run code jt [exitErr2.i] afterErr2.i afterErr2.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The value's cell `fp + value`. -/
def cellE : Sym := .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 60))

/-- The page's index `t >> 16`. -/
abbrev idxO : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The cell's offset in its page, `32 (t mod 2^16)`. -/
abbrev offO : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The second own range's test (`setae; seta; orb`): `t` past its end or below its start. -/
abbrev flagO : Sym :=
  .bin .merge .W8
    (.bin .merge .W8 (.reg .rbp)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8
      (.bin .merge .W8 (.reg .rbp)
        (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
          (.lit 0)))
      (.bin .merge .W8 (.reg .rax)
        (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not.and
          (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not) (.lit 1) (.lit 0))))

/-- The first own cell's address: the page's pointer and the cell's offset. -/
def cellOA : Sym := .bin .add .W64 (.load 2 0 8) (.var 36)

/-- To the first own cell: its address, the page's pointer, the cell's offset. -/
def σCO : List (Nat × Sym) := [(22, cellOA), (48, .load 2 0 8), (36, offO)]

/-- The word's lanes loaded from the cell (`GetKit.σW`'s). -/
def σWo : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- The hint's offset, `fp + offset` (stack) or the pointer's cell (heap). -/
def offH : Sym := .bin .add .W64 (.var 55) (.load 2 16 4)

/-- To the loop's head from the hint: `nbits`, the bits' base. -/
def σHS : List (Nat × Sym) := [(29, .load 2 8 4), (49, .un .trunc .W32 offH)]
def σHH : List (Nat × Sym) := [(29, .load 2 8 4), (49, .un .trunc .W32 (.var 49))]

/-- To the hint read again after `heap_base`: the heap's base. -/
def σBR : List (Nat × Sym) := [(49, rg wAfterHB.S2 .rdx)]

/-- The observe's frame writes: the word's lanes at `24(%rsp)`, `48(%rsp)`, `56(%rsp)`. -/
def limW : List (Nat × Nat × Nat) := [(0, 32, 48), (0, 56, 72)]

/-- The error's call writes: the return slot, the fault at `528(%rsp)`. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 608)]

/-- `heap_base`'s error's: also the fault's copy at `848(%rsp)` and the base's slot. -/
def limErrH : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 608), (0, 856, 920), (0, 1152, 1160)]

/-- `heap_base`'s writes: its result at `192(%rsp)`, the segment. -/
def climHB : List (Nat × Nat × Nat) := [(0, 200, 272), (1, 0, 272)]

/-- `heap_base`'s result: its tag (ghost 27), the base (ghost 47). -/
def resHB : List (Nat × Nat × Nat) := [(0, 200, 27), (0, 204, 47)]

end

public section

open ProverX64V3Clmul.Execute.SegWalk.PutKit (σPg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)
open ProverX64V3Clmul.Execute.SegWalk (errRes errClim)

/-! ## The entry -/

theorem ok_E_regs : rg wEntry.S1 .rbx = cellE := by decide +kernel

theorem ok_EO : edgeOk2 [(33, cellE)] entry own1 2 wEntry.S1 [] = true ∧
    entry.dirty.all (covered [(33, cellE)] [] entry own1) = true := by decide +kernel

theorem ok_EErr : callOk2 [] [] errRes entry afterErr 2 wEntry.S2 limErr errClim [] = true ∧
    writesWithin wEntry.S2 limErr = true ∧
    (entry.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) entry afterErr) = true ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S2.reg .rcx = some (.ptr 0 536) ∧ wEntry.S2.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEntry.S2.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_EP : edgeOk2 [] entry panicE 2 wEntry.S0 [] = true ∧
    entry.dirty.all (covered [] [] entry panicE) = true := by decide +kernel

theorem ok_AX : edgeOk2 [] afterErr exitErr 2 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-! ## The own test -/

theorem ok_O_regs : rg wOwn1.S1 .rax = offO ∧ rg wOwn1.S1 .rcx = idxO ∧
    rg wOwn1.S1 .rbp = flagO ∧ rg wOwn1.S2 .rbp = flagO ∧ rg wOwn1.S4 .rax = idxO ∧
    wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_OP2 : edgeOk2 (σPg flagO offO idxO) own1 pg2 2 wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg flagO offO idxO) [] own1 pg2) = true := by decide +kernel

theorem ok_OPO : edgeOk2 (σPg (.lit 0) offO idxO) own1 pgO 2 wOwn1.S4 [] = true ∧
    own1.dirty.all (covered (σPg (.lit 0) offO idxO) [] own1 pgO) = true := by decide +kernel

theorem ok_OO : callOk2 [(34, flagO)] [(.rax, 22)] [] own1 overR 2 wOwn1.S2 limCall climSeg [] =
      true ∧ writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, flagO)] (exOf [(.rax, 22)] []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

/-! ## The slot's cell -/

theorem ok_PC : edgeOk2 σCO pgO cellO 2 wPgO.S0 [] = true ∧
    pgO.dirty.all (covered σCO [] pgO cellO) = true := by decide +kernel

theorem ok_P2C : edgeOk2 [(22, cellOA)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, cellOA)] [] pg2 cell) = true := by decide +kernel

theorem ok_RC : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by decide +kernel

/-! ## The observe's decision -/

theorem ok_COk : edgeOk2 σWo cellO obs 2 wCellO.S1 limW = true ∧
    (dirtyRs ++ limW).all (covered σWo [] cellO obs) = true := by decide +kernel

theorem ok_COa : edgeOk2 σWo cellO obs 2 wCellO.S0 (limW ++ limAb) = true ∧
    (dirtyRs ++ (limW ++ limAb)).all (covered σWo [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_Ck : edgeOk2 σWo cell obs 2 wCell.S0 limW = true ∧
    edgeOk2 σWo cell obs 2 wCell.S1 limW = true ∧
    (dirtyRs ++ limW).all (covered σWo [] cell obs) = true := by decide +kernel

theorem ok_Ce : edgeOk2 σWo cell ev 2 wCell.S0 limW = true ∧
    edgeOk2 σWo cell ev 2 wCell.S3 limW = true ∧ edgeOk2 σWo cell ev 2 wCell.S4 limW = true ∧
    (dirtyRs ++ limW).all (covered σWo [] cell ev) = true := by decide +kernel

theorem ok_Ca : edgeOk2 σWo cell obs 2 wCell.S2 (limW ++ limAb) = true ∧
    edgeOk2 σWo cell obs 2 wCell.S5 (limW ++ limAb) = true ∧
    (dirtyRs ++ (limW ++ limAb)).all (covered σWo [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S5.mem = some (.lit 1, i)) := by decide +kernel

/-! ## The event -/

theorem ok_VR : edgeOk2 [(38, .load 1 16 8)] ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered [(38, .load 1 16 8)] [] ev evR) = true := by decide +kernel

theorem ok_VG : callOk2 [(38, .load 1 16 8)] [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] ev evR) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_VS : edgeOk2 [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] [] evR evS) = true := by decide +kernel

theorem ok_VP : edgeOk2 [] evS obs 2 wEvS.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

/-! ## The hint again, the bits' base -/

theorem ok_OH : edgeOk2 [] obs hintR 2 wObs.S0 [] = true ∧
    obs.dirty.all (covered [] [] obs hintR) = true := by decide +kernel

theorem ok_HE : edgeOk2 [] hintR errH 2 wHintR.S0 [] = true ∧
    edgeOk2 [] hintR errH 2 wHintR.S3 [] = true ∧
    hintR.dirty.all (covered [] [] hintR errH) = true := by decide +kernel

theorem ok_ErrH : callOk2 [] [] errRes errH afterErr2 2 wErrH.S0 limErr errClim [] = true ∧
    writesWithin wErrH.S0 limErr = true ∧
    (errH.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) errH afterErr2) = true ∧
    wErrH.S0.reg .rsp = some (.ptr 0 0) ∧ wErrH.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrH.S0.reg .rcx = some (.ptr 0 536) ∧ wErrH.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrH.S0.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_HX : edgeOk2 [] hintR exitNext 2 wHintR.S1 [(0, 1152, 1160)] = true ∧
    (hintR.dirty ++ [(0, 1152, 1160)]).all (covered [] [] hintR exitNext) = true := by
  decide +kernel

theorem ok_HH : edgeOk2 σHS hintR headO 2 wHintR.S2 [(0, 32, 48), (0, 1152, 1160)] = true ∧
    (hintR.dirty ++ [(0, 32, 48), (0, 1152, 1160)]).all (covered σHS [] hintR headO) = true := by
  decide +kernel

theorem ok_HB : callOk2 [(29, .load 2 8 4)] [] resHB hintR afterHB 2 wHintR.S4 limCall climHB [] =
      true ∧ writesWithin wHintR.S4 limCall = true ∧
    (hintR.dirty ++ limCall ++ climHB).all
      (covered [(29, .load 2 8 4)] (exOf [] resHB) hintR afterHB) = true ∧
    wHintR.S4.reg .rsp = some (.ptr 0 0) ∧ wHintR.S4.reg .rdi = some (.ptr 0 200) ∧
    wHintR.S4.reg .rsi = some (.ptr 1 0) ∧ wHintR.S4.reg .rdx = some offH := by decide +kernel

theorem ok_BErr : callOk2 [] [] errRes afterHB afterErr2 2 wAfterHB.S0 limErrH errClim [] = true ∧
    writesWithin wAfterHB.S0 limErrH = true ∧
    (afterHB.dirty ++ limErrH ++ errClim).all
      (covered [] (exOf [] errRes) afterHB afterErr2) = true ∧
    wAfterHB.S0.reg .rsp = some (.ptr 0 0) ∧ wAfterHB.S0.reg .rdi = some (.ptr 0 200) ∧
    wAfterHB.S0.reg .rcx = some (.ptr 0 536) ∧ wAfterHB.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wAfterHB.S0.mem =
      some (.un (.bytes 0 4) .W64 (.var 27), i)) := by decide +kernel

theorem ok_BE : edgeOk2 [] afterHB errH 2 wAfterHB.S1 [] = true ∧
    afterHB.dirty.all (covered [] [] afterHB errH) = true := by decide +kernel

theorem ok_BR_rdx : rg wAfterHB.S2 .rdx = .un (.bytes 4 4) .W64 (.var 27) := by decide +kernel

theorem ok_BR : edgeOk2 σBR afterHB reHB 2 wAfterHB.S2 [] = true ∧
    afterHB.dirty.all (covered σBR [] afterHB reHB) = true := by decide +kernel

theorem ok_RX : edgeOk2 [] reHB exitNext 2 wReHB.S0 [(0, 1152, 1160)] = true ∧
    (reHB.dirty ++ [(0, 1152, 1160)]).all (covered [] [] reHB exitNext) = true := by
  decide +kernel

theorem ok_RH : edgeOk2 σHH reHB headO 2 wReHB.S1 [(0, 32, 48), (0, 1152, 1160)] = true ∧
    (reHB.dirty ++ [(0, 32, 48), (0, 1152, 1160)]).all (covered σHH [] reHB headO) = true := by
  decide +kernel

theorem ok_EX2 : edgeOk2 [] afterErr2 exitErr2 2 wAfterErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exitErr2) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
