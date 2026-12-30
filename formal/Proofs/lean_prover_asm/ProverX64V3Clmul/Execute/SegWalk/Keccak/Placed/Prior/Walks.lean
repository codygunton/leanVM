module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the observe's walks

One walk per observe cut (`Prior.Cuts`), the terms of its tests, and the edges' checks
(`decide +kernel`), as `FieldLimbs.Obs.Walks`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (σPg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)

set_option Elab.async false

sym_walk wOwn1 := run code jt [pgO.i, pg2.i, 10607] own1.i own1.S

sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S

sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S

sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S

sym_walk wOverR := run code jt [cell.i] overR.i overR.S

sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S

sym_walk wEv := run code jt [evR.i] ev.i ev.S

sym_walk wEvRet := run code jt [evR.i] evRet.i evRet.S

sym_walk wEvR := run code jt [evS.i] evR.i evR.S

sym_walk wEvS := run code jt [obs.i] evS.i evS.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The cell's offset in its page, `32 (t mod 2^16)`, from R13 (`movzwl %r13w`). -/
abbrev offV : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 33)) (.lit 5)

/-- The page's index `t >> 16`. -/
abbrev idxT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The second own range's not-own flag in R12B (rustc's `seta`, `setae`, `orb`). -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r12)
    (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .r12)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
        (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The word's two low lanes stored at `48(%rsp)`. -/
def limL : List (Nat × Nat × Nat) := [(0, 56, 72)]

/-- The event's push. -/
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- The slot's word read into ghosts `24`, `25`, `26` (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the first range's own cell: the page's pointer (ghost 48), the cell's offset (ghost 36). -/
def σO : List (Nat × Sym) := [(48, .load 2 0 8), (36, offV)]

/-- The new event's place and the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

end

public section

/-! ## The own test and the slot -/

theorem ok_own1Pg2 : edgeOk2 (σPg (rg wOwn1.S1 .r12) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx))
      own1 pg2 2 wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .r12) (rg wOwn1.S1 .rax)
      (rg wOwn1.S1 .rcx)) [] own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offV ∧ rg wOwn1.S1 .rcx = idxT := by decide +kernel

theorem ok_own1PgO : edgeOk2 (σPg (.lit 0) offV (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] =
      true ∧
    own1.dirty.all (covered (σPg (.lit 0) offV (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = idxT := by decide +kernel

theorem ok_own1Over : callOk2 [(34, rg wOwn1.S2 .r12)] [(.rax, 22)] [] own1 overR 2 wOwn1.S2
      limCall climSeg [] = true ∧
    writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .r12)] (exOf [(.rax, 22)] []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_own1Flag : rg wOwn1.S1 .r12 = flagE ∧ rg wOwn1.S2 .r12 = flagE := by decide +kernel

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

/-! ## The slot's cell -/

theorem ok_pgOCellO : edgeOk2 ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) pgO cellO 2
      wPgO.S0 [] = true ∧
    pgO.dirty.all (covered ((22, .bin .add .W64 (.load 2 0 8) (.var 36)) :: σO) [] pgO cellO) =
      true ∧
    cellO.aliases = [(.bin .add .W64 (.var 48) (.var 36), 2, 0)] := by decide +kernel

theorem ok_overRCell : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by decide +kernel

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S1 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cellO obs) = true := by decide +kernel

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S0 (limL ++ limAb) = true ∧
    (dirtyRs ++ (limL ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by decide +kernel

/-! ## The cell's state -/

theorem ok_cellKeep : edgeOk2 σW cell obs 2 wCell.S0 limL = true ∧
    edgeOk2 σW cell obs 2 wCell.S1 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cell obs) = true := by decide +kernel

theorem ok_cellAb : edgeOk2 σW cell obs 2 wCell.S2 (limL ++ limAb) = true ∧
    edgeOk2 σW cell obs 2 wCell.S4 (limL ++ limAb) = true ∧
    (dirtyRs ++ (limL ++ limAb)).all (covered σW [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S4.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_cellEv : edgeOk2 σW cell ev 2 wCell.S0 limL = true ∧
    edgeOk2 σW cell ev 2 wCell.S3 limL = true ∧ edgeOk2 σW cell ev 2 wCell.S5 limL = true ∧
    (dirtyRs ++ limL).all (covered σW [] cell ev) = true := by decide +kernel

/-! ## The event -/

theorem ok_evRoom : edgeOk2 [(38, .load 1 16 8)] ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered [(38, .load 1 16 8)] [] ev evR) = true := by decide +kernel

theorem ok_evGrow : callOk2 [(38, .load 1 16 8)] [] [] ev evRet 2 wEv.S1 limCall climSeg [] =
      true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] ev evRet) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_evRet : edgeOk2 [] evRet evR 2 wEvRet.S0 [] = true ∧
    evRet.dirty.all (covered [] [] evRet evR) = true := by decide +kernel

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by decide +kernel

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
