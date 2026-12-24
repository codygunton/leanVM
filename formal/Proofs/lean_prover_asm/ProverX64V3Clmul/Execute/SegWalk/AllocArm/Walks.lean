module

public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep

/-!
# `walk::<Segment>`'s `AllocArm` handler (x86-64): the walks from the cuts (`AllocArm.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocArm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i] entry.i entry.S
sym_walk wAfterErr1 := run code jt [9660, own1.i] afterErr1.i afterErr1.S
sym_walk wOwn1 := run code jt [pgO.i, pg2.i, panicI] own1.i own1.S
sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S
sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S
sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S
sym_walk wOverR := run code jt [cell.i] overR.i overR.S
sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S
sym_walk wEv := run code jt [evR.i] ev.i ev.S
sym_walk wEvR := run code jt [evS.i] evR.i evR.S
sym_walk wEvS := run code jt [obs.i] evS.i evS.S
sym_walk wObs := run code jt [glog.i, inK.i] obs.i obs.S
sym_walk wInK := run code jt [] inK.i inK.S
sym_walk wAfterErr2 := run code jt [10190] afterErr2.i afterErr2.S
sym_walk wMiss := run code jt [] miss.i miss.S
sym_walk wAfterErr3 := run code jt [9580] afterErr3.i afterErr3.S
sym_walk wJoin := run code jt [oob.i, pick.i] join.i join.S
sym_walk wOob := run code jt [] oob.i oob.S
sym_walk wPick := run code jt [4242] pick.i pick.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The entry's leaf to `own1`: the cell `t` (ghost 33). -/
def σT (S : SState) : List (Nat × Sym) := [(33, rg S .r12)]

/-- To a page's slot (`PutKit.σPg`). -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

/-- The cell's address on the first range's path: the page's pointer and the offset. -/
abbrev cellOA : Sym := .bin .add .W64 (.load 2 0 8) offS

/-- To the first range's cell: its address, the page's pointer. -/
def σO : List (Nat × Sym) := [(22, cellOA), (48, .load 2 0 8)]

/-- The page's index `t >> 16`, as the code forms it from R12D (`t`). -/
abbrev idxT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The second own range's not-own flag in BPL (rustc's `seta`/`setae`/`orb` against the range's
start and end: `ObsKit.flag2_low`'s form). -/
abbrev flagA : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp)
    (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .rbp)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
        (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The word read (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the events' `Vec` with room: the length. -/
def σG : List (Nat × Sym) := [(38, .load 1 16 8)]

/-- To the event's slot: its address, the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

/-- To the size: its place, `e`. -/
def σPick (S : SState) : List (Nat × Sym) :=
  [(65, mkAdd64 (mkAdd64 (rg S .rcx) (mkBin .mul .W64 (rg S .rax) (.lit 4))) (.lit 0)),
    (66, rg S .rax)]

def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]
def resOver : List (Reg64 × Nat) := [(.rax, 22)]
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- `ptr` at `48`. -/
def limPtr : List (Nat × Nat × Nat) := [(0, 56, 60)]

/-- Before `ExecError::new`: the return slot, the fault from `528(%rsp)` (its tag, then `n`
bytes). -/
def limFault (n : Nat) : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 536 + n)]

end

public section

/-! ## The entry -/

theorem ok_entryOwn : edgeOk2 (σT wEntry.S0) entry own1 2 wEntry.S0 limPtr = true ∧
    (entry.dirty ++ limPtr).all (covered (σT wEntry.S0) [] entry own1) = true ∧
    rg wEntry.S0 .r12 = .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 61)) := by
  decide +kernel

theorem ok_entryErr : callOk2 [] [] errRes entry afterErr1 2 wEntry.S1 (limPtr ++ limFault 4)
      errClim [] = true ∧
    writesWithin wEntry.S1 (limPtr ++ limFault 4) = true ∧
    (entry.dirty ++ (limPtr ++ limFault 4) ++ errClim).all
      (covered [] (exOf [] errRes) entry afterErr1) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S1.reg .rcx = some (.ptr 0 536) ∧ wEntry.S1.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_err1Exit : edgeOk2 [] afterErr1 exit9660 2 wAfterErr1.S0 [] = true ∧
    afterErr1.dirty.all (covered [] [] afterErr1 exit9660) = true := by decide +kernel

/-! ## The own test -/

theorem ok_ownPgO : edgeOk2 (σPg (.lit 0) offS (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] = true ∧
    own1.dirty.all (covered (σPg (.lit 0) offS (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = idxT := by decide +kernel

theorem ok_ownPg2 : edgeOk2 (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx)) own1 pg2 2
      wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax)
      (rg wOwn1.S1 .rcx)) [] own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offS ∧ rg wOwn1.S1 .rcx = idxT := by decide +kernel

theorem ok_ownOver : callOk2 [(34, rg wOwn1.S2 .rbp)] resOver [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧ writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .rbp)] (exOf resOver []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_ownFlag : rg wOwn1.S1 .rbp = flagA ∧ rg wOwn1.S2 .rbp = flagA := by decide +kernel

theorem ok_ownPanic : wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_pgOCell : edgeOk2 σO pgO cellO 2 wPgO.S0 [] = true ∧
    pgO.dirty.all (covered σO [] pgO cellO) = true ∧
    cellO.aliases = [(cellOSym, 2, 0)] := by decide +kernel

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_overRCell : edgeOk2 [] overR cell 3 wOverR.S0 [] = true ∧
    overR.dirty.all (covered [] [] overR cell) = true := by decide +kernel

/-! ## The slot's cell -/

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S1 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cellO obs) = true := by decide +kernel

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S0 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S0.mem = some (.lit 1, i)) := by decide +kernel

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

theorem ok_evRoom : edgeOk2 σG ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered σG [] ev evR) = true := by decide +kernel

theorem ok_evGrow : callOk2 σG [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered σG [] ev evR) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by decide +kernel

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

/-! ## `in_k`, the logarithm's misses and the size -/

theorem ok_obsGlog : edgeOk2 [] obs glog 2 wObs.S0 [] = true ∧
    (obs.dirty ++ []).all (covered [] [] obs glog) = true := by decide +kernel

theorem ok_obsInK : edgeOk2 [] obs inK 2 wObs.S0 [] = true ∧
    (obs.dirty ++ []).all (covered [] [] obs inK) = true := by decide +kernel

theorem ok_inKErr : callOk2 [] [] errRes inK afterErr2 2 wInK.S0 (limFault 48) errClim [] = true ∧
    writesWithin wInK.S0 (limFault 48) = true ∧
    (inK.dirty ++ limFault 48 ++ errClim).all (covered [] (exOf [] errRes) inK afterErr2) = true ∧
    wInK.S0.reg .rsp = some (.ptr 0 0) ∧ wInK.S0.reg .rdi = some (.ptr 0 200) ∧
    wInK.S0.reg .rcx = some (.ptr 0 536) ∧ wInK.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wInK.S0.mem = some (.lit 2, i)) := by decide +kernel

theorem ok_err2Exit : edgeOk2 [] afterErr2 exit10190 2 wAfterErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exit10190) = true := by decide +kernel

theorem ok_missErr : callOk2 [] [] errRes miss afterErr3 2 wMiss.S0 (limFault 32) errClim [] = true ∧
    writesWithin wMiss.S0 (limFault 32) = true ∧
    (miss.dirty ++ limFault 32 ++ errClim).all (covered [] (exOf [] errRes) miss afterErr3) = true ∧
    wMiss.S0.reg .rsp = some (.ptr 0 0) ∧ wMiss.S0.reg .rdi = some (.ptr 0 200) ∧
    wMiss.S0.reg .rcx = some (.ptr 0 536) ∧ wMiss.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wMiss.S0.mem = some (.lit 3, i)) := by decide +kernel

theorem ok_err3Exit : edgeOk2 [] afterErr3 exit9580 2 wAfterErr3.S0 [] = true ∧
    afterErr3.dirty.all (covered [] [] afterErr3 exit9580) = true := by decide +kernel

theorem ok_joinOob : edgeOk2 [] join oob 2 wJoin.S0 [] = true ∧
    join.dirty.all (covered [] [] join oob) = true := by decide +kernel

theorem ok_oobErr : callOk2 [] [] errRes oob exitOob 2 wOob.S0 (limFault 32) errClim [] = true ∧
    writesWithin wOob.S0 (limFault 32) = true ∧
    (oob.dirty ++ limFault 32 ++ errClim).all (covered [] (exOf [] errRes) oob exitOob) = true ∧
    wOob.S0.reg .rsp = some (.ptr 0 0) ∧ wOob.S0.reg .rdi = some (.ptr 0 200) ∧
    wOob.S0.reg .rcx = some (.ptr 0 536) ∧ wOob.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wOob.S0.mem = some (.lit 3, i)) := by decide +kernel

theorem ok_joinPick : edgeOk2 (σPick wJoin.S1) join pick 2 wJoin.S1 [] = true ∧
    join.dirty.all (covered (σPick wJoin.S1) [] join pick) = true ∧
    σPick wJoin.S1 = [(65, .bin .add .W64 (.var 64) (.bin .mul .W64 (.un .trunc .W32 (.var 62))
      (.lit 4))), (66, .un .trunc .W32 (.var 62))] := by
  decide +kernel

theorem ok_pickSym : pickSym = .bin .add .W64 (.var 64) (.bin .mul .W64 (.var 66) (.lit 4)) := by
  decide +kernel

/-- The size's leaf to the allocation path (4242): nothing written, R12D `sizes[e]`. -/
theorem ok_pickPath : writesWithin wPick.S0 [] = true ∧ wPick.S0.reg .r12 = some (.load 2 0 4) ∧
    wPick.S0.reg .rsp = some (.ptr 0 8) ∧ wPick.S0.reg .r15 = some (.var 15) := by decide +kernel


end


end ProverX64V3Clmul.Execute.SegWalk.AllocArm
