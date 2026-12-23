module

public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `AllocDyn` handler (x86-64): the walks from the cuts (`AllocDyn.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocDyn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [own1.i] entry.i entry.S
sym_walk wAfterErr1 := run code jt [exitDyn.i, 4242] afterErr1.i afterErr1.S
sym_walk wOwn1 := run code jt [pgO.i, pg2.i, panicI] own1.i own1.S
sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S
sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S
sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S
sym_walk wOverR := run code jt [cell.i] overR.i overR.S
sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S
sym_walk wEv := run code jt [evR.i] ev.i ev.S
sym_walk wEvR := run code jt [evS.i] evR.i evR.S
sym_walk wEvS := run code jt [obs.i] evS.i evS.S
sym_walk wObs := run code jt [glog.i] obs.i obs.S
sym_walk wAfterErr2 := run code jt [exitDyn.i, 4242] afterErr2.i afterErr2.S
sym_walk wMiss := run code jt [] miss.i miss.S
sym_walk wAfterErr3 := run code jt [exitDyn.i, 4242] afterErr3.i afterErr3.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The entry's leaf to `own1`: the cell `t` (ghost 33). -/
def σT (S : SState) : List (Nat × Sym) := [(33, rg S .r12)]

/-- To a page's slot (`PutKit.σPg`): the not-own flag, the cell's offset in its page, the page's
index. -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

/-- The page's index `t >> 16`, as the code forms it from R12 (`t`). -/
abbrev idxS : Sym := .bin .shr .W64 (.var 33) (.lit 16)

/-- The cell's address on the first range's path: the page's pointer and the offset. -/
abbrev cellOA : Sym := .bin .add .W64 (.load 2 0 8) offS

/-- To the first range's cell: its address, the page's pointer. -/
def σO : List (Nat × Sym) := [(22, cellOA), (48, .load 2 0 8)]

/-- The second own range's not-own flag in BPL (rustc's `setae`/`setb`/`orb` against the range's
end and start). -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp)
    (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 43)) (.var 33)).or
      (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 43)) (.var 33))) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .rbp)
      (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 43)) (.var 33)).or
        (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 43)) (.var 33))) (.lit 1) (.lit 0)))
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

/-- The flag `abandoned`. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- A call's return slot; a call on the segment's ranges. -/
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- `over`'s result: RAX the cell (ghost 22). -/
def resOver : List (Reg64 × Nat) := [(.rax, 22)]

/-- The event's push: the length, the slot. -/
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

/-- `ExecError::new`'s result at `o(%rsp)` (ghosts 62, 63), its 104 bytes. -/
def resErr (o : Nat) : List (Nat × Nat × Nat) := [(0, o + 8, 62), (0, o + 16, 63)]
def climErr (o : Nat) : List (Nat × Nat × Nat) := [(0, o + 8, o + 112)]

/-- The entry's writes: `ptr` at `48`. -/
def limPtr : List (Nat × Nat × Nat) := [(0, 56, 60)]

/-- The fault at `1536(%rsp)` and the return slot, before `ExecError::new`. -/
def limFault : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1544, 1592)]

/-- The error's copy at `848(%rsp)`. -/
def limCopy : List (Nat × Nat × Nat) := [(0, 856, 960)]

end

public section

/-! ## The entry -/

theorem ok_entryOwn : edgeOk2 (σT wEntry.S1) entry own1 2 wEntry.S1 limPtr = true ∧
    (entry.dirty ++ limPtr).all (covered (σT wEntry.S1) [] entry own1) = true ∧
    rg wEntry.S1 .r12 = .bin .add .W64 (.var 55) (.un (.bytes 0 4) .W64 (.var 61)) := by
  decide +kernel

theorem ok_entryErr : callOk2 [] [] (resErr 528) entry afterErr1 2 wEntry.S0 (limPtr ++ limFault)
      (climErr 528) [] = true ∧
    writesWithin wEntry.S0 (limPtr ++ limFault) = true ∧
    (entry.dirty ++ (limPtr ++ limFault) ++ climErr 528).all
      (covered [] (exOf [] (resErr 528)) entry afterErr1) = true ∧
    wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.ptr 0 536) ∧
    wEntry.S0.reg .rcx = some (.ptr 0 1544) := by decide +kernel

theorem ok_err1Exit : edgeOk2 [] afterErr1 exitDyn 2 wAfterErr1.S0 limCopy = true ∧
    (afterErr1.dirty ++ limCopy).all (covered [] [] afterErr1 exitDyn) = true := by decide +kernel

/-! ## The own test and the slot -/

theorem ok_own1Pg2 : edgeOk2 (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx))
      own1 pg2 2 wOwn1.S1 [] = true ∧
    own1.dirty.all (covered (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax)
      (rg wOwn1.S1 .rcx)) [] own1 pg2) = true ∧
    rg wOwn1.S1 .rax = offS ∧ rg wOwn1.S1 .rcx = idxS := by decide +kernel

theorem ok_own1PgO : edgeOk2 (σPg (.lit 0) offS (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] = true ∧
    own1.dirty.all (covered (σPg (.lit 0) offS (rg wOwn1.S4 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S4 .rax = idxS := by decide +kernel

theorem ok_own1Over : callOk2 [(34, rg wOwn1.S2 .rbp)] resOver [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧
    writesWithin wOwn1.S2 limCall = true ∧
    (own1.dirty ++ limCall ++ climSeg).all
      (covered [(34, rg wOwn1.S2 .rbp)] (exOf resOver []) own1 overR) = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) ∧
    wOwn1.S2.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_own1Flag : rg wOwn1.S1 .rbp = flagE ∧ rg wOwn1.S2 .rbp = flagE := by decide +kernel

theorem ok_own1Panic : wOwn1.S0.reg .rsp = some (.ptr 0 8) ∧ wOwn1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_pg2Cell : edgeOk2 [(22, rg wPg2.S0 .rax)] pg2 cell 2 wPg2.S0 [] = true ∧
    pg2.dirty.all (covered [(22, rg wPg2.S0 .rax)] [] pg2 cell) = true ∧
    rg wPg2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_pgOCellO : edgeOk2 σO pgO cellO 2 wPgO.S0 [] = true ∧
    pgO.dirty.all (covered σO [] pgO cellO) = true ∧
    cellO.aliases = [(cellOSym, 2, 0)] := by decide +kernel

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

/-! ## `in_k` and the errors -/

theorem ok_obsGlog : edgeOk2 [] obs glog 2 wObs.S0 [] = true ∧
    (obs.dirty ++ []).all (covered [] [] obs glog) = true := by decide +kernel

theorem ok_obsErr : callOk2 [] [] (resErr 192) obs afterErr2 2 wObs.S1 limFault (climErr 192)
      [] = true ∧ writesWithin wObs.S1 limFault = true ∧
    (obs.dirty ++ limFault ++ climErr 192).all
      (covered [] (exOf [] (resErr 192)) obs afterErr2) = true ∧
    wObs.S1.reg .rsp = some (.ptr 0 0) ∧ wObs.S1.reg .rdi = some (.ptr 0 200) ∧
    wObs.S1.reg .rcx = some (.ptr 0 1544) := by decide +kernel

theorem ok_err2Exit : edgeOk2 [] afterErr2 exitDyn 2 wAfterErr2.S0 limCopy = true ∧
    (afterErr2.dirty ++ limCopy).all (covered [] [] afterErr2 exitDyn) = true := by decide +kernel

theorem ok_missErr : callOk2 [] [] (resErr 848) miss afterErr3 2 wMiss.S0 limFault (climErr 848)
      [] = true ∧ writesWithin wMiss.S0 limFault = true ∧
    (miss.dirty ++ limFault ++ climErr 848).all
      (covered [] (exOf [] (resErr 848)) miss afterErr3) = true ∧
    wMiss.S0.reg .rsp = some (.ptr 0 0) ∧ wMiss.S0.reg .rdi = some (.ptr 0 856) ∧
    wMiss.S0.reg .rcx = some (.ptr 0 1544) := by decide +kernel

theorem ok_err3Exit : edgeOk2 [] afterErr3 exitDyn 2 wAfterErr3.S0 [] = true ∧
    (afterErr3.dirty ++ []).all (covered [] [] afterErr3 exitDyn) = true := by decide +kernel

/-! ## The leaves to the error exit: the error's registers, its copy to `848(%rsp)` -/

theorem ok_err1Leaf : WalkMem.copiesAt wAfterErr1.S0.mem 0 856 104 536 = true ∧
    wAfterErr1.S0.reg .rax = some (.load 0 536 8) ∧ wAfterErr1.S0.reg .r12 = some (.load 0 544 4) := by
  decide +kernel

theorem ok_err2Leaf : WalkMem.copiesAt wAfterErr2.S0.mem 0 856 104 200 = true ∧
    wAfterErr2.S0.reg .rax = some (.load 0 200 8) ∧ wAfterErr2.S0.reg .r12 = some (.load 0 208 8) := by
  decide +kernel

theorem ok_err3Leaf : wAfterErr3.S0.reg .rax = some (.load 0 856 8) ∧
    wAfterErr3.S0.reg .r12 = some (.load 0 864 4) := by decide +kernel

/-! ## The calls of `ExecError::new`: the fault's tag, RSI the program -/

theorem ok_errTags : (∀ i < 4, findWrite 0 (1544 + i) wEntry.S0.mem = some (.lit 6, i)) ∧
    (∀ i < 4, findWrite 0 (1544 + i) wObs.S1.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 0 (1544 + i) wMiss.S0.mem = some (.lit 3, i)) ∧
    wEntry.S0.reg .rsi = some (.var 56) ∧ wObs.S1.reg .rsi = some (.var 56) ∧
    wMiss.S0.reg .rsi = some (.var 56) := by decide +kernel

end


end ProverX64V3Clmul.Execute.SegWalk.AllocDyn
