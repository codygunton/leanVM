module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), the read loop: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wHead := run code jt [own1.i] head.i head.S

sym_walk wOwn1 := run code jt [pgO.i, ovC.i, pgA.i, 9665] own1.i own1.S

sym_walk wOvC := run code jt [] ovC.i ovC.S

sym_walk wPgA := run code jt [pg2.i, 9665] pgA.i pgA.S

sym_walk wPgO := run code jt [cellO.i] pgO.i pgO.S

sym_walk wCellO := run code jt [obs.i] cellO.i cellO.S

sym_walk wPg2 := run code jt [cell.i] pg2.i pg2.S

sym_walk wOverR := run code jt [cell.i] overR.i overR.S

sym_walk wCell := run code jt [obs.i, ev.i] cell.i cell.S

sym_walk wEv := run code jt [evR.i] ev.i ev.S

sym_walk wGret := run code jt [evR.i] gret.i gret.S

sym_walk wEvR := run code jt [evS.i] evR.i evR.S

sym_walk wEvS := run code jt [obs.i] evS.i evS.S

sym_walk wObs := run code jt [1253, 1106] obs.i obs.S

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The cell `b + j` as the code computes it. -/
abbrev cellT : Sym := .bin .add .W64 (.var 52) (.var 50)

/-- The cell's offset in its page, `32 (t mod 2^16)`. -/
abbrev offT : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- The page's index, `t >> 16`. -/
abbrev idxT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The second own range's not-own flag in R12B (rustc's `setae`, `seta`, `orb`). -/
abbrev flagE : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r12)
    (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .r12)
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
        (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
        (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
        (.lit 1) (.lit 0))))

/-- The new ghosts at the page's slot (`PutKit.σPg`). -/
def σPg (a34 a36 a37 : Sym) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 a37 (.lit 8))), (34, a34), (36, a36), (37, a37)]

/-- To `own1`: the cell `b + j`. -/
def σT : List (Nat × Sym) := [(33, cellT)]

/-- To `ovC` and `pgA`: the not-own flag. -/
def σF : List (Nat × Sym) := [(34, flagE)]

/-- `t` at `160(%rsp)`; `144(%rsp)`; `504(%rsp)`. -/
def limT : List (Nat × Nat × Nat) := [(0, 168, 176)]
def limL2 : List (Nat × Nat × Nat) := [(0, 152, 160)]
def limEv : List (Nat × Nat × Nat) := [(0, 152, 160), (0, 512, 520)]

/-- A call's return slot; the segment, a callee's range. -/
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- The flag `abandoned`. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- The slot's word read into ghosts `24`, `25`, `26` (`GetKit.σW`). -/
def σW : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- To the first range's own cell: the page's pointer (ghost 48), the cell's offset (ghost 36). -/
def σO : List (Nat × Sym) := [(48, .load 2 0 8), (36, offT)]

/-- The new event's place and the events' pointer. -/
def σV : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

/-- The cell's word is zero: its lanes' `or`. -/
def zT : SBool := .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.var 24) (.var 25)) (.var 26)) (.lit 0)

/-- `j ≥ 64`: bit 6 of `j`. -/
def c64 : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 64)) (.lit 0)).not

/-- `1 << j`'s low and high words, as `shl`, `shld` and the test of bit 6 compute them. -/
def loB : Sym := .ite c64 (.lit 0) (.bin .shl .W64 (.lit 1) (.var 50))
def hiB : Sym :=
  .ite c64 (.bin .shl .W64 (.lit 1) (.var 50)) (.tern .shld .W64 (.lit 0) (.lit 1) (.un .trunc .W32 (.var 50)))

/-- The word's new halves: bit `j` set unless the cell's word is zero. -/
def r13S : Sym := .bin .or .W64 (.var 53) (.ite zT (.lit 0) loB)
def r14S : Sym := .bin .or .W64 (.var 54) (.ite zT (.lit 0) hiB)

/-- The loop's end test, `j + 1 = nbits`. -/
def endC : SBool := .cmp .eq .W64 (.var 51) (.bin .add .W64 (.var 50) (.lit 1))

end

public section

/-! ## The head and the own tests -/

theorem ok_headOwn : edgeOk2 σT head own1 2 wHead.S0 [] = true ∧
    head.dirty.all (covered σT [] head own1) = true := by decide +kernel

theorem ok_own1Flag : rg wOwn1.S0 .r12 = flagE := by decide +kernel

theorem ok_own1PgA : edgeOk2 σF own1 pgA 2 wOwn1.S0 limT = true ∧
    (own1.dirty ++ limT).all (covered σF [] own1 pgA) = true := by decide +kernel

theorem ok_own1OvC : edgeOk2 σF own1 ovC 2 wOwn1.S0 limT = true ∧
    (own1.dirty ++ limT).all (covered σF [] own1 ovC) = true := by decide +kernel

theorem ok_own1PgO : edgeOk2 (σPg (.lit 0) offT (rg wOwn1.S2 .rax)) own1 pgO 2 wOwn1.S2 [] =
      true ∧
    own1.dirty.all (covered (σPg (.lit 0) offT (rg wOwn1.S2 .rax)) [] own1 pgO) = true ∧
    rg wOwn1.S2 .rax = idxT := by decide +kernel

theorem ok_own1Panic : wOwn1.S1.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_pgAPg2 : edgeOk2 (σPg (.var 34) (rg wPgA.S1 .rax) (rg wPgA.S1 .rcx)) pgA pg2 2
      wPgA.S1 [] = true ∧
    pgA.dirty.all (covered (σPg (.var 34) (rg wPgA.S1 .rax) (rg wPgA.S1 .rcx)) [] pgA pg2) =
      true ∧
    rg wPgA.S1 .rax = offT ∧ rg wPgA.S1 .rcx = idxT := by decide +kernel

theorem ok_pgAPanic : wPgA.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_ovC : callOk2 [(34, .var 34)] [(.rax, 22)] [] ovC overR 2 wOvC.S0 limCall climSeg [] =
      true ∧
    writesWithin wOvC.S0 limCall = true ∧
    (ovC.dirty ++ limCall ++ climSeg).all
      (covered [(34, .var 34)] (exOf [(.rax, 22)] []) ovC overR) = true ∧
    wOvC.S0.reg .rsp = some (.ptr 0 0) ∧ wOvC.S0.reg .rdi = some (.ptr 1 0) ∧
    wOvC.S0.reg .rsi = some (.var 33) := by decide +kernel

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

theorem ok_cellOKeep : edgeOk2 σW cellO obs 2 wCellO.S0 [] = true ∧
    (dirtyRs ++ []).all (covered σW [] cellO obs) = true := by decide +kernel

theorem ok_cellOAb : edgeOk2 σW cellO obs 2 wCellO.S1 ([] ++ limAb) = true ∧
    (dirtyRs ++ ([] ++ limAb)).all (covered σW [] cellO obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCellO.S1.mem = some (.lit 1, i)) := by decide +kernel

/-! ## The cell's state -/

theorem ok_cellKeep : edgeOk2 σW cell obs 2 wCell.S0 limL2 = true ∧
    edgeOk2 σW cell obs 2 wCell.S2 limL2 = true ∧
    (dirtyRs ++ limL2).all (covered σW [] cell obs) = true := by decide +kernel

theorem ok_cellAb : edgeOk2 σW cell obs 2 wCell.S3 (limL2 ++ limAb) = true ∧
    edgeOk2 σW cell obs 2 wCell.S5 (limL2 ++ limAb) = true ∧
    (dirtyRs ++ (limL2 ++ limAb)).all (covered σW [] cell obs) = true ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S3.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wCell.S5.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_cellEv : edgeOk2 σW cell ev 2 wCell.S1 limEv = true ∧
    edgeOk2 σW cell ev 2 wCell.S4 limEv = true ∧ edgeOk2 σW cell ev 2 wCell.S6 limEv = true ∧
    (dirtyRs ++ limEv).all (covered σW [] cell ev) = true := by decide +kernel

/-! ## The event -/

theorem ok_evRoom : edgeOk2 [(38, .load 1 16 8)] ev evR 2 wEv.S0 [] = true ∧
    ev.dirty.all (covered [(38, .load 1 16 8)] [] ev evR) = true := by decide +kernel

theorem ok_evGrow : callOk2 [(38, .load 1 16 8)] [] [] ev gret 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    (ev.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] ev gret) = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_gret : edgeOk2 [] gret evR 2 wGret.S0 [] = true ∧
    gret.dirty.all (covered [] [] gret evR) = true := by decide +kernel

theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true ∧
    evR.dirty.all (covered σV [] evR evS) = true := by decide +kernel

theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evS.dirty ++ [(1, 16, 24)]).all (covered [] [] evS obs) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wEvS.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wEvS.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wEvS.S0.mem = some (.un .trunc .W32 (.var 33), i)) := by
  decide +kernel

/-! ## The bit -/

/-- From the observe: nothing written, `j + 1` in RBX, the word's new halves in R13 and R14; on to
the head or the word's end by `endC`. -/
theorem ok_O : writesWithin wObs.S0 [] = true ∧ wObs.S0.reg .rsp = some (.ptr 0 8) ∧
    wObs.S0.reg .rbx = some (.bin .add .W64 (.var 50) (.lit 1)) ∧
    wObs.S0.reg .r13 = some r13S ∧ wObs.S0.reg .r14 = some r14S ∧
    wObs.S0.reg .r15 = some (.var 15) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body
