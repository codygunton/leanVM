module

public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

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
sym_walk wOverR := run code jt [obs.i, ev.i] overR.i overR.S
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

/-- To the first range's cell: its address, the page's pointer. -/
def σCO (S : SState) : List (Nat × Sym) :=
  [(22, mkAdd64 (mkAdd64 (rg S .rax) (mkBin .mul .W64 offS (.lit 1))) (.lit 0)), (48, rg S .rax)]

/-- To the second range's cell: its address. -/
def σC2 (S : SState) : List (Nat × Sym) := [(22, rg S .rax)]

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

/-- `ExecError::new`'s result at `192(%rsp)` (ghosts 40, 42), its 104 bytes: `ErrStep.errRes`,
`ErrStep.errClim`. -/
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]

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

theorem ok_entryOwn : edgeOk2 (σT wEntry.S0) entry own1 2 wEntry.S0 limPtr = true := by
  decide +kernel

theorem ok_entryErr : callOk2 [] [] resErr entry afterErr1 2 wEntry.S1
      (limPtr ++ limFault 4) climErr [] = true ∧
    writesWithin wEntry.S1 (limPtr ++ limFault 4) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S1.reg .rcx = some (.ptr 0 536) := by decide +kernel

theorem ok_err1Exit : edgeOk2 [] afterErr1 exit9660 2 wAfterErr1.S0 [] = true := by decide +kernel

/-! ## The own test -/

theorem ok_ownPgO : edgeOk2 (σPg (.lit 0) offS (rg wOwn1.S4 .rax)) own1 pgO 2 wOwn1.S4 [] = true := by
  decide +kernel
theorem ok_ownPg2 : edgeOk2 (σPg (rg wOwn1.S1 .rbp) (rg wOwn1.S1 .rax) (rg wOwn1.S1 .rcx)) own1 pg2 2
      wOwn1.S1 [] = true := by decide +kernel
theorem ok_ownOver : callOk2 [(34, rg wOwn1.S2 .rbp)] resOver [] own1 overR 2 wOwn1.S2 limCall
      climSeg [] = true ∧ writesWithin wOwn1.S2 limCall = true ∧
    wOwn1.S2.reg .rsp = some (.ptr 0 0) ∧ wOwn1.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_pgOCell : edgeOk2 (σCO wPgO.S0) pgO cellO 2 wPgO.S0 [] = true := by decide +kernel
theorem ok_pg2Cell : edgeOk2 (σC2 wPg2.S0) pg2 cell 2 wPg2.S0 [] = true := by decide +kernel

/-! ## The state's decision -/

theorem ok_cellO0 : edgeOk2 σW cellO obs 2 wCellO.S0 limAb = true := by decide +kernel
theorem ok_cellO1 : edgeOk2 σW cellO obs 2 wCellO.S1 [] = true := by decide +kernel

theorem ok_cell0 : edgeOk2 σW cell obs 2 wCell.S0 [] = true := by decide +kernel
theorem ok_cell1 : edgeOk2 σW cell ev 2 wCell.S0 [] = true := by decide +kernel
theorem ok_cell2 : edgeOk2 σW cell obs 2 wCell.S1 [] = true := by decide +kernel
theorem ok_cell3 : edgeOk2 σW cell obs 2 wCell.S2 limAb = true := by decide +kernel
theorem ok_cell4 : edgeOk2 σW cell ev 2 wCell.S3 [] = true := by decide +kernel
theorem ok_cell5 : edgeOk2 σW cell ev 2 wCell.S4 [] = true := by decide +kernel
theorem ok_cell6 : edgeOk2 σW cell obs 2 wCell.S5 limAb = true := by decide +kernel

theorem ok_overR0 : edgeOk2 σW overR obs 2 wOverR.S0 [] = true := by decide +kernel
theorem ok_overR1 : edgeOk2 σW overR ev 2 wOverR.S0 [] = true := by decide +kernel
theorem ok_overR2 : edgeOk2 σW overR obs 2 wOverR.S1 [] = true := by decide +kernel
theorem ok_overR3 : edgeOk2 σW overR obs 2 wOverR.S2 limAb = true := by decide +kernel
theorem ok_overR4 : edgeOk2 σW overR ev 2 wOverR.S3 [] = true := by decide +kernel
theorem ok_overR5 : edgeOk2 σW overR ev 2 wOverR.S4 [] = true := by decide +kernel
theorem ok_overR6 : edgeOk2 σW overR obs 2 wOverR.S5 limAb = true := by decide +kernel

/-! ## The event -/

theorem ok_evRoom : edgeOk2 σG ev evR 2 wEv.S0 [] = true := by decide +kernel
theorem ok_evGrow : callOk2 σG [] [] ev evR 2 wEv.S1 limCall climSeg [] = true ∧
    writesWithin wEv.S1 limCall = true ∧
    wEv.S1.reg .rsp = some (.ptr 0 0) ∧ wEv.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel
theorem ok_evSlot : edgeOk2 σV evR evS 2 wEvR.S0 [] = true := by decide +kernel
theorem ok_evPush : edgeOk2 [] evS obs 2 wEvS.S0 limEv = true := by decide +kernel

/-! ## `in_k`, the logarithm's misses and the size -/

theorem ok_obsGlog : edgeOk2 [] obs glog 2 wObs.S0 [] = true := by decide +kernel
theorem ok_obsInK : edgeOk2 [] obs inK 2 wObs.S0 [] = true := by decide +kernel

theorem ok_inKErr : callOk2 [] [] resErr inK afterErr2 2 wInK.S0 (limFault 48)
      climErr [] = true ∧ writesWithin wInK.S0 (limFault 48) = true ∧
    wInK.S0.reg .rsp = some (.ptr 0 0) ∧ wInK.S0.reg .rdi = some (.ptr 0 200) ∧
    wInK.S0.reg .rcx = some (.ptr 0 536) := by decide +kernel
theorem ok_err2Exit : edgeOk2 [] afterErr2 exit10190 2 wAfterErr2.S0 [] = true := by decide +kernel

theorem ok_missErr : callOk2 [] [] resErr miss afterErr3 2 wMiss.S0 (limFault 32)
      climErr [] = true ∧ writesWithin wMiss.S0 (limFault 32) = true ∧
    wMiss.S0.reg .rsp = some (.ptr 0 0) ∧ wMiss.S0.reg .rdi = some (.ptr 0 200) ∧
    wMiss.S0.reg .rcx = some (.ptr 0 536) := by decide +kernel
theorem ok_err3Exit : edgeOk2 [] afterErr3 exit9580 2 wAfterErr3.S0 [] = true := by decide +kernel

theorem ok_joinOob : edgeOk2 [] join oob 2 wJoin.S0 [] = true := by decide +kernel
theorem ok_oobErr : callOk2 [] [] resErr oob exitOob 2 wOob.S0 (limFault 32)
      climErr [] = true ∧ writesWithin wOob.S0 (limFault 32) = true ∧
    wOob.S0.reg .rsp = some (.ptr 0 0) ∧ wOob.S0.reg .rdi = some (.ptr 0 200) ∧
    wOob.S0.reg .rcx = some (.ptr 0 536) := by decide +kernel

theorem ok_joinPick : edgeOk2 (σPick wJoin.S1) join pick 2 wJoin.S1 [] = true := by decide +kernel
theorem ok_pickPath : edgeOk2 [] pick exitPath 2 wPick.S0 [] = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.AllocArm
