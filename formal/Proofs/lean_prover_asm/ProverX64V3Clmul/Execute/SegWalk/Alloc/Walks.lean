module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Alloc.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s allocation path (x86-64): the walks from the cuts (`Alloc.Cuts`)

Each walk's leaf states are definitions of this module (`sym_walk`), so the edges' checks are
here, one per leaf: `edgeOk2` to a cut, `callOk2` to a call's return cut with the call's
arguments. The leaves of a walk, in order:

- `wEntry`: `ExecError::new` of the region (`S0`), `join1` with and without `used`'s update
  (`S1`, `S2`), `cov1` (`S3`), `ExecError::new` of the cell (`S4`);
- `wCov1`: the cache's insert; `wIns`: `join1` without and with `used`'s update;
- `wJoin1`: `join2` with the word `1` (`S0`), `cov2` (`S1`); `wCov2`: `join2` with the product;
- `wJoin2`: `over` (`S0`, a cell in neither own range, and `S0` again, one past the first),
  `expect_failed` (`S1`, `S3`), `ownPg` (`S2`, the second own range; `S4`, the first);
- `wPg`: `cell`;
- `wCell`: `spread` (`S0`), the next hint after a store on an own cell (`S1`), `ev` (`S2`),
  `grow_one` (`S3`), the next hint after a conflict (`S4`, `S5`, `S7`) or an equal word (`S6`);
- `wEv`: `spread` (`S0`), the next hint (`S1`); `wGrow`: `ev`; `wSpread`: the next hint;
- `wErr1`: the error exit (`S0`), the `Ok` niche (`S0`, contradicted); `wErr2`: the error exit.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [250, 9593, 9580, 4258, 4277, 4302] entry.i entry.S
sym_walk wChk2 := run code jt [250, 9593, 9580, 4277, 4302] chk2.i chk2.S
sym_walk wCov1 := run code jt [250, 9593, 9580] cov1.i cov1.S
sym_walk wIns := run code jt [4302] afterIns.i afterIns.S
sym_walk wJoin1 := run code jt [4307, 4328] join1.i join1.S
sym_walk wCov2 := run code jt [4328] cov2.i cov2.S
sym_walk wJoin2 := run code jt [4361, 4370] join2.i join2.S
sym_walk wPg := run code jt [4370] ownPg.i ownPg.S
sym_walk wCell := run code jt [250, 237] cell.i cell.S
sym_walk wEv := run code jt [250] ev.i ev.S
sym_walk wGrow := run code jt [237] afterGrow.i afterGrow.S
sym_walk wSpread := run code jt [250] afterSpread.i afterSpread.S
sym_walk wErr1 := run code jt [9593, 4258] afterErr1.i afterErr1.S
sym_walk wErr2 := run code jt [9580] afterErr2.i afterErr2.S

@[expose] public section

/-- What a call on the segment may write in it: all but the page table (`72`, `80`) and the
g-power table's pointer (`184`), which `SegHeld` keeps. -/
def segClim : List (Nat × Nat × Nat) := [(1, 0, 72), (1, 88, 184), (1, 192, 272)]

/-- `ExecError::new`'s result: the error's site capacity (ghost 40), the next word (ghost 42);
its 104 bytes (`ErrStep.errRes`, `ErrStep.errClim`). -/
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- The leaves' writes. -/
def limErr2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 544)]
def limErr1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def limJ1a : List (Nat × Nat × Nat) := [(1, 264, 265), (1, 248, 256), (0, 1100, 1104)]
def limJ1b : List (Nat × Nat × Nat) := [(1, 264, 265), (0, 1100, 1104)]
def limFlag : List (Nat × Nat × Nat) := [(1, 264, 265)]
def limInsA : List (Nat × Nat × Nat) := [(0, 1100, 1104)]
def limInsB : List (Nat × Nat × Nat) := [(0, 1100, 1104), (1, 248, 256)]
def limWord : List (Nat × Nat × Nat) := [(0, 200, 224), (1, 248, 256)]
def limOver : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 200, 224), (1, 248, 256)]
def limRet : List (Nat × Nat × Nat) := [(0, 0, 8)]
def limCellCall : List (Nat × Nat × Nat) := [(0, 0, 8), (4, 0, 32)]
def limCellNext : List (Nat × Nat × Nat) := [(0, 532, 536), (1, 264, 265), (4, 0, 32)]
def limEvCall : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 16, 24), (4, 0, 32)]
def limEvNext : List (Nat × Nat × Nat) := [(0, 532, 536), (1, 16, 24), (4, 0, 32)]
def limNext : List (Nat × Nat × Nat) := [(0, 532, 536)]

/-- The writes of a leaf from `cell` or `ev` outside the born region 4, which the cut after drops. -/
def limCellNext' : List (Nat × Nat × Nat) := [(0, 532, 536), (1, 264, 265)]
def limEvNext' : List (Nat × Nat × Nat) := [(0, 532, 536), (1, 16, 24)]
def limEvCall' : List (Nat × Nat × Nat) := [(0, 0, 8), (1, 16, 24)]

/-- The ownership RBP holds at `cell`, from a leaf of `wJoin2`. -/
def bpOf (S : SState) : Sym := (S.reg .rbp).getD (.lit 0)

/-- The ghosts at `ownPg`: the page's slot, the ownership. -/
def σPg (S : SState) : List (Nat × Sym) :=
  [(28, mkAdd64 (mkAdd64 (.var 44) (mkBin .mul .W64 pgIdx (.lit 8))) (.lit 0)), (29, bpOf S)]

/-- The ghosts at `ev` from `cell`: the event's address, the old state, the events' length and
buffer. -/
def σEv : List (Nat × Sym) :=
  [(41, mkAdd64 (mkAdd64 (.load 1 8 8) (mkBin .shl .W64 (.load 1 16 8) (.lit 5))) (.lit 0)),
    (42, .un (.zext .W8) .W32 (.load 4 28 1)), (43, .load 1 16 8), (46, .load 1 8 8)]

/-- The ghosts at `grow_one`'s return from `cell`. -/
def σGrow : List (Nat × Sym) := [(42, .un (.zext .W8) .W32 (.load 4 28 1)), (43, .load 1 16 8)]

/-- The ghosts at `ev` from `afterGrow`. -/
def σGrowEv : List (Nat × Sym) :=
  [(41, mkAdd64 (mkAdd64 (.load 1 8 8) (mkBin .shl .W64 (.var 43) (.lit 5))) (.lit 0)), (46, .load 1 8 8)]

/-- The word `g^next_free` at `join2` from `cov2`: the product. -/
def σProd : List (Nat × Sym) := [(27, ProverX64V3Clmul.Field.Inv.mulT (.load 4 0 8) (.load 5 0 8))]

end

public section

/-! ## The entry and the region's check -/

theorem ok_entryChk2 : edgeOk2 [] entry chk2 4 wEntry.S0 [] = true ∧
    writesWithin wEntry.S0 [] = true ∧
    entry.dirty.all (covered [] [] entry chk2) = true := by decide +kernel

theorem ok_entryErr1 : callOk2 [] [] resErr entry afterErr1 4 wEntry.S1 limErr1 climErr [] = true ∧
    writesWithin wEntry.S1 limErr1 = true ∧
    (entry.dirty ++ limErr1 ++ climErr).all (covered [] (exOf [] resErr) entry afterErr1) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧ wEntry.S1.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S1.reg .rcx = some (.ptr 0 536) ∧ wEntry.S1.reg .rsi = some (.var 31) ∧
    wEntry.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_entryErr1_tag : ∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_chk2Err2 : callOk2 [] [] resErr chk2 afterErr2 4 wChk2.S0 limErr2 climErr [] = true ∧
    writesWithin wChk2.S0 limErr2 = true ∧
    (chk2.dirty ++ limErr2 ++ climErr).all (covered [] (exOf [] resErr) chk2 afterErr2) = true ∧
    wChk2.S0.reg .rsp = some (.ptr 0 0) ∧ wChk2.S0.reg .rdi = some (.ptr 0 200) ∧
    wChk2.S0.reg .rcx = some (.ptr 0 536) ∧ wChk2.S0.reg .rsi = some (.var 38) ∧
    wChk2.S0.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 39)) := by decide +kernel

theorem ok_chk2Err2_tag : ∀ i < 4, findWrite 0 (536 + i) wChk2.S0.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_chk2J1a : edgeOk2 [] chk2 join1 4 wChk2.S1 limJ1a = true ∧
    (chk2.dirty ++ limJ1a).all (covered [] [] chk2 join1) = true := by decide +kernel

theorem ok_chk2J1b : edgeOk2 [] chk2 join1 4 wChk2.S2 limJ1b = true ∧
    (chk2.dirty ++ limJ1b).all (covered [] [] chk2 join1) = true := by decide +kernel

theorem ok_chk2Cov1 : edgeOk2 σCov chk2 cov1 4 wChk2.S3 limFlag = true ∧
    (chk2.dirty ++ limFlag).all (covered σCov [] chk2 cov1) = true := by decide +kernel

/-! ## `g_note` -/

theorem ok_ins : callOk2 [] [] [] cov1 afterIns 4 wCov1.S0 limRet segClim [] = true ∧
    (cov1.dirty ++ limRet ++ segClim).all (covered [] [] cov1 afterIns) = true ∧
    wCov1.S0.reg .rsp = some (.ptr 0 0) ∧ wCov1.S0.reg .rdi = some (.ptr 1 192) ∧
    wCov1.S0.reg .rdx = some nfS ∧
    wCov1.S0.reg .rsi = some (ProverX64V3Clmul.Field.Inv.mulT (.load 4 0 8) (.load 5 0 8)) := by
  decide +kernel

theorem ok_insJ1a : edgeOk2 [] afterIns join1 4 wIns.S0 limInsA = true ∧
    (afterIns.dirty ++ limInsA).all (covered [] [] afterIns join1) = true := by decide +kernel

theorem ok_insJ1b : edgeOk2 [] afterIns join1 4 wIns.S1 limInsB = true ∧
    (afterIns.dirty ++ limInsB).all (covered [] [] afterIns join1) = true := by decide +kernel

/-! ## `g_pow` -/

theorem ok_join1Join2 : edgeOk2 [(27, .lit 1)] join1 join2 4 wJoin1.S0 limFlag = true ∧
    (join1.dirty ++ limFlag).all (covered [(27, .lit 1)] [] join1 join2) = true := by decide +kernel

theorem ok_join1Cov2 : edgeOk2 σCov join1 cov2 4 wJoin1.S1 [] = true ∧
    join1.dirty.all (covered σCov [] join1 cov2) = true := by decide +kernel

theorem ok_cov2Join2 : edgeOk2 σProd cov2 join2 4 wCov2.S0 [] = true ∧
    cov2.dirty.all (covered σProd [] cov2 join2) = true := by decide +kernel

/-! ## The cell's place -/

theorem ok_over : callOk2 [(29, bpOf wJoin2.S0)] [(.rax, 26)] [] join2 cell 4 wJoin2.S0 limOver
      segClim [] = true ∧
    (join2.dirty ++ limOver ++ segClim).all
      (covered [(29, bpOf wJoin2.S0)] (exOf [(.rax, 26)] []) join2 cell) = true ∧
    wJoin2.S0.reg .rsp = some (.ptr 0 0) ∧ wJoin2.S0.reg .rdi = some (.ptr 1 0) ∧
    wJoin2.S0.reg .rsi = some (.un .trunc .W32 cellS) := by decide +kernel

theorem ok_stop : wJoin2.S1.reg .rsp = some (.ptr 0 0) ∧ wJoin2.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem ok_pg2 : edgeOk2 (σPg wJoin2.S2) join2 ownPg 4 wJoin2.S2 limWord = true ∧
    (join2.dirty ++ limWord).all (covered (σPg wJoin2.S2) [] join2 ownPg) = true := by decide +kernel

theorem ok_pg4 : edgeOk2 (σPg wJoin2.S4) join2 ownPg 4 wJoin2.S4 limWord = true ∧
    (join2.dirty ++ limWord).all (covered (σPg wJoin2.S4) [] join2 ownPg) = true := by decide +kernel

theorem ok_pgCell : edgeOk2 [(26, (wPg.S0.reg .rax).getD (.lit 0))] ownPg cell 4 wPg.S0 [] = true ∧
    ownPg.dirty.all (covered [(26, (wPg.S0.reg .rax).getD (.lit 0))] [] ownPg cell) = true := by
  decide +kernel

/-! ## `store` -/

theorem ok_cellSpread : callOk2 [] [] [] cell afterSpread 4 wCell.S0 limCellCall segClim [] = true ∧
    (baseDirty ++ limRet ++ segClim).all (covered [] [] cell afterSpread) = true ∧
    wCell.S0.reg .rsp = some (.ptr 0 0) ∧ wCell.S0.reg .rdi = some (.ptr 1 0) ∧
    wCell.S0.reg .rsi = some (.un .trunc .W32 cellS) ∧ wCell.S0.reg .rdx = some (.ptr 0 200) := by
  decide +kernel

theorem ok_cellNext : (∀ S ∈ [wCell.S1, wCell.S4, wCell.S5, wCell.S6, wCell.S7],
      edgeOk2 [] cell exitNext 4 S limCellNext = true) ∧
    (baseDirty ++ limCellNext').all (covered [] [] cell exitNext) = true := by decide +kernel

theorem ok_cellEv : edgeOk2 σEv cell ev 4 wCell.S2 limCellCall.tail = true ∧
    (baseDirty ++ []).all (covered σEv [] cell ev) = true := by decide +kernel

theorem ok_cellGrow : callOk2 σGrow [] [] cell afterGrow 4 wCell.S3 limCellCall segClim [] = true ∧
    (baseDirty ++ limRet ++ segClim).all (covered σGrow [] cell afterGrow) = true ∧
    wCell.S3.reg .rsp = some (.ptr 0 0) ∧ wCell.S3.reg .rdi = some (.ptr 1 0) := by decide +kernel

/-! ## The event and the exits -/

theorem ok_evSpread : callOk2 [] [] [] ev afterSpread 4 wEv.S0 limEvCall segClim [] = true ∧
    (baseDirty ++ limEvCall' ++ segClim).all (covered [] [] ev afterSpread) = true ∧
    wEv.S0.reg .rsp = some (.ptr 0 0) ∧ wEv.S0.reg .rdi = some (.ptr 1 0) ∧
    wEv.S0.reg .rsi = some (.un .trunc .W32 cellS) ∧ wEv.S0.reg .rdx = some (.ptr 0 200) := by
  decide +kernel

theorem ok_evNext : edgeOk2 [] ev exitNext 4 wEv.S1 limEvNext = true ∧
    (baseDirty ++ limEvNext').all (covered [] [] ev exitNext) = true := by decide +kernel

theorem ok_growEv : edgeOk2 σGrowEv afterGrow ev 4 wGrow.S0 [] = true ∧
    afterGrow.dirty.all (covered σGrowEv [] afterGrow ev) = true := by decide +kernel

theorem ok_spreadNext : edgeOk2 [] afterSpread exitNext 4 wSpread.S0 limNext = true ∧
    (afterSpread.dirty ++ limNext).all (covered [] [] afterSpread exitNext) = true := by decide +kernel

theorem ok_err1Exit : edgeOk2 [] afterErr1 exitErr1 4 wErr1.S0 [] = true ∧
    afterErr1.dirty.all (covered [] [] afterErr1 exitErr1) = true := by decide +kernel

theorem ok_err2Exit : edgeOk2 [] afterErr2 exitErr2 4 wErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exitErr2) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
