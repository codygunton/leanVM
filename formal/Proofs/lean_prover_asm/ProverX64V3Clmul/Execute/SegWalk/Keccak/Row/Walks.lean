module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: the walks and their checks

The walks from table `5`'s cuts (`Keccak.Row.Cuts`) and the checks of their edges: the kit's
drain's (`drainDChecks`, `bornDList`) and row's (`rowChecks`, `bornRList`), and the new chunk's
own (`newKChecks`), with the leaves' writes. Each check is `decide +kernel` here, in the walks'
module.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit

set_option Elab.async false

sym_walk wTag := run code jt [keccakT.loop, keccakT.drained] keccakT.tag (tagCut keccakT).S
sym_walk wLoop := run code jt [keccakT.body, keccakT.grown] keccakT.loop (loopCut keccakT).S
sym_walk wGrown := run code jt [keccakT.body] keccakT.grown (grownCut keccakT).S
sym_walk wBody := run code jt [keccakT.loop, keccakT.drained] keccakT.body (bodyCut keccakT).S
sym_walk wDrained := run code jt [keccakT.mret, keccakT.hdr] keccakT.drained
  (drainedCut keccakT).S
sym_walk wMret := run code jt [10706] keccakT.mret (mretCut keccakT).S
sym_walk wPm := run code jt [keccakT.hdr] pmCut.i pmCut.S
sym_walk wHdr := run code jt [keccakT.row] keccakT.hdr (hdrCut keccakT).S
sym_walk wRow := run code jt [keccakT.fin] keccakT.row (rowCut keccakT).S
-- The row is there (`rowIn`), before the pc's step and the test of the loop.
sym_walk wRowIn := run code jt [rowIn.i] keccakT.row (rowCut keccakT).S

public section

theorem ok_drain :
    (drainDChecks keccakT wTag.S0 wTag.S1 wLoop.S0 wLoop.S1 wGrown.S0 wBody.S0).all id = true := by
  decide +kernel

theorem ok_bornD : (bornDList keccakT).all id = true := by decide +kernel

theorem ok_row : (rowChecks keccakT wHdr.S0 wRow.S0).all id = true := by decide +kernel

theorem ok_rowIn : edgeOk2 [] (rowCut keccakT) rowIn 3 wRowIn.S0 (limRow keccakT) = true ∧
    (low ((rowCut keccakT).dirty ++ limRow keccakT)).all (covered [] [] (rowCut keccakT) rowIn) = true := by decide +kernel

theorem ok_bornR : (bornRList keccakT).all id = true := by decide +kernel

theorem ok_new : (newKChecks wDrained.S1 wDrained.S0 wMret.S1 wPm.S0).all id = true := by
  decide +kernel

theorem mem_tag : wTag.S0.mem = tagMem keccakT ∧ wTag.S1.mem = tagMem keccakT := by decide +kernel
theorem mem_body : wBody.S0.mem = bodyMem keccakT := by decide +kernel
theorem mem_row : rowMemOk keccakT wRow.S0 := by unfold rowMemOk; decide +kernel
theorem mem_rowIn : rowMemOk keccakT wRowIn.S0 := by unfold rowMemOk; decide +kernel
theorem mem_fldIn : rowFldOk keccakT wRowIn.S0 = true := by decide +kernel
/-- The row's push writes the row's fields. -/
theorem mem_fld : rowFldOk keccakT wRow.S0 = true := by decide +kernel

/-- The drain's end's leaves stage the row's placed fills and counts, `2080(%rsp)` to `528(%rsp)`. -/
theorem mem_staged : (∀ j < 19, ∀ i < 8, findWrite 0 (536 + 8 * j + i) wDrained.S0.mem =
      some (.load 0 (2088 + 8 * j) 8, i)) ∧
    ∀ j < 19, ∀ i < 8, findWrite 0 (536 + 8 * j + i) wDrained.S1.mem =
      some (.load 0 (2088 + 8 * j) 8, i) := by
  decide +kernel

theorem rsp_row : wHdr.S0.reg .rsp = some (.ptr 0 8) ∧ wRow.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The drain's end's leaves' `nbump`, and RSP at its way to the last chunk's header, at the null
chunk, at `push_mut`'s return's way to the header. -/
theorem mem_drained : (∀ i < 1, findWrite 1 (265 + i) wDrained.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 1, findWrite 1 (265 + i) wDrained.S1.mem = some (.lit 0, i)) ∧
    wDrained.S0.reg .rsp = some (.ptr 0 8) ∧ wMret.S0.reg .rsp = some (.ptr 0 8) ∧
    wPm.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The new chunk's staged header: its capacity `2^14`, the block (ghost 48), its length `0`. -/
theorem mem_pm : (∀ i < 8, findWrite 0 (1544 + i) wMret.S1.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 0 (1552 + i) wMret.S1.mem = some (.var 48, i)) ∧
    (∀ i < 8, findWrite 0 (1560 + i) wMret.S1.mem = some (.lit 0, i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
