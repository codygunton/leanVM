module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.WalksS
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.WalksS

/-!
# `quicksort`'s walks: the merge

Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.FieldKClosure04

set_option Elab.async false

@[expose] public section

sym_walk wBm := run code (jumpTable code) cutsS bm.i bm.S

sym_walk wBi := run code (jumpTable code) cutsS bi.i bi.S

sym_walk wBk := run code (jumpTable code) cutsS bk.i bk.S

sym_walk wBo := run code (jumpTable code) cutsS bo.i bo.S

sym_walk wBp := run code (jumpTable code) cutsS bp.i bp.S

theorem okBmBi : edgeOkF 18 σBi bm bi 2 wBm.S0 (writable bm) = true := by
  heavy_decide

theorem okBiBk1 : edgeOkF 18 σBk bi bk 2 wBi.S0 (writable bi) = true := by
  heavy_decide

theorem okBiBk2 : edgeOkF 18 σBk bi bk 2 wBi.S1 (writable bi) = true := by
  heavy_decide

theorem okBkBo1 : edgeOkF 18 σBn bk bo 2 wBk.S0 (writable bk) = true := by
  heavy_decide

theorem okBkBi1 : edgeOkF 18 σBn bk bi 2 wBk.S0 (writable bk) = true := by
  heavy_decide

theorem okBkBo2 : edgeOkF 18 σBn bk bo 2 wBk.S1 (writable bk) = true := by
  heavy_decide

theorem okBkBi2 : edgeOkF 18 σBn bk bi 2 wBk.S1 (writable bk) = true := by
  heavy_decide

theorem okBoX1 : edgeOkF 18 [] bo x 2 wBo.S0 (writable bo) = true := by
  heavy_decide

theorem okBoX2 : edgeOkF 18 [] bo x 2 wBo.S3 (writable bo) = true := by
  heavy_decide

theorem okBoBp : edgeOkF 18 σBp bo bp 2 wBo.S4 (writable bo) = true := by
  heavy_decide

theorem okBpX1 : edgeOkF 18 [] bp x 2 wBp.S0 (writable bp) = true := by
  heavy_decide

theorem okBpX2 : edgeOkF 18 [] bp x 2 wBp.S3 (writable bp) = true := by
  heavy_decide

/-- These walks write only the frame. -/
theorem wFrM : writesWithin wBm.S0 [(0, 0, F)] = true ∧
    writesWithin wBo.S0 [(0, 0, F)] = true ∧
    writesWithin wBo.S3 [(0, 0, F)] = true ∧
    writesWithin wBo.S4 [(0, 0, F)] = true := by
  heavy_decide

/-- The front's entry: the second half's, or the first's. -/
theorem wBi_put : PutOk 4 0 (lds 2 0) wBi.S0 = true ∧
    writesWithin wBi.S0 [(0, 0, F), (4, 0, 32)] = true ∧
    PutOk 4 0 (lds 3 0) wBi.S1 = true ∧
    writesWithin wBi.S1 [(0, 0, F), (4, 0, 32)] = true := by
  heavy_decide

/-- The back's entry: the first half's, or the second's. -/
theorem wBk_put : PutOk 4 0 (lds 2 0) wBk.S0 = true ∧
    writesWithin wBk.S0 [(0, 0, F), (4, 0, 32)] = true ∧
    PutOk 4 0 (lds 3 0) wBk.S1 = true ∧
    writesWithin wBk.S1 [(0, 0, F), (4, 0, 32)] = true := by
  heavy_decide

/-- The middle entry. -/
theorem wBp_put : PutOk 3 0 (lds 2 0) wBp.S0 = true ∧
    writesWithin wBp.S0 [(0, 0, F), (3, 0, 32)] = true ∧
    PutOk 3 0 (lds 2 0) wBp.S3 = true ∧
    writesWithin wBp.S3 [(0, 0, F), (3, 0, 32)] = true := by
  heavy_decide

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
