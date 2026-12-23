module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64): the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt entryCuts entry.i entry.S

sym_walk wAfterErr := run code jt errCuts afterErr.i afterErr.S

sym_walk wPgOwn := run code jt [250, 9580, 9593, 500] pgOwn.i pgOwn.S

sym_walk wCellOwn := run code jt [250, 9580, 9593, 2894] cellOwn.i cellOwn.S

@[expose] public section

/-- `ExecError::new`'s call: the return slot and the fault's tag; the error's 104 bytes. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 45)]

end

public section

/-- The value's cell past `MAX_CELLS`: `ExecError::new` of `OutOfMemory` (tag `6` at `528(%rsp)`),
its site the program's (`128(%rsp)`) at the pc (`136(%rsp)`). -/
theorem ok_entryErr : callOk2 [] [] resErr entry afterErr 3 wEntry.S5 limErr climErr [] = true ∧
    writesWithin wEntry.S5 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) entry afterErr) = true ∧
    wEntry.S5.reg .rsp = some (.ptr 0 0) ∧ wEntry.S5.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S5.reg .rcx = some (.ptr 0 536) ∧ wEntry.S5.reg .rsi = some (.var 31) ∧
    wEntry.S5.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by heavy_decide

/-- The value's cell own: to its page, the page pointer's slot a new region. -/
theorem ok_entryPg : edgeOk2 σPg entry pgOwn 3 wEntry.S4 [] = true ∧
    entry.dirty.all (covered σPg [] entry pgOwn) = true := by heavy_decide

/-- The page pointer read: to the cell, a new region. -/
theorem ok_pgCell : edgeOk2 σCell pgOwn cellOwn 4 wPgOwn.S0 [] = true ∧
    pgOwn.dirty.all (covered σCell [] pgOwn cellOwn) = true := by heavy_decide

/-- After `ExecError::new`, to the error exit. -/
theorem ok_errExit : edgeOk2 [] afterErr exitErr 3 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by heavy_decide

end

