module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the walks from the cuts (`FrameAddress.Cuts`)

Each walk's leaf state is a definition of this module (`sym_walk`), so the edges' checks are here:
`ok_entryNext` (the table does not cover `k`: `abandoned`, to the next hint), `ok_entryCov` (to
the product, the stride and the first power new regions under `σCov`), `ok_entryErr` (`k` past
`MAX_CELLS`: `ExecError::new`, its site's capacity the memory result `40`), `ok_errExit`,
`ok_cov` (the cache's insert, the key `mulT` of the two words, the exponent `kSym`; the insert may
write the whole segment), `ok_insNext`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt entryCuts entry.i entry.S

sym_walk wCov := run code jt exits cov.i cov.S

sym_walk wAfterErr := run code jt errCuts afterErr.i afterErr.S

sym_walk wAfterIns := run code jt exits afterIns.i afterIns.S

@[expose] public section

/-- The abandoned flag's byte, the only write to the next hint. -/
def limAbandon : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- `ExecError::new`'s call: the return slot and the fault's tag; the error's 104 bytes. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40)]

/-- The insert's call: the return slot; the segment. -/
def limIns : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climIns : List (Nat × Nat × Nat) := [(1, 0, 272)]

end

public section

theorem ok_entryNext : edgeOk2 [] entry exitNext 5 wEntry.S0 limAbandon = true ∧
    (entry.dirty ++ limAbandon).all (covered [] [] entry exitNext) = true := by decide +kernel

/-- The leaf to the next hint: RSP, the callee-saved registers, its one write (`abandoned`). -/
theorem ok_entryNext_leaf : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wEntry.S0.reg r = some (.var r.idx)) ∧
    writesWithin wEntry.S0 limAbandon = true ∧ findWrite 1 264 wEntry.S0.mem = some (.lit 1, 0) := by
  decide +kernel

/-- The leaf to the product writes nothing. -/
theorem ok_entryCov_mem : wEntry.S1.mem = [] := by decide +kernel

theorem ok_entryCov : edgeOk2 σCov entry cov 5 wEntry.S1 [] = true ∧
    entry.dirty.all (covered σCov [] entry cov) = true := by decide +kernel

theorem ok_entryErr : callOk2 [] [] resErr entry afterErr 5 wEntry.S2 limErr climErr [] = true ∧
    writesWithin wEntry.S2 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) entry afterErr) = true ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S2.reg .rcx = some (.ptr 0 536) ∧ wEntry.S2.reg .rsi = some (.var 31) ∧
    wEntry.S2.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

/-- The leaf to `ExecError::new` stores `Fault::OutOfMemory`'s tag `6` at `528(%rsp)`. -/
theorem ok_entryErr_tag : ∀ i < 4, findWrite 0 (536 + i) wEntry.S2.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_errExit : edgeOk2 [] afterErr exitErr 5 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-- The leaf to the error exit: RCX the error's word (ghost 40), RAX its `u32` at `200(%rsp)`. -/
theorem ok_errExit_regs : wAfterErr.S0.reg .rcx = some (.var 40) ∧
    wAfterErr.S0.reg .rax = some (.load 0 208 4) := by decide +kernel

theorem ok_cov : callOk2 [] [] [] cov afterIns 5 wCov.S0 limIns climIns [] = true ∧
    writesWithin wCov.S0 limIns = true ∧
    (cov.dirty ++ limIns ++ climIns).all (covered [] [] cov afterIns) = true ∧
    wCov.S0.reg .rsp = some (.ptr 0 0) ∧ wCov.S0.reg .rdi = some (.ptr 1 192) ∧
    wCov.S0.reg .rdx = some kSym ∧
    wCov.S0.reg .rsi = some (ProverX64V3Clmul.Field.Inv.mulT (.load 5 0 8) (.load 6 0 8)) := by
  decide +kernel

theorem ok_insNext : edgeOk2 [] afterIns exitNext 5 wAfterIns.S0 [] = true ∧
    afterIns.dirty.all (covered [] [] afterIns exitNext) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
