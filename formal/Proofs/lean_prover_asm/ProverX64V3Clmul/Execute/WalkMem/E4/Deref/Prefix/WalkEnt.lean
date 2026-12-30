module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the entry's walks

- `pEnt` (3387): `a1 = fp + o1` (`E3.Set.aSym`) in R14, its low 32 bits in R15, `o3` (R8) spilled to
  `112(%rsp)`, the mode's byte (R10B) to `448(%rsp)`; `a1 ≥ MAX_CELLS`: `ExecError::new` for
  `OutOfMemory` (`ent_err`); else `used ≤ a1`: `Mem::grow`'s block (6710), or the read (3410).
- `pOomRet` (3401): the error copied to the result, or the niche (3405).
- `pGrow` (6710): `Mem::grow(ma, a1)`; `pGrowRet` (6715): back to the read.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (aSym)

set_option Elab.async false

sym_walk pEnt := run code jt [3410, 6710] 3387 sNone

/-- The entry's spills: `o3` (R8) to `112(%rsp)`, the mode's byte (R10B) to `448(%rsp)`. -/
@[expose] public def entSpills (S : SState) : Prop :=
  (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.reg .r8, i)) ∧
    findWrite 0 456 S.mem = some (.un .trunc .W8 (.reg .r10), 0)

public instance (S : SState) : Decidable (entSpills S) := by unfold entSpills; infer_instance

/-- **The entry's leaves**: past the check (6710, 3410) R14 `a1`, R15 its low 32 bits, RBX kept,
the spills; the error's call (`S1`) an `ErrCallLeaf` for `OutOfMemory` (tag `6`, the program from
`72(%rsp)`). -/
public theorem ent_leaves :
    (∀ S ∈ [pEnt.S0], writesWithin S [(0, 120, 128), (0, 456, 457)] = true ∧
      frameFree false [] [(0, 120, 128), (0, 456, 457)] = true ∧ entSpills S ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some aSym ∧
      S.reg .r15 = some (.un .trunc .W32 aSym) ∧ S.reg .rbx = some (.reg .rbx) ∧
      S.reg .r13 = some (.reg .r13)) ∧
    ErrCallLeaf pEnt.S1 72 6 [(0, 0, 8), (0, 472, 476), (0, 120, 128), (0, 456, 457)] := by
  refine ⟨by decide +kernel, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel

sym_walk pOomRet := run code jt [3405, 7658] 3401 sNone

/-- The return from `ExecError::new` for `OutOfMemory` (3401): its leaves `errRetLeaf`s. -/
public theorem oomRet_leaves :
    ((run code jt [3405, 7658] 3401 (errRetS false)).getD []).all errRetLeaf = true := by
  rw [show errRetS false = sNone from rfl, pOomRet]; decide +kernel

sym_walk pGrow := run code jt [] 6710 sNone
sym_walk pGrowRet := run code jt [3410] 6715 sNone

/-- `Mem::grow(ma, a1)`'s call (6710): the return address at `R - 8`; RDI the `Mem`, RSI R15
`a1`; R13, R14, R15, RBX kept. The return (6715): no store, RSP `R`, the registers kept. -/
public theorem grow_leaves :
    writesWithin pGrow.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
    pGrow.S0.reg .rsp = some (.ptr 0 0) ∧ pGrow.S0.reg .rdi = some (.ptr 2 0) ∧
    pGrow.S0.reg .rsi = some (.reg .r15) ∧
    (∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], pGrow.S0.reg r = some (.reg r)) ∧
    pGrowRet.S0.mem = [] ∧ pGrowRet.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .r13, .r14, .r15], pGrowRet.S0.reg r = some (.reg r)) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
