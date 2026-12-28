module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Shim.Spec

/-!
# The seeds' `reserve_rehash`, x86v3clmul: its contract

`Prediction::args` reserves room for all its arguments in the table that it has just made, hashbrown's static empty one. Its inserts never
grow the table again, so `SeedsReserveSpec` is the only contract of `RawTable<(u32, Cell)>::reserve_rehash` that the program needs.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

/-- **The seeds' `reserve_rehash` on a table without a block**: room for `add` (RSI) entries, `0 < add ≤ 2 ^ 32`, for the 40-byte entries of
`(u32, Cell)` hashed by `Fold`; the hole is left alone. No byte of the hole is data memory at the entry. An allocation failure is its only stop. -/
def SeedsReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ add σ ctrl (t : RawTable Nat Cell) mp, t.mask = 0 → 0 < add → add ≤ 2 ^ 32 →
    SpecOrAbort (Kraken.label! seedsRehashLabel)
      (HashTable.TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add ∧ HoleUnmapped m.dmem) rt S σ ctrl t mp)
      (fun m m' ↦ HashTable.TablePost 40 seedEntryAt foldHash add rt S σ ctrl t mp m m' ∧ HoleKept m m')

end

end ProverX64V3Clmul.Execute.SegRun.Args
