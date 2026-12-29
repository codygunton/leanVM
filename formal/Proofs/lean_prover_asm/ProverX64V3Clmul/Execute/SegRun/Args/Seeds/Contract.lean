module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Runtime.Ghost.AccDef
public import ProverAsm.Runtime.HashTableRel

/-!
# The seeds' `reserve_rehash`, x86v3clmul: its contract

`Prediction::args` reserves room for all its arguments in the table that it has just made, hashbrown's static empty one. Its inserts never
grow the table again, so `SeedsReserveSpec` is the only contract of `RawTable<(u32, Cell)>::reserve_rehash` that the program needs. `SeedsReserveFor` is the same for a call in a
run `ρ`, with the bytes that it takes (`SeedsIn`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (foldHash)
open ProverAsm.Runtime.HashTable (RawTable)

@[expose] public section

/-- **The program's own run**, which may end the process at a failed allocation and nowhere else. -/
def seqAbortCfg [Host] (rt : Runtime) : RunCfg := { seqStopCfg rt with Stp := AllocAbort }

/-- **The seeds' `reserve_rehash` on a table without a block**: room for `add` (RSI) entries, `0 < add ≤ 2 ^ 32`, for the 40-byte entries of
`(u32, Cell)` hashed by `Fold`; the hole is left alone. No byte of the hole is data memory at the entry. An allocation failure is its only stop. -/
def SeedsReserveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ add σ ctrl (t : RawTable Nat Cell) mp, t.mask = 0 → 0 < add → add ≤ 2 ^ 32 →
    SpecOrAbort (Kraken.label! seedsRehashLabel)
      (HashTable.TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add ∧ HoleUnmapped m.dmem) rt S σ ctrl t mp)
      (fun m m' ↦ HashTable.TablePostRel 40 seedEntryAt foldHash add rt S σ ctrl t mp m m' ∧ HoleKept m m')

/-- **The bytes that the reserve takes** of the run `ρ`: its stack and the header at RDI. Nothing that it may write is frozen. -/
structure SeedsIn [Kraken.Labels] (ρ : RunCfg) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  hdr : ∀ d q, InRange (reg m .rdi) 32 q → ρ.Rd d q ∧ ρ.Wr d q
  thaw : Thaw ρ σ S m (InRange (reg m .rdi) 32)

/-- **The same under the run `ρ`**, from the entries where `P` holds. -/
def SeedsReserveFor [Host] (ρ : RunCfg) (P : MachineData → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ add σ ctrl (t : RawTable Nat Cell) mp, t.mask = 0 → 0 < add → add ≤ 2 ^ 32 → ρ.SpecStop (Kraken.label! seedsRehashLabel)
    (fun m ↦ HashTable.TablePre 40 seedEntryAt foldHash seedsPools (fun m ↦ (reg m .rsi).toNat = add) rt S σ ctrl t mp m ∧ SeedsIn ρ S σ m ∧ P m)
    (fun m m' ↦ HashTable.TablePostRel 40 seedEntryAt foldHash add rt S σ ctrl t mp m m' ∧ HoleKept m m')

end

public section

theorem seqAbortCfg_acc [Host] (rt : Runtime) : (seqAbortCfg rt).Acc :=
  ⟨fun _ _ h ↦ h.step1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩

/-- The program's own run: the hole is unmapped at each entry that kept `m0`'s. -/
theorem SeedsReserveSpec.for [Host] {rt : Runtime} {S : Nat} (h : SeedsReserveSpec rt S) {m0 : MachineData} (h0 : HoleUnmapped m0.dmem) :
    SeedsReserveFor (seqAbortCfg rt) (HoleKept m0) rt S := fun add σ ctrl t mp h1 h2 h3 m ⟨hm, _, hk⟩ ↦
  h add σ ctrl t mp h1 h2 h3 m ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2, fun p hp ↦ hk p hp (h0 p hp)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Args
