module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The names' `reserve_rehash` outside a claim, x86v3clmul

`StrRehashSpec`: the sequential contract of the `FastMap<&str, u32>`'s `reserve_rehash` copy, as the loop over the parts of `execute_once`
calls it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.ExecOnce.PlanJob

@[expose] public section

/-- The names' `reserve_rehash`'s own facts: the keys' bytes `R` none of the runtime's, off the stack, apart from the
header and the old block (nothing the copy writes or hands back). -/
def strRehashExtra (R : BitVec 64 → Prop) (σ : RtState) (S : Nat) (ctrl : BitVec 64) (mask : Nat) (m : MachineData) :
    Prop :=
  ∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdi) 32 p ∧
    ¬ InRegions (HashTable.block 24 ctrl mask) p

/-- **The names' map after `reserve_rehash`** from `m` to `m'`: `HashTable.TablePost` for `strEntryIn R` with room for one
more entry, where `free` may unmap the old block (`RtPostRel`), without a `DELETED` byte, the hole left alone. -/
def StrRehashPost [Kraken.Labels] (R : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (mp : String → Option Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  let old := HashTable.block 24 ctrl t.mask
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ' ctrl', ∃ t' : HashTable.RawTable String Nat,
    RtPostRel rt S σ σ' (fun p ↦ InRange a 32 p ∨ InRegions old p) (InRegions old) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions old p) ∧
    HashTable.RawTableAtBy 24 (strEntryIn R) m'.dmem a ctrl' t' ∧ t'.Rep strFoldHash mp ∧ 1 ≤ t'.growth ∧ NoDeleted t' ∧
    σ'.live.Perm (HashTable.block 24 ctrl' t'.mask ++ old.foldl List.erase σ.live) ∧
    Moved S σ σ' m m' old (HashTable.block 24 ctrl' t'.mask)

/-- **The names' `reserve_rehash` contract**: one more entry, for the 24-byte entries of `(&str, u32)` hashed by `Fold`,
the keys' bytes in a region `R` the copy neither writes nor hands back; a failed allocation (`AllocAbort`) its only stop. The
table has no room left and no `DELETED` byte, so the copy resizes; it has fewer than `2 ^ 32` entries, so no size overflows. No byte
of the hole is data memory. -/
def StrRehashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (R : BitVec 64 → Prop) σ ctrl (t : HashTable.RawTable String Nat) mp,
    ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! strRehashLabel)
      (HashTable.TablePre 24 (strEntryIn R) strFoldHash strPools
        (fun m ↦ strRehashExtra R σ S ctrl t.mask m ∧ t.growth = 0 ∧ NoDeleted t ∧ t.items < 2 ^ 32 ∧ HoleUnmapped m.dmem) rt S σ ctrl t mp)
      (StrRehashPost R rt S σ ctrl t mp)

end

end ProverX64V3Clmul.Execute.ExecOnce
