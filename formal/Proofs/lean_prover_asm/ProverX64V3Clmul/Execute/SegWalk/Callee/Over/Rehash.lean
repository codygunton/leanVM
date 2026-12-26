module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Hash.Stop

/-!
# The overlay's `reserve_rehash`: its contract

`RawTable<(u32, Over)>::reserve_rehash::<make_hasher<u32, Over, Fold>>`, ingested as
`ProverX64V3Clmul.Execute.SegmentsOverClosure0`, which `Segment::over` calls when the overlay has
no room left (`growth_left` zero): hashbrown's `RehashSpecFor` for one more entry, the 48-byte
entries `(u32, Over)` keyed by the cell and hashed by `Fold` (`encOver`: the key's bytes, then the
44 bytes the copy moves whole), the constant pool `.LCPI277_0` (sixteen `DELETED` bytes, which the
in-place rehash ors into the control bytes, as the links' copy's `.LCPI275_0`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open ProverAsm.Runtime (SpecOrStop HoleKept)
open ProverAsm.Runtime.HashTable

@[expose] public section

/-- The overlay's `reserve_rehash` (`ProverX64V3Clmul.Execute.SegmentsOverClosure0`). -/
def overRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTmNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments4OverEE14reserve_rehashNCINvNtB8_3map11make_hashermBR_INtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtBV_7execute4FoldEE0EBX_"

/-- **The overlay's `reserve_rehash` contract**: one more entry, for the 48-byte entries of
`(u32, Over)` hashed by `Fold` (`ProverAsm.Model.Segments.foldHash` of the cell). -/
def OverRehashSpec [Host] (rt : ProverAsm.Runtime.Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl (t : RawTable Nat (Vector UInt8 44)) mp, SpecOrStop (Kraken.label! overRehashLabel)
    (TablePre 48 (bytesE encOver) ProverAsm.Model.Segments.foldHash overRehashPools (fun _ ↦ True) rt S σ ctrl t mp)
    (fun m m' ↦ TablePost 48 (bytesE encOver) ProverAsm.Model.Segments.foldHash 1 rt S σ ctrl t mp m m' ∧
      HoleKept m m')

/-- **`OverRehashSpec`, its stops at `Stp`**, for a table of at most `B` entries. -/
def OverRehashFor [Host] (Stp : MachineState → Prop) (B : Nat) (rt : ProverAsm.Runtime.Runtime) (S : Nat) :
    Prop :=
  ∀ σ ctrl (t : RawTable Nat (Vector UInt8 44)) mp, t.items ≤ B →
    ProverX64V3Clmul.Hash.SpecOr Stp (Kraken.label! overRehashLabel)
      (TablePre 48 (bytesE encOver) ProverAsm.Model.Segments.foldHash overRehashPools (fun _ ↦ True) rt S σ ctrl t
        mp)
      (fun m m' ↦ TablePost 48 (bytesE encOver) ProverAsm.Model.Segments.foldHash 1 rt S σ ctrl t mp m m' ∧
        HoleKept m m')

end

end ProverX64V3Clmul.Execute.SegWalk
