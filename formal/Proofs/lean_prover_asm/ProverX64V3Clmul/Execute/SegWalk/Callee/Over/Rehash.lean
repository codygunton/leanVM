module

public import ProverX64V3Clmul.Execute.SegWalk.Held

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

open ProverAsm.Runtime.HashTable

@[expose] public section

/-- The overlay's `reserve_rehash` (`ProverX64V3Clmul.Execute.SegmentsOverClosure0`). -/
def overRehashLabel : Label :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTmNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments4OverEE14reserve_rehashNCINvNtB8_3map11make_hashermBR_INtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtBV_7execute4FoldEE0EBX_"

/-- Its constant pool, `.LCPI277_0`: sixteen `DELETED` bytes. -/
def overRehashPoolLabel : Label := ".LCPI277_0"

/-- The constant pools the overlay's `reserve_rehash` reads. -/
def overRehashPools : List (Label × List UInt8) :=
  [(overRehashPoolLabel, List.replicate 16 ctrlDeleted)]

/-- **The overlay's `reserve_rehash` contract**: one more entry, for the 48-byte entries of
`(u32, Over)` hashed by `Fold` (`ProverAsm.Model.Segments.foldHash` of the cell). -/
def OverRehashSpec [Host] (rt : ProverAsm.Runtime.Runtime) (S : Nat) : Prop :=
  RehashSpecFor (K := Nat) (V := Vector UInt8 44) overRehashLabel 48 1 (bytesE encOver)
    ProverAsm.Model.Segments.foldHash overRehashPools (fun _ ↦ True) rt S

end

end ProverX64V3Clmul.Execute.SegWalk
