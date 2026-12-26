module

public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.LinksSpec
public import ProverX64V3Clmul.Hash.OverSpec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Spec
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The segment's tables' `reserve_rehash` and `Segment::over`, x86v3clmul

From the runtime's contracts (`malloc`, `memset`, `memmove`, `free`) and the ingested functions placed:

- `linksRehash`: the links' `reserve_rehash` (`LinksRehashSpec`), the hole left alone;
- `overRehash`: the overlay's (`OverRehashSpec`);
- `segmentOver`: `Segment::over` (`OverSpec`);
- `linksRehash_alloc`, `overRehash_alloc`, `segmentOver_alloc`: the same, the only stop an allocation
  failure.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (TablePre TablePost bytesE enc32 foldHash32 linksPools linksRehashLabel
  LinksRehashSpec)

public section

variable [Host] {k kc kr : Nat} {rt : Runtime} {Sc S : Nat}

/-- **The links' `reserve_rehash`**, the hole left alone. -/
theorem linksRehash (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) (σ : RtState) (ctrl : BitVec 64)
    (t : HashTable.RawTable UInt32 (Vector UInt8 28)) (mp : UInt32 → Option (Vector UInt8 28)) :
    SpecOrStop (Kraken.label! linksRehashLabel)
      (TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) rt (S + 112) σ ctrl t mp)
      (fun m m' ↦ TablePost 32 (bytesE enc32) foldHash32 1 rt (S + 112) σ ctrl t mp m m' ∧ HoleKept m m') :=
  fun m hm ↦ linksRehash_for hp (fallibleFor_any (HashCap.fallible_kept hc hmal hms hS) _) hfree hmv σ ctrl t mp
    (items_word hm) m hm

/-- **The links' `reserve_rehash` stops only on an allocation failure**, for a table of at most `2^32`
entries. -/
theorem linksRehash_alloc (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) (σ : RtState) (ctrl : BitVec 64)
    (t : HashTable.RawTable UInt32 (Vector UInt8 28)) (mp : UInt32 → Option (Vector UInt8 28))
    (hi : t.items ≤ 2 ^ 32) :
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! linksRehashLabel)
      (TablePre 32 (bytesE enc32) foldHash32 linksPools (fun _ ↦ True) rt (S + 112) σ ctrl t mp)
      (fun m m' ↦ TablePost 32 (bytesE enc32) foldHash32 1 rt (S + 112) σ ctrl t mp m m' ∧ HoleKept m m') :=
  linksRehash_for hp ((HashCap.fallible_alloc hc hmal hms hS).mono (by decide)) hfree hmv σ ctrl t mp hi

/-- **`LinksRehashSpec`.** -/
theorem linksRehash_spec (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) : LinksRehashSpec rt (S + 112) :=
  fun σ ctrl t mp m hm ↦ (linksRehash hp hc hmal hms hS hfree hmv σ ctrl t mp m hm).mono
    fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) id

/-- **The overlay's `reserve_rehash`.** -/
theorem overRehash (hp : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) :
    ProverX64V3Clmul.Execute.SegWalk.OverRehashSpec rt (S + 112) :=
  fun σ ctrl t mp m hm ↦ overRehash_for hp (fallibleFor_any (HashCap.fallible_kept hc hmal hms hS) _) hfree hmv
    σ ctrl t mp (items_word hm) m hm

/-- **The overlay's `reserve_rehash` stops only on an allocation failure**, for a table of at most
`2^32` entries. -/
theorem overRehash_alloc (hp : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code k)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) :
    ProverX64V3Clmul.Execute.SegWalk.OverRehashFor ProverAsm.Statement.AtAllocFailure (2 ^ 32) rt (S + 112) :=
  overRehash_for hp ((HashCap.fallible_alloc hc hmal hms hS).mono (by decide)) hfree hmv

/-- **`Segment::over`.** -/
theorem segmentOver (hp : Placed ProverX64V3Clmul.Execute.SegmentOver.code k)
    (hr : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code kr)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) :
    ProverX64V3Clmul.Execute.SegWalk.OverSpec rt (S + 112 + 176) :=
  ProverX64V3Clmul.Execute.SegWalk.Callee.Over.over_spec hp (overRehash hr hc hmal hms hS hfree hmv)

/-- **`Segment::over` stops only on an allocation failure**: `OverSpec`'s pre and post. -/
theorem segmentOver_alloc (hp : Placed ProverX64V3Clmul.Execute.SegmentOver.code k)
    (hr : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code kr)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) :
    ProverX64V3Clmul.Execute.SegWalk.Callee.Over.OverAllocSpec rt (S + 112 + 176) :=
  ProverX64V3Clmul.Execute.SegWalk.Callee.Over.over_alloc hp (overRehash_alloc hr hc hmal hms hS hfree hmv)

/-- **`Segment::over` at every stack `T` of at least `S0 + 360` bytes**, the runtime's contracts at `S0`. -/
theorem segmentOver_at {S0 T : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentOver.code k)
    (hr : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code kr)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt S0) (hms : MemsetSpec S0) (hfree : FreeSpec rt S0)
    (hmv : MemmoveSpec S0) (hT : S0 + 360 ≤ T) : ProverX64V3Clmul.Execute.SegWalk.OverSpec rt T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 + 176 := ⟨T - 288, by omega⟩
  exact segmentOver hp hr hc hmal hms (by omega) (hfree.up (by omega)) (hmv.up (by omega))

/-- `segmentOver_at`, the only stop an allocation failure. -/
theorem segmentOver_alloc_at {S0 T : Nat} (hp : Placed ProverX64V3Clmul.Execute.SegmentOver.code k)
    (hr : Placed ProverX64V3Clmul.Execute.SegmentsOverClosure0.code kr)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt S0) (hms : MemsetSpec S0) (hfree : FreeSpec rt S0)
    (hmv : MemmoveSpec S0) (hT : S0 + 360 ≤ T) : ProverX64V3Clmul.Execute.SegWalk.Callee.Over.OverAllocSpec rt T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 + 176 := ⟨T - 288, by omega⟩
  exact segmentOver_alloc hp hr hc hmal hms (by omega) (hfree.up (by omega)) (hmv.up (by omega))

end

end ProverX64V3Clmul.Hash

#guard_axioms ProverX64V3Clmul.Hash.linksRehash
#guard_axioms ProverX64V3Clmul.Hash.linksRehash_spec
#guard_axioms ProverX64V3Clmul.Hash.overRehash
#guard_axioms ProverX64V3Clmul.Hash.segmentOver
#guard_axioms ProverX64V3Clmul.Hash.linksRehash_alloc
#guard_axioms ProverX64V3Clmul.Hash.overRehash_alloc
#guard_axioms ProverX64V3Clmul.Hash.segmentOver_alloc
#guard_axioms ProverX64V3Clmul.Hash.segmentOver_at
#guard_axioms ProverX64V3Clmul.Hash.segmentOver_alloc_at
