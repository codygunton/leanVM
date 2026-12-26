module

public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.CacheSpec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Spec
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The segment's cache's insert, x86v3clmul

From the runtime's contracts and the ingested functions placed: `cacheInsert`, `CacheInsertSpec`;
`cacheInsert_alloc`, the same pre and post for a table of at most `2^32` entries, the only stop an
allocation failure.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (TablePre TablePost bytesE)
open ProverX64V3Clmul.Execute.SegWalk (CacheInsertSpec cacheInsertLabel enc64 foldHash64 cachePools cacheArgs)
open ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert (insert_for GrowSpec)

public section

variable [Host] {k kc kr : Nat} {rt : Runtime} {Sc S : Nat}

/-- **The cache's insert.** -/
theorem cacheInsert (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr) (hc : Placed Std.AllocGlobal.code kc)
    (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S) (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) :
    CacheInsertSpec rt (S + 112 + 48) := by
  intro σ ctrl t mp m hm
  have hg : GrowSpec AtStop (2 ^ 64) rt (S + 112) :=
    cacheRehash_for hr (fallibleFor_any (HashCap.fallible_kept hc hmal hms hS) _) hfree hmv
  exact insert_for hp hg σ ctrl t mp (items_word hm) m hm

/-- **The cache's insert stops only on an allocation failure**, for a table of at most `2^32` entries. -/
theorem cacheInsert_alloc (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr) (hc : Placed Std.AllocGlobal.code kc)
    (hmal : MallocSpec rt Sc) (hms : MemsetSpec Sc) (hS : Sc + 72 ≤ S) (hfree : FreeSpec rt S) (hmv : MemmoveSpec S)
    (σ : RtState) (ctrl : BitVec 64) (t : HashTable.RawTable UInt64 UInt32) (mp : UInt64 → Option UInt32)
    (hi : t.items ≤ 2 ^ 32) :
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! cacheInsertLabel)
      (TablePre 16 (bytesE enc64) foldHash64 cachePools (fun _ ↦ True) rt (S + 112 + 48) σ ctrl t mp)
      (fun m m' ↦ TablePost 16 (bytesE enc64) foldHash64 0 rt (S + 112 + 48) σ ctrl t
        (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m' ∧ HoleKept m m') :=
  have hg : GrowSpec ProverAsm.Statement.AtAllocFailure (2 ^ 32) rt (S + 112) :=
    cacheRehash_for hr ((HashCap.fallible_alloc hc hmal hms hS).mono (by decide)) hfree hmv
  insert_for hp hg σ ctrl t mp hi

/-- **The cache's insert at every stack `T` of at least `S0 + 232` bytes**, the runtime's contracts at `S0`. -/
theorem cacheInsert_at {S0 T : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr)
    (hc : Placed Std.AllocGlobal.code kc) (hmal : MallocSpec rt S0) (hms : MemsetSpec S0) (hfree : FreeSpec rt S0)
    (hmv : MemmoveSpec S0) (hT : S0 + 232 ≤ T) : CacheInsertSpec rt T := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 + 48 := ⟨T - 160, by omega⟩
  exact cacheInsert hp hr hc hmal hms (by omega) (hfree.up (by omega)) (hmv.up (by omega))

end

end ProverX64V3Clmul.Hash

#guard_axioms ProverX64V3Clmul.Hash.cacheInsert
#guard_axioms ProverX64V3Clmul.Hash.cacheInsert_alloc
#guard_axioms ProverX64V3Clmul.Hash.cacheInsert_at
