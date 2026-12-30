module

public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.CacheSpec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Spec
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The segment's cache's insert, x86v3clmul

From the run's facts (`RunCfg.Ok`, `RunCfg.Full`) and the ingested functions placed: `cacheInsert_small`, the contract for a table of
at most `2^32` entries; `cacheInsert_E`, `CacheInsertE`, whose map has no value twice (`items_le_of_inj`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.HashTable (TablePre TablePost bytesE)
open ProverX64V3Clmul.Execute.SegWalk (CacheInsertE TableIn cacheInsertLabel enc64 foldHash64 cachePools cacheArgs)
open ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert (insert_for GrowSpec)

public section

variable [Host] {k kc kr : Nat} {E : RunCfg} {S : Nat}

omit [Host] in
/-- **At most `2^32` entries** where no two keys have the same value: the values are `u32`s. -/
theorem items_le_of_inj {hash : UInt64 → Nat} {t : HashTable.RawTable UInt64 UInt32} {mp : UInt64 → Option UInt32} (hr : t.Rep hash mp)
    (hinj : ∀ k k' v, mp k = some v → mp k' = some v → k = k') : t.items ≤ 2 ^ 32 := by
  rw [hr.items, HashTable.RawTable.count_none_eq]
  generalize hL : (List.range (t.mask + 1)).filter (fun j ↦ decide ((t.ctrl j).toNat < 0x80)) = L
  have hm : ∀ j ∈ L, j ≤ t.mask ∧ t.Full j := fun j hj ↦ by
    rw [← hL] at hj
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
    exact ⟨Nat.le_of_lt_succ (List.mem_range.1 h1), of_decide_eq_true h2⟩
  have hnd : (L.map fun j ↦ (t.val j).toNat).Nodup := (hL ▸ List.nodup_range.filter _ : L.Nodup).map_on fun i hi j hj he ↦ by
    obtain ⟨hi1, hi2⟩ := hm i hi
    obtain ⟨hj1, hj2⟩ := hm j hj
    exact hr.uniq i hi1 j hj1 hi2 hj2 (hinj _ _ (t.val j) (UInt32.toNat_inj.1 he ▸ hr.full i hi1 hi2) (hr.full j hj1 hj2))
  have := (hnd.subperm (l₂ := List.range (2 ^ 32)) fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (t.val j).toNat_lt).length_le
  rwa [List.length_map, List.length_range] at this

/-- **The segment's `HashMap<u64, u32>::insert`** on a table of at most `B` entries, with `S + 160` bytes of stack, from
`fallible_with_capacity`'s contract with `S`. -/
theorem cacheInsert_for {B : Nat} (hE : E.Ok) (hF : E.Full) (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr) (hfc : FallibleFor E E.Stp (2 * B + 2) E.rt S)
    (hb : E.rt.budget ≤ S) (σ : RtState) (ctrl : BitVec 64) (t : HashTable.RawTable UInt64 UInt32) (mp : UInt64 → Option UInt32)
    (hi : t.items ≤ B) : E.SpecStop (Kraken.label! cacheInsertLabel)
      (fun m ↦ TablePre 16 (bytesE enc64) foldHash64 cachePools (fun _ ↦ True) E.rt (S + 112 + 48) σ ctrl t mp m ∧
        TableIn E σ (S + 112 + 48) 16 cachePools ctrl t.mask m)
      (fun m m' ↦ TablePost 16 (bytesE enc64) foldHash64 0 E.rt (S + 112 + 48) σ ctrl t
        (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m' ∧ HoleKept m m') := fun m hm ↦
  have hg : GrowSpec E E.Stp B (S + 112) :=
    cacheRehash_for hr hE hfc (fun σ n ↦ hE.freeFn hb σ n) (hE.memmoveFn hb)
  insert_for hE hF hp hg σ ctrl t mp hi m hm

/-- **It stops only on an allocation failure** on a table of at most `2^32` entries. -/
theorem cacheInsert_small (hE : E.Ok) (hF : E.Full) (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr) (hc : Placed Std.AllocGlobal.code kc)
    {T : Nat} (hT : E.rt.budget + 232 ≤ T) (σ : RtState) (ctrl : BitVec 64) (t : HashTable.RawTable UInt64 UInt32)
    (mp : UInt64 → Option UInt32) (hi : t.items ≤ 2 ^ 32) : E.SpecStop (Kraken.label! cacheInsertLabel)
      (fun m ↦ TablePre 16 (bytesE enc64) foldHash64 cachePools (fun _ ↦ True) E.rt T σ ctrl t mp m ∧
        TableIn E σ T 16 cachePools ctrl t.mask m)
      (fun m m' ↦ TablePost 16 (bytesE enc64) foldHash64 0 E.rt T σ ctrl t
        (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m' ∧ HoleKept m m') := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 112 + 48 := ⟨T - 160, by omega⟩
  exact cacheInsert_for hE hF hp hr (((HashCap.fallible_alloc hc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ)
    (hE.memsetFn (Nat.le_refl _)) (by omega)).mono (by decide)).weaken fun _ h ↦ have a := ProverX64V3Clmul.Runtime.AllocAbort.of_stop h; hE.stop _ a.1 a.2) (by omega) σ ctrl t mp hi

/-- **It meets `CacheInsertE`**, its stops the run's (`RunCfg.Stp`). -/
theorem cacheInsert_E (hE : E.Ok) (hF : E.Full) (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k)
    (hr : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure03.code kr) (hc : Placed Std.AllocGlobal.code kc)
    {T : Nat} (hT : E.rt.budget + 232 ≤ T) : CacheInsertE E E.rt T := fun σ ctrl t mp m hm ↦
  cacheInsert_small hE hF hp hr hc hT σ ctrl t mp (items_le_of_inj hm.1.2.2.2.1 hm.2.2) m ⟨hm.1, hm.2.1⟩

end

end ProverX64V3Clmul.Hash

#guard_axioms ProverX64V3Clmul.Hash.cacheInsert_E
#guard_axioms ProverX64V3Clmul.Hash.cacheInsert_small
