module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxProbe

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the shared index

The copies probe the shared `GPow`'s index (`GPow::lookup`, `SharedGPowTable.lookup`) with
`walk::<Mem>`'s code (`WalkMem.E4.Deref.IdxProbe`): the same model of the probe (`FindProof.Co`,
`idxOf`) serves, from the segment's `SegHeld` in place of the `Mem`'s `Held`.

- `SegHeld.idx`, `SegHeld.co`: the index in memory, as the probe reads it;
- `lookup_eq`: the shared table's `lookup` is the index's `find`;
- `cache_find_some`, `cache_find_none`: hashbrown's `find` on the segment's cache (`CacheAt`) is the
  cache's map.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr GPowAt IndexAt)
open ProverX64V3Clmul.Execute.SegWalk (CacheAt CacheHdr foldHash64)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idxOf)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open LeanVM.Parameters (K)

public section

/-- **The shared table's `lookup`** is its index's `find`. -/
theorem lookup_eq (t : GPow) (x : K) : SharedGPowTable.lookup t x = t.index.find x := rfl

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The shared index in memory**, at the `GPow`'s `24`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.idx
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    IndexAt d (ga + BitVec.ofNat 64 ProverX64V3Clmul.Hints.indexOff) gh.index s.mem.g.index :=
  H.gpow.2.2.2.1

/-- **The shared index as the probe reads it.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.co
    (H : SegHeld σ d sa h s pg pgt ga n gh tb) : (idxOf gh s.mem.g).At d := by
  have hsl := (H.gLive _ (show (gh.index.slots, 16 * s.mem.g.index.slots.size) ∈
    gh.blocks s.mem.g by simp [GPowHdr.blocks, IndexHdr.blocks])).2.2
  have htg := (H.gLive _ (show (gh.index.tags, s.mem.g.index.slots.size) ∈
    gh.blocks s.mem.g by simp [GPowHdr.blocks, IndexHdr.blocks])).2.2
  exact ProverX64V3Clmul.Hints.FindProof.Co.At.of_indexAt H.idx H.inv.index_wf hsl htg

end

/-! ## The segment's cache -/

/-- `Fold`'s hash of a `u64` is a word. -/
theorem foldHash64_lt (k : UInt64) : foldHash64 k < 2 ^ 64 := by
  unfold foldHash64
  have hk := k.toNat_lt
  have h1 : k.toNat * 0x9e3779b97f4a7c15 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have h2 : k.toNat * 0x9e3779b97f4a7c15 / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by
      calc k.toNat * 0x9e3779b97f4a7c15 < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul_of_lt_of_lt hk (by norm_num)
        _ = 2 ^ 64 * 2 ^ 64 := rfl)
  exact Nat.xor_lt_two_pow h1 h2

section
variable {d : DataMem} {a : BitVec 64} {cx : CacheHdr} {c : K → Option Nat}

/-- **The cache's `find` hits bucket `i`**: it holds `x`, its value `x`'s exponent in the cache. -/
theorem cache_find_some (hc : CacheAt d a cx c) {x : K} {i : Nat}
    (h : cx.t.find foldHash64 x.lane = some i) :
    i ≤ cx.t.mask ∧ cx.t.Full i ∧ cx.t.key i = x.lane ∧ c x = some (cx.t.val i).toNat := by
  obtain ⟨mp, hRep, hmp⟩ := hc.2
  obtain ⟨hi, hf, hk, hm⟩ := hRep.find_some (foldHash64_lt _) h
  have he := hmp x.lane
  rw [hm] at he
  exact ⟨hi, hf, hk, he.symm⟩

/-- **The cache's `find` misses `x`**: the cache has no exponent for it. -/
theorem cache_find_none (hc : CacheAt d a cx c) {x : K} (h : cx.t.find foldHash64 x.lane = none) :
    c x = none := by
  obtain ⟨mp, hRep, hmp⟩ := hc.2
  rcases hv : mp x.lane with _ | v
  · have he := hmp x.lane
    rw [hv] at he
    exact he.symm
  · obtain ⟨i, hi, -, -⟩ := hRep.find_of_mem hv (foldHash64_lt _)
    rw [h] at hi
    cases hi

end

end

end ProverX64V3Clmul.Execute.SegWalk.GLog
