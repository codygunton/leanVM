module

public import ProverAsm.Runtime.LibcWitness.Together

/-!
# A state with live heap blocks

`rtPre_live`: the runtime's precondition holds, for the witness's runtime `wrt` and a stack of 16
bytes, of `σL` and `mL`, where two heap blocks are live: `liveP`, of `poolBytes` (640) bytes, and
`liveW`, of `workerBytes * 2` (48) bytes, allocated in that order by the bump allocator, after a block of 80 bytes
that was freed (so the pool lies at a multiple of 128). Each live block is
mapped, apart from the other, from the runtime's memory, the stack and the GOT (`live_mapped`,
`live_apart`, `live_off`).

The blocks hold a pool of two threads, between two dispatches, its statics outside the runtime's
memory (`statics_off`), so a dispatch's precondition holds on the witness's C library:
`poolPre_live` (`PoolPre`) and `topologyAt_live` (`TopologyAt 2`).
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- Byte `i` of the words `ws`: each `(o, v)` is the 8-byte word `v` at offset `o`, little-endian;
`0` outside them. -/
def wordsByte (ws : List (Nat × Nat)) (i : Nat) : UInt8 :=
  match ws.find? (fun w => w.1 ≤ i && i < w.1 + 8) with
  | some (o, v) => UInt8.ofNat (v / 256 ^ (i - o))
  | none => 0

/-- The pool's block, the second allocated: after a freed block of 80 bytes, so that it lies at a multiple of 128. -/
abbrev liveP : BitVec 64 := 0x10000080#64

/-- The workers' array's block, the third allocated. -/
abbrev liveW : BitVec 64 := 0x10000310#64

/-- The bump value after the three allocations. -/
abbrev liveH : Nat := 0x10000340

/-- The heap's bytes from the bump word: the bump word `liveH`, the three blocks' headers, the pool's
closed entry, its workers' array `liveW` and length `2`, both workers' `Once` words `1` (their threads never
started), the rest zero (both locks free, no panic payload). -/
def liveHeap : Nat → UInt8 :=
  wordsByte [(0, liveH), (0x18, 80), (0x78, 640), (0x80 + poolEntry, entryClosed), (0x2C0, 0x10000310), (0x2C8, 2),
    (0x308, 48), (0x318, 1), (0x330, 1)]

/-- The statics' bytes from `topoW`: `TOPOLOGY` two performance workers and no efficiency worker,
initialized; `POOL` the pool `liveP`, initialized; the rest zero (`GLOBAL_PANIC_COUNT` `0`). -/
def liveRsv : Nat → UInt8 := wordsByte [(0, 2), (0x800, 0x10000080)]

/-- A byte of one of the two live blocks. -/
def InBlk (q : BitVec 64) : Prop := InRange liveP poolBytes q ∨ InRange liveW (workerBytes * 2) q

theorem inBlk_iff {q : BitVec 64} : InBlk q ↔
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) := by
  unfold InBlk
  rw [inRange_iff (by decide), inRange_iff (by decide)]
  simp only [poolBytes, workerBytes]
  simp only [BitVec.toNat_ofNat]

/-- The runtime owns the bump word, the heap from the bump value on and the three blocks' headers. -/
def σL : RtState :=
  ⟨fun p ↦ InRange bumpW 16 p ∨ (liveH ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr [0x10000018, 0x10000078, 0x10000308] p,
    [(liveP, poolBytes), (liveW, workerBytes * 2)], wtls 0, wthr 0, fun _ ↦ 0⟩

/-- What the runtime owns, by address. -/
theorem ownL_iff {p : BitVec 64} : σL.own p ↔ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000010) ∨
    (0x10000340 ≤ p.toNat ∧ p.toNat < 0x20000000) ∨ (0x10000018 ≤ p.toNat ∧ p.toNat < 0x10000020) ∨
      (0x10000078 ≤ p.toNat ∧ p.toNat < 0x10000080) ∨ (0x10000308 ≤ p.toNat ∧ p.toNat < 0x10000310) := by
  simp only [σL, InHdr, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [inRange_iff (by decide), inRange_iff (by decide), inRange_iff (by decide), inRange_iff (by decide)]
  simp only [BitVec.toNat_ofNat]
  exact Iff.rfl

/-- The memory of `σL`'s state, RSP at `0x40000000`. -/
abbrev mL : MachineData := machOf liveRsv liveHeap

theorem liveP_add (o : Nat) : liveP + BitVec.ofNat 64 o = bumpW + BitVec.ofNat 64 (0x80 + o) := by
  rw [show liveP = bumpW + BitVec.ofNat 64 0x80 by decide, addr_add]

theorem liveW_add (o : Nat) : liveW + BitVec.ofNat 64 o = bumpW + BitVec.ofNat 64 (0x310 + o) := by
  rw [show liveW = bumpW + BitVec.ofNat 64 0x310 by decide, addr_add]

/-- A byte of a live block is not the runtime's. -/
theorem not_own_of_inBlk {q : BitVec 64} (h : InBlk q) : ¬ σL.own q := by
  intro ho
  have := inBlk_iff.mp h
  have := ownL_iff.mp ho
  omega

/-- Byte `i` of block `b`, for `i` below its size. -/
theorem inBlk_of_live {b : BitVec 64 × Nat} (hb : b ∈ σL.live) {i : Nat} (hi : i < b.2) :
    InBlk (b.1 + BitVec.ofNat 64 i) := by
  simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have : i < 640 := hi
    rw [inBlk_iff, toNat_rsv (by simp; omega)]
    simp
    omega
  · have : i < 48 := hi
    rw [inBlk_iff, toNat_rsv (by simp; omega)]
    simp
    omega

/-- The two blocks are mapped. -/
theorem inBlk_mapped {q : BitVec 64} (h : InBlk q) : (mL.dmem.get? q).isSome := by
  have := inBlk_iff.mp h
  exact memOf_heap_some _ _ (by omega) (by omega)

/-- **The heap's state with the two blocks live.** -/
theorem heapInv_live : HeapInv σL mL.dmem liveH := by
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hz : WordAt mL.dmem thrW 8 0 := by
    rw [show thrW = bumpW + BitVec.ofNat 64 8 by decide]
    exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
  refine ⟨?_, by decide, by decide, by decide, fun i hi => .inl (inRange_ofNat hi (by decide)), fun p h1 h2 => ?_,
    fun b hb' => ?_, owns_zero hz (.cons (n := 80) ?_ (by decide) (.cons (n := 640) ?_ (by decide) (.cons (n := 48) ?_ (by decide) .nil)))
      fun _ => Iff.rfl, 0, hz, rfl, rfl, fun h => absurd rfl h⟩
  · have := memOf_heapWord liveRsv liveHeap (o := 0) (n := 8) (v := liveH) (by decide)
      (by decide) (by decide)
    simpa [mL, machOf] using this
  · have h1' : 0x10000340 ≤ p.toNat := h1
    have h2' : p.toNat < 0x20000000 := h2
    exact ⟨.inr (.inl ⟨h1, h2⟩), memOf_heap_some _ _ (by omega) h2'⟩
  · -- Each block: past `heapStart + 16`, below the bump value, its size in the header below it,
    -- the header the runtime's.
    have hdr : ∀ o : Nat, o = 0x78 ∨ o = 0x308 →
        ∀ i < 8, σL.own (bumpW + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      intro o h1 i hi
      have e : (bumpW + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x10000000 + o + i := by
        rw [addr_add, toNat_rsv (by rw [hb]; omega), hb]; omega
      rw [ownL_iff, e]
      omega
    simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · have e : liveP - 8#64 = bumpW + BitVec.ofNat 64 0x78 := by decide
      refine ⟨by decide, by decide, ?_, ?_⟩
      · rw [e]
        exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
      · rw [e]
        exact hdr 0x78 (.inl rfl)
    · have e : liveW - 8#64 = bumpW + BitVec.ofNat 64 0x308 := by decide
      refine ⟨by decide, by decide, ?_, ?_⟩
      · rw [e]
        exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
      · rw [e]
        exact hdr 0x308 (.inr rfl)
  · rw [show BitVec.ofNat 64 (heapStart + 8) = bumpW + BitVec.ofNat 64 0x18 by decide]
    exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
  · rw [show BitVec.ofNat 64 (bumpNext heapStart 80 + 8) = bumpW + BitVec.ofNat 64 0x78 by decide]
    exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
  · rw [show BitVec.ofNat 64 (bumpNext (bumpNext heapStart 80) 640 + 8) = bumpW + BitVec.ofNat 64 0x308 by decide]
    exact memOf_heapWord _ _ (by decide) (by decide) (by decide)

/-- The live blocks are apart from the runtime's memory and from each other, and mapped. -/
theorem liveApart_live : LiveApart σL mL.dmem := by
  refine ⟨fun b hb i hi => not_own_of_inBlk (inBlk_of_live hb hi),
    List.pairwise_pair.mpr (by unfold Apart; decide), fun b hb => ?_⟩
  refine ⟨fun i hi => inBlk_mapped (inBlk_of_live hb hi), ?_⟩
  simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;>
    exact ⟨by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩

/-- A byte of a live block is none of the GOT slots'. -/
theorem gotApart_of_inBlk {q : BitVec 64} {n : Nat} (hn : q.toNat + n ≤ 2 ^ 64)
    (h : ∀ i < n, 0x10000000 ≤ (q + BitVec.ofNat 64 i).toNat ∨ (q + BitVec.ofNat 64 i).toNat < 0xA000) :
    GotApart q n := by
  intro l hl i hi hin
  have hb := gotAddr_bounds hl hi
  rw [inRange_iff hn] at hin
  have := h ((gotAddr l + BitVec.ofNat 64 i).toNat - q.toNat) (by omega)
  rw [toNat_rsv (by omega), Nat.add_sub_cancel' (by omega)] at this
  omega

/-- **The runtime's precondition holds with two live blocks**, of `σL` and `mL`, with a stack of
16 bytes. -/
theorem rtPre_live : RtPre (wrt 0) 16 σL mL := by
  refine rtPre_of _ _ heapInv_live liveApart_live (fun p ho => ?_) fun b hb => ?_
  · exact .inr (heapInv_live.own_heap ho)
  · refine gotApart_of_inBlk ?_ fun i hi => .inl ?_
    · simp only [σL, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    · have := inBlk_iff.mp (inBlk_of_live hb hi)
      omega

/-! ## The live blocks' API -/

theorem live_blocks : σL.live = [(liveP, poolBytes), (liveW, workerBytes * 2)] := rfl

theorem live_sizes : poolBytes = 640 ∧ workerBytes * 2 = 48 := ⟨rfl, rfl⟩

theorem live_mapped : Mapped mL.dmem liveP poolBytes ∧ Mapped mL.dmem liveW (workerBytes * 2) :=
  ⟨fun i hi => inBlk_mapped (inBlk_of_live (b := (liveP, poolBytes)) (by simp [σL]) hi),
    fun i hi => inBlk_mapped (inBlk_of_live (b := (liveW, workerBytes * 2)) (by simp [σL]) hi)⟩

theorem live_apart : Apart liveP poolBytes liveW (workerBytes * 2) := by
  unfold Apart; decide

theorem live_nowrap : NoWrap liveP poolBytes ∧ NoWrap liveW (workerBytes * 2) := by
  unfold NoWrap; decide

/-- A byte of a live block is not the runtime's, not on the stack or the return address, and not
a GOT slot's. -/
theorem live_off {q : BitVec 64} (h : InBlk q) :
    ¬ σL.own q ∧ ¬ scratchRet mL 16 q ∧ GotApart q 1 := by
  have h' := inBlk_iff.mp h
  refine ⟨not_own_of_inBlk h, fun hs => ?_, gotApart_of_inBlk (by have := q.isLt; omega)
    fun i hi => .inl ?_⟩
  · change (q - (rspOf mL - BitVec.ofNat 64 16)).toNat < 16 + 8 at hs
    rw [rsp_machOf] at hs
    bv_omega
  · obtain rfl : i = 0 := by omega
    simp
    omega

/-! ## A dispatch's precondition on the witness -/

/-- The statics a dispatch reads: `TOPOLOGY`'s, `POOL`'s and `GLOBAL_PANIC_COUNT`'s bytes. -/
def Statics (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange (addrOf globalPanicCountLabel) 8 q

/-- The statics a dispatch reads, by address: `TOPOLOGY`'s 20 bytes, `POOL`'s 12 and
`GLOBAL_PANIC_COUNT`'s 8. -/
theorem statics_toNat {q : BitVec 64} (h : Statics q) :
    (0x8000 ≤ q.toNat ∧ q.toNat < 0x8014) ∨ (0x8800 ≤ q.toNat ∧ q.toNat < 0x880C) ∨
      (0x9800 ≤ q.toNat ∧ q.toNat < 0x9808) := by
  unfold Statics at h
  rw [host_topo, host_pool, host_panic] at h
  rcases h with h | h | h <;> rw [inRange_iff (by decide)] at h <;>
    simp only [topoBytes, poolStaticBytes, topoW, poolW, panicW, BitVec.toNat_ofNat] at h <;> omega

/-- **The statics are off the runtime**: mapped, none of the runtime's memory, off the stack and
the GOT. -/
theorem statics_off {q : BitVec 64} (h : Statics q) :
    ¬ σL.own q ∧ (mL.dmem.get? q).isSome ∧ ¬ scratchRet mL 16 q ∧ GotApart q 1 := by
  have h' := statics_toNat h
  refine ⟨?_, ?_, fun hs => ?_, gotApart_of_inBlk (by have := q.isLt; omega) fun i hi => .inr ?_⟩
  · intro ho
    have := heapInv_live.own_heap ho
    omega
  · show ((memOf liveRsv liveHeap).get? q).isSome
    rw [memOf_rsv _ _ (by omega) (by omega)]
    rfl
  · change (q - (rspOf mL - BitVec.ofNat 64 16)).toNat < 16 + 8 at hs
    rw [rsp_machOf] at hs
    bv_omega
  · obtain rfl : i = 0 := by omega
    simp
    omega

/-- **`TOPOLOGY` says two threads.** -/
theorem topologyAt_live : TopologyAt 2 mL.dmem := by
  unfold TopologyAt
  rw [host_topo]
  refine ⟨2, 0, ?_, ?_, ?_, rfl, by decide⟩
  · simpa [mL, machOf] using memOf_rsvWord liveRsv liveHeap (o := 0) (n := 8) (v := 2) (by decide)
      (by decide) (by decide)
  · exact memOf_rsvWord liveRsv liveHeap (o := 8) (n := 8) (v := 0) (by decide) (by decide)
      (by decide)
  · exact memOf_rsvWord liveRsv liveHeap (o := 16) (n := 4) (v := 0) (by decide) (by decide)
      (by decide)

/-- Both workers' `Once` words are `1`: their threads never started. -/
theorem once_live {i : Nat} (hi : i < 2) : WordAt mL.dmem (onceAddr liveW i) 4 1 := by
  unfold onceAddr
  rw [liveW_add]
  match i, hi with
  | 0, _ => exact memOf_heapWord _ _ (by decide) (by decide) (by decide)
  | 1, _ => exact memOf_heapWord _ _ (by decide) (by decide) (by decide)

/-- The pool's memory is the two blocks: no worker's thread started. -/
theorem poolMem_live {q : BitVec 64} (h : PoolMem liveP liveW 2 mL.dmem q) : InBlk q := by
  rcases h with ⟨-, h | h | ⟨i, hi, hw, -⟩⟩
  · exact .inl h
  · exact .inr h
  · exact absurd (WordAt.eq hw (once_live hi)) (by decide)

/-- **The pool at a dispatch on the witness's C library**: two threads, the `Pool` at `liveP`, the
workers' array at `liveW`, `IN_TASK` and the dispatcher's `WORKER_ID` at `0`. -/
theorem poolPre_live : PoolPre liveP liveW 2 0 0 σL mL.dmem := by
  have hw : ∀ (o n v : Nat), v < 256 ^ n → 0x10000000 + (0x80 + o) + n ≤ 0x20000000 →
      (∀ i < n, liveHeap (0x80 + o + i) = UInt8.ofNat (v / 256 ^ i)) →
      WordAt mL.dmem (liveP + BitVec.ofNat 64 o) n v := fun o n v h1 h2 h3 => by
    rw [liveP_add]
    exact memOf_heapWord _ _ h1 h2 h3
  refine ⟨by decide, ⟨entryClosed, Nat.le_refl _, hw _ _ _ (by decide) (by decide) (by decide)⟩, ?_, live_apart, fun q hq => ⟨fun hs => ?_, fun hs => ?_⟩, fun hq => ?_, fun i hi hq => ?_,
    fun q hq => not_own_of_inBlk (poolMem_live hq), fun l hl i hi hq => ?_,
    fun i hi h0 => absurd (WordAt.eq h0 (once_live hi)) (by decide)⟩
  · unfold PoolAt NoPanic
    rw [host_pool, host_panic]
    refine ⟨?_, ?_, live_mapped.1, live_nowrap.1, hw _ _ _ (by decide) (by decide) (by decide),
      hw _ _ _ (by decide) (by decide) (by decide), hw _ _ _ (by decide) (by decide) (by decide),
      hw _ _ _ (by decide) (by decide) (by decide), hw _ _ _ (by decide) (by decide) (by decide),
      live_mapped.2, live_nowrap.2, fun q hq => inBlk_mapped (poolMem_live hq), ?_⟩
    · rw [show poolW = topoW + BitVec.ofNat 64 0x800 by decide]
      exact memOf_rsvWord _ _ (by decide) (by decide) (by decide)
    · rw [show poolW + 8#64 = topoW + BitVec.ofNat 64 0x808 by decide]
      exact memOf_rsvWord (v := 0) _ _ (by decide) (by decide) (by decide)
    · rw [show panicW = topoW + BitVec.ofNat 64 0x1800 by decide]
      exact memOf_rsvWord (v := 0) _ _ (by decide) (by decide) (by decide)
  · have := inBlk_iff.mp (poolMem_live hq)
    unfold DispatchStatics at hs
    rw [host_topo, host_pool] at hs
    rcases hs with h | h | h <;> rw [inRange_iff (by decide)] at h
    · simp only [topoW, topoBytes, BitVec.toNat_ofNat] at h; omega
    · simp only [poolW, poolStaticBytes, BitVec.toNat_ofNat] at h; omega
    · have : (0 : BitVec 64).toNat = 0 := rfl
      omega
  · have := inBlk_iff.mp (poolMem_live hq)
    have := statics_toNat (.inr (.inr hs))
    omega
  · have := inBlk_iff.mp (poolMem_live hq)
    simp at this
  · have := inBlk_iff.mp (poolMem_live hq)
    simp at this
    omega
  · have := inBlk_iff.mp (poolMem_live hq)
    have := gotAddr_bounds hl hi
    omega

#guard_axioms rtPre_live
#guard_axioms live_off
#guard_axioms statics_off
#guard_axioms topologyAt_live
#guard_axioms poolPre_live

end ProverAsm.Runtime.LibcWitness

end
