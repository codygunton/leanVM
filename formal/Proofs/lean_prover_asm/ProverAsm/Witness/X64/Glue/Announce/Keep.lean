module

public import ProverAsm.Witness.X64.Glue.Announce.Ctx
public import ProverAsm.Runtime.FirstDispatch

/-!
# The pool and the runtime across a change of memory

The announce fragment writes its frame and the proof's block, and its calls write the runtime's memory and their
stack. None of it is the pool's memory, so the pool stays set up (`poolReady_keep`), and none of it the runtime's
own memory or GOT slots, so the runtime's state stays (`rtAt_keep`).

- `PoolAll`: the memory `PoolReady` reads, `TOPOLOGY`, the pool, `POOL`, `GLOBAL_PANIC_COUNT`, the dispatcher's
  `WORKER_ID`, the workers' scratches;
- `poolReady_keep`: `PoolReady` across a change outside it, at a later runtime state that keeps the scratches'
  lines live and owns no more of their cells;
- `rtAt_keep`: `RtAt` across a change outside the runtime's memory and GOT slots that keeps mapped memory mapped.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Transcript.X64Tier (inRange_add)

@[expose] public section

section
variable [Kraken.Labels]

/-- The memory `PoolReady` reads. -/
def PoolAll (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) (p : BitVec 64) : Prop :=
  PoolMem pool wp T d p ∨ InRange (addrOf poolLabel) 12 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
    InRange cell 8 p ∨ InRegions (sc.regions T) p ∨ InRange (addrOf topologyLabel) 20 p

omit [Kraken.Labels] in
/-- A word survives a change of memory outside `R` if its bytes are apart from `R`. -/
theorem wordAt_keep {d d' : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hs : SameOutside d d' R) (hr : ∀ i < n, ¬ R (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  h.of_sameOutside hs fun i hi _ ↦ hr i hi

omit [Kraken.Labels] in
/-- The workers' words are unchanged: the pool's memory of `d'` is the pool's memory of `d`. -/
theorem poolMem_of {d d' : DataMem} {R : BitVec 64 → Prop} {pool wp : BitVec 64} {T : Nat}
    (hs : SameOutside d d' R) (hR : ∀ p, InRange wp (workerBytes * T) p → ¬ R p) {q : BitVec 64}
    (h : PoolMem pool wp T d' q) : PoolMem pool wp T d q := by
  rcases h with h | h | ⟨i, hi, hw, hq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have hT : workerBytes * i + workerBytes ≤ workerBytes * T := by
      unfold workerBytes; omega
    refine .inr (.inr ⟨i, hi, hw.of_agree fun t ht ↦ ?_, ?_⟩)
    · rw [add_ofNat_add]
      exact (hs _ (hR _ (inRange_add wp (by unfold workerOnce workerBytes at *; omega)))).symm
    · rwa [wordOf_congr (d' := d) fun t ht ↦ by
        rw [add_ofNat_add]
        exact hs _ (hR _ (inRange_add wp (by unfold workerBytes at *; omega)))] at hq

/-- **The pool stays set up** across a change of memory outside its memory that keeps mapped memory mapped, at a
later runtime state `σ'` that keeps the scratches' lines live and owns no more of their cells. -/
theorem poolReady_keep {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d d' : DataMem}
    {R : BitVec 64 → Prop} (h : PoolReady σ T pool wp cell sc d) (hk : Kept d d') (hs : SameOutside d d' R)
    (hR : ∀ p, PoolAll T pool wp cell sc d p → ¬ R p)
    (hlive : ∀ i < T, 0 < (sc.lines i).2 → lineBlock (sc.lines i) ∈ σ'.live)
    (hown : ∀ i < T, ∀ p, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p → σ'.own p → σ.own p) :
    PoolReady σ' T pool wp cell sc d' := by
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, hT, hT1⟩, hpool, ⟨w0, hcell⟩, htls⟩ := h
  have top : ∀ o n, o + n ≤ 20 → ∀ i < n, ¬ R (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n hon i hi ↦ by
      rw [add_ofNat_add]
      exact hR _ (.inr (.inr (.inr (.inr (.inr (inRange_add _ (by omega)))))))
  refine ⟨⟨perf, eff, wordAt_keep ht0 hs fun i hi ↦ hR _ (.inr (.inr (.inr (.inr (.inr
    (inRange_add _ (by omega))))))), wordAt_keep ht8 hs (top 8 8 (by decide)),
    wordAt_keep ht16 hs (top 16 4 (by decide)), hT, hT1⟩, ?_, ⟨w0, wordAt_keep hcell hs fun i hi ↦
      hR _ (.inr (.inr (.inr (.inl (inRange_add _ hi)))))⟩, fun i hi ↦ ?_⟩
  · obtain ⟨hp0, hp8, hmp, hnwp, hlock, hplock, hpay, hwk, hwl, hmw, hnww, hpm, hnp⟩ := hpool
    have hpw : ∀ o n, o + n ≤ poolBytes → ∀ i < n, ¬ R (pool + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o n hon i hi ↦ by
        rw [add_ofNat_add]
        exact hR _ (.inl (.inl (inRange_add _ (by omega))))
    have hwr : ∀ p, InRange wp (workerBytes * T) p → ¬ R p := fun p hp ↦ hR p (.inl (.inr (.inl hp)))
    refine ⟨wordAt_keep hp0 hs fun i hi ↦ hR _ (.inr (.inl (inRange_add _ (by omega)))),
      wordAt_keep hp8 hs fun i hi ↦ ?_, fun i hi ↦ hk _ (hmp i hi), hnwp,
      wordAt_keep hlock hs (hpw _ 5 (by decide)), wordAt_keep hplock hs (hpw _ 5 (by decide)),
      wordAt_keep hpay hs (hpw _ 8 (by decide)), wordAt_keep hwk hs (hpw _ 8 (by decide)),
      wordAt_keep hwl hs (hpw _ 8 (by decide)), fun i hi ↦ hk _ (hmw i hi), hnww,
      fun q hq ↦ hk _ (hpm q (poolMem_of hs hwr hq)),
      wordAt_keep hnp hs fun i hi ↦ hR _ (.inr (.inr (.inl (inRange_add _ hi))))⟩
    rw [add_ofNat_add]
    exact hR _ (.inr (.inl (inRange_add _ (by omega))))
  · obtain ⟨hsa, hl, hdis, hno⟩ := htls i hi
    have hcell : ∀ p, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p → ¬ R p := fun p hp ↦
      hR p (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_self⟩, hp⟩)))))
    exact ⟨hsa.of_sameOutside hk hs fun j hj _ ↦ hcell _ (inRange_add _ hj), fun h0 ↦ hlive i hi h0, hdis,
      fun p hp ho ↦ hno p hp (hown i hi p hp ho)⟩

/-- **The runtime's state stays** across a change of memory that keeps mapped memory mapped and changes no byte
the runtime owns and no GOT slot. -/
theorem rtAt_keep {rt : Runtime} {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop} (h : RtAt rt σ d)
    (hk : Kept d d') (hs : SameOutside d d' R) (hown : ∀ p, σ.own p → ¬ R p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ R (gotAddr l + BitVec.ofNat 64 i)) : RtAt rt σ d' := by
  obtain ⟨hinv, ⟨hla1, hla2, hla3⟩, hg1, hg2, hg3⟩ := h
  refine ⟨rt.inv_frame σ d d' hinv fun p hp ↦ hs p (hown p hp), ⟨hla1, hla2, fun b hb ↦ ?_⟩,
    fun l hl ↦ ?_, hg2, hg3⟩
  · obtain ⟨hm, hnw, h0, hlt⟩ := hla3 b hb
    exact ⟨fun i hi ↦ hk _ (hm i hi), hnw, h0, hlt⟩
  · obtain ⟨hw, hnw, hno⟩ := hg1 l hl
    exact ⟨wordAt_keep hw hs (hgot l hl), hnw, hno⟩

end

end

end ProverAsm.Witness.X64.Glue.Announce
