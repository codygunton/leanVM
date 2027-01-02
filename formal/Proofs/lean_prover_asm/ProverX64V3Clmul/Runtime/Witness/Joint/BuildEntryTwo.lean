import ProverX64V3Clmul.Runtime.Witness.Joint.PoolTwo
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# P.05: the clause on the build's entry with a ready pool of two threads (x86-64)

**`build_entry_warm`**: all premises of `P05BuildEntryFrozen` at one state at 118 of the model host, with a pool of two threads that is ready. The memory is that of a later call of the process (`warm_call_at`), with a frame below it.
`build_entry_detected` (`PoolTwo.lean`) is the same clause with no pool.

The clause asks that each place of the pool that memory shows is apart from the scratches (`PoolPlacement`). Memory shows one place only (`same_places`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (tbE pE wE)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (PoolReady Scratches InRegions)
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve (scW cellW)
open ProverX64V3Clmul.Execute.ExecOnce
open Wave0.Runtime

public section

/-- The memory that says which workers have started. -/
private theorem array_in {i j : Nat} (hi : i < 2) (hj : j < 4) : InRange wE (workerBytes * 2) (onceAddr wE i + BitVec.ofNat 64 j) := by
  have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
  exact rgN' (A := 0x10000310) (n := 48) (ha i hi j hj) (by decide)

/-- **The placement for the same threads in another memory** that has the same array of workers and the same buffers of `TABLES`. -/
theorem placement_of [Kraken.Labels] {σ : RtState} {p cell : BitVec 64} {sc sc' : Scratches} {d d' : DataMem} (h : PoolPlacement σ 2 p wE cell sc d)
    (ha : ∀ q, InRange wE (workerBytes * 2) q → d'.get? q = d.get? q) (hg : gPowBlocks d' = gPowBlocks d) (ht : ∀ i < 2, sc'.tbs i = sc.tbs i) (ho : sc'.off = sc.off) (hl : ∀ i < 2, sc'.lines i = sc.lines i) :
    PoolPlacement σ 2 p wE cell sc' d' := by
  have hS : ∀ q, StartMem σ 2 sc'.tbs q → StartMem σ 2 sc.tbs q := fun q hq ↦ hq.imp_left fun ⟨i, h0, hi, h⟩ ↦ ⟨i, h0, hi, h.imp_right fun ⟨l, hm, hx⟩ ↦ ⟨l, hm, ht i hi ▸ hx⟩⟩
  have hW : ∀ q, DispatchReads p wE 2 cell d' q ∨ WorkerMem σ wE 2 sc'.tbs d' q → DispatchReads p wE 2 cell d q ∨ WorkerMem σ wE 2 sc.tbs d q := fun q hq ↦
    hq.imp (fun h ↦ h.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ ha) q).1) fun h ↦ h.imp
      (fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.imp (fun ⟨h2, h0, hw, hin⟩ ↦ ⟨h2, h0, hw.of_agree fun j hj ↦ (ha _ (array_in hi hj)).symm, ProverX64V3Clmul.Runtime.threadOf_congr hi ha ▸ hin⟩) fun h ↦ ht i hi ▸ h⟩)
      fun ⟨h2, h⟩ ↦ ⟨h2, hS q h⟩
  have hR : sc'.regions 2 = sc.regions 2 := by
    show (List.range 2).flatMap _ = (List.range 2).flatMap _
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi := List.mem_range.1 hi
    simp only [ht i hi, ho, hl i hi]
  refine ⟨fun q hq ↦ hR ▸ h.scratch q (hW q hq), fun h2 ↦ ⟨fun q hq w hw ↦ ht w hw ▸ (h.starts h2).1 q (hS q hq) w hw, fun w h0 hw ↦ ht w hw ▸ (h.starts h2).2 w h0 hw⟩, fun i hi q hq ↦ h.tables i hi q ?_, fun q hq ↦ ?_⟩
  · simpa only [TlsByte, ThreadWord, ht i hi, ho] using hq
  · have hb := h.buffers q (hg ▸ hq)
    exact ⟨fun hx ↦ hb.1 (hW q hx), hR ▸ hb.2⟩

/-- **Two memories that agree on the pool's words show one pool**: its addresses, the threads' blocks and the scratches' lines. -/
theorem same_places [Kraken.Labels] {σ : RtState} {T : Nat} {p wp p' wp' cell : BitVec 64} {sc sc' : Scratches} {d d' : DataMem} (h : PoolReady σ 2 p wp cell sc d) (h' : PoolReady σ T p' wp' cell sc' d') (ho : sc'.off = sc.off)
    (ha : ∀ q, InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf poolLabel) 16 q ∨ InRange p poolBytes q ∨ (∃ i < 2, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d'.get? q = d.get? q) :
    T = 2 ∧ p' = p ∧ wp' = wp ∧ (∀ i < 2, sc'.tbs i = sc.tbs i) ∧ ∀ i < 2, sc'.lines i = sc.lines i := by
  have hT : TopologyAt 2 d' := ProverX64V3Clmul.Runtime.TopologyAt.of_agree h.1.1 fun i hi ↦ ha _ (.inl (inRange_offset (Nat.lt_of_lt_of_le hi (by decide))))
  obtain rfl : T = 2 := topology_one h'.1.1 hT
  obtain ⟨a1, -, -, -, -, -, -, a2, -⟩ := (h.1.2.1 (Nat.le_refl 2)).pool
  obtain ⟨b1, -, -, -, -, -, -, b2, -⟩ := (h'.1.2.1 (Nat.le_refl 2)).pool
  have a1 := a1.of_agree (d' := d') fun i hi ↦ ha _ (.inr (.inl (inRange_offset (Nat.lt_of_lt_of_le hi (by decide)))))
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (b1.2.symm.trans a1.2)
  have a2 := a2.of_agree (d' := d') fun i hi ↦ ha _ (.inr (.inr (.inl (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine inRange_offset (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) ?_)
    decide))))
  have ht : ∀ i < 2, sc'.tbs i = sc.tbs i := fun i hi ↦ (h'.1.2.2.2.1 i hi).2.2.2.2.1.symm.trans (h.1.2.2.2.1 i hi).2.2.2.2.1
  refine ⟨rfl, rfl, BitVec.eq_of_toNat_eq (b2.2.symm.trans a2.2), ht, fun i hi ↦ ?_⟩
  obtain ⟨-, c2, c3, -⟩ := (h.1.2.2.2.1 i hi).1
  obtain ⟨-, e2, e3, -⟩ := (h'.1.2.2.2.1 i hi).1
  rw [ht i hi, ho] at e2 e3
  have c2 := c2.of_agree (d' := d') fun j hj ↦ ha _ (.inr (.inr (.inr ⟨i, hi, by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact inRange_offset (show 8 + j < 40 by omega)⟩)))
  have c3 := c3.of_agree (d' := d') fun j hj ↦ ha _ (.inr (.inr (.inr ⟨i, hi, by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    exact inRange_offset (show 16 + j < 40 by omega)⟩)))
  exact Prod.ext (BitVec.eq_of_toNat_eq (e3.2.symm.trans c3.2)) (e2.2.symm.trans c2.2)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **The clause on the build's entry, with a ready pool of two threads.** -/
theorem build_entry_warm : ∃ rt k σ M m, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ ImageLink proveImage tbP ∧ LeftReadyFrozen proveImage rt σ tbP (tbP + addrOf workerIdDtpoffLabel) offT M m ∧ RtPre rt 100000 σ m ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 100000) (100000 + 8) ∧
    (∀ q, InRegions [(rspOf m - BitVec.ofNat 64 100000, 100000 + 2888)] q → ¬ StartStatic q ∧ (M q → Still tbP m.dmem q)) ∧
    (∀ T p wp sc, sc.tbs 0 = tbP → sc.off = offT → PoolReady σ T p wp (tbP + addrOf workerIdDtpoffLabel) sc m.dmem → PoolPlacement σ T p wp (tbP + addrOf workerIdDtpoffLabel) sc m.dmem) ∧
    TopologyAt 2 m.dmem ∧ ¬ PoolUninit m.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := execution2
  obtain ⟨b, R, M, h, h1, h2, -, e, hd⟩ := warm_call_at
  have hF := hostFacts2
  have hT := ColdFill.threads2
  have low : ∀ q : BitVec 64, (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∨ (0x28000000 ≤ q.toNat ∧ q.toNat < 0x40000000) ∨ (∃ s ∈ proveImageAll.statics, InRange (addrOf s.1) s.2 q) →
      b.m0.dmem.get? q = (ColdFill.dT Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨s, hs, hq⟩
    · rw [hd q (by omega), ColdFill.dT_heap hq]
    · rw [hd q (by omega), ColdFill.dT_block hF ⟨hq.1, by omega⟩]
    · have := (WarmProve.static_rg hF hs hq)
      have := (WarmProve.static_at hF hs).2
      rw [hd q (by omega), ColdFill.dT_static hF hs hq]
  have hp : ∀ T p wp sc, sc.tbs 0 = tbP → sc.off = offT → PoolReady b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc b.m0.dmem → PoolPlacement b.σ₀ T p wp (tbP + addrOf workerIdDtpoffLabel) sc b.m0.dmem := by
    intro T p wp sc _ ho hr
    rw [e] at hr ⊢
    obtain ⟨rfl, rfl, rfl, t1, t2⟩ := same_places (ColdFill.poolT hF hT) hr ho fun q hq ↦ low q (by
      rcases hq with hq | hq | hq | ⟨i, hi, hq⟩
      · exact .inr (.inr ⟨_, WarmProve.dispatch_statics _ List.mem_cons_self, hq⟩)
      · exact .inr (.inr ⟨_, WarmProve.dispatch_statics _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩)
      · have := rgN (A := 0x10000080) (n := 640) hq (by decide)
        omega
      · have hq : InRange (scratchCell (tbE i) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)) scratchCellBytes q := hq
        rw [WarmProve.cell_eq hT i] at hq
        have := WarmProve.local_block hT hi WarmProve.scratch_mem hq
        omega)
    exact placement_of (ColdFill.placementT hF hT) (fun q hq ↦ low q (by
      have := rgN (A := 0x10000310) (n := 48) hq (by decide)
      omega)) (ProverAsm.Contract.Prove.EntryImage.gPowBlocks_same fun i hi ↦ low _ (.inr (.inr ⟨_, LaterCall.gPow_static, inRange_offset hi⟩))) t1 ho t2
  have hc := h.state.ready.pool.imp_right fun ⟨T, p, wp, sc, t1, t2, hr, hm⟩ ↦ (⟨T, p, wp, sc, t1, t2, hr, fun hT ↦ (poolPlaces_iff.mp (hm.1 hT)).1, hm.2⟩ : PoolWarmFrozen _ _ _ _ _ _)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.build_entry hc hp
  exact ⟨b.rt, k, b.σ₀, M, lowered b.m0, hk, a1, a2, a3, a4, a5, a6, h2, h1⟩

end

#guard_axioms build_entry_warm

end ProverX64V3Clmul.Runtime.Witness.Joint
