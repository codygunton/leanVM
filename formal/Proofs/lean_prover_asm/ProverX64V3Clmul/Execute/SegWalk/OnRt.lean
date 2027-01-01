module

public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Code on the segment's machine under a new runtime (x86-64)

`SegOn.of_rt`: `SegOn` at a memory whose machine is held under another runtime state, the read-only data's bytes kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb : Option GPowHdr} {m0 m1 : MachineData}

/-- **Code on the segment's machine under a new runtime**: the runtime's precondition for `σ'` at
the same RSP, the machine held under `σ'`, the read-only data none of `σ'`'s and its bytes kept. -/
theorem SegOn.of_rt (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hrt : RtPre rt S σ' m1) (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false)
    (hH : SegHeld σ' m1.dmem sa h s pg pgt ga n gh tb)
    (hro : ∀ p, RoByte p → ¬ σ'.own p ∧ m1.dmem.get? p = m0.dmem.get? p) :
    SegOn rt S σ' sa h s pg pgt ga n gh tb m1 := by
  have stk : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun h ↦ by rw [hr]; exact h
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 S a k →
      (∀ i < k, RoByte (a + BitVec.ofNat 64 i)) → ConstArea σ' m1 S a k := fun hc hr' ↦
    ⟨hc.1, stk hc.2.1, fun i hi ↦ (hro _ (hr' i hi)).1⟩
  have hbytes : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m0.dmem a bs →
      (∀ i < bs.length, RoByte (a + BitVec.ofNat 64 i)) → BytesAt m1.dmem a bs :=
    fun hb hr' i hi ↦ by rw [(hro _ (hr' i hi)).2]; exact hb i hi
  obtain ⟨hl, ⟨hfr, he, het⟩, hfa⟩ := O.consts
  have rLk : ∀ l ∈ lookupLabels, ∀ i < 16, RoByte (addrOf l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    .inl (.inl ⟨l, hl, inRange_off0 hi⟩)
  have rFr : ∀ i < 6144, RoByte (addrOf Field.Inv.frobLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inl (inRange_off0 hi)))
  have rEr : ∀ i < 8, RoByte (errnoSlot + BitVec.ofNat 64 i) := fun i hi ↦ .inl (.inr (.inr (inRange_off0 hi)))
  have rVt : ∀ i < 8, RoByte (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi))
  have rPl : ∀ x ∈ poolRegions, ∀ i < x.2, RoByte (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ↦
    .inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩))
  have consts : HintsConsts σ' m1 S := by
    refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨fun i hi ↦ ?_, hca he.2 rEr⟩, het⟩, hca hfa rFr⟩
    · obtain ⟨hb, hal, hc⟩ := hl l hlm
      exact ⟨hbytes hb (fun i hi ↦ rLk l hlm i (by simpa [Field.Inv.spillBytes] using hi)), hal,
        hca hc (rLk l hlm)⟩
    · refine kword_of_agree (hfr j hj i hi) fun t ht ↦ (hro _ (.inl (.inr (.inl ?_)))).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
    · rw [(hro _ (rEr i hi)).2]
      exact he.1 i hi
  refine ⟨hrt, (by call_rule hdf), hH, consts,
    ⟨⟨⟨fun i hi ↦ ?_, ?_⟩, O.vtable.1.2⟩, hca O.vtable.2 rVt⟩, O.constsOff,
    ⟨stk O.tableOff.1, fun x hx b hb ↦ stk (O.tableOff.2 x hx b hb)⟩, fun r hr ↦ stk (O.stack r hr),
    fun c hc ↦ stk (O.emptyStack c hc), ?_, ?_, ?_, O.poolsOff⟩
  · rw [(hro _ (rVt i hi)).2]; exact O.vtable.1.1.1 i hi
  · obtain ⟨hm, hw⟩ := O.vtable.1.1
    rw [← hw]
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [(hro _ (rVt i (List.mem_range.1 hi))).2]
  · obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    have hU : (addrOf unwrittenLabel, 32) ∈ poolRegions := by simp [poolRegions]
    refine ⟨fun l hlm ↦ ?_, hbytes hu (fun i hi ↦ rPl _ hU i (by simpa using hi)),
      hca hua (rPl _ hU), hur⟩
    obtain ⟨hb, hal, hc, hr'⟩ := hpl l hlm
    have hx : (addrOf l, 16) ∈ poolRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
      rcases hlm with rfl | rfl <;> simp [poolRegions]
    exact ⟨hbytes hb (fun i hi ↦ rPl _ hx i (by simpa [poolBytes] using hi)), hal,
      hca hc (rPl _ hx), hr'⟩
  · obtain ⟨hpa, hpd, hcp⟩ := O.cachePools
    have rC : ∀ x ∈ HashTable.poolRegions SegWalk.cachePools, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, hpd, fun x hx ↦ ⟨hca (hcp x hx).1 (rC x hx), (hcp x hx).2⟩⟩
    have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
        HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨q, hq, rfl⟩
    exact ⟨hbytes (hpa q hq).1 (rC _ hx), (hpa q hq).2⟩
  · obtain ⟨hpa, hcp⟩ := O.segConsts
    have rS : ∀ x ∈ HashTable.poolRegions SegWalk.segConsts, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inr ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, fun x hx ↦ ⟨hca (hcp x hx).1 (rS x hx), (hcp x hx).2⟩⟩
    have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
        HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨q, hq, rfl⟩
    exact ⟨hbytes (hpa q hq).1 (rS _ hx), (hpa q hq).2⟩

end

end ProverX64V3Clmul.Execute.SegWalk
