module

public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Code on a segment's machine lower on its stack (x86-64)

A function on the segment's machine (`SegCallPre`) that pushes, reserves its frame and calls the
machine's callees runs, at its body and at each call, `j` bytes lower on the stack than at its
entry, its own writes in those `j` bytes. `SegOn.descend`: it is on the machine there, with `S`
of its entry's `S + j` bytes of stack. The window of the entry's stack holds the new one, so every
region apart from the one is apart from the other.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le not_inRange_of_apart')
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

/-- **The window `j` bytes lower inside the entry's**: a region apart from the entry's `S + j`
bytes of stack and its return address is apart from the `S` bytes below `r - j` and the 8 above. -/
theorem apart_lower {a r : BitVec 64} {k S j : Nat} (hT : S + j ≤ r.toNat)
    (h : Apart a k (r - BitVec.ofNat 64 (S + j)) (S + j + 8)) :
    Apart a k (r - BitVec.ofNat 64 j - BitVec.ofNat 64 S) (S + 8) := by
  unfold Apart at *
  rw [toNat_sub_of_le hT] at h
  rw [toNat_sub_of_le (by rw [toNat_sub_of_le (by omega)]; omega), toNat_sub_of_le (by omega)]
  omega

/-- **The `j` bytes below `r` are none of a region apart from the entry's window.** -/
theorem not_window {a r p : BitVec 64} {k S j : Nat} (hT : S + j ≤ r.toNat)
    (htop : r.toNat + 8 ≤ 2 ^ 64) (hnw : NoWrap a k)
    (h : Apart a k (r - BitVec.ofNat 64 (S + j)) (S + j + 8)) (ha : InRange a k p) :
    ¬ InRange (r - BitVec.ofNat 64 j) j p := fun hw ↦ by
  unfold Apart at h
  unfold NoWrap at hnw
  rw [toNat_sub_of_le hT] at h
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnw] at ha
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; rw [toNat_sub_of_le (by omega)]; omega),
    toNat_sub_of_le (by omega)] at hw
  omega

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **Lower on the stack, still on the machine**: from code on the machine with `S + j` bytes of
stack at `m0`, a state `j` bytes lower whose memory changed only in those `j` bytes, the direction
flag clear, is on the machine with `S`. -/
theorem SegOn.descend {j : Nat} {m0 m1 : MachineData}
    (H : SegOn rt (S + j) σ sa h s pg pgt ga n gh tb m0)
    (hr : rspOf m1 = rspOf m0 - BitVec.ofNat 64 j) (hdf : m1.df = false)
    (hk : Kept m0.dmem m1.dmem)
    (hw : SameOutside m0.dmem m1.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j)) :
    SegOn rt S σ sa h s pg pgt ga n gh tb m1 := by
  have hT := H.rt.1.1
  have htop := H.rt.1.2.1
  have hnwj : NoWrap (rspOf m0 - BitVec.ofNat 64 j) j := by
    unfold NoWrap; rw [toNat_sub_of_le (by omega)]; omega
  have hwin0 : ∀ p, InRange (rspOf m0 - BitVec.ofNat 64 j) j p → scratchRet m0 (S + j) p :=
    fun p hp ↦ by
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hT htop]
      rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnwj, toNat_sub_of_le (by omega)] at hp
      omega
  -- A byte apart from the entry's window is the entry's.
  have hag : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k →
      Apart a k (rspOf m0 - BitVec.ofNat 64 (S + j)) (S + j + 8) →
      ∀ p, InRange a k p → m1.dmem.get? p = m0.dmem.get? p := fun hnw hap p hp ↦
    hw p (not_window hT htop hnw hap hp)
  have hfr : Frame rt σ σ (InRange (rspOf m0 - BitVec.ofNat 64 j) j) (fun _ ↦ False) m0 m1 :=
    Frame.of_safe H.rt.2.1 H.rt.2.2.1 H.rt.2.2.2.2.1 hk hw
      (fun p hp ↦ H.rt.2.2.2.1 p (hwin0 p hp))
      fun l hl i hi hp ↦ H.rt.2.2.2.2.2 l hl i hi (hwin0 _ hp)
  have hrt : RtPre rt S σ m1 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame H.rt hfr (fun _ h ↦ h.elim) hr
  have h1 : (rspOf m1).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  have hwin : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 (S + j)) (S + j + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun hap ↦ by
    rw [hr]; exact apart_lower hT hap
  -- The machine's footprint is apart from the window.
  have hfoot : ∀ p, Foot sa h s pg pgt ga n gh tb p → m1.dmem.get? p = m0.dmem.get? p := by
    intro p hp
    rcases hp with ⟨x, hx, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩
    · exact hag (H.held.disj.1 x hx) (H.stack x hx) p hin
    · exact hag H.held.table.2.1 H.tableOff.1 p hin
    · have ht := H.held.table
      rw [hx] at ht
      exact hag (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) (H.tableOff.2 _ hx b hb) p hin
    · exact hag (H.held.empty e he).1 (H.emptyStack e he) p hin
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 (S + j) a k → ConstArea σ m1 S a k :=
    fun h ↦ h.of_stack hT (by omega) (by omega) (by omega)
  have hcon : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 (S + j) a k →
      ∀ p, InRange a k p → m1.dmem.get? p = m0.dmem.get? p := fun h ↦ hag h.1 h.2.1
  have hvt := H.vtable.1
  refine ⟨hrt, (by call_rule hdf), H.held.agree hk hfoot,
    H.consts.of_agree (fun p hp ↦ ?_) hT (by omega) (by omega) (by omega),
    ⟨⟨hvt.1.of_agree fun i hi ↦ hcon H.vtable.2 _ (ProverX64V3Clmul.Hints.inRange_off0 hi), hvt.2⟩,
      hca H.vtable.2⟩, H.constsOff,
    ⟨hwin H.tableOff.1, fun hb e b hbb ↦ hwin (H.tableOff.2 hb e b hbb)⟩,
    fun r hr ↦ hwin (H.stack r hr), fun e he ↦ hwin (H.emptyStack e he), ?_, ?_, ?_, H.poolsOff⟩
  · obtain ⟨hl, hf, hfa⟩ := H.consts
    rcases hp with ⟨l, hlm, hin⟩ | hin | hin
    · exact hcon (hl l hlm).2.2 p hin
    · exact hcon hfa p hin
    · exact hcon hf.2.1.2 p hin
  · -- The pools: read-only data apart from the window, so their bytes are the entry's.
    have hbytes : ∀ {a : BitVec 64} {k : Nat} {bs : List UInt8}, ConstArea σ m0 (S + j) a k →
        bs.length = k → BytesAt m0.dmem a bs → BytesAt m1.dmem a bs :=
      fun hc hl hb i hi ↦ by
        rw [hcon hc _ (ProverX64V3Clmul.Hints.inRange_off0 (hl ▸ hi))]
        exact hb i hi
    obtain ⟨hl, hu, hua, hur⟩ := H.pools
    refine ⟨fun l hlm ↦ ?_, hbytes hua (by simp) hu, hca hua, hur⟩
    obtain ⟨hb, hal16, hcl, hrl⟩ := hl l hlm
    exact ⟨hbytes hcl (by simp [poolBytes]) hb, hal16, hca hcl, hrl⟩
  · -- The cache insert's pools, likewise.
    obtain ⟨hpa, hdj, hcp⟩ := H.cachePools
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, hdj, fun r hr ↦ ⟨hca (hcp r hr).1, (hcp r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hcon (hcp _ hr).1 _ (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi
  · -- `walk::<Segment>`'s own constants, likewise.
    obtain ⟨hpa, hcp⟩ := H.segConsts
    refine ⟨fun p hp ↦ ⟨fun i hi ↦ ?_, (hpa p hp).2⟩, fun r hr ↦ ⟨hca (hcp r hr).1, (hcp r hr).2⟩⟩
    have hr : ((Kraken.label! p.1).toBitVec, p.2.length) ∈
        HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨p, hp, rfl⟩
    rw [hcon (hcp _ hr).1 _ (ProverX64V3Clmul.Hints.inRange_off0 (n := p.2.length) hi)]
    exact (hpa p hp).1 i hi

end

end ProverX64V3Clmul.Execute.SegWalk
