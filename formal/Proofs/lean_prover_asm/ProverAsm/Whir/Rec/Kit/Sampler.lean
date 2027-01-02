module

public import ProverAsm.Whir.Rec.Kit.Duplex
public import ProverAsm.Transcript.X64Tier.SampleQueries.Run
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Heavy

/-!
# A call of `sample_queries_ordered` inside the recursive prover

`sampler_pre`: its precondition, for a result in the frame. `sampler_back`: the cut after it: the queries' buffer is a new held block.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (PsBufs VecUsizesAt)
open ProverAsm.Statement.TranscriptTier (rcSize psSize)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallPre CallPost)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-- The proof's header of the cut's buffers is the heap's. -/
theorem withProof_self {pb : PsBufs} (h : pb.proof.2 < 2 ^ 63) : withProof pb (hdrOf pb.proof) = pb := by
  unfold withProof hdrOf
  rw [show (BitVec.ofNat 64 pb.proof.2).toNat = pb.proof.2 by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)]

theorem slot_add (m0 : MachineData) (F o i : Nat) : slot m0 F o + BitVec.ofNat 64 i = slot m0 F (o + i) := by unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [Kraken.Labels] {rt : Runtime} {S N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {F f' o D n : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

/-- The bytes of the frame that a step gives a callee are in the range `(o, o + k)`. -/
theorem slot_in {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : F ≤ S) {i k : Nat}
    (ho : o + k ≤ F) (hi : i < F + 8 + 8) (h : InRange (slot m0 F o) k (slot m0 F i)) : o ≤ i ∧ i < o + k := by
  obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists h
  rw [slot_add] at e
  have e := congrArg BitVec.toNat e
  have h0 := H.rsp
  rw [H.slot_nat hA.wrap hS hi, H.slot_nat hA.wrap hS (by omega)] at e
  omega

/-- **A call of `sample_queries_ordered` at a cut meets its precondition**, its result at the code offset `o`. -/
theorem sampler_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : Kept' (F + 8) taken a.ps m0 σ' lines own m)
    (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : N + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb)
    (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hrdi : reg m .rdi = slot m0 F o) (hrsi : reg m .rsi = a.ps) (hrdx : reg m .rdx = BitVec.ofNat 64 (2 ^ D))
    (h1 : 0 < D) (h2 : D < 64) (hrcx : (reg m .rcx).toNat = n) (h3 : 0 < n) (h4 : n < 2 ^ 60) : CallPre rt N σ' sp proof openings (heapOf pb) D m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  have hr := R.off _ rc_region
  have hpr := H.regs _ List.mem_cons_self
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H (args_of hE hI) hk hF hn ho
  have hH := heap_of H hk hps hbl hnd
  obtain ⟨c1, c2, c3⟩ := caps_lt hps
  have hB := blocks_heapOf c1 c2 c3
  have hc := psCallPre (extra := [(slot m0 F o, 24), (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) H hk (by omega) hn h16 hH (fun b hb ↦ hbl b (hB ▸ hb)) ?_ (fun r hr' ↦ ?_) fun r hr' q hq ↦ ?_
  · obtain ⟨-, h8, hrt, -, hd, hno, -⟩ := hc
    refine ⟨⟨hrt, hk.df, hrsi ▸ hH, rcAt hE hI htb hk, by rw [hrdi, hrsi]; exact hd, ?_, h8, hrdi ▸ s3, hrdi ▸ s2, hrsi ▸ hpr.2.2⟩, hrdx, h1, h2, hrcx ▸ h3, hrcx ▸ h4⟩
    rw [hrdi, hrsi]
    rintro q ⟨r, hr', hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact hno q ⟨_, by simp, hq⟩
    · exact hno q ⟨_, List.mem_cons_self, hq⟩
    · exact hno q ⟨_, by simp, hq⟩
  · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (by show 0 < 24; decide) (by show 0 < rcSize; decide) s1 hr.1.1 fun q h2 h1 ↦ (R.now H hk ⟨_, rc_region, h1⟩).2.2.2.2.2 (s4 q h2).2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨by show 0 < 24; decide, s1⟩
    · exact ⟨by show 0 < rcSize; decide, hr.1.1⟩
  · have sub : ∀ q, InRegions (heapOf pb).blocks q → InRegions own q := fun q ⟨b, hb, h⟩ ↦ ⟨b, hbl b (hB ▸ hb), h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · obtain ⟨h1, h2, h3, h4, -⟩ := s4 q hq
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ro_region H R hk (by omega) hn ⟨_, rc_region, hq⟩
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩

variable {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}

/-- **A call into the runtime that writes `G` and hands out one block**, `new`, and takes none: what the cut keeps. -/
theorem new_back {G : BitVec 64 → Prop} {σ'' : RtState} {new : BitVec 64 × Nat} {L : List (Nat × Nat)} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hn : N + (F + 8) ≤ S) (hp : RtPost rt N σ' σ'' G m m') (hng : NoGift σ' σ'' m) (hdf : m'.df = false)
    (hl : σ''.live = new :: σ'.live) (h0 : 0 < new.2) (hnew : ∀ q, InRange new.1 new.2 q → σ'.own q ∨ (m.dmem.get? q).isNone) (hG : ∀ q, G q → Mine S ps own m0 q)
    (hGo : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ G q) (hGf : ∀ o < F + 8 + 8, G (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    Kept' f' blocks ps m0 σ'' lines (new :: own) m' ∧ FrSame m0 F (F + 8 + 8) L m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  have hno : new ∉ own := fun hm ↦ hk.own_rt hm (inRange_self h0) ((hnew _ (inRange_self h0)).imp_right .inl)
  refine ⟨hk.rtCall (old := []) (new := [new]) H (by omega) hn hp hrsp hdf (fun b ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) hG (fun q hq ho ↦ ?_) (fun _ h ↦ h.elim) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
      (List.nodup_cons.mpr ⟨hno, own_nodup hk.own hk.la⟩),
    frSame_rt H hA hk hn hp hGf, ownSame_rt H hk (by omega) hn hp (fun _ h ↦ h) hGo, hp.1.1⟩
  · rw [hl]
    simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, and_true, or_false]
    exact or_comm
  · have := (hk.mine H (by omega) (hG q hq)).2.1
    exact absurd ((hng q ho).imp_right .inl) this
  · obtain rfl := List.mem_singleton.mp hb
    exact .inr fun q hq ↦ (hnew q hq).imp_right .inl
  · exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩

/-- **The cut after a call of `sample_queries_ordered`.** -/
theorem sampler_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F)
    (hn : N + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hrdi : reg m .rdi = slot m0 F o) (hrsi : reg m .rsi = ps)
    (hrcx : (reg m .rcx).toNat = n) (h3 : 0 < n) (hpost : CallPost rt N σ' sp proof openings (heapOf pb) D m m') (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    ∃ σ'' qs sp' ptr, driveSS (ProverAsm.Model.Whir.Recursive.sampleQueriesOrdered (2 ^ D) n) sp proof = some (qs, sp', proof) ∧ qs.length = n ∧
      Kept' f' blocks ps m0 σ'' lines ((ptr, 8 * n) :: own) m' ∧ FrSame m0 F (F + 8 + 8) [(o, o + 24)] m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps sp' proof openings pb ∧ VecUsizesAt m'.dmem (slot m0 F o) ptr qs := by
  obtain ⟨σ'', qs, sp', ptr, h1, h2, -, hp, hng, hdf, hst, hv, -, hl, hnew, -⟩ := hpost
  simp only [hrdi, hrsi, hrcx] at h1 h2 hp hst hv hl hnew
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H hA hk hF hn ho
  obtain ⟨k1, k2, k3, k4⟩ := new_back (L := [(o, o + 24)]) H hA hk hF hn hp hng hdf hl (by show 0 < 8 * n; omega) hnew
    (fun q hq ↦ hq.elim (fun hq ↦ (s4 q hq).2.2.2.2.1) fun hq ↦ .inr (.inl hq)) (fun b hb q hq hg ↦ hg.elim (fun hg ↦ (s4 q hg).2.2.2.1 ⟨b, hb, hq⟩) (hk.own_ps H hb hq))
    (fun i hi hg ↦ hg.elim (fun hg ↦ ⟨_, List.mem_cons_self, slot_in H hA (by omega) (by omega) hi hg⟩) fun hg ↦ absurd ⟨_, List.mem_cons_self, hg⟩ (slot_cases H hA (F := F) (by omega) hi).1.2.2) hrsp
  refine ⟨σ'', qs, sp', ptr, h1, h2, k1, k2, k3, k4, ?_, hv⟩
  have := (ofHeap hps (v := hdrOf pb.proof) hst k1.la (.inl rfl)).1
  rwa [withProof_self (caps_lt hps).1] at this

end

end ProverAsm.Whir.Rec.Kit
