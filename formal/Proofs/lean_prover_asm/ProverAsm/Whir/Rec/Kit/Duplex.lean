module

public import ProverAsm.Whir.Rec.Kit.Slot
public import ProverAsm.Whir.Rec.Kit.GrindBack
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.Grind.Entry
import ProverAsm.Heavy

/-!
# A call of `duplex` inside the recursive prover

`duplex_pre`: its precondition, for a result in the frame. `duplex_back`: the cut after it. `proverState_fs`: a `ProverState` whose sponge changed.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (PsBufs)
open ProverAsm.Statement.TranscriptTier (DuplexPre DuplexPost duplexStack duplexed rcSize)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

/-- **A `ProverState` whose first 240 bytes changed**: the sponge is another one, the headers and the buffers are the same. -/
theorem proverState_fs {d d' : DataMem} {own : List (BitVec 64 × Nat)} {p : BitVec 64} {sp sp' : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {b : PsBufs}
    (h : ∀ o k, 240 ≤ o → o + k ≤ 288 → Eqs d d' (off p o) k) (hs : OwnSame own d d') (hb : ∀ x ∈ b.blocks, x ∈ own) (hfs : ProverAsm.Statement.Transcript.X64.StateAt d' p sp')
    (hp : ProverAsm.Statement.Whir.ProverStateAt d p sp proof openings b) : ProverAsm.Statement.Whir.ProverStateAt d' p sp' proof openings b := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have held : ∀ {q : BitVec 64} {cap n : Nat}, (q, cap) ∈ b.proof :: (b.openings.1, 24 * b.openings.2) :: b.each → n ≤ cap → ProverAsm.Contract.Prove.Cut.Held own q n := fun {q cap n} hm hn ↦ by
    by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr ⟨(q, cap), hb _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by show 0 < cap; omega)⟩), rfl, hn⟩
  have hv : Eqs d d' b.openings.1 (24 * openings.length) := Eqs.ofOwn hs (held (List.mem_cons_of_mem _ List.mem_cons_self) (by omega))
  refine ⟨hfs, (h 240 24 (by omega) (by omega)).vecBytes (Eqs.ofOwn hs (held List.mem_cons_self h1.2.2.2.1)) h1, (h 264 8 (by omega) (by omega)).usize h2, (h 272 8 (by omega) (by omega)).usize h3,
    (h 280 8 (by omega) (by omega)).usize h4, h5, h6, h7, h8, h9, h10, fun i hi hi' ↦ ?_⟩
  have hx := h11 i hi hi'
  exact (hv.sub (by omega)).vecBytes (Eqs.ofOwn hs (held (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hx.2.2.2.1)) hx

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {F f' o : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

/-- **A call of `duplex` at a cut meets its precondition**, its result at the code offset `o`. -/
theorem duplex_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : Kept' (F + 8) taken a.ps m0 σ' lines own m)
    (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : duplexStack + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb)
    (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hrdi : reg m .rdi = slot m0 F o) (hrsi : reg m .rsi = a.ps) : DuplexPre sp m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  have hr := R.off _ rc_region
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H (args_of hE hI) hk hF hn ho
  have hH := heap_of H hk hps hbl hnd
  obtain ⟨c1, c2, c3⟩ := caps_lt hps
  have hB := blocks_heapOf c1 c2 c3
  have hc := psCallPre (extra := [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (slot m0 F o, 24)]) H hk (by omega) hn h16 hH (fun b hb ↦ hbl b (hB ▸ hb)) ?_ (fun r hr' ↦ ?_) fun r hr' q hq ↦ ?_
  · obtain ⟨-, -, hrt, -, ⟨w1, w2⟩, -, -⟩ := hc
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp w2
    obtain ⟨p3, p4⟩ := List.pairwise_cons.mp p2
    obtain ⟨p5, -⟩ := List.pairwise_cons.mp p4
    have hpw := (H.regs _ List.mem_cons_self).1.1
    have sub : ∀ {x : BitVec 64} {n : Nat}, Apart x n a.ps 288 → Apart x n a.ps ProverAsm.Statement.Transcript.stateSize := fun h ↦ by
      unfold Apart ProverAsm.Statement.Transcript.stateSize at *
      omega
    unfold DuplexPre
    dsimp only
    rw [hrdi, hrsi]
    refine ⟨hk.df, hrt.1, rcAt hE hI htb hk, hps.1, s2, fun r hr' ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl
      · exact w1 _ List.mem_cons_self
      · exact hr.1.1
      · unfold NoWrap ProverAsm.Statement.Transcript.stateSize ProverAsm.Statement.Whir.proverStateBytes at *
        simp only at hpw ⊢
        omega
      · exact s1
    · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl
        · exact p1 _ (by simp)
        · exact sub (p1 (a.ps, 288) (by simp [ProverAsm.Statement.TranscriptTier.psSize]))
        · exact p1 _ (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact sub (p3 (a.ps, 288) (by simp [ProverAsm.Statement.TranscriptTier.psSize]))
        · exact p3 _ (by simp)
      · obtain rfl := List.mem_singleton.mp hr'
        exact (sub (p5 (a.ps, 288) (by simp [ProverAsm.Statement.TranscriptTier.psSize]))).symm
  · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (by show 0 < rcSize; decide) (by show 0 < 24; decide) hr.1.1 s1 fun q h1 h2 ↦ (R.now H hk ⟨_, rc_region, h1⟩).2.2.2.2.2 (s4 q h2).2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨by show 0 < rcSize; decide, hr.1.1⟩
    · exact ⟨by show 0 < 24; decide, s1⟩
  · have sub : ∀ q, InRegions (heapOf pb).blocks q → InRegions own q := fun q ⟨b, hb, h⟩ ↦ ⟨b, hbl b (hB ▸ hb), h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := ro_region H R hk (by omega) hn ⟨_, rc_region, hq⟩
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := s4 q hq
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩

/-- **The cut after a call of `duplex`.** -/
theorem duplex_back {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
    (hk : Kept' (F + 8) blocks ps m0 σ' lines own m) (hF : 48 ≤ F) (hn : duplexStack + (F + 8) ≤ S) (ho : o + 24 + 48 ≤ F)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hrdi : reg m .rdi = slot m0 F o) (hrsi : reg m .rsi = ps)
    (hpost : DuplexPost sp m m') (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    Kept' f' blocks ps m0 σ' lines own m' ∧ FrSame m0 F (F + 8 + 8) [(o, o + 24)] m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      EAt m'.dmem (slot m0 F o) (challengeOf (duplexed sp).state) ∧ ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps (duplexed sp) proof openings pb := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpost
  simp only [hrdi, hrsi] at h1 h2 h3
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H hA hk hF hn ho
  have hpn : ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have hst : ∀ {q}, InRange ps ProverAsm.Statement.Transcript.stateSize q → InRange ps 288 q := fun {q} h ↦ by
    unfold InRange ProverAsm.Statement.Transcript.stateSize at *
    omega
  have hWm : ∀ q, (InRange ps ProverAsm.Statement.Transcript.stateSize q ∨ InRange (slot m0 F o) 24 q ∨ scratch m duplexStack q) → Mine S ps own m0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr (.inl (hst hq))
    · exact (s4 q hq).2.2.2.2.1
    · exact hk.callee_mine H (by omega) hn hq
  have hown : OwnSame own m.dmem m'.dmem := fun b hb q hq ↦ h3 q fun h ↦ by
    rcases h with h | h | h
    · exact hk.own_ps H hb hq (hst h)
    · exact (s4 q h).2.2.2.1 ⟨b, hb, hq⟩
    · exact hk.own_stk H hb hq (stk_ret H (hk.callee_ret H (by omega) hn (by unfold scratch scratchRet InRange at *; omega)))
  have hsl : ∀ {i}, i < F + 8 + 8 → ∀ {k}, k < F + 8 + 8 → slot m0 F i = slot m0 F k → i = k := fun {i} hi {k} hk' e ↦ by
    have e := congrArg BitVec.toNat e
    have h0 := H.rsp
    rw [H.slot_nat hA.wrap (by omega) hi, H.slot_nat hA.wrap (by omega) hk'] at e
    omega
  refine ⟨hk.walk H (by omega) hrsp (h5.trans hk.df.symm) h4.2 h3 hWm, fun i hi hr ↦ h3 _ fun h ↦ ?_, hown, h4.1, h1, proverState_fs (fun o' k' h6 h7 i hi ↦ h3 _ fun h ↦ ?_) hown hbl h2 hps⟩
  · have hs := (slot_cases H hA (F := F) (by omega) hi).1
    rcases h with h | h | h
    · exact hs.2.2 ⟨_, List.mem_cons_self, hst h⟩
    · obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists h
      have hj : j < 24 := hj
      rw [show slot m0 F o + BitVec.ofNat 64 j = slot m0 F (o + j) by unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at e
      have := hsl hi (by omega) e
      have := hr (o, o + 24) List.mem_cons_self
      simp only at this
      omega
    · exact slot_scratch H hA hk hn hi h
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have hq : InRange ps 288 (ps + BitVec.ofNat 64 (o' + i)) := inRange_lt' (by omega)
    rcases h with h | h | h
    · rw [inRange_iff (by unfold ProverAsm.Statement.Transcript.stateSize; omega), toNat_add_ofNat _ _ (by omega)] at h
      unfold ProverAsm.Statement.Transcript.stateSize at h
      omega
    · exact (s4 _ h).2.1 hq
    · exact H.stk_blocks (stk_ret H (hk.callee_ret H (by omega) hn (by unfold scratch scratchRet InRange at *; omega))) ⟨_, List.mem_cons_self, hq⟩

end

end ProverAsm.Whir.Rec.Kit
