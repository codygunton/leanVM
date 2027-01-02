module

public import ProverAsm.Whir.Rec.Kit.GrindBack
public import ProverAsm.Whir.Rec.Kit.Slot
public import ProverAsm.Whir.Rec.Kit.Stage
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
import ProverAsm.Transcript.X64Tier.AddScalar
import ProverAsm.Runtime.X64.ReserveFs
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Heavy

/-!
# The state after a call that sends scalars or a root

`grown_back`: the cut after a call whose post is `ProofGrown` (`add_scalar`, `add_scalars`, `add_root`): the proof's block is its old one or a new one, the other held blocks stay, and the frame is the same.
`scalar_pre`: a call of `add_scalar` with the scalar in the frame meets its precondition.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Statement.TranscriptTier (AddScalarPost addScalarSym ProofGrown VecHdr PsHeap AddScalarPre addScalarStack rcSize)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option linter.unusedSectionVars false

@[expose] public section

/-- **`add_scalar`**, its one end besides the return a refused allocation, for a proof shorter than `2 ^ 61` bytes. -/
def AddScalarAbortSpec [Host] (rt : Runtime) (Sr : Nat) : Prop :=
  ∀ σ sp proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym) (AddScalarPre rt Sr σ sp proof openings h x) (AddScalarPost rt Sr σ sp proof openings h x)

end

public section

/-- **`add_scalar` meets `AddScalarAbortSpec`**, from `duplex` and from the placed code of `do_reserve_and_handle` and `finish_grow` with the allocator. -/
theorem add_scalar_abort [Host] {ks kr kf : Nat} (hs : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code ks) (hr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} {S Sr : Nat} (hdup : ProverAsm.Statement.TranscriptTier.DuplexSpec) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) : AddScalarAbortSpec rt S := fun σ sp proof openings h x hl m hm ↦
  (ProverAsm.Transcript.X64Tier.AddScalar.add_scalar_allocIf hs hdup (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hr hg hmal hre hS True) σ sp proof openings h x (fun _ ↦ hl) m hm).mono
    fun _ h ↦ h.imp_right fun h ↦ .of_stop (h.2 trivial)

theorem callee_scalar : addScalarSym ∈ recCallees := callee_of_site 2323 (by decide +kernel) (by decide +kernel)

/-- Nothing waits after an `observe` where nothing waited. -/
theorem scalar_ground (ps : ProverState) (x : E) : (ps.addScalar keccakF1600 x).fs.ground = ps.fs.ground := by
  rw [ProverAsm.Model.Transcript.addScalar_fs]
  simp only [ProverAsm.Model.Transcript.FsState.observe, ProverAsm.Model.Transcript.FsState.absorb]
  split
  · simp only [ProverAsm.Model.Transcript.FsState.duplex]
  · rfl

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f' F : Nat} {sp sp' : Sponge} {proof proof' : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

/-- **The cut after a call that adds to the proof.** -/
theorem grown_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8) (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines own m)
    (hS : 48 ≤ F) (hn : Sr + (F + 8) ≤ S) (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hne : proof' ≠ [])
    (hrdi : reg m .rdi = ps) (hpost : ProofGrown rt Sr σ' (reg m .rdi) (heapOf pb) (fun _ ↦ False) sp' proof' openings m m') (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    ∃ σ'' v, CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' ∧ FrSame m0 F (F + 8 + 8) [] m.dmem m'.dmem ∧
      OwnSame (without own ((hdrOf pb.proof).block 1)) m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length ∧
      ProverAsm.Statement.Whir.ProverStateAt m'.dmem ps sp' proof' openings (withProof pb v) := by
  obtain ⟨rest, hsp1, hsp2⟩ := blocks_split hps
  obtain ⟨σ'', v, hR, hst, hsw, hmv, hno, -, hdf⟩ := hpost
  rw [hrdi] at hR hst hno
  have hR : RtPostRel rt Sr σ' σ'' (fun p ↦ InRange ps proverStateBytes p ∨ InRegions ((hdrOf pb.proof).block 1) p ∨ False) (InRegions ((hdrOf pb.proof).block 1)) m m' := hR
  have hlk := hk.la
  have hold : ∀ b ∈ (hdrOf pb.proof).block 1, b ∈ own := fun b hb ↦ hbl b (hsp1 ▸ List.mem_append_left _ hb)
  have hnew : ∀ b ∈ v.block 1, b ∈ (hdrOf pb.proof).block 1 ∨ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((hdrOf pb.proof).block 1) q := fun b hb ↦ by
    rcases hmv with e | hh
    · exact .inl (e ▸ hb)
    · refine .inr fun q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact ((hh b hb).2.2 i hi).1
  have hpos : ∀ b ∈ own, InRange b.1 b.2 b.1 := fun b hb ↦ inRange_self (hlk.2.2 b (hk.own.live b hb)).2.2.2.2.1
  have hdis : ∀ b ∈ without own ((hdrOf pb.proof).block 1), b ∉ v.block 1 := fun b hb hv ↦ by
    obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hnew b hv with h | h
    · exact h2 h
    · rcases h b.1 (hpos b h1) with h | h | ⟨r, hr, h⟩
      · exact hk.own_rt h1 (hpos b h1) (.inl h)
      · exact hk.own_rt h1 (hpos b h1) (.inr (.inl h))
      · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) (hpos b h1) h ▸ hr)
  have hvn : (v.block 1).Nodup := by unfold VecHdr.block; split <;> simp
  have hown : (without own ((hdrOf pb.proof).block 1) ++ v.block 1).Nodup :=
    List.nodup_append.mpr ⟨(own_nodup hk.own hlk).filter _, hvn, fun b hb b' hb' e ↦ hdis b hb (e ▸ hb')⟩
  have hk' : CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines (without own ((hdrOf pb.proof).block 1) ++ v.block 1) m' :=
    hk.rtCall H (by omega) hn hR hrsp hdf hsw (fun b hb ↦ .inl (hold b hb))
      (fun q hq ↦ hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun ⟨r, hr, h⟩ ↦ .inr (.inr ⟨r, hold r hr, h⟩)) False.elim)
      (fun q hq ho ↦ hq.elim (fun h ↦ absurd ho (hno q ⟨_, List.mem_singleton_self _, h⟩)) fun h ↦ h.elim id False.elim) (fun _ hq ↦ hq)
      (fun b hb ↦ (hnew b hb).imp_left (hold b)) (fun b hb ↦ (List.mem_append.mp hb).imp mem_without.mp id) hown
  refine ⟨σ'', v, hk', frSame_rt H hA hk hn hR fun o ho hw ↦ ?_, ownSame_rt H hk (by omega) hn hR (fun b hb ↦ (mem_without.mp hb).1) fun b hb q hq hw ↦ ?_, hR.1.1, ?_, (ofHeap hps hst hk'.la (.inr hne)).1⟩
  · exfalso
    have hst := (slot_cases H hA (F := F) (by omega) ho).1
    rcases hw with hw | ⟨r, hr, hw⟩ | hw
    · exact hst.2.2 ⟨_, List.mem_cons_self, hw⟩
    · exact (hk.own_src (hold r hr) hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩
    · exact hw
  · obtain ⟨h1, h2⟩ := mem_without.mp hb
    rcases hw with hw | ⟨r, hr, hw⟩ | hw
    · exact hk.own_ps H h1 hq hw
    · exact h2 (live_eq hlk (hk.own.live b h1) (hk.own.live r (hold r hr)) hq hw ▸ hr)
    · exact hw
  · rw [show pb.blocks.drop ((hdrOf pb.proof).block 1).length = rest by rw [hsp1, List.drop_left]]
    exact (ofHeap hps hst hk'.la (.inr hne)).2.trans (hsp2 _)

variable {a : RecArgs} {W : Array E}

/-- **A call of `add_scalar` at a cut meets its precondition**, the scalar at the code offset `o`. -/
theorem scalar_pre (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : addScalarStack Sr + (F + 8) ≤ S) {o : Nat} (ho : o + 24 + 48 ≤ F)
    (hps : ProverAsm.Statement.Whir.ProverStateAt m.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none) (hrdi : reg m .rdi = a.ps)
    (hrsi : reg m .rsi = slot m0 F o) {x : E} (hx : BytesAt m.dmem (slot m0 F o) x.toBytes) : AddScalarPre rt Sr σ' sp proof openings (heapOf pb) x m := by
  have H := home_of hE hI htb
  have R := ro_of hE hI
  have hr := R.off _ rc_region
  obtain ⟨s1, s2, s3, s4⟩ := slot_region H (args_of hE hI) hk hF hn ho
  have hH := heap_of H hk hps hbl hnd
  obtain ⟨c1, c2, c3⟩ := caps_lt hps
  have hB := blocks_heapOf c1 c2 c3
  unfold AddScalarPre
  dsimp only
  rw [hrdi, hrsi]
  refine ⟨psCallPre (extra := [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (slot m0 F o, 24)]) H hk (by omega) hn h16 hH (fun b hb ↦ hbl b (hB ▸ hb)) ?_ (fun r hr' ↦ ?_) fun r hr' q hq ↦ ?_, rcAt hE hI htb hk, hg, hx⟩
  · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact Fragment.apart_of_disjoint (show 0 < rcSize by decide) (show 0 < 24 by decide) hr.1.1 s1 fun q h1 h2 ↦ (R.now H hk ⟨_, rc_region, h1⟩).2.2.2.2.2 (s4 q h2).2.2.2.2.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨show 0 < rcSize by decide, hr.1.1⟩
    · exact ⟨show 0 < 24 by decide, s1⟩
  · have sub : ∀ q, InRegions (heapOf pb).blocks q → InRegions own q := fun q ⟨b, hb, h⟩ ↦ ⟨b, hbl b (hB ▸ hb), h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := ro_region H R hk (by omega) hn ⟨_, rc_region, hq⟩
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := s4 q hq
      exact ⟨h1, h2, h3, fun h ↦ h4 (sub q h)⟩

end

end ProverAsm.Whir.Rec.Kit
