module

public import ProverAsm.Whir.Rec.Commit.ValueAll
public import ProverAsm.Whir.Rec.Commit.Root4
public import ProverAsm.Whir.Rec.Commit.Root5
import ProverAsm.Whir.Open.Free
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Model.Whir.Induce.LanesEquiv

/-!
# A level's next commitment: what it sends (directives 2818 to 3209, x86-64)

`send_all`: the root of the new tree is added to the transcript, the point is sampled, its equality table is made, and the out-of-domain value is computed and sent. The process ends before only at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap rcSize PsCallPre observeSym ObserveSpec ObservePre ObservePost observeStack)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel SendPre SendPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open ProverAsm.Whir.Open (itAt)
open ProverAsm.Whir.X64.RecDrain (OptEAt tabA)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Statement.TranscriptTier (addRootSym addRootStack AddRootPre AddRootPost rootObserved sampleVecSym SampleVecPre SampleVecPost)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the stretch writes. -/
def frsS : List (Nat × Nat) := frOf limJ3 ++ (frOf [(0, 0, 8)] ++ [(3136, 3160)]) ++ (frOf [(0, 0, 8)] ++ [(2104, 2128)]) ++ frOf [(0, 0, 8)] ++ frsV

end

public section

section
variable [Host] {rt : Runtime} {S Sd Sr Sc Se : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kt : Nat} {s0 st : MachineState} {s : LevelState} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem vecHeld_sub {own' : List (BitVec 64 × Nat)} {d : DataMem} {v : BitVec 64} {xs : List E} (h : VecHeld own d v xs) (hs : ∀ b ∈ own, b ∈ own') : VecHeld own' d v xs :=
  let ⟨q, h1, h2⟩ := h
  ⟨q, h1, h2.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, hs b hb, h⟩⟩

/-- The blocks of the `ProverState` beside the proof's are not the proof's. -/
theorem rest_ne (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) :
    ∀ b ∈ pb.blocks.drop ((hdrOf pb.proof).block 1).length, b ∈ without own ((hdrOf pb.proof).block 1) := by
  intro b hb
  refine mem_without.mpr ⟨hbl b (List.mem_of_mem_drop hb), fun hx ↦ ?_⟩
  by_cases h0 : 0 < pb.proof.2
  · have e : pb.blocks = pb.proof :: ((pb.openings.1, 24 * pb.openings.2) :: pb.each).filter fun r ↦ 0 < r.2 := by
      unfold PsBufs.blocks
      rw [List.filter_cons_of_pos (by simpa using h0)]
    have hlt := (ProverAsm.Whir.Open.own_live hk (hbl pb.proof (by rw [e]; exact List.mem_cons_self))).2.1
    have hx' : b.1 = pb.proof.1 := by
      unfold VecHdr.block hdrOf at hx
      split at hx
      · exact absurd hx List.not_mem_nil
      · rw [List.mem_singleton.mp hx]
    have hl : ((hdrOf pb.proof).block 1).length = 1 := by
      unfold VecHdr.block at hx ⊢
      split at hx
      · exact absurd hx List.not_mem_nil
      · rename_i h; rw [ite_eq_right h]; rfl
    rw [hl, e, List.drop_succ_cons, List.drop_zero] at hb
    rw [e, List.map_cons] at hnd
    exact (List.nodup_cons.mp hnd).1 (hx' ▸ List.mem_map_of_mem hb)
  · unfold VecHdr.block hdrOf at hx
    rw [show pb.proof.2 = 0 by omega] at hx
    exact absurd hx (by simp)

/-- **The blocks of the grown `ProverState`** are held and have different addresses. -/
theorem grown_blocks (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m) {own0 : List (BitVec 64 × Nat)} {v : VecHdr} (hown : own = own0 ++ v.block 1) {rest : List (BitVec 64 × Nat)} (hr : ∀ b ∈ rest, b ∈ own0)
    (hnr : rest.Nodup) (he : (withProof pb v).blocks = v.block 1 ++ rest) : (∀ b ∈ (withProof pb v).blocks, b ∈ own) ∧ ((withProof pb v).blocks.map (·.1)).Nodup := by
  have hn := ProverAsm.Whir.Open.own_nodup hk
  rw [hown] at hn
  obtain ⟨-, n2, n3⟩ := List.nodup_append.mp hn
  have h1 : ∀ b ∈ (withProof pb v).blocks, b ∈ own := fun b hb ↦ by
    rw [he] at hb
    rw [hown]
    exact (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_right _ h) fun h ↦ List.mem_append_left _ (hr b h)
  refine ⟨h1, map_nodup hk.own hk.la h1 ?_⟩
  rw [he]
  exact List.nodup_append.mpr ⟨n2, hnr, fun x hx y hy e ↦ n3 y (hr y hy) x hx e.symm⟩

/-- **What a level sends of its next commitment** (directives 2818 to 3209): the root, and the out-of-domain value at the sampled point `z`. -/
theorem send_all (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0) (hhole : HoleOff rt) (hp : Placed recCode k)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hobs : ObserveSpec)
    (hsend : ∀ σ sp proof openings h bs, SpecOrAbort (Kraken.label! sendLabel) (SendPre rt Sr σ sp proof openings h bs) (SendPost rt Sr σ sp proof openings h bs))
    (hadd : ∀ σ sp proof openings h root, SpecOrAbort (Kraken.label! addRootSym) (AddRootPre rt Sr σ sp proof openings h root) (AddRootPost rt Sr σ sp proof openings h root))
    (hsamp : ∀ σ sp pf os h, SpecOrAbort (Kraken.label! sampleVecSym) (SampleVecPre rt Sr σ sp pf os h) (SampleVecPost rt Sr σ sp pf os h))
    (heq : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSc : 160 ≤ Sc) (hSe : Se + (recFrame + 8) ≤ S)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor s.mu Sc ≤ Se)
    (hSo : observeStack + (recFrame + 8) ≤ S) (hSa : addRootStack Sr + (recFrame + 8) ≤ S) (hbud : rt.budget + 112 ≤ Sd) (hSr : Sr + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own st.data) (r15 : reg st.data .r15 = fr m0 3136)
    {nodes : BitVec 64} {cap : Nat} {hs : List Digest256} (hv : VecAt st.data.dmem (fr m0 2808) nodes hs.length) (hdg : DigestsAt st.data.dmem nodes hs) (h0 : hs ≠ []) (hb : (nodes, cap) ∈ own) (hc : 32 * hs.length ≤ cap)
    (hmu : 0 < s.mu) (hmu' : s.mu < 56) (hsz : s.p.size = 2 ^ s.mu) (w160 : FrWord m0 160 s.mu st.data) (w512 : FrWord m0 512 s.p.size st.data) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (w7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hP : VecHeld (without own ((hdrOf pb.proof).block 1)) st.data.dmem (fr m0 496) s.p.toList)
    (hps : ProverAsm.Statement.Whir.ProverStateAt st.data.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup) (hg : sp.ground = none)
    (hpc : st.pc = Host.addrOf (k + 2818)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (l'' : Nat → BitVec 64 × Nat) (v : VecHdr) (buf : BitVec 64), let z := (sampledN (rootObserved sp (hs.getLast h0)) s.mu).1
      CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ'' l'' (((buf, 24 * 2 ^ s.mu) :: without own ((hdrOf pb.proof).block 1)) ++ v.block 1) st'.data →
      FrSame m0 recFrame frN frsS st.data.dmem st'.data.dmem → OwnSame (without own ((hdrOf pb.proof).block 1)) st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 3209) →
      VecHeld (((buf, 24 * 2 ^ s.mu) :: without own ((hdrOf pb.proof).block 1)) ++ v.block 1) st'.data.dmem (fr m0 2104) (eqTable z).toList →
      reg st'.data .rdi = a.ps → reg st'.data .r14 = BitVec.ofNat 64 (eWord (oodSent s z) 0) → reg st'.data .r13 = BitVec.ofNat 64 (eWord (oodSent s z) 2) → FrWord m0 1944 (eWord (oodSent s z) 1) st'.data →
      reg st'.data .r15 = fr m0 3136 → reg st'.data .r12 = 1 → reg st'.data .rbx = fr m0 336 → (withProof pb v).blocks = v.block 1 ++ pb.blocks.drop ((hdrOf pb.proof).block 1).length →
      ProverAsm.Statement.Whir.ProverStateAt st'.data.dmem a.ps (observed (sampledN (rootObserved sp (hs.getLast h0)) s.mu).2 (oodSent s z)) (proof ++ KeccakHash.digestBytes (hs.getLast h0) ++ (oodSent s z).toBytes) openings
        (withProof pb v) → Reaches s0 st' → R st') :
    Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hpw : 2 ^ s.mu < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) hmu'
  have hrest := rest_ne hk hbl hnd
  refine root_add hE hI htb hp hadd hSa hk hpc hr r15 hv hdg h0 hb hc w7824 hps hbl hnd hg stop fun s1 σ1 v1 hk1 hf1 ho1 pc1 r15 hb1 hps1 hr1 ↦ ?_
  have hnr : (pb.blocks.drop ((hdrOf pb.proof).block 1).length).Nodup := (List.Nodup.of_map _ hnd).sublist (List.drop_sublist _ _)
  obtain ⟨hbl1, hnd1⟩ := grown_blocks (pb := pb) hk1 rfl hrest hnr hb1
  generalize hw0 : without own ((hdrOf pb.proof).block 1) = own0 at *
  have n1 := ProverAsm.Whir.Open.own_nodup hk1
  refine root_sample hE hI htb hp hsamp (by omega) hk1 pc1 hr1 r15 hmu (by omega) (hf1.frWord w160 (by decide +kernel) (by decide)) (hf1.frWord w7824 (by decide +kernel) (by decide)) hps1 hbl1 hnd1 stop
    fun s2 σ2 zp zc hk2 hf2 ho2 pc2 z1 z2 hz hps2 hr2 ↦ ?_
  have hzl : (sampledN (rootObserved sp (hs.getLast h0)) s.mu).1.length = s.mu := ProverAsm.Transcript.X64Tier.length_sampledN _ _
  have n2 := ProverAsm.Whir.Open.own_nodup hk2
  refine root_eq hE hI htb hp heq hSe hSc hk2 pc2 hr2 List.mem_cons_self z1 z2 hz (by omega) (by omega) (by rw [hzl]; exact hstk) stop fun s3 σ3 l3 buf hk3 hf3 ho3 pc3 rbx hq hr3 ↦ ?_
  rw [hzl] at hk3 hq
  have n3 := ProverAsm.Whir.Open.own_nodup hk3
  have hzb : (zp, 24 * zc) ∉ own0 ++ v1.block 1 := (List.nodup_cons.mp n2).1
  have hbuf := (List.nodup_cons.mp n3).1
  have ne3 : ∀ b ∈ (buf, 24 * 2 ^ s.mu) :: (own0 ++ v1.block 1), b ∈ (buf, 24 * 2 ^ s.mu) :: (zp, 24 * zc) :: (own0 ++ v1.block 1) ∧ b ≠ (zp, 24 * zc) := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨List.mem_cons_self, fun he ↦ hbuf (he ▸ List.mem_cons_self)⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), fun he ↦ hzb (he ▸ hb)⟩
  refine root_free hE hI htb hp hfree (by omega) hk3 pc3 hr3 (List.mem_cons_of_mem _ List.mem_cons_self) (hf3.frWord z1 (by decide +kernel) (by decide)) rbx ne3
    (List.nodup_cons.mpr ⟨fun hx ↦ hbuf (List.mem_cons_of_mem _ hx), n1⟩) fun s4 σ4 hk4 hf4 ho4 pc4 hr4 ↦ ?_
  -- what the four steps keep
  have hf : FrSame m0 recFrame frN (frOf limJ3 ++ (frOf [(0, 0, 8)] ++ [(3136, 3160)]) ++ (frOf [(0, 0, 8)] ++ [(2104, 2128)]) ++ frOf [(0, 0, 8)]) st.data.dmem s4.data.dmem := ((hf1.trans hf2).trans hf3).trans hf4
  have o12 : OwnSame (own0 ++ v1.block 1) s1.data.dmem s4.data.dmem := (ho2.trans fun b hb ↦ ho3 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).trans fun b hb ↦ ho4 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have o0 : OwnSame own0 st.data.dmem s4.data.dmem := ho1.trans fun b hb ↦ o12 b (List.mem_append_left _ hb)
  have hps4 : ProverAsm.Statement.Whir.ProverStateAt s4.data.dmem a.ps (sampledN (rootObserved sp (hs.getLast h0)) s.mu).2 (proof ++ KeccakHash.digestBytes (hs.getLast h0)) openings (withProof pb v1) := by
    refine Eqs.proverState (fun i hi ↦ ?_) (OwnSame.trans (fun b hb ↦ ho3 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) fun b hb ↦ ho4 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hbl1 hps2
    exact (ho4 _ List.mem_cons_self _ (inRange_lt' hi)).trans (ho3 _ List.mem_cons_self _ (inRange_lt' hi))
  have hP4 : VecHeld ((buf, 24 * 2 ^ s.mu) :: (own0 ++ v1.block 1)) s4.data.dmem (fr m0 496) s.p.toList :=
    vecHeld_sub (VecHeld.keep hP (fun i hi ↦ hf.byte (o := 496) (n := 24) (by decide +kernel) (by decide) hi) o0) fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  have hQ3 : VecHeld [(buf, 24 * 2 ^ s.mu)] s4.data.dmem (fr m0 2104) (eqTable (sampledN (rootObserved sp (hs.getLast h0)) s.mu).1).toList :=
    VecHeld.keep hq (fun i hi ↦ hf4.byte (o := 2104) (n := 24) (by decide) (by decide) hi) fun b hb ↦ ho4 b (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hsub : ∀ b ∈ [(buf, 24 * 2 ^ s.mu)], b ∈ (buf, 24 * 2 ^ s.mu) :: (own0 ++ v1.block 1) := fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self
  refine value_all hE hI htb h16 hhole hp hpt hplt htls hd hmem hfree hobs hsend hSo hbud hSr hS hk4 (z := (sampledN (rootObserved sp (hs.getLast h0)) s.mu).1) (by rw [hsz, ProverAsm.Model.Whir.Induce.size_eqTable, hzl]) (by rw [hsz]; exact Nat.two_pow_pos _)
    (by rw [hsz]; exact hpw) (hf.frWord w512 (by decide +kernel) (by decide)) (hf.frWord w8 (by decide +kernel) (by decide)) (hf.frWord w7824 (by decide +kernel) (by decide)) hP4 (vecHeld_sub hQ3 hsub) hps4 (fun b hb ↦ List.mem_cons_of_mem _ (hbl1 b hb)) hnd1
    (ProverAsm.Transcript.X64Tier.sampledN_ground (.inr hmu)) pc4 hr4 stop fun s5 σ5 l5 v2 hk5 hf5 ho5 pc5 c1 c2 c3 c4 c5 c6 c7 c8 c9 hr5 ↦ ?_
  have hpb : (hdrOf (withProof pb v1).proof).block 1 = v1.block 1 := by
    unfold withProof hdrOf
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hpb] at hk5 ho5 c8
  have hwo : without ((buf, 24 * 2 ^ s.mu) :: (own0 ++ v1.block 1)) (v1.block 1) = (buf, 24 * 2 ^ s.mu) :: own0 := by
    obtain ⟨-, -, nn⟩ := List.nodup_append.mp n1
    have h1 : (buf, 24 * 2 ^ s.mu) ∉ v1.block 1 := fun hx ↦ hbuf (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    unfold without
    rw [List.filter_cons_of_pos (by simpa using h1), List.filter_append, List.filter_eq_self.mpr (fun b hb ↦ by simpa using fun hx ↦ nn b hb b hx rfl), List.filter_eq_nil_iff.mpr (fun b hb ↦ by simpa using hb), List.append_nil]
  rw [hwo] at hk5 ho5
  rw [hb1, List.drop_left] at c8
  exact cont s5 σ5 l5 v2 buf hk5 (hf.trans hf5) (o0.trans fun b hb ↦ ho5 b (List.mem_cons_of_mem _ hb)) pc5
    (vecHeld_sub (VecHeld.keep hQ3 (fun i hi ↦ hf5.byte (o := 2104) (n := 24) (by decide +kernel) (by decide) hi) fun b hb ↦ ho5 b (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self)) fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact List.mem_append_left _ List.mem_cons_self)
    c1 c2 c3 c4 c5 c6 c7 c8 c9 hr5

end

#guard_axioms send_all

end

end ProverAsm.Whir.Rec.Commit
