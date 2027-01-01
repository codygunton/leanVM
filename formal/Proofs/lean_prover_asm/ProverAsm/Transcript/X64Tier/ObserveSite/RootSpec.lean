module

public import ProverAsm.Contract.Whir.RootSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.PolySpec
public meta import ProverAsm.Transcript.X64Tier.ObserveSite.PolyCuts
import ProverAsm.Heavy

/-!
# The call of `add_root` in `whir::recursive_prover_with_prepared_basis` meets its contract

**`root_spec`**: from 2825, the call (2828) meets `add_root`'s precondition and returns (2829) as `RootPost`, or stops
in the allocator, given `add_root`'s contract.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Whir.GrindPoly ProverAsm.Contract.Whir.RootSite
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

sym_walk wT := run code [] [2829] 2825 (cP 2825 2829).S

theorem wT_ok : writesWithin wT.S0 limG = true ∧ wT.S0.reg .rdi = some (.var 19) ∧
    wT.S0.reg .rsi = some (.var 28) ∧ wT.S0.reg .rsp = some (.ptr 0 0) ∧
    ∀ q ∈ savedG, wT.S0.reg q.1 = some q.2 := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {root : Digest256} {ps : BitVec 64} {m : MachineData}

/-- **`add_root` at its call** (2825 to 2829). -/
theorem root_spec (hp : Placed code k) (hA : AddRootSpec rt Sa) (hSa : addRootStack Sa + 8 ≤ S)
    (hm0 : RootPre rt S σ sponge proof openings h root ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2829) ∧
      RootPost rt S σ sponge proof openings h root ps m st.data) ∨ AtStop st) ⟨m, Host.addrOf (k + 2825)⟩ := by
  have h1 := hm0.toSiteAt
  obtain ⟨hSN, n2, n3⟩ := h1.nums
  have hF : whirSite.frame = 7832 := rfl
  obtain ⟨⟨a1, a2, a4, a5⟩, ⟨b1, b3, b4⟩, d1, d2⟩ := h1.geo
  have hrcB : ∀ b ∈ h.blocks, Apart Statement.TranscriptTier.rcAddr rcSize b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp (List.pairwise_cons.mp h1.apart.2).2).1 b (List.mem_cons_of_mem _ hb)
  have hpsd := h1.psAt.2.2.2.2.2.2
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m 0 ps := ⟨_, rfl⟩
  obtain ⟨hwf, hmatch, h0, hb0, hv⟩ := cP_facts h1 (by omega) k 2825 2829 0 hge
  refine walk_then hp wT hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 2825)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wT_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwf l1).mono fun a ha => limG_slot (by omega) h0 ha
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ l2).trans (hv 19)
  have hrsi : reg st1.data .rsi = frameAt m 3136 := ((hm.regs _ _ l3).trans (hv 28)).trans hm0.slot
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show ((cP 2825 2829).envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the root's slot in the frame
  have hN := h1.slotN (o := 3136) (by omega)
  have hin : ∀ q, InRange (frameAt m 3136) 32 q → InRange (rspOf m) whirSite.frame q := fun q hq => by
    rw [inRange_iff (by rw [hN]; omega), hN] at hq
    rw [inRange_iff n2]
    omega
  have hXnw : NoWrap (frameAt m 3136) 32 := by unfold NoWrap; rw [hN]; omega
  have hW : NoWrap (rspOf m - BitVec.ofNat 64 S) S := by unfold NoWrap; rw [n3]; omega
  have hSF : ∀ {r : Region}, Apart (rspOf m - BitVec.ofNat 64 S) (S + whirSite.frame) r.1 r.2 →
      Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 ∧ Apart (frameAt m 3136) 32 r.1 r.2 := fun h => by
    unfold Apart at h ⊢
    rw [n3] at h ⊢
    rw [hN]
    omega
  have hSX : Apart (rspOf m - BitVec.ofNat 64 S) S (frameAt m 3136) 32 := by unfold Apart; rw [n3, hN]; omega
  have hsym : ∀ {r r' : Region}, Apart r.1 r.2 r'.1 r'.2 → Apart r'.1 r'.2 r.1 r.2 := fun h => by
    unfold Apart at h ⊢; omega
  have hdisj : Statement.TranscriptTier.Disjoint ((rspOf m - BitVec.ofNat 64 S, S) ::
      [(Statement.TranscriptTier.rcAddr, rcSize), (frameAt m 3136, digestSize)] ++ (ps, psSize) :: h.blocks) := by
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨⟨hW, a2, hXnw, a4, a5⟩, ⟨(hSF (r := (_, _)) b1).1, hSX, (hSF (r := (_, _)) b3).1, fun b hb => (hSF
        (b4 b hb)).1⟩,
      ⟨hsym (r := (_, _)) (r' := (_, _)) (hSF (r := (_, _)) b1).2, d1, hrcB⟩,
      ⟨(hSF (r := (_, _)) b3).2, fun b hb => (hSF (b4 b hb)).2⟩, d2, (List.pairwise_cons.mp hpsd.2).2⟩
  have hown : NotOwned σ [(ps, psSize), (Statement.TranscriptTier.rcAddr, rcSize), (frameAt m 3136, digestSize)] := by
    rintro q ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1.own q ⟨(ps, psSize), by simp, hq⟩
    · exact hm0.rcOwn q ⟨_, List.mem_singleton_self _, hq⟩
    · exact h1.own q ⟨(rspOf m, whirSite.frame), by simp, hin q hq⟩
  have hcall := ps_call_pre (n := addRootStack Sa) h1.rtPre h1.align hSa h1.psAt hdisj hown h1.gotPs
    (hm.df.trans h1.df) hrsp hk1 hs1
  have hslot : ∀ {r : Region}, NoWrap r.1 r.2 → Apart (rspOf m - BitVec.ofNat 64 S) S r.1 r.2 → ∀ q,
      InRange r.1 r.2 q → ¬ InRange (Fragment.fragBase m) 8 q := fun hr ha q hq hc => by
    have := slot_num (by omega) hc
    exact apart_not ha hW hr ((scratch_num hSN).mpr (by omega)) hq
  have hrc1 : RcAt st1.data.dmem := BytesAt.keep h1.rc hs1 fun i hi =>
    hslot a2 (hSF (r := (_, _)) b1).1 _ (inRange_add _ (by rwa [Init.length_rc] at hi))
  have hx1 : BytesAt st1.data.dmem (frameAt m 3136) (digestBytes root) := BytesAt.keep hm0.root hs1 fun i hi =>
    hslot (r := (frameAt m 3136, 32)) hXnw hSX _
      (inRange_add _ (show i < 32 by rwa [NativeProver.Transcript.length_digestBytes] at hi))
  refine call_leafS hpc1 (hA σ sponge proof openings h root) ⟨by rw [hrdi, hrsi]; exact hcall, hrc1, h1.ground,
    by rw [hrsi]; exact hx1⟩ (fun st2 hpc2 hsp2 hq => .done _ (.inl ⟨hpc2, ?_⟩)) fun st2 hs => .done _ (.inr hs)
  unfold AddRootPost at hq
  rw [hrdi] at hq
  obtain ⟨σ', pv, ht, hps, hno, hdf, hregs⟩ := trStep_of_grown hSN hSa hrsp hk1 hs1 hq
  have hrsp2 : rspOf st2.data = rspOf m := by
    rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  have hgr : (rootObserved sponge root).ground = none :=
    (AddRoot.observed_ground _ _).trans ((AddRoot.observed_ground _ _).trans h1.ground)
  refine ⟨σ', pv, siteAt_step h1 hm0.rcOwn whir_ok.psSlot ht hps hno hdf hrsp2 hgr,
    TrStep.kept_all h1.rtPre.2.2.1 (fun b hb => blocks_live h1.psAt b (proof_block hb)) ht, hrsp2, fun r hr => ?_⟩
  refine (hregs r (whir_ok.keep r hr)).trans ?_
  obtain ⟨v, hrv⟩ : ∃ v, (r, v) ∈ savedG := by
    have : ∀ r ∈ whirSite.keep, ∃ q ∈ savedG, q.1 = r := by simp [savedG, whirSite]
    obtain ⟨q, hq, rfl⟩ := this r hr
    exact ⟨q.2, hq⟩
  exact (hm.regs _ _ (l5 _ hrv)).trans (saved_ghost hv _ hrv)

#guard_axioms root_spec

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir
