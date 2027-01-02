module

public import ProverAsm.Whir.Rec.Commit.Root3
import all ProverAsm.Whir.Rec.Commit.Walks3
import ProverAsm.Heavy

/-!
# A level's next commitment: the out-of-domain point

`root_sample` (2829 to 2833): `sample_vec` draws the point, its `Vec` at `3136(%rsp)`, its buffer held.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap rcSize PsCallPre sampleVecSym SampleVecPre SampleVecPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts at directive 2829. -/
def gJ4 (a : RecArgs) (m0 : MachineData) (n : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 24 => a.ps
  | 33 => BitVec.ofNat 64 n
  | _ => 0

end

public section

theorem sampleVec_callee : sampleVecSym ∈ recCallees := callee_mem 2832 (by decide +kernel) (by decide +kernel)

/-- The proof's block put in its own place. -/
theorem withProof_self {pb : PsBufs} (h : pb.proof.2 < 2 ^ 63) : withProof pb (hdrOf pb.proof) = pb := by
  unfold withProof hdrOf
  simp only
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 : MachineState} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {pb : PsBufs}

/-- **From 2829 to 2833: `sample_vec`.** -/
theorem root_sample (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k)
    (hspec : ∀ σ sp pf os h, SpecOrAbort (Kraken.label! sampleVecSym) (SampleVecPre rt Sr σ sp pf os h) (SampleVecPost rt Sr σ sp pf os h)) (hSr : Sr + (recFrame + 8) ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 2829)) (hr : Reaches s0 st) (r15 : reg st.data .r15 = fr m0 3136)
    {n : Nat} (h0 : 0 < n) (h59 : n < 2 ^ 59) (w160 : FrWord m0 160 n st.data) (w7824 : FrWord m0 7824 a.ps.toNat st.data)
    (hps : ProverAsm.Statement.Whir.ProverStateAt st.data.dmem a.ps sp proof openings pb) (hbl : ∀ b ∈ pb.blocks, b ∈ own) (hnd : (pb.blocks.map (·.1)).Nodup)
    {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (ptr : BitVec 64) (cap : Nat), CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' ((ptr, 24 * cap) :: own) st'.data →
      FrSame m0 recFrame frN (frOf [(0, 0, 8)] ++ [(3136, 3160)]) st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + 2833) →
      FrWord m0 3136 cap st'.data → FrWord m0 3144 ptr.toNat st'.data → ProverAsm.Statement.VecEAt (fun _ ↦ True) st'.data.dmem (fr m0 3136) (sampledN sp n).1 →
      ProverAsm.Statement.Whir.ProverStateAt st'.data.dmem a.ps (sampledN sp n).2 proof openings pb → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  refine walk0 (g := gJ4 a m0 n) H hAr hS hp hk wJ4 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atJ4, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨3136, rfl, r15⟩)
  · intro w hw
    simp only [atJ4, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, rfl, by decide, word_nat w160⟩
    · exact ⟨rfl, rfl, by decide, w7824⟩
  obtain ⟨hM1, frw, rg, rp⟩ := leaf0 H hAr hS hk rfl rfl hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
  have hpc1 : st1.pc = Kraken.label! sampleVecSym ∧ retOf st1.data = Host.addrOf (k + 2833) := hl.2.2
  have hk1 := hM1.kept
  have g1 : reg st1.data .rdi = fr m0 3136 := rp .rdi rfl
  have g2 : reg st1.data .rsi = a.ps := rg .rsi rfl
  have g3 : reg st1.data .rdx = BitVec.ofNat 64 n := rg .rdx rfl
  have g3' : (reg st1.data .rdx).toNat = n := by rw [g3, nat64 (by omega)]
  have stkps : ∀ {o}, o < frN → ¬ InRange a.ps proverStateBytes (slot m0 recFrame o) := fun ho hx ↦ (slot_cases H hAr (F := recFrame) (by omega) ho).1.2.2 ⟨_, List.mem_cons_self, hx⟩
  have hps1 : ProverAsm.Statement.Whir.ProverStateAt st1.data.dmem a.ps sp proof openings pb := by
    refine Eqs.proverState (fun i hi ↦ ?_) hM1.same hbl hps
    have hA : Reads atJ4 recFrame 8 S m0 st.data.dmem (gJ4 a m0 n) [] := reads0 rfl rfl
    exact (ro_leaf H hAr hA hk (by decide) hS hl rfl (by omega) (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)).2.2 _ fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, inRange_lt' hi⟩
  have hc := psRc_pre hE hI htb hk1 hSr (o := 3136) (n := 24) (by decide) (by decide) hps1 hbl hnd
  have hpre : SampleVecPre rt Sr σ' sp proof openings (heapOf pb) st1.data := by
    obtain ⟨-, -, c3, c4, ⟨c5, c6⟩, c7, -⟩ := hc
    unfold SampleVecPre
    rw [g1, g2, g3']
    have hpm : ((ProverAsm.Statement.TranscriptTier.stackRegion st1.data Sr :: [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (fr m0 3136, 24)]) ++ (a.ps, ProverAsm.Statement.TranscriptTier.psSize) :: (heapOf pb).blocks).Perm
        (ProverAsm.Statement.TranscriptTier.stackRegion st1.data Sr :: (fr m0 3136, 24) :: (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) :: (a.ps, ProverAsm.Statement.TranscriptTier.psSize) :: (heapOf pb).blocks) :=
      (List.Perm.swap _ _ _).cons _
    refine ⟨c3, hk1.rule H (by decide) (by omega), c4, rcAt hE hI htb hk1, h59, ⟨fun r hr ↦ c5 r (hpm.mem_iff.mpr hr), (hpm.pairwise_iff fun {x y} h ↦ Or.symm h).mp c6⟩, fun q ⟨r, hr, hq⟩ ↦ c7 q ⟨r, ?_, hq⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h
    · exact .inr (.inr h)
    · exact .inl h
    · exact .inr (.inl h)
  refine call_step (hspec σ' sp proof openings (heapOf pb)) hpc1.1 hpre hr1 (fun st2 hpc2 hsp2 hq hr2 ↦ ?_) fun st2 hr2 ha ↦ stop st2 (rec_sub sampleVec_callee hr1 hpc1.1 hr2 ha)
  unfold SampleVecPost at hq
  rw [g1, g2, g3'] at hq
  obtain ⟨σ'', hR, hdf, hng, hst, hv, cap, ptr, wc, wp', hx⟩ := hq
  obtain ⟨-, hlive, hsrc⟩ := hx.resolve_left fun h ↦ by omega
  obtain ⟨f1, f2, f3, f4⟩ := slot_region H hAr hk1 (by decide) hSr (o := 3136) (k := 24) (by decide)
  have hla2 := hR.2.2.1
  have hpos := (hla2.2.2 (BitVec.ofNat 64 ptr, 24 * cap) (by rw [hlive]; exact List.mem_cons_self)).2.2.2.2.1
  have hnew : (BitVec.ofNat 64 ptr, 24 * cap) ∉ own := fun hb ↦ by
    have hq := inRange_self (a := BitVec.ofNat 64 ptr) hpos
    exact hk1.own_rt hb hq ((hsrc _ hq).imp id .inl)
  have hk2 : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines' ((BitVec.ofNat 64 ptr, 24 * cap) :: own) st2.data := by
    refine hk1.rtCall (old := []) (new := [(BitVec.ofNat 64 ptr, 24 * cap)]) H (by decide) hSr hR (rsp_back H hk1 hS hsp2) hdf (fun b ↦ by rw [hlive]; simp [or_comm]) (fun _ hb ↦ absurd hb List.not_mem_nil)
      (fun q hq ↦ hq.elim (fun h ↦ (f4 q h).2.2.2.2.1) fun h ↦ .inr (.inl h)) (fun q hq ho ↦ ?_) (fun _ h ↦ h.elim) (fun b hb ↦ .inr fun q hq ↦ ?_)
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (List.nodup_cons.mpr ⟨hnew, own_nodup hk1.own hk1.la⟩)
    · exfalso
      rcases hng q ho with h | h
      · rcases hq with hq | hq
        · exact (f4 q hq).2.2.1 h
        · exact (hk1.mine H (Nat.le_trans (by decide) hS) (.inr (.inl hq))).2.1 (.inl h)
      · rcases hq with hq | hq
        · have := mapped_in f2 hq
          rw [Option.isNone_iff_eq_none] at h
          rw [h] at this
          exact absurd this (by decide)
        · exact (hk1.mine H (Nat.le_trans (by decide) hS) (.inr (.inl hq))).2.1 (.inr (.inl h))
    · obtain rfl := List.mem_singleton.mp hb
      exact (hsrc q hq).imp_right .inl
  have hF2 : FrSame m0 recFrame frN [(3136, 3160)] st1.data.dmem st2.data.dmem := frSame_rt H hAr hk1 hSr hR fun o ho hw ↦ by
    rcases hw with hw | hw
    · obtain ⟨i, hi, he⟩ := slot_of hw
      have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho
      have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) (o := 3136 + i) (Nat.lt_trans (m := 3160) (by omega) (by decide))
      rw [he, e2] at e1
      have hr := H.rsp
      have h31 : 3160 < recFrame := by decide
      exact ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
    · exact absurd hw (stkps ho)
  have hO2 : OwnSame own st1.data.dmem st2.data.dmem := ownSame_rt H hk1 (by decide) hSr hR (fun _ h ↦ h) fun b hb q hq hw ↦ by
    rcases hw with hw | hw
    · exact (f4 q hw).2.2.2.1 ⟨b, hb, hq⟩
    · exact hk1.own_ps H hb hq hw
  have hps2 := (ofHeap hps1 hst hk2.la (.inl rfl)).1
  rw [withProof_self (caps_lt hps1).1] at hps2
  have hptr : ptr < 2 ^ 64 := wp'.2 ▸ wordOf_lt _ _
  refine cont st2 σ'' (BitVec.ofNat 64 ptr) cap hk2 (hM1.frame.trans hF2) (hM1.same.trans hO2) (hpc2.trans hpc1.2) wc ?_ hv hps2 hr2
  rw [nat64 hptr]
  have := wp'
  rwa [show fr m0 3136 + 8#64 = fr m0 3144 from (fr_off 3136 8).symm] at this

end

end

end ProverAsm.Whir.Rec.Commit
