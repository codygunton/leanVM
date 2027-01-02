module

public import ProverAsm.Whir.Rec.OpenFirst.PathToks
public import ProverX64V3Clmul.Whir.Open.GrowVecs.Spec
import ProverAsm.Whir.Open.Calls.Grow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
import ProverAsm.Heavy

/-!
# The openings of level 0: the list of the tokens grows

`path_grow`: the call of `RawVec<Vec<u8>>::grow_one` with the full list at 1168: the list is in a larger block, and the other blocks are as they were. Or an allocation was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (GrowOnePreFor)
open ProverAsm.Whir.Open (slot_lent block_lent spot_slot swap_stay own_live Spot)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Runtime (AllocAbort GrowFits)

set_option linter.unusedSectionVars false

public section

theorem nodup_put {α : Type} {a c : List α} {b b' : α} (h : (a ++ b :: c).Nodup) (hb : b' ∉ a ++ c) : (a ++ b' :: c).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at h hb ⊢
  grind

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {tp : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat} {ex : List (BitVec 64 × Nat)}
  {s0 st : MachineState} {R : MachineState → Prop}

local notation "Path'" => PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS

/-- **The full list grows.** -/
theorem path_grow (hg : GrowVecsSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    (h : Path' (recFrame + 8) ex σ' tp tc ts ks st.data) (hc : 8 * ks.length ≤ P.cS) (h0 : 0 < tc) (hlt : tc ≤ 2 ^ 40) (hpc : st.pc = Kraken.label! ProverX64V3Clmul.Runtime.VecVecU8GrowOne.entryLabel)
    (hdi : reg st.data .rdi = fr m0 1168) (hr : Reaches s0 st)
    (cont : ∀ st' σ2 tp' tc', st'.pc = retOf st.data → Path' recFrame ex σ2 tp' tc' ts ks st'.data → tc < tc' → tc' ≤ 2 * tc + 4 → FrSame m0 recFrame (recFrame + 8 + 8) [(1168, 1184)] st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: (ex ++ tokBs ts ++ (P.sp, P.cS) :: own1)) st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', Reaches st st' → AllocAbort st' → R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨m1, m2, m3, hnd⟩ := h.mem
  have hk := h.kept
  obtain ⟨own, hown⟩ : ∃ o, o = ex ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1) := ⟨_, rfl⟩
  rw [← hown] at hk m1 m2 hnd
  have hv2 := own_live hk m1
  let hd : VecHdr := ⟨BitVec.ofNat 64 tc, tp⟩
  have hc64 : hd.cap.toNat = tc := toNat_of (by omega)
  have hb : hd.block 24 = [(tp, 24 * tc)] := by
    unfold VecHdr.block
    rw [hc64, ite_eq_right fun e ↦ ?_]
    rw [e] at hc64
    have : 0 = tc := hc64
    omega
  have hold : ∀ b ∈ hd.block 24, b ∈ own := by rw [hb]; exact fun b hb ↦ List.mem_singleton.mp hb ▸ m1
  have hv : Spot S Sr ps own (hd.block 24) m0 st.data recFrame 8 [(1168, 1168 + 16)] (fr m0 1168) 16 := spot_slot H hAr hk (by omega) hSr hold (by decide)
  obtain ⟨hl1, hl2⟩ := slot_lent H hk (by omega) hSr (o := 1168) (k := 16) (by decide)
  have hL : Lent S Sr ps own m0 st.data ((fr m0 1168, 16) :: hd.block 24) := fun r hr ↦ (List.mem_cons.mp hr).elim (fun e ↦ hl1 r (e ▸ List.mem_singleton_self _)) fun hr ↦
    block_lent H hk (by omega) hSr (hold r hr) (o := 0) (k := r.2) (by omega) r (by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact List.mem_singleton_self _)
  have hpw : ((fr m0 1168, 16) :: hd.block 24).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    rw [hb]
    refine List.pairwise_cons.mpr ⟨fun b hb' ↦ ?_, List.pairwise_singleton _ _⟩
    exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (by rw [List.mem_singleton.mp hb']; exact hv2.2.2.2.2.1) (hl1 _ (List.mem_singleton_self _)).1 (by rw [List.mem_singleton.mp hb']; exact hv2.2.1) fun q hq ↦ hv.old b (hb ▸ hb') q hq
  have hreg := hL.regions H hk (by omega) (by omega) hSr (fun r hr h0 ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd h0 (by simp)
    · exact absurd h0 (by have := (own_live hk (hold r hr)).2.2.2.2.1; omega)) hpw
  obtain ⟨hrg, hpw'⟩ := hreg
  have hrv := hrg _ List.mem_cons_self
  have hstk : NoWrap (rspOf st.data - BitVec.ofNat 64 Sr) (Sr + 8) := by
    have h1 := H.rsp
    have h2 : (rspOf st.data).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [hk.rsp, H.sub (by omega)]
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega
  have w2 : WordAt st.data.dmem (fr m0 1176) 8 tp.toNat := h.ptr
  rw [show fr m0 1176 = fr m0 1168 + 8#64 from fr_off 1168 8] at w2
  have hP : GrowOnePreFor 24 rt Sr σ' hd st.data ∧ GrowFits 24 hd := by
    refine ⟨⟨hk.rule H (by decide) (by omega), hk.rtPre H (by omega) hSr, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hdi, hc64]; exact h.cap
    · rw [hdi]; exact w2
    · rw [hc64]; omega
    · exact fun b hb ↦ ⟨hk.own.live b (hold b hb), (own_live hk (hold b hb)).1, (own_live hk (hold b hb)).2.1⟩
    · rw [hdi]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, (List.pairwise_cons.mp hpw').2⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hrv.1.1
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hstk
          · exact (hrg r (List.mem_cons_of_mem _ hr)).1.1
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hrv.1.2
        · exact (List.pairwise_cons.mp hpw').1 r hr
      · exact (hrg r (List.mem_cons_of_mem _ hr)).1.2.symm
    · rw [hdi]
      rintro q ⟨r, hr, hq⟩
      rw [List.mem_singleton.mp hr] at hq
      exact (hl1.now H hk (by omega) ⟨_, List.mem_singleton_self _, hq⟩).1
    · rw [hdi]; exact hrv.2.2
    · unfold GrowFits; rw [hc64]; omega
  refine call_step (hg σ' hd) hpc hP hr (fun st' hpc' hsp hQ hr' ↦ ?_) stop
  obtain ⟨h', ⟨σ2, hR, hown2, hlive, hnb, hnl, hdf⟩, ⟨hw0, hw8⟩, hcp, -, -, hby⟩ := hQ
  rw [hdi] at hR hw0 hw8
  rw [hc64] at hcp hby
  have hst := swap_stay H hAr hk (by omega) hSr hold hR hv
  rw [hb] at hR hown2 hlive hnb hnl hst
  have hnew : (h'.ptr, 24 * h'.cap.toNat) ∉ ex ++ tokBs ts ++ (P.sp, P.cS) :: own1 := fun hx ↦ by
    rw [hown, ← List.append_assoc] at hnd
    have hx' : (h'.ptr, 24 * h'.cap.toNat) ∈ own := by
      rw [hown]
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      grind
    refine hnl ⟨hk.own.live _ hx', fun e ↦ ?_⟩
    rw [List.mem_singleton.mp e] at hx
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd hx
    grind
  have hsub : ∀ b ∈ ex ++ tokBs ts ++ (P.sp, P.cS) :: own1, b ∈ own ∧ b ∉ [(tp, 24 * tc)] := fun b hb ↦ by
    rw [hown, ← List.append_assoc] at hnd
    refine ⟨?_, fun e ↦ ?_⟩
    · rw [hown]
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      grind
    · rw [List.mem_singleton.mp e] at hb
      simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd hb
      grind
  have hk2 : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines (ex ++ (tokBs ts ++ (h'.ptr, 24 * h'.cap.toNat) :: (P.sp, P.cS) :: own1)) st'.data := by
    have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 recFrame := ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp
    refine hk.rtCall (old := [(tp, 24 * tc)]) (new := [(h'.ptr, 24 * h'.cap.toNat)]) H (by omega) hSr hR hsp' hdf hlive (fun b hb ↦ .inl (List.mem_singleton.mp hb ▸ m1)) (fun q hq ↦ ?_) (fun q hq ho ↦ ?_) (fun q hq ↦ hq)
      (fun b hb ↦ .inr (List.mem_singleton.mp hb ▸ hnb)) (fun b hb ↦ ?_) ?_
    · exact hq.elim (fun hq ↦ ((hl1 _ (List.mem_singleton_self _)).2 q hq).1) fun ⟨b, hb, hq⟩ ↦ .inr (.inr ⟨b, List.mem_singleton.mp hb ▸ m1, hq⟩)
    · rcases hq with hq | hq
      · rcases hown2 q ho with hx | hx | hx
        · exact absurd hx (hl1.now H hk (by omega) ⟨_, List.mem_singleton_self _, hq⟩).1
        · exact absurd hx (not_none_of_some (hk.stk_map H (hl2 q hq)))
        · exact hx
      · exact hq
    · by_cases e : b = (h'.ptr, 24 * h'.cap.toNat)
      · exact .inr (e ▸ List.mem_singleton_self _)
      · refine .inl (hsub b ?_)
        simp only [List.mem_append, List.mem_cons] at hb ⊢
        grind
    · rw [← List.append_assoc]
      rw [hown, ← List.append_assoc] at hnd
      exact nodup_put hnd hnew
  have hsame : OwnSame ((ps, proverStateBytes) :: (ex ++ tokBs ts ++ (P.sp, P.cS) :: own1)) st.data.dmem st'.data.dmem := fun b hb q hq ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hst.ps q hq
    · exact hst.own b (hsub b hb).1 (hsub b hb).2 q hq fun hx ↦ hk.own_stk H (hsub b hb).1 hq (hl2 q hx)
  have hf := hst.fr
  have hcap : h'.cap.toNat = max (2 * tc) 4 := by rw [hcp]
  have hle := h.le
  refine cont st' σ2 h'.ptr h'.cap.toNat hpc' ?_ (by omega) (by omega) hf hsame hst.saved hr'
  have w : ∀ {o v : Nat}, o ∈ 1184 :: pathO → FrWord m0 o v st.data → FrWord m0 o v st'.data := fun {o v} ho hw ↦ by
    have := List.all_eq_true.mp (show (1184 :: pathO).all (fun o ↦ clear [(1168, 1184)] o && Nat.ble (o + 8) 7832) = true by decide) _ ho
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.frWord hw this.1 this.2
  have msp : (P.sp, P.cS) ∈ (ps, proverStateBytes) :: (ex ++ tokBs ts ++ (P.sp, P.cS) :: own1) := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have hnums : Has ks.length (fun i ↦ ks.getD i 0) P.sp st'.data := h.nums.same fun i hi ↦ by
    have hi' : i < P.cS := Nat.lt_of_lt_of_le hi hc
    exact hsame (P.sp, P.cS) msp _ (inRange_lt hi')
  exact {
    kept := hk2
    frame := (h.frame.trans hf).mono (by decide)
    same := h.same.trans (hsame.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (by simp [hb]))
    words := fun p hp ↦ w (List.mem_cons_of_mem _ (PathN.mem hp)) (h.words p hp)
    toks := h.toks.keep (fun i hi ↦ bytes_moved hby (fun j hj ↦ hv2.1 j hj) i (by omega)) fun x hx q hq ↦ hsame x (List.mem_cons_of_mem _ (by simp [hx])) q hq
    cap := hw0
    ptr := by show WordAt _ (fr m0 1176) 8 _; rw [show fr m0 1176 = fr m0 1168 + 8#64 from fr_off 1168 8]; exact hw8
    len := w List.mem_cons_self h.len
    le := by omega
    nums := hnums
    r14 := (hst.saved .r14 rfl).trans h.r14 }

end

end

#guard_axioms path_grow

end ProverAsm.Whir.Rec.OpenFirst
