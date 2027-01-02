module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunCalls2

/-!
# `open` calls `realloc` (x86-64)

`ORun.realloc`, `AtCall.realloc`: a block of the run is replaced by a new one that begins with its bytes, or the piece ends at a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.Cut (allocOf stageOf RefusedExit)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (Disp Area stackFor)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {i S : Nat}

/-- **A call of `realloc`** on the block `b` of the run, to `n` bytes. -/
theorem ORun.realloc {R : MachineState → Prop} (hre : ReallocSpec c.rt S) (hS : Fits c S) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! "realloc") {b : Region} (hdi : reg st.data .rdi = b.1) (hb : b ∈ bl) {bl' : List Region} (hsub : bl'.Sublist bl) (hnb : b ∉ bl') {n : Nat} (hn : (reg st.data .rsi).toNat = n) (hpos : 0 < n)
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRange b.1 b.2) fun _ ↦ False) [(0, 16)] st.data σ' st'.data →
      (reg st'.data .rax = 0 ∧ ORun c lines bl sp' pf' pv σ' st'.data) ∨ (reg st'.data .rax ≠ 0 ∧ ORun c lines ((reg st'.data .rax, n) :: bl') sp' pf' pv σ' st'.data ∧
        MallocAligned n (reg st'.data .rax) ∧ BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 n))) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hS
  have hfr := he.frameOk.1
  obtain ⟨hl, hp0, -⟩ := h.blocks b hb
  obtain ⟨hm, hw, -⟩ := h.frame.2.2.1.2.2 b hl
  refine Eventually.bind (Spec.apply (hre σc b.2) hpc ⟨hpre, by rw [hdi]; exact hl, by rw [hdi]; exact hm, by rw [hdi]; exact hw,
    fun i hi hs ↦ (h.block_off he hb (by rw [hdi]; exact inRange_of_lt _ hi)).1 (he.stk_ret (scratchRet_stk hfr hr hSi' hs)), by rw [hn]; exact hpos, hcr⟩) fun st' ⟨h1, h2, ⟨σ', ha, hh⟩, h4⟩ ↦ ?_
  rcases ha with ⟨hax, hpost, hlv⟩ | ⟨hne, hpost, hH, hal, hby, hlv⟩
  · obtain ⟨a1, a2, -⟩ := h.alloc he hr hdf hS (Skip.Frame.of_post hpost hh) h2 h4 (List.mem_singleton_self _) fun q hq ↦ .inl hq
    exact cont st' σ' h1 (Skip.saved_own hpost).1 (a1.sub fun q hq ↦ hq.1) (.inl ⟨hax, a2 hlv⟩)
  · rw [hdi, hn] at hH
    rw [hdi] at hpost hby hlv
    rw [hn] at hal hby hlv
    have hF := frame_of_rel (W := fun _ ↦ False) hpost (fun _ hq ↦ .inr hq) (fun _ hq ↦ hq) (fun _ hq ↦ hq.elim) hh
    have hborn : ∀ q, InRange (reg st'.data .rax) n q → Born σc st.data.dmem q ∨ InRange b.1 b.2 q := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact or_assoc.mpr (hH.2.2 i hi).1
    have hne' : ∀ x ∈ bl', x ≠ b := fun x hx e ↦ hnb (e ▸ hx)
    have hlv' : ∀ x ∈ σc.live, x ≠ b → x ∈ σ'.live := fun x hx hxb ↦ by rw [hlv]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxb).mpr hx)
    obtain ⟨a1, a2⟩ := h.after (D := fun _ ↦ False) (bl' := (reg st'.data .rax, n) :: bl') he hr hdf hS hF h2 h4 (List.mem_singleton_self _) (fun q hq ↦ hq.imp_right fun h ↦ h.elim) (fun _ hq ↦ hq.elim)
      (fun q hq ↦ ⟨b, hb, hq⟩) (fun x hx ↦ by
        by_cases hxb : x = b
        · exact .inr ⟨by rw [hxb]; exact Nat.pos_iff_ne_zero.mp hp0, fun p hp ↦ hxb ▸ hp⟩
        · exact .inl (hlv' x hx hxb))
      (fun x hx ↦ by
        rw [hlv] at hx
        exact (List.mem_cons.mp hx).elim (fun e ↦ .inr (by subst e; exact hborn)) fun hx ↦ .inl (List.mem_of_mem_erase hx))
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ by subst e; exact ⟨by rw [hlv]; exact List.mem_cons_self .., .inr hborn⟩)
        fun hx ↦ ⟨hlv' x (h.blocks x (hsub.subset hx)).1 (hne' x hx), .inl (hsub.subset hx)⟩)
      (List.pairwise_cons.mpr ⟨fun x hx ↦ by
        have hpw := hF.2.2.1.2.1
        unfold LiveDisjoint at hpw
        rw [hlv] at hpw
        exact (List.pairwise_cons.mp hpw).1 x ((List.mem_erase_of_ne (hne' x hx)).mpr (h.blocks x (hsub.subset hx)).1), h.blApart.sublist hsub⟩)
    exact cont st' σ' h1 hpost.1.1 a2 (.inr ⟨hne, a1, hal, hby⟩)

/-- **A call of `realloc`**: the block `b` of the run is replaced by one of `n` bytes that begins with its bytes, or the piece ends. -/
theorem AtCall.realloc {A : MachineState → Prop} (hre : ReallocSpec c.rt S) (hS : Fits c S) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc "realloc" (i + 1) st)
    {b : Region} (hdi : reg st.data .rdi = b.1) (hb : b ∈ bl) {bl' : List Region} (hsub : bl'.Sublist bl) (hnb : b ∉ bl') {n : Nat} (hn : (reg st.data .rsi).toNat = n)
    (hpos : 0 < n) (hi : (i, some "realloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length) {jt : List (Nat × Nat)} {cuts : List Nat} {e v : Nat} (hv : (BitVec.ofNat 64 v) ≠ 0)
    (hw : ∃ lv, run openCode jt cuts (i + 1) (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr e v].any (·.ok lf)) = true)
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl') sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → Kp c σc [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ' st st' →
      MallocAligned n (reg st'.data .rax) → BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 n)) → BlSame bl' st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') :
    Eventually (step1 Host.exe) (OutL k s A) st := by
  refine withReach (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRange b.1 b.2) fun _ ↦ False) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ ORun c lines bl sp' pf' pv σ' st'.data) ∨ (reg st'.data .rax ≠ 0 ∧ ORun c lines ((reg st'.data .rax, n) :: bl') sp' pf' pv σ' st'.data ∧
        MallocAligned n (reg st'.data .rax) ∧ BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 n)))))
    (fun R hR ↦ H.run.realloc hre hS he H.rsp H.df H.pc hdi hb hsub hnb hn hpos fun st' σ' h1 h2 h3 h4 ↦ hR st' ⟨σ', h1, h2, h3, h4⟩) fun st' ⟨σ', h1, h2, h3, h4⟩ hre ↦ ?_
  have hoff : ∀ q, InRange b.1 b.2 q ∨ False → ¬scratchRet c.m0 c.N q := fun q hq ↦ hq.elim (fun hq ↦ (H.run.block_off he hb hq).1) False.elim
  rcases h4 with ⟨h4, hR⟩ | ⟨hne, hR, hal, hby⟩
  · refine ((H.back he h1 h3 hoff hR).refused hp he h4 hv hw).mono fun st2 ⟨g1, g2⟩ ↦ .inr ?_
    exact .inl (stop_lib (mem_libs hi rfl) h0 H.pc H.ret hre h1 (by rw [h3.rsp, H.rsp]; exact (add_add_ofNat c.l 8 8).symm) h4 g2 g1)
  · exact cont st' σ' (H.back he h1 h3 hoff hR) hne ⟨h2, h3⟩ hal hby ((⟨h2, h3⟩ : Kp ..).bl he H.run (fun b' hb' ↦ hsub.subset hb') fun b' hb' q hq ↦
      ⟨fun hq' ↦ live_disj H.run.frame.2.2.1 (H.run.blocks b' (hsub.subset hb')).1 (H.run.blocks b hb).1 (fun e ↦ hnb (e ▸ hb')) hq hq', id⟩) (h0.trans hre)

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.realloc
