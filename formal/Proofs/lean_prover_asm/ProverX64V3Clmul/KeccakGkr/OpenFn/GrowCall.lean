module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Realloc
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy

/-!
# `open` calls `grow_one` (x86-64)

- `ORun.grow`, `AtCall.grow`: a call of a copy of `RawVec<T>::grow_one` on a `RawVec` in the frame, whose buffer is a block of the run, or which has none yet. At its return the buffer is another block, with the
  new capacity and the old elements; or the piece ends at a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr rcAddr rcSize)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Contract.Prove.Cut (allocOf stageOf RefusedExit)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits AllocAbort)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

/-- The block of a `RawVec`, if it has one. -/
theorem block_cases {size : Nat} {h0 : VecHdr} {P : List Region → Prop} (h1 : h0.cap = 0 → P []) (h2 : h0.cap ≠ 0 → P [(h0.ptr, size * h0.cap.toNat)]) : P (h0.block size) := by
  unfold VecHdr.block
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {i S : Nat}

/-- **A call of `grow_one`** on the `RawVec` at the frame's offset `o`, whose buffer is a block of the run, or which has none. -/
theorem ORun.grow {R : MachineState → Prop} {sym : Label} {size align : Nat} (hg : GrowOneAbortFor sym size align c.rt S) (hSi : Fits c S) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc st.data)
    (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! sym) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 16 ≤ 840)
    {h0 : VecHdr} (hraw : RawVecAt st.data.dmem (c.l + BitVec.ofNat 64 o) h0) (hb : (h0.block size).Sublist bl) {keep : List Region} (hkeep : keep.Sublist bl)
    (hnk : ∀ b ∈ h0.block size, b ∉ keep) (hsz : size * h0.cap.toNat < 2 ^ 63) (hfit : GrowFits size h0) (hab : ∀ st', AllocAbort st' → Reaches st st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ' h', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → ORun c lines ((h'.ptr, size * h'.cap.toNat) :: keep) sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (h0.block size)) fun _ ↦ False) [(0, 16), (o, o + 16)] st.data σ' st'.data →
      RawVecAt st'.data.dmem (c.l + BitVec.ofNat 64 o) h' → h'.cap.toNat = max (2 * h0.cap.toNat) 4 →
      BytesAt st'.data.dmem h'.ptr (bytesOf st.data.dmem h0.ptr (size * h0.cap.toNat)) → h'.ptr.toNat % align = 0 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  have L := h.lst he (r := 8) hr hdf
  have hlive : ∀ b ∈ h0.block size, b ∈ σc.live := fun b hb' ↦ (h.blocks b (hb.subset hb')).1
  have hP := h.psPre he hr hdf hSi (fs := [(o, 16)]) (bs := h0.block size) (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ⟨ho, Nat.succ_pos 15, ho'⟩) (List.pairwise_singleton ..) hb
  obtain ⟨-, -, -, -, ⟨hnw, hpw⟩, hno, -⟩ := hP
  have p1 := List.pairwise_cons.mp hpw
  have p2 := List.pairwise_cons.mp p1.2
  have p3 := List.pairwise_cons.mp p2.2
  have hgp : ProverAsm.Statement.RawVec.GrowOnePreFor size c.rt S σc h0 st.data := by
    unfold ProverAsm.Statement.RawVec.GrowOnePreFor
    rw [hdi]
    refine ⟨hcr, hpre, hraw, hsz, fun x hx ↦ ⟨hlive x hx, (h.frame.2.2.1.2.2 _ (hlive x hx)).1, (h.frame.2.2.1.2.2 _ (hlive x hx)).2.1⟩, ⟨fun r hr' ↦ ?_, ?_⟩, fun p hp ↦ ?_, L.gotFrame ho'⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hnw _ (by simp [frameReg])
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hnw _ (by simp)
        · exact hnw _ (by simp [hr'])
    · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, h.blApart.sublist hb⟩⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact Or.symm (p1.1 (c.l + BitVec.ofNat 64 o, 16) (by simp [frameReg]))
        · exact p3.1 r (by simp [hr'])
      · exact p1.1 r (by simp [hr'])
    · exact hno p (by obtain ⟨r, hr', hq⟩ := hp; exact ⟨r, by rw [List.mem_singleton.mp hr']; simp [frameReg], hq⟩)
  have hrun := hg σc h0 st.data ⟨hgp, hfit⟩
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, σ', h', hpost, hraw', hcap, hsz', hal, hbl', hbytes, hlv, hmv, hno', -, hhk, hdf'⟩ | hab'
  · rw [hdi] at hpost hraw' hno'
    have hc' : h'.cap ≠ 0 := fun e ↦ by rw [e] at hcap; change 0 = _ at hcap; omega
    have hbk' : h'.block size = [(h'.ptr, size * h'.cap.toNat)] := ite_eq_right hc'
    rw [hbk'] at hlv hmv
    have hF := frame_of_rel (W := InRange (c.l + BitVec.ofNat 64 o) 16) (G := InRegions (h0.block size)) hpost (fun q hq ↦ hq) (fun q hq ↦ hq)
      (fun q hq ho ↦ hno' q ⟨_, List.mem_singleton_self _, hq⟩ ho) hhk
    have hnew : ∀ q, InRange h'.ptr (size * h'.cap.toNat) q → Born σc st.data.dmem q ∨ InRegions (h0.block size) q := fun q hq ↦ by
      rcases hmv with e | hm
      · exact .inr ⟨_, e ▸ List.mem_singleton_self _, hq⟩
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        rcases ((hm _ (List.mem_singleton_self _)).2.2 i hi).1 with h' | h' | h'
        · exact .inl (.inl h')
        · exact .inl (.inr h')
        · exact .inr h'
    have er1 : ∀ x ∈ (h0.block size).foldl List.erase σc.live, x ∈ σc.live := block_cases (size := size) (h0 := h0) (P := fun B ↦ ∀ x ∈ B.foldl List.erase σc.live, x ∈ σc.live) (fun _ _ hx ↦ hx) fun _ _ hx ↦ List.mem_of_mem_erase hx
    have er2 : ∀ x ∈ σc.live, x ∉ h0.block size → x ∈ (h0.block size).foldl List.erase σc.live :=
      block_cases (size := size) (h0 := h0) (P := fun B ↦ ∀ x ∈ σc.live, x ∉ B → x ∈ B.foldl List.erase σc.live) (fun _ _ hx _ ↦ hx) fun _ _ hx hn ↦ (List.mem_erase_of_ne fun e ↦ hn (by rw [e]; exact List.mem_singleton_self _)).mpr hx
    have hlv' : ∀ x, x ∈ σ'.live ↔ x = (h'.ptr, size * h'.cap.toNat) ∨ x ∈ (h0.block size).foldl List.erase σc.live := fun x ↦ by rw [hlv]; simp
    have hla := h.frame.2.2.1
    have hkp : ∀ x ∈ keep, x ∈ σ'.live := fun x hx ↦ (hlv' x).mpr (.inr (er2 x (h.blocks x (hkeep.subset hx)).1 fun hm ↦ hnk x hm hx))
    have first : ∀ {x : Region}, x ∈ σc.live → InRange x.1 x.2 x.1 := fun hx ↦ ProverX64V3Clmul.KeccakGkr.SlotWeights.inRange_first (hla.2.2 _ hx).2.2.2.2.1
    have hA := h.after (bl' := (h'.ptr, size * h'.cap.toNat) :: keep) (D := fun _ ↦ False) (dr := [(0, 16), (o, o + 16)]) he hr hdf hSi hF h2 hdf' (List.mem_cons_self ..)
      (fun q hq ↦ hq.imp_right fun hq ↦ .inl ?_) (fun _ hq ↦ hq.elim) (fun q ⟨x, hx, hq⟩ ↦ ⟨x, hb.subset hx, hq⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) (List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, h.blApart.sublist hkeep⟩)
    · exact cont st' σ' h' h1 (fun r hr' ↦ hpost.1.1 r hr') hA.1 hA.2 hraw' hcap hbytes hal
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨(o, o + 16), List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp [hi], by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    · by_cases e : x ∈ h0.block size
      · exact .inr ⟨Nat.pos_iff_ne_zero.mp (h.frame.2.2.1.2.2 x hx).2.2.2.2.1, fun p hp ↦ ⟨x, e, hp⟩⟩
      · exact .inl ((hlv' x).mpr (.inr (er2 x hx e)))
    · rcases (hlv' x).mp hx with rfl | hx
      · exact .inr hnew
      · exact .inl (er1 x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨(hlv' _).mpr (.inl rfl), .inr hnew⟩
      · exact ⟨hkp x hx, .inl (hkeep.subset hx)⟩
    · refine @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hF.2.2.1.2.1 _ ((hlv' _).mpr (.inl rfl)) _ (hkp x hx) fun e ↦ ?_
      have hxl := (h.blocks x (hkeep.subset hx)).1
      have hq := first hxl
      rcases hnew x.1 (e ▸ hq) with h' | ⟨y, hy, hq'⟩
      · exact h.live_off hxl hq h'
      · exact ProverX64V3Clmul.KeccakGkr.SlotWeights.live_disj hla hxl (hlive y hy) (fun e' ↦ hnk y hy (e' ▸ hx)) hq hq'
  · exact hab st' hab' hre

/-- **A call of `grow_one`** from a place, or the piece ends. -/
theorem AtCall.grow {A : MachineState → Prop} {sym : Label} {size align : Nat} (hg : GrowOneAbortFor sym size align c.rt S) (hSi : Fits c S) (he : OEntry c) (h0 : Reaches s st)
    (H : AtCall k c lines bl sp' pf' pv σc sym (i + 1) st) (hi : (i, some sym) ∈ callsIn openCode 0 openCode.length) (hsym : sym ∉ stopEntries ∧ '@' ∉ sym.toList)
    {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 16 ≤ 840) {hd : VecHdr} (hraw : RawVecAt st.data.dmem (c.l + BitVec.ofNat 64 o) hd) (hb : (hd.block size).Sublist bl)
    {keep : List Region} (hkeep : keep.Sublist bl) (hnk : ∀ b ∈ hd.block size, b ∉ keep) (hsz : size * hd.cap.toNat < 2 ^ 63) (hfit : GrowFits size hd)
    (cont : ∀ st' σ' h', AtL k c lines ((h'.ptr, size * h'.cap.toNat) :: keep) sp' pf' pv σ' (i + 1) st' → Kp c σc [(0, 16), (o, o + 16)] (InRegions (hd.block size)) (fun _ ↦ False) σ' st st' →
      RawVecAt st'.data.dmem (c.l + BitVec.ofNat 64 o) h' → h'.cap.toNat = max (2 * hd.cap.toNat) 4 → h'.ptr.toNat % align = 0 → BytesAt st'.data.dmem h'.ptr (bytesOf st.data.dmem hd.ptr (size * hd.cap.toNat)) →
      BlSame keep st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  refine withReach (P := fun st' ↦ (AllocAbort st' ∧ Reaches st st') ∨ ∃ σ' h', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      ORun c lines ((h'.ptr, size * h'.cap.toNat) :: keep) sp' pf' pv σ' st'.data ∧
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (hd.block size)) fun _ ↦ False) [(0, 16), (o, o + 16)] st.data σ' st'.data ∧
      RawVecAt st'.data.dmem (c.l + BitVec.ofNat 64 o) h' ∧ h'.cap.toNat = max (2 * hd.cap.toNat) 4 ∧ BytesAt st'.data.dmem h'.ptr (bytesOf st.data.dmem hd.ptr (size * hd.cap.toNat)) ∧ h'.ptr.toNat % align = 0)
    (fun R hR ↦ H.run.grow hg hSi he H.rsp H.df H.pc hdi ho ho' hraw hb hkeep hnk hsz hfit (fun st' ha hr ↦ hR st' (.inl ⟨ha, hr⟩))
      fun st' σ' h' a1 a2 a3 a4 a5 a6 a7 a8 ↦ hR st' (.inr ⟨σ', h', a1, a2, a3, a4, a5, a6, a7, a8⟩)) fun st' h' hre ↦ ?_
  rcases h' with ⟨ha, hr⟩ | ⟨σ', h', a1, a2, a3, a4, a5, a6, a7, a8⟩
  · exact .done _ (.inr (.inl (stop_sub (mem_subs hi hsym) h0 H.pc hr ha)))
  · have hoff : ∀ q, InRegions (hd.block size) q ∨ False → ¬scratchRet c.m0 c.N q := fun q hq ↦ hq.elim (fun ⟨b, hb', hq⟩ ↦ (H.run.block_off he (hb.subset hb') hq).1) False.elim
    refine cont st' σ' h' (H.back he a1 a4 hoff a3) ⟨a2, a4⟩ a5 a6 a8 a7 ((⟨a2, a4⟩ : Kp ..).bl he H.run (fun b' hb' ↦ hkeep.subset hb') fun b' hb' q hq ↦ ⟨fun ⟨b, hb1, hq'⟩ ↦ ?_, id⟩) (h0.trans hre)
    exact ProverX64V3Clmul.KeccakGkr.SlotWeights.live_disj H.run.frame.2.2.1 (H.run.blocks b' (hkeep.subset hb')).1 (H.run.blocks b (hb.subset hb1)).1 (fun e ↦ hnk b hb1 (e ▸ hb')) hq hq'

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.grow
