module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls2
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import ProverAsm.Heavy

/-!
# A buffer of `prove_layer`'s frame grows (x86-64)

`LRun.grow`: a call of a copy of `RawVec<T>::grow_one` on a `RawVec` in the frame, whose buffer is a block of the run. At its return the buffer is another block, with twice the capacity and the old elements. Its
other end is a failed allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr rcAddr rcSize)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits AllocAbort)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {S : Nat} {R : MachineState → Prop}

/-- **A call of `grow_one`** on the `RawVec` at the frame's offset `o`, whose buffer is the block `(h0.ptr, size · cap)` of the run. -/
theorem LRun.grow {sym : Label} {size align : Nat} (hg : GrowOneAbortFor sym size align c.rt S) (hSi : Fits c S) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data)
    (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! sym) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 16 ≤ 74480)
    {h0 : VecHdr} (hraw : RawVecAt st.data.dmem (c.l + BitVec.ofNat 64 o) h0) (hc0 : h0.cap ≠ 0) (hb : (h0.ptr, size * h0.cap.toNat) ∈ bl) {keep : List Region} (hkeep : keep.Sublist bl)
    (hnk : (h0.ptr, size * h0.cap.toNat) ∉ keep) (hsz : size * h0.cap.toNat < 2 ^ 63) (hfit : GrowFits size h0) (hab : ∀ st', AllocAbort st' → ProverAsm.Runtime.Reaches st st' → R st')
    (cont : ∀ st' σ' h', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines ((h'.ptr, size * h'.cap.toNat) :: keep) sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions [(h0.ptr, size * h0.cap.toNat)]) fun _ ↦ False) [(0, 16), (o, o + 16)] st.data σ' st'.data →
      RawVecAt st'.data.dmem (c.l + BitVec.ofNat 64 o) h' → h'.cap.toNat = max (2 * h0.cap.toNat) 4 →
      BytesAt st'.data.dmem h'.ptr (bytesOf st.data.dmem h0.ptr (size * h0.cap.toNat)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have hfr := he.frameOk.1
  have L := h.lst he (r := 8) hr hdf
  have hbk : h0.block size = [(h0.ptr, size * h0.cap.toNat)] := ite_eq_right hc0
  have hlive := (h.blocks _ hb).1
  have hmap := h.frame.2.2.1.2.2 _ hlive
  have hP := h.psPre he hr hdf hSi (fs := [(o, 16)]) (bs := [(h0.ptr, size * h0.cap.toNat)]) (fun f hf ↦ by rw [List.mem_singleton.mp hf]; exact ⟨ho, Nat.succ_pos 15, ho'⟩) (List.pairwise_singleton ..)
    (List.singleton_sublist.mpr hb)
  obtain ⟨-, -, -, -, ⟨hnw, hpw⟩, hno, -⟩ := hP
  have p1 := List.pairwise_cons.mp hpw
  have p2 := List.pairwise_cons.mp p1.2
  have p3 := List.pairwise_cons.mp p2.2
  have mF : (c.l + BitVec.ofNat 64 o, 16) ∈ [(rcAddr, rcSize)] ++ ([(o, 16)].map (frameReg c) ++ [(h0.ptr, size * h0.cap.toNat)]) := by simp [frameReg]
  have hgp : ProverAsm.Statement.RawVec.GrowOnePreFor size c.rt S σc h0 st.data := by
    unfold ProverAsm.Statement.RawVec.GrowOnePreFor
    rw [hdi, hbk]
    refine ⟨hcr, hpre, hraw, hsz, fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact ⟨hlive, hmap.1, hmap.2.1⟩, ⟨fun r hr' ↦ ?_, ?_⟩, fun p hp ↦ ?_, L.gotFrame ho'⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · exact hnw _ (by simp [frameReg])
      · exact hnw _ (by simp)
      · exact hnw _ (by simp)
    · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_singleton ..⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact Or.symm (p1.1 (c.l + BitVec.ofNat 64 o, 16) (by simp [frameReg]))
        · exact p3.1 (h0.ptr, size * h0.cap.toNat) (by simp)
      · rw [List.mem_singleton.mp hr']
        exact p1.1 (h0.ptr, size * h0.cap.toNat) (by simp)
    · exact hno p (by obtain ⟨r, hr', hq⟩ := hp; exact ⟨r, by rw [List.mem_singleton.mp hr']; simp [frameReg], hq⟩)
  have hrun := hg σc h0 st.data ⟨hgp, hfit⟩
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, σ', h', hpost, hraw', hcap, hsz', -, hbl', hbytes, hlv, hmv, hno', -, hhk, hdf'⟩ | hab'
  · rw [hdi] at hpost hraw' hno'
    rw [hbk] at hpost hlv hmv
    have hc' : h'.cap ≠ 0 := fun e ↦ by rw [e] at hcap; change 0 = _ at hcap; omega
    have hbk' : h'.block size = [(h'.ptr, size * h'.cap.toNat)] := ite_eq_right hc'
    rw [hbk'] at hlv hmv
    have hF := frame_of_rel (W := InRange (c.l + BitVec.ofNat 64 o) 16) (G := InRegions [(h0.ptr, size * h0.cap.toNat)]) hpost (fun q hq ↦ hq) (fun q hq ↦ hq)
      (fun q hq ho ↦ hno' q ⟨_, List.mem_singleton_self _, hq⟩ ho) hhk
    have hnew : ∀ q, InRange h'.ptr (size * h'.cap.toNat) q → Born σc st.data.dmem q ∨ InRegions [(h0.ptr, size * h0.cap.toNat)] q := fun q hq ↦ by
      rcases hmv with e | hm
      · rw [(Prod.mk.inj (List.singleton_injective e)).1, (Prod.mk.inj (List.singleton_injective e)).2] at hq
        exact .inr ⟨_, List.mem_singleton_self _, hq⟩
      · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        rcases ((hm _ (List.mem_singleton_self _)).2.2 i hi).1 with h' | h' | h'
        · exact .inl (.inl h')
        · exact .inl (.inr h')
        · exact .inr h'
    have hlv' : ∀ x, x ∈ σ'.live ↔ x = (h'.ptr, size * h'.cap.toNat) ∨ x ∈ σc.live.erase (h0.ptr, size * h0.cap.toNat) := fun x ↦ by rw [hlv]; simp
    have hla := h.frame.2.2.1
    have hkp : ∀ x ∈ keep, x ∈ σ'.live := fun x hx ↦ (hlv' x).mpr (.inr ((List.mem_erase_of_ne fun e ↦ hnk (by rw [← e]; exact hx)).mpr (h.blocks x (hkeep.subset hx)).1))
    have first : ∀ {x : Region}, x ∈ σc.live → InRange x.1 x.2 x.1 := fun hx ↦ ProverX64V3Clmul.KeccakGkr.SlotWeights.inRange_first (hla.2.2 _ hx).2.2.2.2.1
    have hA := h.after (bl' := (h'.ptr, size * h'.cap.toNat) :: keep) (D := fun _ ↦ False) (dr := [(0, 16), (o, o + 16)]) he hr hdf hSi hF h2 hdf' (hpost.1.1 .rbp rfl) (List.mem_cons_self ..)
      (fun q hq ↦ hq.imp_right fun hq ↦ .inl ?_) (fun _ hq ↦ hq.elim) (fun q ⟨x, hx, hq⟩ ↦ ⟨x, by rw [List.mem_singleton.mp hx]; exact hb, hq⟩) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) (List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, h.blApart.sublist hkeep⟩)
    · exact cont st' σ' h' h1 (fun r hr' ↦ hpost.1.1 r hr') hA.1 hA.2 hraw' hcap hbytes
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨(o, o + 16), List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp [hi], by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    · by_cases e : x = (h0.ptr, size * h0.cap.toNat)
      · exact .inr ⟨Nat.pos_iff_ne_zero.mp (h.frame.2.2.1.2.2 x hx).2.2.2.2.1, fun p hp ↦ ⟨x, by rw [e]; exact List.mem_singleton_self _, hp⟩⟩
      · exact .inl ((hlv' x).mpr (.inr ((List.mem_erase_of_ne e).mpr hx)))
    · rcases (hlv' x).mp hx with rfl | hx
      · exact .inr hnew
      · exact .inl (List.mem_of_mem_erase hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨(hlv' _).mpr (.inl rfl), .inr hnew⟩
      · exact ⟨hkp x hx, .inl (hkeep.subset hx)⟩
    · refine @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hF.2.2.1.2.1 _ ((hlv' _).mpr (.inl rfl)) _ (hkp x hx) fun e ↦ ?_
      have hxl := (h.blocks x (hkeep.subset hx)).1
      have hq := first hxl
      rcases hnew x.1 (e ▸ hq) with h' | ⟨y, hy, hq'⟩
      · exact h.live_off hxl hq h'
      · rw [List.mem_singleton.mp hy] at hq'
        exact ProverX64V3Clmul.KeccakGkr.SlotWeights.live_disj hla hxl hlive (fun e' ↦ hnk (by rw [← e']; exact hx)) hq hq'
  · exact .done _ (hab st' hab' hre)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.LRun.grow
