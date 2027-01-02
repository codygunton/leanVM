module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frame
public import ProverX64V3Clmul.Runtime.StopAbort
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `memcpy` into a held block, and the growth of a buffer

- `copy_step`: `memcpy` from one held block to another, at the cut that calls it.
- `grow_step`: `do_reserve_and_handle` of a `RawVec` in the frame.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr stackRegion)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false

public section

/-- A part of a range that does not wrap. -/
theorem inRange_part {a : BitVec 64} {z o n : Nat} (hw : NoWrap a z) (h : o + n ≤ z) (h0 : 0 < n) : NoWrap (a + BitVec.ofNat 64 o) n ∧ ∀ q, InRange (a + BitVec.ofNat 64 o) n q → InRange a z q := by
  have hw' : a.toNat + z ≤ 2 ^ 64 := hw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  have h1 : NoWrap (a + BitVec.ofNat 64 o) n := by unfold NoWrap; omega
  exact ⟨h1, fun q hq ↦ (inRange_iff hw).mpr (by have := (inRange_iff h1).mp hq; omega)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **`memcpy(p + o, q, n)`** from the held block `q` to the held block `p`. -/
theorem copy_step (hcpy : MemcpySpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "memcpy") (hr : Reaches s0 st)
    {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') {o n : Nat} (h0 : 0 < n) (ho : o + n ≤ b.2) (hn : n ≤ b'.2)
    (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = b'.1) (hdx : (reg st.data .rdx).toNat = n)
    (cont : ∀ st' : MachineState, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → After m0 rw s0 st "memcpy" [] (own.filter (· ∉ [b])) st' →
      BytesAt st'.data.dmem (b.1 + BitVec.ofNat 64 o) (bytesOf st.data.dmem b'.1 n) →
      (∀ c ∈ own, ∀ q, InRange c.1 c.2 q → ¬ InRange (b.1 + BitVec.ofNat 64 o) n q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  obtain ⟨m1, w1, -, -, -, -⟩ := own_live h hb
  obtain ⟨m2, w2, -, -, -, -⟩ := own_live h hb'
  obtain ⟨wd, hd⟩ := inRange_part w1 ho h0
  obtain ⟨ws, hsrc⟩ := inRange_part (o := 0) w2 (by omega) h0
  rw [BitVec.add_zero] at ws hsrc
  have offs : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → ¬ scratch st.data Sr q := fun q hq hx ↦ h.own_stk H hb (hd q hq) (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega))
  refine pure_step H (L := []) (V := fun _ ↦ False) (kp := own.filter (· ∉ [b])) hcpy hSr h hpc (fun hp hc ↦ ?_) hr (X := InRange (b.1 + BitVec.ofNat 64 o) n) (fun c hc ↦ (List.mem_filter.mp hc).1) (fun m' ⟨⟨⟨d, hq, hs⟩, hk⟩, hdf⟩ ↦ ?_)
    (fun q hq ↦ .inr (.inr ⟨b, hb, by simp, hd q hq⟩)) fun st' ⟨⟨⟨d, hq, hs⟩, hk⟩, hdf⟩ hk' ha hsame ↦ cont st' hk' ha ?_ hsame
  · have hstk : StackOk st.data Sr := hp.1
    have ha : Apart (b.1 + BitVec.ofNat 64 o) n b'.1 n := Fragment.apart_of_disjoint h0 h0 wd ws fun q h1 h2 ↦ hne (own_eq h hb hb' (hd q h1) (hsrc q h2))
    refine ⟨?_, hstk, DataRule.of_inv hc hp.2.1 fun q hq ↦ ?_⟩
    · show StackOk st.data 0 ∧ Mapped _ _ _ ∧ Mapped _ _ _ ∧ NoWrap _ _ ∧ NoWrap _ _ ∧ Apart _ _ _ _ ∧ Apart _ _ _ _
      rw [hdi, hsi, hdx]
      refine ⟨(h.rtPre (Sr := 0) H (by omega) (by omega)).1, fun i hi ↦ ?_, fun i hi ↦ m2 i (by omega), wd, ws, ha, ?_⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact m1 _ (by omega)
      · have e : (rspOf st.data).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
        refine Fragment.apart_of_disjoint h0 (by omega) wd (by unfold NoWrap; omega) fun q hq hx ↦ h.own_stk H hb (hd q hq) (H.stkR.mpr ?_)
        have := (inRange_iff (show NoWrap (rspOf st.data) 8 by unfold NoWrap; omega)).mp hx
        omega
    · unfold CopyMem at hq
      rw [hdi, hdx] at hq
      rcases hq with hq | hq
      · exact (live_byte h.la (h.own.live b hb) (hd q hq)).2
      · exact hp.2.2.2.1 q hq
  · obtain ⟨-, -, h3, h4⟩ := hq
    refine ⟨⟨h4.1, hk⟩, fun q hq ↦ (hs q fun hx ↦ hq (.inl hx)).trans (h3 q fun hx ↦ hq (.inr ?_)), hdf⟩
    rwa [hdi, hdx] at hx
  · obtain ⟨-, h3, -, -⟩ := hq
    rw [hdi, hsi, hdx] at h3
    intro i hi
    have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
    exact (hs _ fun hx ↦ offs _ (inRange_lt' hi') hx).trans (h3 i hi)

/-- **`do_reserve_and_handle`**, a copy `sym` of it (with the alignment in RCX and the size in R8 where `la`, else the size in RCX), of the `RawVec` at offset `o` of the frame, with `len` of its `cap` elements of `size` bytes in use, for `add` more. -/
theorem grow_any {size : Nat} {sym : Label} {la : Bool} (hgrow : ∀ h m, ReservePreFor size 8 la rt Sr σ' h m → h.cap.toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat → (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 52 → (reg m .rcx).toNat = (if la then 8 else size) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor size 8 rt Sr σ' h m st.data) ∨ Runtime.AllocAbort st) ⟨m, Kraken.label! sym⟩) (hSr : Sr + 2888 + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! sym) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st')
    {o : Nat} {v : VecHdr} {len add : Nat} (ho : o + 16 ≤ 2888) (w1 : WordAt st.data.dmem (fr m0 o) 8 v.cap.toNat) (w2 : WordAt st.data.dmem (fr m0 (o + 8)) 8 v.ptr.toNat)
    (hv : ∀ b ∈ v.block size, b ∈ own) (hl : len ≤ v.cap.toNat) (hadd : v.cap.toNat ≤ len + add) (hfew : len + add < 2 ^ 52)
    (hdi : reg st.data .rdi = fr m0 o) (hsi : (reg st.data .rsi).toNat = len) (hdx : (reg st.data .rdx).toNat = add) (hcx : (reg st.data .rcx).toNat = if la then 8 else size) (h8 : la = true → (reg st.data .r8).toNat = size)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v' : VecHdr), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (v'.block size ++ own.filter (· ∉ v.block size)) st'.data →
      After m0 rw s0 st sym [(o, o + 16)] (own.filter (· ∉ v.block size)) st' → WordAt st'.data.dmem (fr m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (fr m0 (o + 8)) 8 v'.ptr.toNat →
      len + add ≤ v'.cap.toNat → size * v'.cap.toNat < 2 ^ 63 → v'.ptr.toNat % 8 = 0 → BytesAt st'.data.dmem v'.ptr (bytesOf st.data.dmem v.ptr (size * len)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  have fn := H.xgf_nat (o := o) (by omega)
  have w16 : NoWrap (fr m0 o) 16 := by unfold NoWrap; omega
  have rng : ∀ q, InRange (fr m0 o) 16 q → ∃ o' < 2888, q = fr m0 o' ∧ ∃ r ∈ [(o, o + 16)], r.1 ≤ o' ∧ o' < r.2 := fun q hq ↦ by
    have := (inRange_iff w16).mp hq
    refine ⟨o + (q.toNat - (fr m0 o).toNat), by omega, ?_, _, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
    rw [fr_add]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have rstk : ∀ q, InRange (fr m0 o) 16 q → scratchRet m0 S q := fun q hq ↦ by
    obtain ⟨o', ho', rfl, -⟩ := rng q hq
    exact H.xslot_stk (by omega)
  have blk : ∀ b ∈ v.block size, v.cap ≠ 0 ∧ b = (v.ptr, size * v.cap.toNat) := fun b hb ↦ by
    unfold VecHdr.block at hb
    split at hb
    · exact absurd hb List.not_mem_nil
    · exact ⟨‹_›, List.mem_singleton.mp hb⟩
  have hstkb : ∀ b ∈ v.block size, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q := fun b hb q hq ↦ h.own_stk H (hv b hb) hq
  refine callee_step H (Q := ReservePostFor size 8 rt Sr σ' v st.data) (E := Runtime.AllocAbort) hSr h hpc (fun hp hc ↦ ?_) hr (fun st' hr' he ↦ .done _ (stop st' hr' he)) fun m' hq ↦ ?_
  · have := hgrow v st.data ⟨hc, hp, ?_, by omega, fun b hb ↦ ⟨h.own.live b (hv b hb), (own_live h (hv b hb)).1, (own_live h (hv b hb)).2.1⟩, fun e ↦ ⟨by rw [hcx, e]; rfl, h8 e⟩, ?_, ?_, ?_⟩ (by omega) (by rw [hsi, hdx]; exact hfew) hcx
    · rw [← hpc] at this
      exact this
    · rw [hdi]
      exact ⟨w1, by have := w2; rw [fr_add] at this; exact this⟩
    · have e : (rspOf st.data).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
      have hss : ∀ q, InRange (stackRegion st.data Sr).1 (stackRegion st.data Sr).2 q → scratchRet m0 S q := fun q hq ↦ stk_ret H (h.callee_ret H (by omega) (by omega) hq)
      have ws : NoWrap (stackRegion st.data Sr).1 (stackRegion st.data Sr).2 := by
        unfold stackRegion NoWrap
        simp only
        rw [Fragment.sub_toNat (by omega)]
        omega
      rw [hdi]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact w16
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ws
        · exact (own_live h (hv r hr)).2.1
      · rcases List.mem_cons.mp hr with rfl | hr
        · unfold stackRegion Apart
          simp only
          rw [Fragment.sub_toNat (by omega)]
          omega
        · exact Fragment.apart_of_disjoint (show 0 < 16 by omega) (own_live h (hv r hr)).2.2.2.2.1 w16 (own_live h (hv r hr)).2.1 fun q hq hq' ↦ hstkb r hr q hq' (rstk q hq)
      · exact Fragment.apart_of_disjoint (Nat.succ_pos _) (own_live h (hv r hr)).2.2.2.2.1 ws (own_live h (hv r hr)).2.1 fun q hq hq' ↦ hstkb r hr q hq' (hss q hq)
      · unfold VecHdr.block
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
    · intro q ⟨r, hr, hq⟩
      obtain rfl := List.mem_singleton.mp hr
      rw [hdi] at hq
      exact fun hx ↦ h.stk_rt H (rstk q hq) (.inl hx)
    · rw [hdi]
      intro l hl i hi hx
      exact H.rt.2.2.2.2.2 l hl i hi (rstk _ hx)
  · obtain ⟨σ'', v', hp, hraw, hcap, hsz, hal, hlive', hby, hlv, hmv, hno, -, hh, hdf⟩ := hq
    rw [hdi] at hp hraw hno
    rw [hsi, hdx] at hcap
    rw [hsi] at hby
    have hfold : ∀ b, b ∈ (v.block size).foldl List.erase σ'.live ↔ b ∈ σ'.live ∧ b ∉ v.block size := fun b ↦ by
      unfold VecHdr.block at hv ⊢
      split
      · simp
      · rename_i hc
        have hb := hv _ (by rw [ite_eq_right hc]; exact List.mem_singleton.mpr rfl)
        show b ∈ σ'.live.erase _ ↔ _
        rw [ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 (own_live h hb).2.2.2.2.1, List.mem_singleton]
    have hnew : ∀ b ∈ v'.block size, b ∉ v.block size → ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions (v.block size) q := fun b hb hn q hq ↦ by
      rcases hmv with e | hmv
      · exact absurd (e ▸ hb) hn
      · have := (hmv b hb).2.2 _ hq
        rw [eq_add_off] at this
        exact this.1
    refine ⟨σ'', _, _, fun _ ↦ False, v.block size, v'.block size, v'.block size ++ own.filter (· ∉ v.block size), own.filter (· ∉ v.block size), [(o, o + 16)], hp, hh, hdf, fun b ↦ ?_, hv, fun b hb ↦ by simpa using hb,
      fun q hq ↦ hq.elim (fun hq ↦ .inr (.inl (rng q hq))) .inl, fun q hq hx ↦ hq.elim (fun hq ↦ absurd hx (hno q ⟨_, List.mem_singleton.mpr rfl, hq⟩)) id, fun _ hq ↦ hq, fun b hb q hq ↦ ?_, fun b hb ↦ ?_, ?_, fun st' e hk ha _ ↦ ?_⟩
    · rw [hlv, List.mem_append, hfold]
      exact or_comm
    · by_cases hn : b ∈ v.block size
      · exact .inr (.inr ⟨b, hn, hq⟩)
      · exact hnew b hb hn q hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact .inr hb
      · exact .inl (by simpa using hb)
    · refine List.nodup_append.mpr ⟨?_, (own_nodup h).filter _, fun b hb c hc e ↦ ?_⟩
      · unfold VecHdr.block
        split
        · exact List.nodup_nil
        · exact List.nodup_singleton _
      · subst e
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hc
        have h4 : b ∉ v.block size := by simpa using h4
        have hpos := (own_live h h3).2.2.2.2.1
        rcases hnew b hb h4 b.1 (ProverAsm.Runtime.inRange_self hpos) with hx | hx | ⟨c, hc, hx⟩
        · exact (live_byte h.la (h.own.live b h3) (ProverAsm.Runtime.inRange_self hpos)).2 hx
        · exact ProverAsm.Runtime.not_none_of_some (live_byte h.la (h.own.live b h3) (ProverAsm.Runtime.inRange_self hpos)).1 hx
        · exact h4 (own_eq h h3 (hv c hc) (ProverAsm.Runtime.inRange_self hpos) hx ▸ hc)
    · subst e
      exact cont st' σ'' v' hk ha hraw.1 (by have := hraw.2; rw [fr_add]; exact this) hcap hsz hal hby


/-- **The prover's own `do_reserve_and_handle`** of the `RawVec` at offset `o` of the frame, with `len` of its `cap` elements of `size` bytes in use, for `add` more. -/
theorem grow_step {size : Nat} (hgrow : Runtime.ReserveStopFor Runtime.AllocAbort coreReserveSym size 8 rt Sr) (hSr : Sr + 2888 + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! coreReserveSym) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st')
    {o : Nat} {v : VecHdr} {len add : Nat} (ho : o + 16 ≤ 2888) (w1 : WordAt st.data.dmem (fr m0 o) 8 v.cap.toNat) (w2 : WordAt st.data.dmem (fr m0 (o + 8)) 8 v.ptr.toNat)
    (hv : ∀ b ∈ v.block size, b ∈ own) (hl : len ≤ v.cap.toNat) (hadd : v.cap.toNat ≤ len + add) (hfew : len + add < 2 ^ 52)
    (hdi : reg st.data .rdi = fr m0 o) (hsi : (reg st.data .rsi).toNat = len) (hdx : (reg st.data .rdx).toNat = add) (hcx : (reg st.data .rcx).toNat = 8) (h8 : (reg st.data .r8).toNat = size)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (v' : VecHdr), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (v'.block size ++ own.filter (· ∉ v.block size)) st'.data →
      After m0 rw s0 st coreReserveSym [(o, o + 16)] (own.filter (· ∉ v.block size)) st' → WordAt st'.data.dmem (fr m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (fr m0 (o + 8)) 8 v'.ptr.toNat →
      len + add ≤ v'.cap.toNat → size * v'.cap.toNat < 2 ^ 63 → v'.ptr.toNat % 8 = 0 → BytesAt st'.data.dmem v'.ptr (bytesOf st.data.dmem v.ptr (size * len)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  grow_any H (la := true) (fun v m h1 h2 h3 _ ↦ hgrow σ' v m h1 h2 h3) hSr h hpc hr stop ho w1 w2 hv hl hadd hfew hdi hsi hdx hcx (fun _ ↦ h8) cont

end

#guard_axioms copy_step
#guard_axioms grow_step

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
