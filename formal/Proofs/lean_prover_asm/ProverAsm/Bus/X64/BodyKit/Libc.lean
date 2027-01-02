module

public import ProverAsm.Bus.X64.BodyKit.Transcript
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The body's calls of the C library besides the allocator's

- `tls_step`: `__tls_get_addr` through its PLT entry, for a `tls_index` whose offset is zero: RAX is the thread's block.
- `memcpy_step`: `memcpy` to the start of a held block.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut

public section

variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {t a : BitVec 64}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **`__tls_get_addr`** of a `tls_index` with the offset zero. -/
theorem tls_step (htls : TlsGetAddrSpec rt Sr t) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + LocalArea.bytes + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT") (ht : TlsIndexAt st.data.dmem (reg st.data .rdi))
    (hr : Reaches s0 st)
    (cont : ∀ st' σ'', reg st'.data .rax = t → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own st'.data →
      After m0 rw s0 ⟨st.data, Kraken.label! "__tls_get_addr"⟩ "__tls_get_addr" [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have e := hplt st.data (h.run.1.2.2.1 "__tls_get_addr" (by decide +kernel)).1
  rw [show ("__tls_get_addr" ++ "@PLT" : Label) = "__tls_get_addr@PLT" from by decide, ← hpc] at e
  refine (eventually_reaches e).bind fun st1 ⟨e1, hr1⟩ ↦ ?_
  subst e1
  refine rt_step H (htls σ') hSr h rfl (fun h1 h2 ↦ ⟨h1, ht.1, ht.2.1, h2⟩) (hr.trans hr1) fun m' ⟨⟨σ'', hp, hlv, hax, hh⟩, hdf⟩ ↦ ?_
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
    fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
  subst e
  refine cont st' σ'' ?_ hk (hf ▸ ha)
  rw [hax, ht.2.2.2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **`memcpy`** of `n` bytes from `a` to the start of a held block. -/
theorem memcpy_step (hcpy : MemcpySpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own)
    (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = b.1) (hsi : reg st.data .rsi = a) (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hn : n ≤ b.2) (hsm : Mapped st.data.dmem a n)
    (hsw : NoWrap a n) (hap : Apart b.1 n a n) (hr : Reaches s0 st)
    (cont : ∀ st', BytesAt st'.data.dmem b.1 (bytesOf st.data.dmem a n) → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st'.data →
      After m0 rw s0 st "memcpy" [] (own.filter (· ∉ [b])) st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.depth
  obtain ⟨hm, hw, -, -, hpos, -⟩ := own_live h hb
  have hst := stack_wrap H h.rsp hSr
  have hsub : ∀ q, InRange b.1 n q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hn
  have hoff : ∀ q, InRange b.1 n q → ¬ scratchRet st.data Sr q := fun q hq hx ↦ h.own_stk H hb (hsub q hq) (callee_off H h hSr hx)
  have top : ∀ i < 8, rspOf st.data + BitVec.ofNat 64 i = rspOf st.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 (Sr + i) := fun i _ ↦ by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have wb : NoWrap b.1 n := by unfold NoWrap at hw ⊢; omega
  refine pure_step H hcpy hSr h hpc (fun hrt hcr ↦ ?_) hr (L := []) (X := InRange b.1 n) (V := fun _ ↦ False) (kp := own.filter (· ∉ [b])) (fun c hc ↦ (List.mem_filter.mp hc).1) (fun m' hq ↦ ?_)
    (fun q hq ↦ .inr (.inr ⟨b, hb, fun hc ↦ by simp at hc, hsub q hq⟩)) fun st' hq hk ha _ ↦ ?_
  · refine ⟨?_, hrt.1, .of_rt hcr hrt fun q hq ↦ ?_⟩
    · unfold MemcpyPre
      simp only [hdi, hsi, hdx]
      refine ⟨⟨Nat.zero_le _, hrt.1.2.1, fun i hi ↦ ?_⟩, fun i hi ↦ hm i (by omega), hsm, wb, hsw, hap, ?_⟩
      · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, top i (by omega)]
        exact hrt.1.2.2 _ (by omega)
      · refine Fragment.apart_of_disjoint h0 (by decide) wb (by unfold NoWrap; exact hrt.1.2.1) fun q hq hx ↦ hoff q hq ?_
        obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
        rw [top i hi]
        exact inRange_lt' (by omega)
    · rw [hdi, hdx] at hq
      exact (live_byte h.la (h.own.live b hb) (hsub q hq)).2
  · obtain ⟨⟨⟨d, hp, hs⟩, hkp⟩, hdf⟩ := hq
    unfold MemcpyPost at hp
    simp only [hdi, hsi, hdx] at hp
    obtain ⟨-, -, h3, h4⟩ := hp
    exact ⟨⟨h4.1, hkp⟩, fun q hq ↦ (hs q fun hx ↦ hq (.inl hx)).trans (h3 q fun hx ↦ hq (.inr hx)), hdf⟩
  · refine cont st' (fun i hi ↦ ?_) hk ha
    obtain ⟨⟨⟨d, hp, hs⟩, -⟩, -⟩ := hq
    unfold MemcpyPost at hp
    simp only [hdi, hsi, hdx] at hp
    have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
    refine (hs _ fun hx ↦ hoff _ (inRange_lt' hi') ?_).trans (hp.2.1 i hi)
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega

end

#guard_axioms tls_step
#guard_axioms memcpy_step

end ProverAsm.Bus.X64.BodyKit
