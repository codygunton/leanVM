module

public import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.Grow
import all ProverAsm.Bus.X64.Products.Kit.Grow
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Sort.Move
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Bus.X64.LayoutTables.Extend.Entry
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# `memcpy` from one place of the frame to another
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {n : Nat}

omit [Host] in
/-- A word whose bytes were copied. -/
theorem word_moved {d d' : DataMem} {a b : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (he : ∀ i < 8, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' b 8 v :=
  ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt (ProverAsm.Bus.X64.Sort.usizeAt_moves _ _ _ _ _ (ProverAsm.Bus.X64.usizeAt_of_wordAt h (h.2 ▸ wordOf_lt_pow _ _ 8)) he)

/-- **`memcpy`** of `n` bytes from the offset `o` of the frame to the offset `o'`. -/
theorem frame_copy (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 3184 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines own st.data)
    {o o' : Nat} (h0 : 0 < n) (ho : o + n ≤ 3072) (ho' : o' + n ≤ 3072) (hd : o + n ≤ o' ∨ o' + n ≤ o) (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = gf m0 o')
    (hsi : reg st.data .rsi = gf m0 o) (hdx : (reg st.data .rdx).toNat = n) (hs : Reaches s0 st)
    (cont : ∀ st', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own st'.data → After m0 rw s0 st "memcpy" [(o', o' + n)] own st' →
      (∀ i < n, st'.data.dmem.get? (gf m0 o' + BitVec.ofNat 64 i) = st.data.dmem.get? (gf m0 o + BitVec.ofNat 64 i)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have w1 : NoWrap (gf m0 o) n := gf_wrap H ho
  have w2 : NoWrap (gf m0 o') n := gf_wrap H ho'
  have hst := stack_wrap H h.rsp hSr
  have i1 : ∀ {o}, o + n ≤ 3072 → ∀ q, InRange (gf m0 o) n q → scratchRet m0 S q ∧ ¬ scratchRet st.data Sr q := fun {o} ho q hq ↦ by
    obtain ⟨i, hi, rfl, -, -⟩ := gf_in hq ho
    exact ⟨gf_slot H hi, gf_ret H h.rsp hSr hi⟩
  have hdp := H.depth
  have hr8 : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (depth m0 + 8) := h.rsp
  have stk : ∀ q, InRange (rspOf st.data) 8 q → scratchRet m0 S q := fun q hq ↦ by
    have h1 := H.rsp
    have h2 := H.room
    have e : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [hr8, H.sub (by omega)]
    have := (inRange_iff (show NoWrap (rspOf st.data) 8 by unfold NoWrap; omega)).mp hq
    exact H.stkR.mpr (by omega)
  have nret : ∀ q, InRange (rspOf st.data) 8 q → scratchRet st.data Sr q := fun q hq ↦ by
    have h1 := H.rsp
    have h2 := H.room
    have e : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [hr8, H.sub (by omega)]
    have h3 := (inRange_iff (show NoWrap (rspOf st.data) 8 by unfold NoWrap; omega)).mp hq
    have e' : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf st.data).toNat - Sr := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratchRet
    rw [inRange_iff (by rw [e']; omega), e']
    omega
  refine pure_step H hcpy hSr h hpc (fun hrt hcr ↦ ?_) hs (kp := own) (X := InRange (gf m0 o') n) (V := fun _ ↦ False) (L := [(o', o' + n)]) (fun b hb ↦ hb) (fun m' hq ↦ ?_) (fun q hq ↦ ?_) fun st' hq hk ha _ ↦ ?_
  · refine ⟨?_, hrt.1, hcr, Runtime.DataOk.of_inv hrt.2.1 fun q hq ↦ ?_⟩
    · unfold MemcpyPre
      simp only [hdi, hsi, hdx]
      refine ⟨⟨Nat.zero_le _, hrt.1.2.1, fun i hi ↦ ?_⟩, fun i hi ↦ h.stk_map H (i1 ho' _ (inRange_lt' hi)).1, fun i hi ↦ h.stk_map H (i1 ho _ (inRange_lt' hi)).1, w2, w1, ?_, ?_⟩
      · rw [show rspOf st.data - BitVec.ofNat 64 0 = rspOf st.data from BitVec.sub_zero _]
        exact h.stk_map H (stk _ (inRange_lt' hi))
      · refine Fragment.apart_of_disjoint h0 h0 w2 w1 fun q h1 h2 ↦ ?_
        obtain ⟨i, hi, e1, h3, h4⟩ := gf_in h1 ho'
        obtain ⟨i', hi', e2, h5, h6⟩ := gf_in h2 ho
        have a1 := H.gf_nat (o := i) (by omega)
        have a2 := H.gf_nat (o := i') (by omega)
        rw [← e1] at a1
        rw [← e2] at a2
        omega
      · refine Fragment.apart_of_disjoint h0 (by decide) w2 (by have := hrt.1.2.1; unfold NoWrap; omega) fun q h1 h2 ↦ (i1 ho' q h1).2 (nret q h2)
    · unfold CopyMem at hq
      rw [hdi, hdx] at hq
      exact hq.elim (fun hq hx ↦ h.stk_rt H (i1 ho' q hq).1 (.inl hx)) fun hq ↦ hrt.2.2.2.1 q hq
  · obtain ⟨⟨⟨d, ⟨-, -, hsm, hsv⟩, hd⟩, hkd⟩, hdf⟩ := hq
    rw [hdi, hdx] at hsm
    have hsv' : Saved st.data m' := ⟨hsv.1, hkd⟩
    exact ⟨hsv', fun q hq ↦ (hd q fun hx ↦ hq (.inl hx)).trans (hsm q fun hx ↦ hq (.inr hx)), hdf⟩
  · obtain ⟨i, hi, e, h3, h4⟩ := gf_in hq ho'
    exact .inl ⟨i, hi, e, _, List.mem_singleton_self _, h3, h4⟩
  · obtain ⟨⟨⟨d, ⟨-, hby, -, -⟩, hd⟩, -⟩, -⟩ := hq
    rw [hdi, hsi, hdx] at hby
    refine cont st' hk ha fun i hi ↦ ?_
    rw [hd _ fun hx ↦ (i1 ho' _ (inRange_lt' hi)).2 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))]
    have hm := h.stk_map H (i1 ho _ (inRange_lt' hi)).1
    have hi' : i < (NativeRustcX64.bytesOf st.data.dmem (gf m0 o) n).length := by simpa [NativeRustcX64.bytesOf] using hi
    rw [hby i hi']
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
    rw [hv]
    rfl

end

#guard_axioms frame_copy

end ProverAsm.Bus.X64.Products.Kit
