module

public import ProverX64V3Clmul.Mle.EqTabSer.Contract
import ProverX64V3Clmul.Mle.EqTabSer.Facts

/-!
# `eq_table_serial` as one call into the runtime (x86-64)

`TabPost.around`: the whole call of `eq_table_serial`, its own stack and the result's place too, in the form of a contract of the runtime (`RtPost`): one new block, and the result's bytes written.
-/

namespace ProverX64V3Clmul.Mle.EqTabSer

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {r : List E} {m m' : MachineData}

/-- **The call as one of the runtime's**: `buf` is the new block, with the table; the three words of the `Vec` are at RDI. -/
theorem TabPost.around (hpre : TabPre rt S σ r m) (hgot : GotApart (reg m .rdi) 24) (h : TabPost rt S σ r m m') :
    m'.df = false ∧ ∃ (buf : BitVec 64) (σ' : RtState), RtPost rt (S + frameSize) σ σ' (InRange (reg m .rdi) 24) m m' ∧ σ'.live = (buf, 24 * 2 ^ r.length) :: σ.live ∧
      (∀ q, InRange buf (24 * 2 ^ r.length) q → σ.own q ∨ (m.dmem.get? q).isNone) ∧ (∀ q, InRange (reg m .rdi) 24 q → ¬ σ'.own q) ∧ buf ≠ 0 ∧ buf.toNat % 8 = 0 ∧
      WordAt m'.dmem (reg m .rdi) 8 (2 ^ r.length) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 buf.toNat ∧ WordAt m'.dmem (reg m .rdi + 16#64) 8 (2 ^ r.length) ∧
      ∀ x < 2 ^ r.length, EAt m'.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x) := by
  obtain ⟨hsv, hdf, buf, w0, w8, w16, hval, hb0, m1, m2, σ', -, hsp1, hs01, hk01, ⟨hR, hcase, -⟩, hk2, hs2⟩ := h
  obtain ⟨⟨hst1, hst2, hst3⟩, hinv, hla, hoff, hgs, hgo⟩ := hpre.rt
  obtain ⟨-, hH, hal, hlive⟩ := hcase.resolve_left fun h ↦ hb0 h.1
  obtain ⟨-, hinv2, hla2, hs12, hown2, hgs2, hthr⟩ := hR
  have hfs : frameSize = 64 := rfl
  have hR64 := (rspOf m).isLt
  have eB : (rspOf m - BitVec.ofNat 64 (S + frameSize)).toNat = (rspOf m).toNat - (S + frameSize) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eF : (rspOf m - BitVec.ofNat 64 frameSize).toNat = (rspOf m).toNat - frameSize := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eF' : (rspOf m - BitVec.ofNat 64 frameSize - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - frameSize - S := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), eF]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), eF]
  have stk : ∀ q, Stk S m q ↔ (rspOf m).toNat - (S + frameSize) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := fun q ↦ by
    show InRange _ _ q ↔ _
    rw [inRange_iff (by rw [eB]; omega), eB]
    omega
  have stkR : ∀ q, Stk S m q → scratchRet m (S + frameSize) q := fun q hq ↦ by
    unfold scratchRet
    rw [inRange_iff (by rw [eB]; omega), eB]
    have := (stk q).mp hq
    omega
  have frS : ∀ q, Frame m q → Stk S m q := fun q hq ↦ by
    have hq : InRange (rspOf m - BitVec.ofNat 64 frameSize) frameSize q := hq
    rw [inRange_iff (by rw [eF]; omega), eF] at hq
    exact (stk q).mpr (by omega)
  have scS : ∀ q, scratch m1 S q → Stk S m q := fun q hq ↦ by
    unfold scratch at hq
    rw [hsp1, inRange_iff (by rw [eF']; omega), eF'] at hq
    exact (stk q).mpr (by omega)
  have ex : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, InRange a n q → ∃ i < n, q = a + BitVec.ofNat 64 i := fun {a n q} hq ↦
    ⟨(q - a).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have hsome : ∀ {d : DataMem} {q : BitVec 64}, (d.get? q).isSome → ¬ (d.get? q).isNone := fun h h' ↦ by rw [Option.isNone_iff_eq_none] at h'; rw [h'] at h; cases h
  have hnone : ∀ q, (m1.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq ↦ by
    by_contra hx
    exact hsome (hk01 q (by simpa [Option.isSome_iff_ne_none, Option.isNone_iff_eq_none] using hx)) hq
  have smap : ∀ q, Stk S m q → (m.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ex hq
    exact hst3 i (by omega)
  have omap : ∀ q, InRange (reg m .rdi) 24 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ex hq
    exact ⟨hpre.out.1 i hi, hpre.out.2.2.2 i hi⟩
  have hbuf : ∀ q, InRange buf (24 * 2 ^ r.length) q → (σ.own q ∨ (m1.dmem.get? q).isNone) ∧ ¬ σ'.own q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ex hq
    obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
    exact ⟨h1.imp_right fun h ↦ h.resolve_right id, h2⟩
  -- A byte that the runtime has afterwards is none that the code wrote.
  have nown : ∀ q, σ'.own q → ¬ Stk S m q ∧ ¬ InRange (reg m .rdi) 24 q ∧ ¬ InRange buf (24 * 2 ^ r.length) q := fun q hq ↦ by
    have h1 : σ.own q ∨ (m.dmem.get? q).isNone := (hown2 q hq).imp_right fun h ↦ hnone q (h.resolve_right id)
    exact ⟨fun h ↦ h1.elim (hoff q (stkR q h)) (hsome (smap q h)), fun h ↦ h1.elim (omap q h).2 (hsome (omap q h).1), fun h ↦ (hbuf q h).2 hq⟩
  have same2 : ∀ q, ¬ Stk S m q → ¬ InRange (reg m .rdi) 24 q → ¬ InRange buf (24 * 2 ^ r.length) q → m'.dmem.get? q = m2.dmem.get? q := fun q h1 h2 h3 ↦ hs2 q fun h ↦ h.elim h1 fun h ↦ h.elim h2 h3
  have hl2 : (buf, 24 * 2 ^ r.length) ∈ σ'.live := hlive ▸ List.mem_cons_self
  have h8 : 8 ≤ 24 * 2 ^ r.length := by have := Nat.two_pow_pos r.length; omega
  refine ⟨hdf, buf, σ', ⟨⟨hsv.1, fun q hq ↦ hsv.2 q fun h ↦ hq (.inl h)⟩, rt.inv_frame _ _ _ hinv2 fun q hq ↦ ?_, ⟨hla2.1, hla2.2.1, fun b hb ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨fun l hl ↦ ?_, hgs2.2⟩, hthr⟩, hlive, fun q hq ↦ (hbuf q hq).1.imp_right (hnone q),
    fun q hq hx ↦ (nown q hx).2.1 hq, hb0, hal 3 (by decide) h8, w0, w8, w16, hval⟩
  · obtain ⟨a1, a2, a3⟩ := nown q hq
    exact same2 q a1 a2 a3
  · obtain ⟨b1, b2⟩ := hla2.2.2 b hb
    exact ⟨fun i hi ↦ hk2 _ (b1 i hi), b2⟩
  · have n1 : ¬ σ.own q := fun h ↦ hq (.inl h)
    have n2 : ¬ Stk S m q := fun h ↦ hq (.inr (.inl h))
    have n3 : ¬ InRange (reg m .rdi) 24 q := fun h ↦ hq (.inr (.inr (.inl h)))
    have n4 : ¬ (m.dmem.get? q).isNone := fun h ↦ hq (.inr (.inr (.inr h)))
    have n5 : ¬ (m1.dmem.get? q).isNone := fun h ↦ n4 (hnone q h)
    rw [same2 q n2 n3 fun h ↦ (hbuf q h).1.elim n1 n5, hs12 q fun h ↦ h.elim n1 fun h ↦ h.elim (fun h ↦ n2 (scS q h)) fun h ↦ h.elim id n5]
    exact hs01 q fun h ↦ n2 (frS q h)
  · exact (hown2 q hq).imp_right fun h ↦ .inl (hnone q (h.resolve_right id))
  · obtain ⟨g1, g2, g3⟩ := hgs2.1 l hl
    refine ⟨g1.of_agree fun i hi ↦ same2 _ (fun h ↦ hgo l hl i hi (stkR _ h)) (fun h ↦ hgot l hl i hi h) (fun h ↦ hgs2.2.1 _ hl2 l hl i hi h), g2, g3⟩

end

#guard_axioms TabPost.around

end ProverX64V3Clmul.Mle.EqTabSer
