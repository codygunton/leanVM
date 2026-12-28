module

public import ProverX64V3Clmul.Hints.LogMiss.Ctx

/-!
# `GPow::log_miss`: the stack and the constants along the run, and a callee's precondition

- `Ctx.*`: the entry's precondition by name, and its stack as numbers.
- `HintsConsts.solid`, `ConstsOff.not_in`: a byte of the read-only constants is mapped, not the
  runtime's, off the stack and off the regions `ConstsOff` names.
- `Carry.stk`, `Carry.cst`: no byte of the entry's stack, nor of the constants, was given to the
  runtime (`Gg`), nor is the runtime's along the run.
- `Carry.rtpre`, `Carry.consts`, `Carry.heapOk`, `Carry.gpowPre`: at the frame's base, the
  runtime's precondition, the constants and `GPowPre` for a callee with `S + extendFrame` bytes of
  stack.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints

public section

/-! ## The constants -/

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- `FROBENIUS`' 6144 bytes are mapped. -/
theorem FrobeniusAt.mapped {d : DataMem} {a q : BitVec 64} (h : Field.Inv.FrobeniusAt d a)
    (hq : InRange a 6144 q) : (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  have hj : i / 2048 < 3 := by omega
  have hw : i % 2048 / 8 < 256 := by omega
  have hb := h (i / 2048) hj (i % 2048 / 8) hw (i % 8) (by simp; omega)
  have e : a + BitVec.ofNat 64 (2048 * (i / 2048)) + BitVec.ofNat 64 (8 * (i % 2048 / 8)) +
      BitVec.ofNat 64 (i % 8) = a + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e] at hb
  rw [hb]; rfl

/-- **A byte of the constants**: mapped, not the runtime's, off the call's stack. -/
theorem HintsConsts.solid {σ : RtState} {m : MachineData} {S : Nat} (h : HintsConsts σ m S)
    (hsnw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8)) {q : BitVec 64} (hq : ConstByte q) :
    ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q := by
  obtain ⟨hl, hf, hfa⟩ := h
  rcases hq with ⟨l, hlm, hin⟩ | hin | hin
  · obtain ⟨hb, -, hnw, hap, hown⟩ := hl l hlm
    obtain ⟨i, hi, rfl⟩ := inRange_elim hin
    exact ⟨hown i hi, by rw [hb i (by simp [Field.Inv.spillBytes]; omega)]; rfl,
      fun hs ↦ not_in_of_apart hap hnw hsnw hs (inRange_off0 hi)⟩
  · obtain ⟨hnw, hap, hown⟩ := hfa
    obtain ⟨i, hi, he⟩ := inRange_elim hin
    exact ⟨he ▸ hown i hi, FrobeniusAt.mapped hf.1 hin, fun hs ↦ not_in_of_apart hap hnw hsnw hs hin⟩
  · obtain ⟨hm, hnw, hap, hown⟩ := hf.2.1
    obtain ⟨i, hi, rfl⟩ := inRange_elim hin
    exact ⟨hown i hi, hm i hi, fun hs ↦ not_in_of_apart hap hnw hsnw hs hin⟩

/-- The constants' bytes are none of a region `ConstsOff` names. -/
theorem ConstsOff.not_in {σ : RtState} {m : MachineData} {S : Nat} (hc : HintsConsts σ m S)
    {rs : List Region} (ho : ConstsOff rs) {r : Region} (hr : r ∈ rs) (hnw : NoWrap r.1 r.2)
    {q : BitVec 64} (hq : ConstByte q) : ¬ InRange r.1 r.2 q := by
  obtain ⟨hl, hf, hfa⟩ := hc
  rcases hq with ⟨l, hlm, hin⟩ | hin | hin
  · exact not_in_of_apart ((ho r hr).1 l hlm).symm hnw (hl l hlm).2.2.1 hin
  · exact not_in_of_apart (ho r hr).2.1.symm hnw hfa.1 hin
  · exact not_in_of_apart (ho r hr).2.2.symm hnw hf.2.1.2.1 hin

/-- `bounded_dlog`'s table, once built. -/
theorem DlogTableAt.built {σ : RtState} {d : DataMem} {tb : Option GPowHdr} (h : DlogTableAt σ d tb)
    {g : GPowHdr} (hg : tb = some g) : TableBuilt σ d g := by
  subst hg
  exact h.2.2.2.2.2

end

/-! ## The entry's facts -/

public section

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {d : MachineData}

end Carry

end

end ProverX64V3Clmul.Hints.LogMissProof
