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

/-- The constants' bytes are none of `TABLE`'s. -/
theorem ConstsOffTable.not_in {σ : RtState} {m : MachineData} {S : Nat} (hc : HintsConsts σ m S)
    (hct : ConstsOffTable) (hnw : NoWrap (addrOf tableLabel) tableBytes) {q : BitVec 64}
    (hq : ConstByte q) : ¬ InRange (addrOf tableLabel) tableBytes q := by
  obtain ⟨hl, hf, hfa⟩ := hc
  rcases hq with ⟨l, hlm, hin⟩ | hin | hin
  · exact not_in_of_apart (hct.1 l hlm).symm hnw (hl l hlm).2.2.1 hin
  · exact not_in_of_apart hct.frob.symm hnw hfa.1 hin
  · exact not_in_of_apart hf.2.2 hnw hf.2.1.2.1 hin

/-- The constants with the runtime in `σ'`, none of their bytes its. -/
theorem HintsConsts.own {σ σ' : RtState} {m : MachineData} {S : Nat} (h : HintsConsts σ m S)
    (ho : ∀ q, ConstByte q → ¬ σ'.own q) : HintsConsts σ' m S := by
  obtain ⟨hl, hf, hfa⟩ := h
  refine ⟨fun l hlm ↦ ?_, ⟨hf.1, ⟨hf.2.1.1, hf.2.1.2.1, hf.2.1.2.2.1, fun i hi ↦ ho _ (.inr (.inr (inRange_off0 hi)))⟩,
    hf.2.2⟩, hfa.1, hfa.2.1, fun i hi ↦ ho _ (.inr (.inl (inRange_off0 hi)))⟩
  obtain ⟨hb, hal, hnw, hap, -⟩ := hl l hlm
  exact ⟨hb, hal, hnw, hap, fun i hi ↦ ho _ (.inl ⟨l, hlm, inRange_off0 hi⟩)⟩

/-- `bounded_dlog`'s table, once built. -/
theorem DlogTableAt.built {σ : RtState} {d : DataMem} {tb : Option GPowHdr} (h : DlogTableAt σ d tb)
    {g : GPowHdr} (hg : tb = some g) : TableBuilt σ d g := by
  subst hg
  exact h.2.2.2.2.2

omit [Kraken.Labels] in
/-- A disjoint list with its head region shrunk. -/
theorem Disjoint.shrink_head {r r' : Region} {rs : List Region} (h : Disjoint (r :: rs))
    (h1 : r.1.toNat ≤ r'.1.toNat) (h2 : r'.1.toNat + r'.2 ≤ r.1.toNat + r.2) :
    Disjoint (r' :: rs) := by
  obtain ⟨hw, hp⟩ := h
  rw [List.pairwise_cons] at hp
  refine ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hp.2⟩⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · have := hw r List.mem_cons_self
      unfold NoWrap at this ⊢; omega
    · exact hw b (List.mem_cons_of_mem _ hb)
  · have := hp.1 b hb
    unfold Apart at this ⊢; omega

end

/-! ## The entry's facts -/

public section

variable [Kraken.Labels] {c : Call}

namespace Ctx

variable (C : Ctx c)
include C

theorem rtpre : RtPre c.rt c.N c.σ0 c.m0 := C.pre.1
theorem df0 : c.m0.df = false := C.pre.2.1
theorem align : (rspOf c.m0).toNat % 16 = 8 := C.pre.2.2.1
theorem consts : HintsConsts c.σ0 c.m0 c.N := C.pre.2.2.2.1
theorem gp0 : GPowAt c.m0.dmem c.a c.h0 c.t0 := C.pre.2.2.2.2.1
theorem inv0 : c.t0.Inv := C.pre.2.2.2.2.2.1
theorem heap : HeapOk c.σ0 c.m0 c.N (c.a, gpowBytes) c.old := C.pre.2.2.2.2.2.2.1
theorem coff0 : ConstsOff ((c.a, gpowBytes) :: c.old) := C.pre.2.2.2.2.2.2.2
theorem disj0 : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: c.old) := C.heap.2.2.1

theorem stk_noWrap : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.N) (c.N + 8) := C.disj0.1 _ List.mem_cons_self

theorem a_noWrap : NoWrap c.a gpowBytes := C.disj0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem stk_iff {q : BitVec 64} :
    scratchRet c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 :=
  scratchRet_iff C.T C.top

theorem F_toNat : c.F.toNat = (rspOf c.m0).toNat - 48 :=
  toNat_sub_of_le (S := 48) (by have := C.T; simp only [Call.N, extendFrame, logMissFrame] at this; omega)

/-- The callees' stack is inside the entry's. -/
theorem in_stk {m : MachineData} (hr : rspOf m = c.F) {q : BitVec 64}
    (hq : scratchRet m c.n q) : scratchRet c.m0 c.N q := by
  have hT := C.T
  have hF := C.F_toNat
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  rw [scratchRet_iff (by rw [hr, hF]; simp only [Call.n, extendFrame]; omega)
    (by rw [hr, hF]; omega), hr, hF] at hq
  rw [C.stk_iff]
  simp only [Call.n, Call.N, extendFrame, logMissFrame] at hq ⊢
  omega

/-- A byte of the entry's stack: mapped at the entry, not the runtime's, and none of the `GPow`'s
nor of an old block's. -/
theorem stk {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    (c.m0.dmem.get? q).isSome ∧ ¬ c.σ0.own q ∧ ¬ InRange c.a gpowBytes q ∧ ¬ InRegions c.old q := by
  refine ⟨?_, C.rtpre.2.2.2.1 q hq, fun h ↦ ?_, fun ⟨b, hb, h⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact C.rtpre.1.2.2 i hi
  · exact not_in_of_apart (List.rel_of_pairwise_cons C.disj0.2 List.mem_cons_self) C.stk_noWrap
      C.a_noWrap h hq
  · exact not_in_of_apart
      (List.rel_of_pairwise_cons C.disj0.2 (List.mem_cons_of_mem _ hb)) C.stk_noWrap
      (C.disj0.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) h hq

end Ctx

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {d : MachineData}

/-- A byte the runtime owns along the run was the runtime's, unmapped, or given to it. -/
theorem own_gg (cr : Carry c σ h t tb d) {q : BitVec 64} (ho : σ.own q) :
    c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ Gg c tb q :=
  cr.fr.2.2.2.2.1 q ho

/-- **A byte of the entry's stack**: none given to the runtime, not its, mapped. -/
theorem stk (C : Ctx c) (cr : Carry c σ h t tb d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    ¬ Gg c tb q ∧ ¬ σ.own q ∧ (d.dmem.get? q).isSome := by
  obtain ⟨hm, ho, ha, hold⟩ := C.stk hq
  have hg : ¬ Gg c tb q := by
    rintro (h' | (h' | h' | h') | h' | ⟨g, hg, h'⟩)
    · exact ha h'
    · exact ho h'
    · exact not_isNone_of_isSome hm h'
    · exact hold h'
    · exact not_in_of_apart C.toff cr.tab.2.1 C.stk_noWrap hq h'
    · obtain ⟨b, hb, hin⟩ := h'
      exact not_in_of_apart (cr.tbstk g hg b hb) ((DlogTableAt.built cr.tab hg).2.2.1 b hb).2.2
        C.stk_noWrap hq hin
  refine ⟨hg, fun h' ↦ ?_, cr.kept q (fun h ↦ h.elim ho hold) hm⟩
  rcases cr.own_gg h' with h' | h' | h'
  · exact ho h'
  · exact not_isNone_of_isSome hm h'
  · exact hg h'

/-- **The `GPow`'s bytes** stay data memory. -/
theorem a_mapped (C : Ctx c) (cr : Carry c σ h t tb d) : Mapped d.dmem c.a gpowBytes := fun i hi ↦
  cr.kept _ (fun hq ↦ hq.elim (C.heap.2.2.2.1 _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩) fun ⟨b, hb, h⟩ ↦
    not_in_of_apart (List.rel_of_pairwise_cons C.disj0.2.of_cons hb) C.a_noWrap
      (C.disj0.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) h (inRange_off0 hi)) (C.heap.2.1 i hi)

/-- **A byte of the constants**: none given to the runtime, not its, mapped at the entry, off the
entry's stack. -/
theorem cst (C : Ctx c) (cr : Carry c σ h t tb d) {q : BitVec 64} (hq : ConstByte q) :
    ¬ Gg c tb q ∧ ¬ σ.own q ∧ (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.N q := by
  obtain ⟨ho, hm, hs⟩ := HintsConsts.solid C.consts C.stk_noWrap hq
  have hg : ¬ Gg c tb q := by
    rintro (h' | (h' | h' | ⟨b, hb, h'⟩) | h' | ⟨g, hg, b, hb, h'⟩)
    · exact ConstsOff.not_in C.consts C.coff0 List.mem_cons_self C.a_noWrap hq h'
    · exact ho h'
    · exact not_isNone_of_isSome hm h'
    · exact ConstsOff.not_in C.consts C.coff0 (List.mem_cons_of_mem _ hb)
        (C.disj0.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) hq h'
    · exact ConstsOffTable.not_in C.consts C.ct cr.tab.2.1 hq h'
    · have hbt := DlogTableAt.built cr.tab hg
      exact ConstsOff.not_in C.consts hbt.2.2.2.2 hb (hbt.2.2.1 b hb).2.2 hq h'
  refine ⟨hg, fun h' ↦ ?_, hm, hs⟩
  rcases cr.own_gg h' with h' | h' | h'
  · exact ho h'
  · exact not_isNone_of_isSome hm h'
  · exact hg h'

/-- A byte neither the runtime's at the entry, nor on its stack, nor given: as at the entry. -/
theorem get_eq (cr : Carry c σ h t tb d) {q : BitVec 64} (ho : ¬ c.σ0.own q)
    (hs : ¬ scratchRet c.m0 c.N q) (hg : ¬ Gg c tb q) (hm : (c.m0.dmem.get? q).isSome) :
    d.dmem.get? q = c.m0.dmem.get? q :=
  cr.fr.get_eq ho (fun h' ↦ hs (by unfold scratch InRange at h'; unfold scratchRet InRange; omega))
    hg hm

/-- **The runtime's precondition at the frame's base**, for a callee with `S + extendFrame` bytes
of stack. -/
theorem rtpre (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) : RtPre c.rt c.n σ d := by
  have hT := C.T
  have hF := C.F_toNat
  have htop := C.top
  simp only [Call.N, extendFrame, logMissFrame] at hT
  refine ⟨⟨by rw [hr, hF]; simp only [Call.n, extendFrame]; omega, by rw [hr, hF]; omega,
    fun i hi ↦ (cr.stk C (C.in_stk hr (inRange_off0 hi))).2.2⟩, cr.fr.2.1, cr.fr.2.2.1,
    fun q hq ↦ (cr.stk C (C.in_stk hr hq)).2.1, cr.fr.2.2.2.2.2.1,
    fun l hl i hi hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (C.in_stk hr hq)⟩

/-- **The constants at the frame's base**, for a callee with `S + extendFrame` bytes of stack. -/
theorem consts (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) :
    HintsConsts σ d c.n := by
  have hT := C.T
  have hF := C.F_toNat
  simp only [Call.N, extendFrame, logMissFrame] at hT
  refine HintsConsts.own (HintsConsts.of_agree C.consts (fun q hq ↦ ?_) C.T
    (by rw [hr, hF]; simp only [Call.n, extendFrame]; omega)
    (by rw [hr, hF]; simp only [Call.n, Call.N, extendFrame, logMissFrame]; omega)
    (by rw [hr, hF]; omega)) fun q hq ↦ (cr.cst C hq).2.1
  obtain ⟨hg, -, hm, hs⟩ := cr.cst C hq
  exact cr.get_eq (HintsConsts.solid C.consts C.stk_noWrap hq).1 hs hg hm

/-- **The `GPow` and its blocks, for a callee** at the frame's base. -/
theorem heapOk (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) :
    HeapOk σ d c.n (c.a, gpowBytes) (h.blocks t) := by
  have hT := C.T
  have hF := C.F_toNat
  simp only [Call.N, extendFrame, logMissFrame] at hT
  have hs0 : (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat = (rspOf c.m0).toNat - c.N :=
    KeccakGkr.toNat_sub_of_le C.T
  have hs1 : (rspOf d - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.N := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hF]; simp only [Call.n, extendFrame]; omega), hr, hF]
    simp only [Call.n, Call.N, extendFrame, logMissFrame]; omega
  refine ⟨cr.live, cr.a_mapped C,
    Disjoint.shrink_head cr.disj ?_ ?_, cr.own, C.heap.2.2.2.2⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat ≤ (rspOf d - BitVec.ofNat 64 c.n).toNat
    rw [hs0, hs1]
  · show (rspOf d - BitVec.ofNat 64 c.n).toNat + (c.n + 8) ≤
      (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat + (c.N + 8)
    rw [hs0, hs1]; simp only [Call.n, Call.N, extendFrame, logMissFrame]; omega

/-- **`GPowPre` at the frame's base**, for a callee with `S + extendFrame` bytes of stack. -/
theorem gpowPre (C : Ctx c) (cr : Carry c σ h t tb d) (hr : rspOf d = c.F) (hdf : d.df = false)
    (hrdi : reg d .rdi = c.a) : GPowPre c.rt c.n σ h t d := by
  rw [GPowPre, hrdi]
  have hT := C.T
  have hF := C.F_toNat
  have hal := C.align
  simp only [Call.N, extendFrame, logMissFrame] at hT
  refine ⟨cr.rtpre C hr, hdf, by rw [hr, hF]; omega, cr.consts C hr, cr.gp, cr.inv, cr.heapOk C hr,
    fun r hr' ↦ ?_⟩
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact C.coff0 _ List.mem_cons_self
  · exact cr.coff r hr'

end Carry

end

end ProverX64V3Clmul.Hints.LogMissProof
