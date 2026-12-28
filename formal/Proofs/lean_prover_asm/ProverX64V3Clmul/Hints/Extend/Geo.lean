module

public import ProverX64V3Clmul.Hints.Extend.Stored

/-!
# `GPow::extend`: the regions of the loop's walks, as numbers

`Geo`: the frame, the `GPow`, the strides' block and the lookup, as numbers, pairwise apart. The
walks' environments name the frame, the `GPow`, strides elements and the lookup; `Geo` gives that
they are data memory, do not wrap and are apart.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters

public section

variable [Host] {c : Call}

/-- **The regions as numbers**: `R` the entry's RSP, `N` the stack, `A` the `GPow`, `B` the
strides' block of `8 cap` bytes, `Lk` the lookup. -/
structure Geo (R N A B cap Lk : Nat) : Prop where
  T : N ≤ R
  top : R + 8 ≤ 2 ^ 64
  N_ge : 192 ≤ N
  a_nw : A + gpowBytes ≤ 2 ^ 64
  b_nw : B + 8 * cap ≤ 2 ^ 64
  lk_nw : Lk + 16 ≤ 2 ^ 64
  stk_a : R - N + (N + 8) ≤ A ∨ A + gpowBytes ≤ R - N
  stk_b : R - N + (N + 8) ≤ B ∨ B + 8 * cap ≤ R - N
  a_b : A + gpowBytes ≤ B ∨ B + 8 * cap ≤ A
  lk_stk : Lk + 16 ≤ R - N ∨ R - N + (N + 8) ≤ Lk
  lk_a : Lk + 16 ≤ A ∨ A + gpowBytes ≤ Lk
  lk_b : Lk + 16 ≤ B ∨ B + 8 * cap ≤ Lk

/-- The lookup apart from a block of the table. -/
theorem Carry.lk_blk (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) {l : Label} (hl : l ∈ lookupLabels) {b : Region} (hb : b ∈ h.blocks t) :
    Apart (addrOf l) 16 b.1 b.2 := by
  obtain ⟨-, -, hnw, -, -⟩ := C.lookupOf hl
  exact apart_of_pred (by decide) (blocks_pos cr.gp cr.inv hb) hnw (P := FreshB c)
    (fun i hi hq ↦ (C.lk_not_gg hl (inRange_off0 hi)).1 (.inr hq)) (cr.fresh b hb)

/-- A stride's word is the run's. -/
theorem Carry.eltIn (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData} (cr : Carry c σ h t d) {j : Nat}
    (hj : j < h.cap.toNat) {ro : Prop} : c.run.Has d.dmem ro (eltAt h j) 8 := fun i hi ↦ by
  have := C.ok.live_rw cr.fr.2.1 cr.fr.2.2.1 (cr.live _ (strides_mem h t)).1
    (inRange_off (show 8 * j + i < 8 * h.cap.toNat by omega))
  exact ⟨this.1, fun _ ↦ this.2⟩

/-- **The numbers of a state the run keeps.** -/
theorem Carry.geo (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) :
    Geo (rspOf c.m0).toNat c.N c.a.toNat h.strides.toNat h.cap.toNat (addrOf lookupLabel).toNat := by
  have hsb := strides_mem h t
  have hdisj := cr.disj
  have hsnw : NoWrap h.strides (8 * h.cap.toNat) :=
    hdisj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsb))
  have hsk := C.stk_toNat
  obtain ⟨-, -, hlnw, hlst, -⟩ := C.lookup
  have hla := C.lk lookupLabel lookup_mem _ List.mem_cons_self
  have hlb := cr.lk_blk C lookup_mem hsb
  have hsa := C.stk_a
  have hsbs : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 h.strides (8 * h.cap.toNat) :=
    List.rel_of_pairwise_cons hdisj.2 (List.mem_cons_of_mem _ hsb)
  have hab : Apart c.a gpowBytes h.strides (8 * h.cap.toNat) :=
    List.rel_of_pairwise_cons (List.pairwise_cons.mp hdisj.2).2 hsb
  have hanw := C.a_noWrap
  unfold Apart NoWrap at *
  simp only [stackRegion] at hsk hsa hsbs
  rw [hsk] at hsa hsbs
  rw [toNat_sub_of_le C.T] at hlst
  exact ⟨C.T, C.top, C.N_ge, hanw, hsnw, hlnw, hsa, hsbs, hab, hlst, hla, hlb⟩

end

end ProverX64V3Clmul.Hints.ExtendProof
