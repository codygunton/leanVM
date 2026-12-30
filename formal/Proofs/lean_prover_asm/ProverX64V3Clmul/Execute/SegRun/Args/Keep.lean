module

public import ProverX64V3Clmul.Execute.SegRun.Args.Step

/-!
# `Prediction::args` (x86-64): the facts kept by an edge

An edge gives some ghosts (`σ`) and keeps the others; a leaf that writes only the frame keeps the
table's block. So the facts about the ghosts it does not give carry over:

- `Base.keep`, `Tbl.keep`, `Iter.keep`: the facts with the ghosts and the block's bytes kept;
- `frame_keeps`: a leaf that writes only the frame keeps every heapish byte, the block's among them;
- `argWin`: argument `i`'s 48 bytes, a clean read-only window apart from the frame and the result,
  at `ha.ptr + 48 i`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun.Fr (heapish_not_clean)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)

public section

variable {c : Call}

theorem Base.keep {g g' : Nat → BitVec 64} {d d' : MachineData} (h : Base c g d)
    (hg : ∀ j ∈ [22, 23, 24], g' j = g j) (hdf : d'.df = false) : Base c g' d' :=
  ⟨hdf, by rw [hg 22 (by decide)]; exact h.g22, by rw [hg 23 (by decide)]; exact h.g23,
    by rw [hg 24 (by decide)]; exact h.g24⟩

section
variable [Kraken.Labels]

theorem Tbl.keep {g g' : Nat → BitVec 64} {d d' : MachineData} {i : Nat} {t : RawTable Nat Cell}
    {σ' : RtState} (h : Tbl c g d i t σ') (hg : ∀ j ∈ [34, 35, 36, 37], g' j = g j)
    (hmem : ∀ a, InRange (cellTableBlock (g 34) t.mask).1 (cellTableBlock (g 34) t.mask).2 a →
      d'.dmem.get? a = d.dmem.get? a)
    (hrt : RtNow c σ' [cellTableBlock (g 34) t.mask] d') : Tbl c g' d' i t σ' := by
  have h34 := hg 34 (by decide)
  refine ⟨by rw [hg 35 (by decide)]; exact h.mask, by rw [hg 36 (by decide)]; exact h.growth,
    by rw [hg 37 (by decide)]; exact h.items, ?_, h.rep, h.le, h.room, h.mask3, by rw [h34]; exact hrt⟩
  rw [h34]
  exact h.body.keep (h.rt.handed _ (List.mem_singleton_self _)).2.1 hmem

theorem Iter.keep {g g' : Nat → BitVec 64} {d d' : MachineData} {i : Nat} {t : RawTable Nat Cell}
    {σ' : RtState} (h : Iter c g d i t σ') (hg : ∀ j ∈ [22, 23, 24, 25, 34, 35, 36, 37], g' j = g j)
    (hdf : d'.df = false)
    (hmem : ∀ a, InRange (cellTableBlock (g 34) t.mask).1 (cellTableBlock (g 34) t.mask).2 a →
      d'.dmem.get? a = d.dmem.get? a)
    (hrt : RtNow c σ' [cellTableBlock (g 34) t.mask] d') : Iter c g' d' i t σ' :=
  ⟨h.base.keep (fun j hj => hg j (by simp at hj ⊢; omega)) hdf,
    by rw [hg 25 (by decide)]; exact h.g25, h.lt,
    h.tbl.keep (fun j hj => hg j (by simp at hj ⊢; omega)) hmem hrt⟩

end

variable [Host] {k : Nat}

/-- **A leaf that writes only the frame keeps every heapish byte.** -/
theorem frame_keeps (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c H B P g st)
    {S : SState} {d' : MachineData} (hm : Match (B.envAt k g st.data) S d')
    (hW : writesWithin S [(0, 0, frameSize)] = true) {a : BitVec 64} (ha : Heapish c a) :
    d'.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hW a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  rw [List.mem_singleton] at hq
  subst hq
  rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hcl := he.frame_clean
  have hnw := hcl.1
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := c.base) (a := a) (n := frameSize + 8) (by omega)
    (by simp only at h2; omega)
  exact heapish_not_clean ha hcl hi rfl

omit [Host] in
/-- The block's bytes are heapish. -/
theorem blk_heapish [Kraken.Labels] {σ' : RtState} {q : BitVec 64 × Nat} {d : MachineData}
    (hrt : RtNow c σ' [q] d) {a : BitVec 64} (ha : InRange q.1 q.2 a) : Heapish c a := by
  have hnw := (hrt.handed q (List.mem_singleton_self _)).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := q.1) (a := a) (n := q.2) ha.1 ha.2
  exact hrt.heapish (List.mem_singleton_self _) i hi

/-! ## The arguments' windows -/

section
variable [Kraken.Labels] (he : Entry c)
include he

omit [Host] in
theorem args_noWrap : c.ha.ptr.toNat + argBytes * c.nArgs ≤ 2 ^ 64 := he.argsArea.2.1

omit [Host] in
/-- **Argument `i`'s 48 bytes**: clean, apart from the frame and the result. -/
theorem argWin {i : Nat} (hi : i < c.nArgs) :
    Clean c (argAddr c i) 48 ∧ Apart (argAddr c i) 48 c.base (frameSize + 8) ∧
      Apart (argAddr c i) 48 c.out 32 ∧ (argAddr c i).toNat = c.ha.ptr.toNat + 48 * i := by
  have hnw := args_noWrap he
  have hb : argBytes = 48 := rfl
  rw [hb] at hnw
  have ht : (argAddr c i).toNat = c.ha.ptr.toNat + 48 * i := by
    simp only [argAddr, hb]; rw [toNat_add_ofNat _ _ (by nlinarith)]
  have hcl := (he.args_clean).sub (o := 48 * i) (n' := 48)
    (by rw [hb]; simp only [Call.nArgs] at hi; nlinarith) (by decide)
  have hf := he.area_frame he.argsArea (by rw [hb]; simp only [Call.nArgs] at hi; omega)
  have ho := apart_of_bytes (by decide) (by rw [hb]; simp only [Call.nArgs] at hi; omega) he.outArgs
  rw [hb] at hf ho
  unfold Apart at hf ho
  have h48 : 48 * i + 48 ≤ 48 * c.p.args.length := by simp only [Call.nArgs] at hi; omega
  refine ⟨by simpa [argAddr, hb] using hcl, ?_, ?_, ht⟩ <;> unfold Apart <;> rw [ht]
  · rcases hf with h | h
    · exact .inr (by omega)
    · exact .inl (by omega)
  · simp only [Call.out]
    rcases ho with h | h
    · exact .inr (by omega)
    · exact .inl (by omega)

end

end

end ProverX64V3Clmul.Execute.SegRun.Args
