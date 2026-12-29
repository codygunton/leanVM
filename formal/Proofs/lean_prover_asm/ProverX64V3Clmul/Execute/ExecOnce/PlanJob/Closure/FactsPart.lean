module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.ContractPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.StatePart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.StatePart

/-!
# Part of `Facts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Facts`:
`PartIn.agree`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (inRange_sub word_agree nameIn_agree)

public section

section
variable [Kraken.Labels] {d d' : DataMem}

omit [Kraken.Labels] in
/-- **A part stays** while its slot, its blocks and its names' bytes do. -/
theorem PartIn.agree {N : BitVec 64 → Prop} {a : BitVec 64} {h : PartHdr} {part : List (String × Nat) × List Nat × Bool}
    (hp : PartIn N d a h part) (hnw : ∀ b ∈ h.blocks, NoWrap b.1 b.2) (h1 : ∀ q, InRange a 56 q → d'.get? q = d.get? q)
    (h2 : ∀ q, N q → d'.get? q = d.get? q) (h3 : ∀ q, InWords h.blocks q → d'.get? q = d.get? q) :
    PartIn N d' a h part := by
  obtain ⟨⟨⟨v0, v1, v2, vl⟩, p2, p3, ⟨i0, i1, i2, il⟩, p5, p6, p7⟩, hN⟩ := hp
  have k : ∀ {o n v : Nat}, o + n ≤ 56 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun ho hw ↦ word_agree hw fun q hq ↦ h1 q (inRange_sub hq ho (by decide))
  have k24 : ∀ {o n v : Nat}, 24 + o + n ≤ 56 → WordAt d (a + 24#64 + BitVec.ofNat 64 o) n v →
      WordAt d' (a + 24#64 + BitVec.ofNat 64 o) n v := fun {o n v} ho hw ↦ by
    have e : a + 24#64 + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (24 + o) := addr_add a 24 o
    rw [e] at hw ⊢
    exact k ho hw
  have nb : ∀ {i o n : Nat} {q : BitVec 64}, i < part.1.length → o + n ≤ 24 →
      InRange (h.names.ptr + BitVec.ofNat 64 (24 * i + o)) n q →
      d'.get? q = d.get? q := fun hi ho hq ↦
    h3 _ (Next.elem_in (by omega) (fun b hb ↦ hnw b (List.mem_append_left _ hb)) hq ho).left
  have ib : ∀ {i : Nat} {q : BitVec 64}, i < part.2.1.length → InRange (h.ids.ptr + BitVec.ofNat 64 (4 * i)) 4 q →
      d'.get? q = d.get? q :=
    fun {i q} hi hq ↦ by
    have h0 : h.ids.cap ≠ 0 := fun h ↦ by rw [h] at il; exact absurd (Nat.lt_of_lt_of_le hi il) (Nat.not_lt_zero _)
    have hb : (h.ids.ptr, 4 * h.ids.cap.toNat) ∈ h.ids.block 4 := by
      simp only [VecHdr.block, h0, ↓reduceIte]
      exact List.mem_singleton_self _
    have hw := hnw _ (List.mem_append_right _ hb)
    unfold NoWrap at hw
    simp only at hw
    exact h3 q ⟨_, List.mem_append_right _ hb, inRange_sub (N := 4 * h.ids.cap.toNat) hq (by omega) (by omega)⟩
  have hname : ∀ i (hi : i < part.1.length), NameIn N d' (h.names.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].1 :=
      fun i hi ↦
    nameIn_agree ⟨(p3 i hi).1, hN i hi⟩ (fun q hq ↦ nb (o := 0) hi (by decide) hq) h2
  refine ⟨⟨⟨?_, k (o := 8) (by decide) v1, k (o := 16) (by decide) v2, vl⟩, p2, fun i hi ↦
      ⟨(hname i hi).1, word_agree (p3 i hi).2 fun q hq ↦
    nb (o := 16) (n := 8) hi (by decide) ?_⟩, ⟨k (o := 24) (by decide) i0, k24 (o := 8) (by decide) i1, k24 (o := 16)
        (by decide) i2, il⟩, p5,
    fun i hi ↦ word_agree (p6 i hi) fun q hq ↦ ib hi hq, k (o := 48) (by decide) p7⟩, fun i hi ↦ (hname i hi).2⟩
  · have := k (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact v0)
    rwa [BitVec.add_zero] at this
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hq

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
