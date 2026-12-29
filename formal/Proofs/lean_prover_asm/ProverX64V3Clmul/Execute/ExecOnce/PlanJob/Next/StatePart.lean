module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.StatePart
public import ProverAsm.Model.Shim.Basic

/-!
# Part of `State` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.State`:
`inRange_sub`, `word_agree`, `word_inj`, `nameIn_agree`, `elem_in`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy bucketAt ctrlLen)

public section

/-- A part of a range is in the range. -/
theorem inRange_sub {a q : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (h1 : o + n ≤ N)
    (h2 : N ≤ 2 ^ 64) :
    InRange a N q := by
  unfold InRange at *
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := q.isLt
  omega

theorem word_agree {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ q, InRange a n q → d'.get? q = d.get? q) : WordAt d' a n v :=
  h.of_agree fun _ hi ↦ he _ (inRange_base_add hi)

/-- Two addresses that one word holds are equal. -/
theorem word_inj {d : DataMem} {a p q : BitVec 64} (h : WordAt d a 8 p.toNat) (h' : WordAt d a 8 q.toNat) : p = q :=
  BitVec.eq_of_toNat_eq (h.2.symm.trans h'.2)

theorem nameIn_agree {N : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {s : String} (h : NameIn N d a s)
    (h1 : ∀ q, InRange a 16 q → d'.get? q = d.get? q) (h2 : ∀ q, N q → d'.get? q = d.get? q) : NameIn N d' a s := by
  obtain ⟨⟨p, w1, w2, hb, hnw⟩, p', w1', hr⟩ := h
  obtain rfl := word_inj w1 w1'
  have k : ∀ {o : Nat}, o + 8 ≤ 16 → ∀ q, InRange (a + BitVec.ofNat 64 o) 8 q → d'.get? q = d.get? q :=
    fun ho q hq ↦ h1 q (inRange_sub hq ho (by decide))
  have w0 : WordAt d' a 8 p.toNat := by
    have := word_agree (a := a + BitVec.ofNat 64 0) (by rwa [BitVec.add_zero]) (k (o := 0) (by decide))
    rwa [BitVec.add_zero] at this
  exact ⟨⟨p, w0, word_agree w2 (k (o := 8) (by decide)),
    fun i hi ↦ (h2 _ (hr i (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at hi))).trans (hb i hi), hnw⟩, p, w0,
        hr⟩

/-- An element of a `Vec` is in its block. -/
theorem elem_in {hn : VecHdr} {i o n : Nat} {q : BitVec 64} (hi : i < hn.cap.toNat) (hnw : ∀ b ∈ hn.block 24, NoWrap b.1
    b.2)
    (hq : InRange (hn.ptr + BitVec.ofNat 64 (24 * i + o)) n q) (hn' : o + n ≤ 24) : InWords (hn.block 24) q := by
  have h0 : hn.cap ≠ 0 := fun h ↦ by rw [h] at hi; exact absurd hi (Nat.not_lt_zero _)
  have hb : hn.block 24 = [(hn.ptr, 24 * hn.cap.toNat)] := by simp only [VecHdr.block, h0, ↓reduceIte]
  rw [hb] at hnw ⊢
  have := hnw _ (List.mem_singleton_self _)
  unfold NoWrap at this
  simp only at this
  exact ⟨_, List.mem_singleton_self _, inRange_sub hq (by omega) (by omega)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
