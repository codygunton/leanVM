module

public import ProverAsm.Model.Segments.E3Links
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Bridge`:
`walkConsts_of_agree`, `errBytesAt_of_agree`, `wordAt_of_agree0`, `jtAt_of_agree`, `roWord_of_agree`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section
open ProverX64V3Clmul.Hints (inRange_off0 WordAt.of_agreeIn VecHdrAt.of_agree GPowAt.of_agree)

variable {d d' : DataMem}

/-- A word at the start of a range where memory agrees. -/
theorem wordAt_of_agree0 {a : BitVec 64} {N n v : Nat} (h : WordAt d a n v) (hn : n ≤ N)
    (hag : ∀ p, InRange a N p → d'.get? p = d.get? p) : WordAt d' a n v :=
  h.of_agree fun i hi ↦ hag _ (inRange_off0 (by omega))

/-- A word inside a read-only region of the walk where memory agrees on them. -/
theorem roWord_of_agree [Kraken.Labels] {q : Region} (hq : q ∈ roData) {o n v : Nat} (hon : o + n ≤ q.2)
    (h : WordAt d (q.1 + BitVec.ofNat 64 o) n v)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) :
    WordAt d' (q.1 + BitVec.ofNat 64 o) n v :=
  WordAt.of_agreeIn h hon fun p hp ↦ hag p ⟨q, hq, hp⟩

/-- **The strings `ExecError::new` reads stay** where memory agrees on their bytes. -/
theorem errBytesAt_of_agree [Kraken.Labels] (h : ErrBytesAt d)
    (hag : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p) : ErrBytesAt d' :=
  fun pr hpr ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree (h pr hpr) fun _ hi ↦
    hag _ ⟨_, List.mem_map_of_mem hpr, inRange_off0 hi⟩

/-- **The jump tables stay** where memory agrees on the read-only data. -/
theorem jtAt_of_agree [Host] {k : Nat} (h : JtAt d k)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) : JtAt d' k := by
  intro t ht
  obtain ⟨hm, hnw, hw⟩ := h t ht
  have hq : (addrOf (jtLabel t), 4 * jtSize t) ∈ roData := by
    simp only [roData, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inl ⟨t, ht, rfl⟩)
  refine ⟨fun i hi ↦ by rw [hag _ ⟨_, hq, inRange_off0 hi⟩]; exact hm i hi, hnw, fun j hj ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := hw j hj
  exact ⟨v, roWord_of_agree hq (o := 4 * j) (by simp only; omega) hv hag, he⟩

/-- **The walk's constants stay** where memory agrees on the read-only data. -/
theorem walkConsts_of_agree [Kraken.Labels] (h : WalkConsts d)
    (hag : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p) : WalkConsts d' := by
  obtain ⟨h1, a1, h0, a0, hk, hp⟩ := h
  have hb : ∀ {l : Label} {bs : List UInt8}, (addrOf l, 16) ∈ roData → bs.length = 16 →
      BytesAt d (addrOf l) bs → BytesAt d' (addrOf l) bs := fun hq hl hb ↦
    ProverX64V3Clmul.Hints.BytesAt.of_agree hb fun i hi ↦ hag _ ⟨_, hq, inRange_off0 (by omega)⟩
  refine ⟨hb (by simp [roData]) rfl h1, a1, hb (by simp [roData]) rfl h0, a0,
    keccakConsts_of_agree hk fun o ho i hi ↦ hag _ ⟨(addrOf o.1, o.2), ?_, inRange_off0 hi⟩,
    fun p hpm ↦ ⟨?_, (hp p hpm).2⟩⟩
  · simp only [roData, List.mem_append, List.mem_map]
    exact .inr ⟨_, ho, rfl⟩
  · have hpb := (hp p hpm).1
    simp only [memLinkPools, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · exact hb (l := memLinkPoolLabel) (by simp [roData]) rfl hpb
    · exact hb (l := ProverAsm.Runtime.HashTable.linksPoolLabel) (by simp [roData]) rfl hpb

end

end ProverX64V3Clmul.Execute.WalkMem
