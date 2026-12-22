module

public import ProverX64V3Clmul.Hints.Contract
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# Words, ranges and live blocks for `cpu::hints`' machine proofs

The contracts (`Contract.lean`) state words as the runtime's `WordAt d a n v` (a number in `n`
bytes); the symbolic executor's proofs read them as `KeccakF.WordAt d a w` (a 64-bit value's eight
bytes). This module converts between them and gives what several proofs of the module need:

- `kword_of_wordAt`, `wordAt_of_kword`: the two word forms.
- `gotAt_of_rt`: a GOT slot as `GotAt` has it, from the runtime's precondition (`GotSlots`,
  `GotOffStack`) and an area apart from the runtime's GOT slots.
- `apart_symm`, `apart_of_notIn`: ranges apart.
- `mem_erase_iff`: an erased live block, the live blocks pairwise apart, is no longer live and the
  others stay.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- Byte `i` of a little-endian word `v` of `n` bytes is digit `i` of `v`. -/
theorem get?_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  induction n generalizing a v i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hmap, hv⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap 0 (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb
    have hw : wordOf d a (n + 1) = b.toNat + 256 * wordOf d (a + 1#64) n := by
      unfold wordOf
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        ← List.sum_map_mul_left]
      simp only [BitVec.add_zero, hb, Option.getD_some, pow_zero, mul_one]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j, pow_succ]
      ring
    have hmap' : Mapped d (a + 1#64) n := fun j hj ↦ by
      have := hmap (j + 1) (by omega)
      rwa [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb, ← hv, hw, pow_zero,
        Nat.div_one]
      congr 1
      apply UInt8.toNat.inj
      simp
    | succ i =>
      have := ih ⟨hmap', rfl⟩ (i := i) (by omega)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm], this, ← hv, hw, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 3
      have := b.toNat_lt
      omega

theorem byteOf_eq' (v : BitVec 64) (i : Nat) : byteOf v i = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- **A word in the executor's form**, from the runtime's. -/
theorem kword_of_wordAt {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    KeccakF.WordAt d a v := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [get?_of_wordAt h hi]
  simp only [List.getElem_map, List.getElem_range, byteOf_eq']

/-- **A word in the runtime's form**, from the executor's. -/
theorem wordAt_of_kword {d : DataMem} {a v : BitVec 64} (h : KeccakF.WordAt d a v) :
    WordAt d a 8 v.toNat :=
  wordAt_of_digits (by have := v.isLt; simpa using this) fun i hi ↦ by
    rw [h i (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, byteOf_eq']

/-- A GOT slot's bytes, as `GotAt` states them, from its word. -/
theorem bytesAt_of_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    BytesAt d a (Int.toBytes 8 v.toInt) := fun i hi ↦ by
  have hi' : i < 8 := by simpa only [Int.toBytes_length] using hi
  have hv := Sym.toBytes_setWidth v 8 i hi'
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
  rw [hv, get?_of_wordAt h hi', byteOf_eq']

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := h.symm

/-- Ranges that do not wrap are apart when no byte of the second lies in the first. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (ha : NoWrap a n) (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  have := b.isLt
  unfold NoWrap at ha
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  · apply h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A runtime GOT slot as `GotAt` has it**, for a call with `n` bytes of stack and an area apart
from the runtime's GOT slots. -/
theorem gotAt_of_rt [Kraken.Labels] {rt : Runtime} {n : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt n σ m) {a : BitVec 64} {len : Nat} (hlen : 0 < len) (hnw : NoWrap a len)
    (hga : GotApart a len) {l : Label} (hl : l ∈ runtimeSyms) : GotAt m n [(a, len)] [l] := by
  refine ⟨fun l' hl' ↦ ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton.mp hl']
  obtain ⟨hw, hnw', -⟩ := h.2.2.2.2.1.1 l hl
  obtain ⟨hS, htop, -⟩ := h.1
  have hsnw : NoWrap (rspOf m - BitVec.ofNat 64 n) (n + 8) := by
    unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS]
    omega
  refine ⟨bytesAt_of_word hw, hnw', apart_symm (apart_of_notIn (by omega) (by decide) hsnw
    fun i hi ↦ h.2.2.2.2.2 l hl i hi), fun a' ha' ↦ ?_⟩
  rw [List.mem_singleton.mp ha']
  exact apart_symm (apart_of_notIn hlen (by decide) hnw fun i hi ↦ hga l hl i hi)

/-- An element of a list pairwise related by `R`, `x` not related to itself: erasing `x` removes
it and keeps the rest. -/
theorem mem_erase_iff {α : Type} [DecidableEq α] {R : α → α → Prop} {l : List α} {x b : α}
    (hl : l.Pairwise R) (hx : ¬ R x x) : b ∈ l.erase x ↔ b ∈ l ∧ b ≠ x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hy : y = x
    · subst hy
      rw [List.erase_cons_head]
      have hn : y ∉ l := fun h ↦ hx (hl.1 y h)
      constructor
      · intro hb; exact ⟨List.mem_cons_of_mem _ hb, fun e ↦ hn (e ▸ hb)⟩
      · rintro ⟨hb, hne⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd rfl hne
        · exact hb
    · rw [List.erase_cons_tail (by simp only [beq_iff_eq]; exact hy), List.mem_cons, List.mem_cons,
        ih hl.2]
      constructor
      · rintro (rfl | ⟨hb, hne⟩)
        · exact ⟨.inl rfl, hy⟩
        · exact ⟨.inr hb, hne⟩
      · rintro ⟨rfl | hb, hne⟩
        · exact .inl rfl
        · exact .inr ⟨hb, hne⟩

end

end ProverX64V3Clmul.Hints
