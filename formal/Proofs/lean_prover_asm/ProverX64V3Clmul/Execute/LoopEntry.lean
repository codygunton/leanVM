module

public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Word

/-!
# A walk's prologue: its frame in the entry's stack, regions apart by kind (x86-64)

A walk's prologue (`walk::<Segment>`'s, `walk::<Mem>`'s) pushes its frame of `F` bytes below the
entry's RSP, inside the `S` bytes of stack its precondition gives (`scratchRet m S`), and leaves
the rest to its callees. This module is generic over the walk: the frame's size is a parameter.

- `entry_R`, `frame_scratch`, `callee_scratch`: the loop's RSP `R = rsp - F`, the frame from
  `R - 8` (a callee's return slot) to the entry's return address, and the callees' stack below it,
  all in the entry's stack.
- `apart_of_sep`, `disjoint_append_iff`, `disjoint_perm`, `cross_sep`: regions apart because a
  predicate tells their bytes apart, and the regions of a list pairwise apart by kind.
-/

namespace ProverX64V3Clmul.Execute.LoopEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff)
open ProverX64V3Clmul.Runtime (inRange_iff)

@[expose] public section

/-! ## Regions apart by kind -/

/-- **Two ranges whose bytes a predicate tells apart are apart.** -/
theorem apart_of_sep {a b : BitVec 64} {n k : Nat} {A : BitVec 64 → Prop} (ha : NoWrap a n)
    (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k) (hA : ∀ q, InRange a n q → A q)
    (hB : ∀ q, InRange b k q → ¬ A q) : Apart a n b k :=
  Ends.apart_of_forall ha hb hn hk fun _ hj hin ↦ hB _ hin (hA _ (Hints.inRange_off0 hj))

/-- A list's regions, each not wrapping, not empty, its bytes `A`'s. -/
def Kind (A : BitVec 64 → Prop) (l : List Region) : Prop :=
  ∀ r ∈ l, NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → A q

theorem Kind.mono {A B : BitVec 64 → Prop} {l : List Region} (h : Kind A l)
    (hAB : ∀ q, A q → B q) : Kind B l := fun r hr ↦
  ⟨(h r hr).1, (h r hr).2.1, fun q hq ↦ hAB q ((h r hr).2.2 q hq)⟩

theorem Kind.append {A : BitVec 64 → Prop} {l l' : List Region} (h : Kind A l) (h' : Kind A l') :
    Kind A (l ++ l') := fun r hr ↦ (List.mem_append.mp hr).elim (h r) (h' r)

/-- **Regions of two kinds whose bytes are told apart are apart.** -/
theorem cross_sep {A B : BitVec 64 → Prop} {l l' : List Region} (h : Kind A l) (h' : Kind B l')
    (hAB : ∀ q, A q → ¬ B q) : ∀ r ∈ l, ∀ r' ∈ l', Apart r.1 r.2 r'.1 r'.2 := fun r hr r' hr' ↦
  apart_of_sep (h r hr).1 (h' r' hr').1 (h r hr).2.1 (h' r' hr').2.1 (h r hr).2.2
    fun q hq hA ↦ hAB q hA ((h' r' hr').2.2 q hq)

theorem apart_comm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := h.symm

/-- **Two lists' regions pairwise apart** are, as one list, when each list's are and each region of
one is apart from each of the other's. -/
theorem disjoint_append_iff {l l' : List Region} :
    Disjoint (l ++ l') ↔ Disjoint l ∧ Disjoint l' ∧ ∀ r ∈ l, ∀ r' ∈ l', Apart r.1 r.2 r'.1 r'.2 := by
  unfold ProverAsm.Statement.TranscriptTier.Disjoint
  simp only [List.mem_append, List.pairwise_append]
  constructor
  · rintro ⟨hn, hl, hl', hx⟩
    exact ⟨⟨fun r hr ↦ hn r (.inl hr), hl⟩, ⟨fun r hr ↦ hn r (.inr hr), hl'⟩, hx⟩
  · rintro ⟨⟨hn, hl⟩, ⟨hn', hl'⟩, hx⟩
    exact ⟨fun r hr ↦ hr.elim (hn r) (hn' r), hl, hl', hx⟩

/-- Regions pairwise apart, in another order. -/
theorem disjoint_perm {l l' : List Region} (hp : l.Perm l') (h : Disjoint l) : Disjoint l' :=
  ⟨fun r hr ↦ h.1 r (hp.symm.subset hr), (hp.pairwise_iff fun h ↦ apart_comm h).mp h.2⟩

/-- Regions of one kind, pairwise apart, and of another, pairwise apart, the kinds' bytes told
apart: all pairwise apart. -/
theorem disjoint_of_kinds {A B : BitVec 64 → Prop} {l l' : List Region} (h : Disjoint l)
    (h' : Disjoint l') (hA : Kind A l) (hB : Kind B l') (hAB : ∀ q, A q → ¬ B q) :
    Disjoint (l ++ l') :=
  disjoint_append_iff.mpr ⟨h, h', cross_sep hA hB hAB⟩

/-- A sublist of regions pairwise apart. -/
theorem disjoint_sublist {l l' : List Region} (hs : l.Sublist l') (h : Disjoint l') : Disjoint l :=
  ⟨fun r hr ↦ h.1 r (hs.subset hr), h.2.sublist hs⟩

/-- Two regions of a list pairwise apart, at distinct indices, are apart. -/
theorem disjoint_getElem {l : List Region} (h : Disjoint l) {i j : Nat} {a b : Region}
    (hij : i ≠ j) (ha : l[i]? = some a) (hb : l[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp' := List.pairwise_iff_getElem.mp h.2
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact hp' i j hi hj hlt
  · exact apart_comm (hp' j i hj hi hlt)

/-! ## Arithmetic a prologue's walk meets -/

open NativeRustcX64.Sym in
/-- `x - 1` in 32 bits, of a `u32` `x` at least `1`. -/
theorem sub32_one {x : Nat} (h1 : 1 ≤ x) (hx : x < 2 ^ 32) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
    show 1 % 2 ^ 64 % 2 ^ 32 = 1 from rfl, Nat.mod_eq_of_lt (show x - 1 < 2 ^ 64 by omega)]
  omega

open NativeRustcX64.Sym in
/-- A product in 64 bits. -/
theorem mul64_eval (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-! ## The frame in the entry's stack -/

section
variable {m : MachineData} {S F : Nat}

/-- **The loop's RSP**, `F` below the entry's. -/
theorem entry_R (hS : S ≤ (rspOf m).toNat) (hF : F ≤ S) :
    (rspOf m - BitVec.ofNat 64 F).toNat = (rspOf m).toNat - F :=
  toNat_sub_of_le (by omega)

/-- **The frame is in the entry's stack**: from the loop's RSP less `8` (a callee's return slot)
to the entry's return address. -/
theorem frame_scratch (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hF : F + 8 ≤ S) {p : BitVec 64}
    (hp : InRange (rspOf m - BitVec.ofNat 64 F - 8#64) (F + 16) p) : scratchRet m S p := by
  have hR := entry_R (m := m) hS (by omega : F ≤ S)
  have hR8 : (rspOf m - BitVec.ofNat 64 F - 8#64).toNat = (rspOf m).toNat - F - 8 := by
    rw [toNat_sub_of_le (S := 8) (by rw [hR]; omega), hR]
  rw [inRange_iff (by rw [hR8]; omega), hR8] at hp
  rw [scratchRet_iff hS htop]
  omega

/-- The frame does not wrap. -/
theorem frame_noWrap (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hF : F + 8 ≤ S) : NoWrap (rspOf m - BitVec.ofNat 64 F - 8#64) (F + 16) := by
  have hR := entry_R (m := m) hS (by omega : F ≤ S)
  unfold NoWrap
  rw [toNat_sub_of_le (S := 8) (by rw [hR]; omega), hR]
  omega

/-- **The callees' stack is in the entry's**: below the loop's RSP, `S - (F + 8)` bytes and a
callee's return slot, then the loop's return slot. -/
theorem callee_scratch (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hF : F + 8 ≤ S) {p : BitVec 64}
    (hp : InRange (rspOf m - BitVec.ofNat 64 F - BitVec.ofNat 64 (S - (F + 8) + 8))
      (S - (F + 8) + 16) p) : scratchRet m S p := by
  have hR := entry_R (m := m) hS (by omega : F ≤ S)
  have hC : (rspOf m - BitVec.ofNat 64 F - BitVec.ofNat 64 (S - (F + 8) + 8)).toNat =
      (rspOf m).toNat - S := by
    rw [toNat_sub_of_le (by rw [hR]; omega), hR]; omega
  rw [inRange_iff (by rw [hC]; omega), hC] at hp
  rw [scratchRet_iff hS htop]
  omega

/-- The callees' stack does not wrap. -/
theorem callee_noWrap (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hF : F + 8 ≤ S) :
    NoWrap (rspOf m - BitVec.ofNat 64 F - BitVec.ofNat 64 (S - (F + 8) + 8)) (S - (F + 8) + 16) := by
  have hR := entry_R (m := m) hS (by omega : F ≤ S)
  unfold NoWrap
  rw [toNat_sub_of_le (by rw [hR]; omega), hR]
  omega

/-- A byte of a range apart from the entry's stack is not on it. -/
theorem not_scratch {a : BitVec 64} {n : Nat} (h : Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (hnw : NoWrap a n) (hS : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {p : BitVec 64} (hp : InRange a n p) : ¬ scratchRet m S p := fun hs ↦ by
  unfold scratchRet at hs
  have hst : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [toNat_sub_of_le hS]; omega
  unfold NoWrap Apart at *
  rw [inRange_iff hnw] at hp
  rw [inRange_iff hst] at hs
  omega

end

end

end ProverX64V3Clmul.Execute.LoopEntry
