module

public import ProverAsm.Whir.Rec.Zero.States
import ProverAsm.Whir.Open.Calls.Extend
import ProverAsm.Bus.X64.Kit
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Heavy

/-!
# The `Terms` in memory, block by block

`TermsAt` names the buffers of the terms with quantifiers. Here each buffer has its address as the word that memory holds (`ptrAt`), and lies in the blocks of `termsBlocks`.

- `Inside`: bytes that do not wrap and lie in given blocks. `Wds`: words, one after the other.
- `vec_in`: a vector's buffer. `patterns_in`, `ring_in`: the buffers of a pattern and of the only ring.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open ProverAsm.Model.Whir.StackOpen (Terms Pattern Ring)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open ProverAsm.Whir.Rec.Kit (OwnSame inRange_lt')
open LeanVM.Parameters

@[expose] public section

/-- The address in the `Vec` at `x`. -/
def ptrAt (d : DataMem) (x : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d (off x 8) 8)

/-- The `n` bytes from `p` do not wrap and are in the blocks `B`. -/
def Inside (B : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop := NoWrap p n ∧ ∀ q, InRange p n q → InRegions B q

/-- The words `vs` from `p` on. -/
def Wds (d : DataMem) (p : BitVec 64) (vs : List Nat) : Prop := ∀ i < vs.length, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (vs.getD i 0)

end

public section

variable {d d' : DataMem} {B B' : List (BitVec 64 × Nat)} {p x : BitVec 64} {n : Nat}

theorem Inside.mono (h : Inside B p n) (hs : ∀ b ∈ B, b ∈ B') : Inside B' p n := ⟨h.1, fun q hq ↦ let ⟨b, hb, h2⟩ := h.2 q hq; ⟨b, hs b hb, h2⟩⟩

theorem range_part {o k : Nat} {q : BitVec 64} (hk : o + k ≤ n) (hq : InRange (off p o) k q) : InRange p n q := by
  have h1 : q - p = (q - off p o) + BitVec.ofNat 64 o := by
    unfold off
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o) p, BitVec.sub_add_cancel]
  have h2 : (q - off p o).toNat < k := hq
  unfold InRange
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mod_le _ _) _) (by omega))

theorem Inside.part (h : Inside B p n) {o k : Nat} (hk : o + k ≤ n) (h0 : 0 < k) : Inside B (off p o) k := by
  have h1 := h.1
  unfold NoWrap at h1
  refine ⟨?_, fun q hq ↦ h.2 q (range_part hk hq)⟩
  unfold NoWrap off
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem Inside.same (h : Inside B p n) (hs : OwnSame B d d') : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by
  obtain ⟨b, hb, h2⟩ := h.2 _ (inRange_lt' hi)
  exact hs b hb _ h2

theorem wds_nil : Wds d p [] := fun _ h ↦ absurd h (Nat.not_lt_zero _)

theorem wds_cons {v : Nat} {vs : List Nat} (h : WordAt d p 8 v) (hs : Wds d (off p 8) vs) : Wds d p (v :: vs)
  | 0, _ => by rw [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p]; exact h
  | i + 1, hi => by
    have := hs i (Nat.lt_of_succ_lt_succ hi)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at this
    exact this

theorem Wds.same {vs : List Nat} (h : Wds d p vs) (hs : ∀ i < 8 * vs.length, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : Wds d' p vs := fun i hi ↦
  (h i hi).of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)

/-- **A vector's buffer**: where it is, that the words of the `Vec` say it, and that it is in the vector's block. -/
theorem vec_in {α : Type} {s al : Nat} {el : BitVec 64 → α → Prop} {xs : List α} (h : VecOfAt d x p s al el xs) :
    ptrAt d x = p ∧ WordAt d (off x 8) 8 p.toNat ∧ WordAt d (off x 16) 8 xs.length ∧ Inside (blkAt d x s) p (s * xs.length) := by
  obtain ⟨⟨cap, h1, h2, h3⟩, h4, h5, h6, h7, h8, -⟩ := h
  have e1 := (wordAt_of_usizeAt h1).2
  have e2 := (wordAt_of_usizeAt h4).2
  have e3 : ptrAt d x = p := by unfold ptrAt; rw [e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨e3, wordAt_of_usizeAt h4, wordAt_of_usizeAt h5, h8, fun q hq ↦ ?_⟩
  have hq' : (q - p).toNat < s * xs.length := hq
  have h0 : 0 < xs.length := Nat.pos_of_ne_zero fun h ↦ by rw [h, Nat.mul_zero] at hq'; omega
  refine ⟨(ptrAt d x, s * cap), ?_, ?_⟩
  · unfold blkAt ptrAt
    rw [e1, ite_eq_right (by omega)]
    exact List.mem_singleton_self _
  · rw [e3]
    exact Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ h2)

/-- The same, with the address that memory holds. -/
theorem vec_here {α : Type} {s al : Nat} {el : BitVec 64 → α → Prop} {xs : List α} (h : ∃ p, VecOfAt d x p s al el xs) : VecOfAt d x (ptrAt d x) s al el xs := by
  obtain ⟨p, h⟩ := h
  rw [(vec_in h).1]
  exact h

theorem bools_at {bs : List Bool} (h : ∀ i (hi : i < bs.length), BoolAt d (off p (1 * i)) bs[i]) : BytesAt d p (ProverX64V3Clmul.Whir.Project.Lay.bools bs) := fun i hi ↦ by
  have hi' : i < bs.length := by simpa [ProverX64V3Clmul.Whir.Project.Lay.bools] using hi
  have := h i hi' 0 (Nat.succ_pos 0)
  simp only [ProverX64V3Clmul.Whir.Project.Lay.bools, List.getElem_map]
  rw [Nat.one_mul, show off p i + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 i from BitVec.add_zero _] at this
  exact this

theorem ranges_at : ∀ {rs : List (Nat × Nat)} {p : BitVec 64}, (∀ i (hi : i < rs.length), UsizeAt d (off p (16 * i)) rs[i].1 ∧ UsizeAt d (off (off p (16 * i)) 8) rs[i].2) → Wds d p (rs.flatMap fun r ↦ [r.1, r.2])
  | [], _, _ => wds_nil
  | r :: rs, p, h => by
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at h0
    refine wds_cons (wordAt_of_usizeAt h0.1) (wds_cons (wordAt_of_usizeAt h0.2) (ranges_at fun i hi ↦ ?_))
    have := h (i + 1) (Nat.succ_lt_succ hi)
    rw [show off p (16 * (i + 1)) = off (off (off p 8) 8) (16 * i) by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
    exact this

theorem usizes_at : ∀ {vs : List Nat} {p : BitVec 64}, (∀ i (hi : i < vs.length), UsizeAt d (off p (8 * i)) vs[i]) → Wds d p vs := fun {vs p} h i hi ↦ by
  rw [List.getD_eq_getElem _ _ hi]
  exact wordAt_of_usizeAt (h i hi)

theorem pairs8_length (t : Array E) : (pairs8 t).length = 192 * (t.size / 8) := by
  unfold pairs8
  rw [List.length_flatMap]
  simp [ProverAsm.Whir.Rec.Kit.K_length, List.length_flatMap]
  omega

theorem nibbles_length (w : Array E) : (nibbleTables w).length = 1536 * (w.size / 8) := by
  unfold nibbleTables
  simp [List.length_flatMap]
  omega

section
variable {t : BitVec 64} {T : Terms}

theorem each_mem {s : Nat} {f : BitVec 64 → List (BitVec 64 × Nat)} {i len : Nat} (hl : WordAt d (off x 16) 8 len) (hi : i < len) {b : BitVec 64 × Nat} (hb : b ∈ f (off (ptrAt d x) (s * i))) : b ∈ eachBlocks d x s f := by
  unfold eachBlocks
  rw [hl.2]
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hb⟩

/-- **Pattern `i`**: it is in the block of the patterns, and its claims, its packed table and its active blocks are in theirs. -/
theorem patterns_in (h : TermsAt d t T) {i : Nat} (hi : i < T.patterns.length) : let c := off (ptrAt d (off t 48)) (120 * i); PatternAt d c (T.patterns.getD i default) ∧ Inside (termsBlocks d t) c 120 ∧
    ∀ b ∈ patternBlocks d c, b ∈ termsBlocks d t := by
  have hv := vec_here h.2.2.1
  obtain ⟨-, -, h3, h4⟩ := vec_in hv
  have hw := h4.1
  unfold NoWrap at hw
  refine ⟨?_, ?_, fun b hb ↦ ?_⟩
  · rw [List.getD_eq_getElem _ _ hi]
    exact hv.2.2.2.2.2.2 i hi
  · refine (h4.part (o := 120 * i) (k := 120) (by omega) (by omega)).mono fun b hb ↦ ?_
    simp only [termsBlocks, List.mem_append]
    exact .inl (.inl (.inl (.inr hb)))
  · simp only [termsBlocks, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (each_mem h3 hi hb)))))

/-- **The only ring.** -/
theorem ring_in (h : TermsAt d t T) {r : Ring} (hr : T.rings = [r]) : let c := ptrAt d (off t 72); RingAt d c r ∧ Inside (termsBlocks d t) c 120 ∧ ∀ b ∈ ringBlocks d c, b ∈ termsBlocks d t := by
  have hv := vec_here h.2.2.2.1
  obtain ⟨-, -, h3, h4⟩ := vec_in hv
  rw [hr] at hv h3 h4
  have e : ∀ x : BitVec 64, off x (120 * 0) = x := fun x ↦ BitVec.add_zero x
  refine ⟨?_, h4.mono fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have := hv.2.2.2.2.2.2 0 (Nat.succ_pos 0)
    rw [e] at this
    exact this
  · simp only [termsBlocks, List.mem_append]
    exact .inl (.inr hb)
  · simp only [termsBlocks, List.mem_append]
    exact .inl (.inl (.inr (each_mem h3 (Nat.succ_pos 0) (by rw [e]; exact hb))))

end

end

#guard_axioms patterns_in
#guard_axioms ring_in

end ProverAsm.Whir.Rec.Zero
