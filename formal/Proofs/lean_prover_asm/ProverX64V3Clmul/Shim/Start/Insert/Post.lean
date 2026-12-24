module

public import ProverX64V3Clmul.Shim.Start.Insert.S153
public import ProverX64V3Clmul.Shim.Start.Insert.Entry

/-!
# The hint map's `insert`: the return's memory, in general

What the exit's step (`Step163`) needs of memory, apart from the walk:

- `Facts.lay`: the entry's regions as numbers (the frame, `out`, the header, the block, the stack),
  pairwise apart;
- `Wn`: the bytes `insert` writes (the frame, `out`'s word, the header's counts, the slot's byte,
  the mirror's byte, the slot's bucket), and `Facts.cover`: each is on the scratch stack, in the
  header's table, in `out` or in the table's block;
- `wordAt_bytes`: a word whose bytes are a value's; `hintE_agree`: a bucket where memory agrees.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

@[expose] public section

variable {c : Ctx}

/-! ## Words and buckets -/

/-- **A word of a value's bytes**: the `n ≤ 8` bytes from `a` are `x`'s, so the word is `x`'s low
`n` bytes. -/
theorem wordAt_bytes {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : ∀ j < n, d.get? (a + BitVec.ofNat 64 j) = some (NativeRustcX64.Sym.byteOf x j)) :
    WordAt d a n (x.toNat % 256 ^ n) := by
  refine ⟨fun j hj ↦ by rw [h j hj]; rfl, ?_⟩
  unfold wordOf
  rw [← digits_sum x.toNat n]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  rw [h j (List.mem_range.1 hj), Option.getD_some, byteOf_mod, UInt8.toNat_ofNat',
    show (2 : Nat) ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul], show (2 : Nat) ^ 8 = 256 from rfl,
    Nat.mod_mod]

/-- A word of `n` bytes where memory agrees. -/
theorem wordOf_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    wordOf d' a n = wordOf d a n :=
  wordOf_congr fun j hj ↦ h j hj

/-- **A bucket where memory agrees** on its 32 bytes holds the same entry. -/
theorem hintE_agree {d d' : DataMem} {b : BitVec 64} {k : UInt32} {v : VecWords}
    (h : hintE d b k v) (hs : ∀ o < 32, d'.get? (b + BitVec.ofNat 64 o) = d.get? (b + BitVec.ofNat 64 o)) :
    hintE d' b k v := by
  have hf : ∀ q < 3, fieldOf d' (b + 8#64) q = fieldOf d (b + 8#64) q := fun q hq ↦
    wordOf_agree fun j hj ↦ by
      rw [show b + 8#64 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j =
          b + BitVec.ofNat 64 (8 + 8 * q + j) by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          Nat.add_assoc]]
      exact hs _ (by omega)
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨?_, by rw [hf 0 (by decide)]; exact h1, by rw [hf 1 (by decide)]; exact h2,
    by rw [hf 2 (by decide)]; exact h3⟩
  unfold u32At at h0 ⊢
  rw [wordOf_agree fun j hj ↦ ?_]
  · exact h0
  · rw [addr_add]; exact hs _ (by omega)

/-- An address of a range, by its offset. -/
theorem inRange_off {x a : BitVec 64} {n : Nat} (h : InRange x n a) :
    ∃ i < n, a = x + BitVec.ofNat 64 i :=
  ⟨(a - x).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## The layout -/

variable [Host]

/-- **The entry's regions as numbers.** -/
theorem Facts.lay (he : Facts c) :
    c.fr.toNat + 88 = (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧ c.S ≤ (rspOf c.m0).toNat ∧
      88 ≤ c.S ∧ c.out.toNat + 24 ≤ 2 ^ 64 ∧ c.hdr.toNat + 48 ≤ 2 ^ 64 ∧
      c.blkB.toNat + c.blkN ≤ 2 ^ 64 ∧ c.ctrl.toNat = c.blkB.toNat + 32 * (c.M + 1) ∧
      c.blkN = 32 * (c.M + 1) + c.M + 17 ∧
      (c.out.toNat + 24 ≤ (rspOf c.m0).toNat - c.S ∨ (rspOf c.m0).toNat + 8 ≤ c.out.toNat) ∧
      (c.hdr.toNat + 48 ≤ (rspOf c.m0).toNat - c.S ∨ (rspOf c.m0).toNat + 8 ≤ c.hdr.toNat) ∧
      (c.blkB.toNat + c.blkN ≤ (rspOf c.m0).toNat - c.S ∨ (rspOf c.m0).toNat + 8 ≤ c.blkB.toNat) ∧
      (c.hdr.toNat + 48 ≤ c.out.toNat ∨ c.out.toNat + 24 ≤ c.hdr.toNat) ∧
      (c.hdr.toNat + 48 ≤ c.blkB.toNat ∨ c.blkB.toNat + c.blkN ≤ c.hdr.toNat) ∧
      (c.out.toNat + 24 ≤ c.blkB.toNat ∨ c.blkB.toNat + c.blkN ≤ c.out.toNat) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, a12, a13, a14, a15, a16, a23, a24, a25, a26, a34, a35, a36, a45,
    a46, a56⟩ := he.apart
  obtain ⟨f1, f2, f3, f4, f5⟩ := he.baseNat
  obtain ⟨g1, g2, -⟩ := he.geo
  have hS := he.hS
  have hF : frameSize = 88 := rfl
  unfold NoWrap at n1 n2
  unfold Apart at a12 a14 a15 a24 a25 a45
  rw [f4] at a14 a24 a45
  refine ⟨by omega, f3, f5, by omega, n2, n1, g2, g1, rfl, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- **The bytes `insert` writes**, as numbers: the frame, `out`'s word, the header's counts, the
mirror's byte (at `mp`), the slot's bucket and its control byte (slot `i`). -/
def Wn (c : Ctx) (i mp x : Nat) : Prop :=
  (c.fr.toNat ≤ x ∧ x < c.fr.toNat + 88) ∨ (c.out.toNat ≤ x ∧ x < c.out.toNat + 8) ∨
    (c.hdr.toNat + 16 ≤ x ∧ x < c.hdr.toNat + 32) ∨ x = c.ctrl.toNat + mp ∨
    (c.ctrl.toNat - 32 * (i + 1) ≤ x ∧ x < c.ctrl.toNat - 32 * i) ∨ x = c.ctrl.toNat + i

/-- **Each byte `insert` writes** is the scratch stack's, the header's, `out`'s or the block's. -/
theorem Facts.cover (he : Facts c) {i mp : Nat} (hi : i ≤ c.M) (hmp : mp < c.M + 17) {a : BitVec 64}
    (h : Wn c i mp a.toNat) :
    scratch c.m0 c.S a ∨ InRange c.hdr 32 a ∨ InRange c.out 24 a ∨ InRange c.blkB c.blkN a := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -⟩ := he.lay
  obtain ⟨f1, f2, f3, f4, f5⟩ := he.baseNat
  unfold scratch
  rw [inRange_iff (x := rspOf c.m0 - BitVec.ofNat 64 c.S) (n := c.S) (by omega),
    inRange_iff (x := c.hdr) (n := 32) (by omega), inRange_iff (x := c.out) (n := 24) (by omega),
    inRange_iff (x := c.blkB) (n := c.blkN) (by omega), f4]
  unfold Wn at h
  omega

/-- The bytes `insert` writes were data memory. -/
theorem Facts.cover_mapped (he : Facts c) {i mp : Nat} (hi : i ≤ c.M) (hmp : mp < c.M + 17)
    {a : BitVec 64} (h : Wn c i mp a.toNat) : (c.m0.dmem.get? a).isSome := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := he.baseNat
  rcases he.cover hi hmp h with h | h | h | h <;> obtain ⟨j, hj, rfl⟩ := inRange_off h
  · exact he.stack.2.2 j (by omega)
  · exact he.hdrM j (by omega)
  · exact he.outM j hj
  · exact he.blk.2.1 j hj

/-- The bytes `insert` writes are not the runtime's. -/
theorem Facts.cover_own (he : Facts c) {i mp : Nat} (hi : i ≤ c.M) (hmp : mp < c.M + 17)
    {a : BitVec 64} (h : Wn c i mp a.toNat) : ¬ c.σ.own a := by
  rcases he.cover hi hmp h with h | h | h | h
  · exact he.scr a (by unfold scratch InRange at h; unfold scratchRet InRange; omega)
  · exact he.own a ⟨(c.hdr, 48), List.mem_cons_self, by unfold InRange at h ⊢; show (a - c.hdr).toNat < 48; omega⟩
  · exact he.own a ⟨(c.out, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_off h
    exact he.liveApart.1 _ he.blk.1 j hj

/-- The bytes `insert` writes are none of the runtime's GOT slots. -/
theorem Facts.cover_got (he : Facts c) {i mp : Nat} (hi : i ≤ c.M) (hmp : mp < c.M + 17)
    {l : Label} (hl : l ∈ runtimeSyms) {j : Nat} (hj : j < 8) :
    ¬ Wn c i mp (gotAddr l + BitVec.ofNat 64 j).toNat := fun h ↦ by
  rcases he.cover hi hmp h with h | h | h | h
  · exact he.gotOff l hl j hj (by unfold scratch InRange at h; unfold scratchRet InRange; omega)
  · exact he.hdrGot l hl j hj (by unfold InRange at h ⊢; omega)
  · exact he.outGot l hl j hj h
  · exact he.got.2.1 _ he.blk.1 l hl j hj h

end

end ProverX64V3Clmul.Shim.Start.Insert
