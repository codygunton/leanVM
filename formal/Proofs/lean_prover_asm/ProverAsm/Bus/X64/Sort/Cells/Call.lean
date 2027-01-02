module

public import ProverAsm.Bus.X64.Sort.Cells.Go
public import Bridge.ProverAsm.Statement.Runtime.Libc
import ProverAsm.Heavy

/-!
# A call over cells

`word d a`: the word in memory at `a`. `Rel.word`: a cell of an abstract state is the word at its address. `Rel.make`: a state in which every cell of a context is mapped is an abstract state. `Rel.back`: after a callee that changes only bytes
that the function may write, the machine is an abstract state again, each cell that the callee did not change as before.
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The bytes at `a`, `n` of them, as a word. -/
def wordN (d : DataMem) (a : BitVec 64) (n : Nat) : BitVec 64 := BitVec.ofNat 64 (Int.ofBytes ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0)).toNat

/-- The word at `a`. -/
def word (d : DataMem) (a : BitVec 64) : BitVec 64 := wordN d a 8

/-- The areas of two contexts are the same, their frames apart from it. -/
structure Same (Y Z : Ctx) : Prop where
  v : Z.v = Y.v
  N : Z.N = Y.N
  b : Z.b = Y.b
  NB : Z.NB = Y.NB
  P : Z.P = Y.P
  got : Z.got = Y.got
  lo : Z.lo = Y.lo

end

public section

theorem ofBytes_toNat (bs : List UInt8) (hn : bs.length ≤ 8) : (BitVec.ofNat 64 (Int.ofBytes bs).toNat).toNat = Nat.ofBytes bs := by
  have := natOfBytes_lt bs
  have h2 : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [ofBytes_natCast, Int.toNat_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem natOfBytes_byte : ∀ (bs : List UInt8) (i : Nat) (h : i < bs.length), UInt8.ofNat (Nat.ofBytes bs / 2 ^ (8 * i)) = bs[i]'h
  | b :: bs, 0, h => by
    show UInt8.ofNat ((Nat.ofBytes bs * 256 + b.toNat) / 2 ^ (8 * 0)) = b
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat']
    have := b.toNat_lt
    omega
  | b :: bs, i + 1, h => by
    have ih := natOfBytes_byte bs i (by simpa using h)
    show UInt8.ofNat ((Nat.ofBytes bs * 256 + b.toNat) / 2 ^ (8 * (i + 1))) = bs[i]'(by simpa using h)
    have := b.toNat_lt
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, show (Nat.ofBytes bs * 256 + b.toNat) / 2 ^ 8 = Nat.ofBytes bs by omega]
    exact ih

/-- A mapped word's bytes. -/
theorem wordN_byte {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 8) (h : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf (wordN d a n) i) := by
  have hl : ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0).length = n := by simp
  unfold byteOf wordN
  rw [ofBytes_toNat _ (by omega), natOfBytes_byte _ i (by omega), List.getElem_map, List.getElem_range]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hx]; rfl

/-- No cell is over eight bytes. -/
theorem Loc.sz_le (l : Loc) : l.sz ≤ 8 := by cases l <;> exact Nat.le_of_ble_eq_true rfl

/-- A word from its bytes. -/
theorem word_of {d : DataMem} {a x : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word wordN
  rw [show ((List.range 8).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) = (List.range 8).map fun i ↦ byteOf x (0 + i) from
    List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi), Nat.zero_add]; rfl, ofBytes_byteOf, Int.toNat_natCast]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_ofNat]
  omega

theorem word_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a = word d a := by
  unfold word wordN
  rw [List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]]

variable {Y Z : Ctx} {A B : Abs} {m0 d d' : MachineData}

/-- **A cell is the word at its address.** -/
theorem Rel.word_eq (hR : Rel Y A m0 d) {l : Loc} (hl : Y.OkR l 1) (h8 : l.sz = 8) : Cells.word d.dmem (Y.addr l) = A.M l :=
  word_of fun i hi ↦ hR.mem l hl i (by omega)

open Classical in
/-- **After a callee** that changed only bytes that the function may write. -/
theorem Rel.back (hR : Rel Y A m0 d) (hdf : d'.df = false) (hs : SameOutside d.dmem d'.dmem Y.W) (hk : ∀ p, (d.dmem.get? p).isSome → (d'.dmem.get? p).isSome) :
    ∃ B : Abs, Rel Y B m0 d' ∧ (∀ r, B.r r = d'.regs.get64 r) ∧ (∀ l, Y.OkR l 1 → l.sz = 8 → B.M l = Cells.word d'.dmem (Y.addr l)) ∧
      ∀ l, Y.OkR l 1 → (∀ i < l.sz, d'.dmem.get? (Y.addr l + BitVec.ofNat 64 i) = d.dmem.get? (Y.addr l + BitVec.ofNat 64 i)) → B.M l = A.M l := by
  refine ⟨⟨fun r ↦ d'.regs.get64 r, fun l ↦ if ∀ i < l.sz, d'.dmem.get? (Y.addr l + BitVec.ofNat 64 i) = d.dmem.get? (Y.addr l + BitVec.ofNat 64 i) then A.M l else wordN d'.dmem (Y.addr l) l.sz, 0⟩,
    ⟨fun _ ↦ rfl, fun l hl i hi ↦ ?_, hdf, fun p hp ↦ (hs p hp).trans (hR.same p hp), fun p hp ↦ hk p (hR.kept p hp)⟩, fun _ ↦ rfl, fun l hl h8 ↦ ?_, fun l _ h ↦ ite_eq_left h⟩
  · dsimp only
    split
    · rename_i h; rw [h i hi]; exact hR.mem l hl i hi
    · exact wordN_byte l.sz_le (fun j hj ↦ hk _ (by rw [hR.mem l hl j hj]; rfl)) hi
  · dsimp only
    split
    · rename_i h; rw [← hR.word_eq hl h8]; exact (word_congr fun i hi ↦ h i (by omega)).symm
    · rw [h8]; rfl

/-- **A state whose cells are mapped.** -/
theorem Rel.make (hdf : d.df = false) (hs : SameOutside m0.dmem d.dmem Y.W) (hk : ∀ p, (m0.dmem.get? p).isSome → (d.dmem.get? p).isSome) (hm : ∀ l, Y.OkR l 1 → ∀ i < l.sz, (d.dmem.get? (Y.addr l + BitVec.ofNat 64 i)).isSome) :
    ∃ B : Abs, Rel Y B m0 d ∧ (∀ r, B.r r = d.regs.get64 r) ∧ ∀ l, l.sz = 8 → B.M l = Cells.word d.dmem (Y.addr l) :=
  ⟨⟨fun r ↦ d.regs.get64 r, fun l ↦ wordN d.dmem (Y.addr l) l.sz, 0⟩, ⟨fun _ ↦ rfl, fun l hl i hi ↦ wordN_byte l.sz_le (hm l hl) hi, hdf, hs, hk⟩, fun _ ↦ rfl, fun l h ↦ by
    show wordN d.dmem (Y.addr l) l.sz = _
    rw [h]; rfl⟩

/-- **A callee's state from the caller's**: the same areas, its frame mapped. -/
theorem Rel.enter (hR : Rel Y A m0 d) (hS : Same Y Z) (ha : Z.hasAn = true → ∀ i < 8, (d.dmem.get? (Z.an + BitVec.ofNat 64 i)).isSome) (hf : ∀ i < Z.F, (d.dmem.get? (Z.fb + BitVec.ofNat 64 i)).isSome) (h2F : Z.h2 ≤ Z.F) :
    ∃ B : Abs, Rel Z B d d ∧ (∀ r, B.r r = d.regs.get64 r) ∧ (∀ i < Y.N, B.M (.v i) = A.M (.v i)) ∧ (∀ i < Y.NB, B.M (.b i) = A.M (.b i)) ∧ (∀ p ∈ Y.P, B.M (.k p) = A.M (.k p)) ∧ B.M .g = A.M .g ∧
      B.M .a = Cells.word d.dmem Z.an ∧ ∀ o, B.M (.f o) = Cells.word d.dmem (Z.fb + BitVec.ofNat 64 o) := by
  obtain ⟨B, h1, h2, h3⟩ := Rel.make (Y := Z) (m0 := d) hR.df (fun _ _ ↦ rfl) (fun _ h ↦ h) fun l hl i hi ↦ by
    have from_Y : ∀ l', Y.OkR l' 1 → Y.addr l' = Z.addr l → l'.sz = l.sz → (d.dmem.get? (Z.addr l + BitVec.ofNat 64 i)).isSome := fun l' h e e2 ↦ by rw [← e, hR.mem l' h i (by omega)]; rfl
    have fr : ∀ o, o + i < Z.F → (d.dmem.get? (Z.fb + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun o h ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hf _ h
    cases l with
    | v j => exact from_Y (.v j) (by have : j + 1 ≤ Z.N := hl; rw [hS.N] at this; exact this) (by simp only [Ctx.addr, hS.v]) rfl
    | b j => exact from_Y (.b j) (by have : j + 1 ≤ Z.NB := hl; rw [hS.NB] at this; exact this) (by simp only [Ctx.addr, hS.b]) rfl
    | k p => exact from_Y (.k p) ⟨rfl, by have := hl.2; rw [hS.P] at this; exact this⟩ rfl rfl
    | g => exact from_Y .g rfl (by simp only [Ctx.addr, hS.got]) rfl
    | a => exact ha hl.2 i hi
    | f o => exact fr o (by simp only [Ctx.OkR, Loc.sz] at hl hi; omega)
    | f4 o => exact fr o (by simp only [Ctx.OkR, Loc.sz] at hl hi; omega)
    | f1 o => exact fr o (by simp only [Ctx.OkR, Loc.sz] at hl hi; omega)
  refine ⟨B, h1, h2, fun i hi ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_, ?_, h3 _ rfl, fun o ↦ h3 _ rfl⟩
  · rw [h3 _ rfl, ← hR.word_eq (l := .v i) (show i + 1 ≤ Y.N from hi) rfl]; simp only [Ctx.addr, hS.v]
  · rw [h3 _ rfl, ← hR.word_eq (l := .b i) (show i + 1 ≤ Y.NB from hi) rfl]; simp only [Ctx.addr, hS.b]
  · rw [h3 _ rfl, ← hR.word_eq (l := .k p) ⟨rfl, hp⟩ rfl]; rfl
  · rw [h3 _ rfl, ← hR.word_eq (l := .g) rfl rfl]; simp only [Ctx.addr, hS.got]

/-- The return address is the word at RSP. -/
theorem ret_eq (h : ∀ i < 8, (d.dmem.get? (rspOf d + BitVec.ofNat 64 i)).isSome) : retOf d = Int64.ofBitVec (Cells.word d.dmem (rspOf d)) := by
  have e := loadInt_of_get? d.dmem (rspOf d) 8 (fun i ↦ (d.dmem.get? (rspOf d + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [hx]; rfl
  unfold retOf Cells.word wordN
  rw [e, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast, Int.toNat_natCast]

/-- Bytes of `memcpy`'s copy, as words. -/
theorem word_copy {s t : BitVec 64} {n : Nat} (hc : ∀ i < 8 * n, d'.dmem.get? (t + BitVec.ofNat 64 i) = d.dmem.get? (s + BitVec.ofNat 64 i)) {j : Nat} (hj : j < n) :
    Cells.word d'.dmem (t + BitVec.ofNat 64 (8 * j)) = Cells.word d.dmem (s + BitVec.ofNat 64 (8 * j)) := by
  unfold Cells.word wordN
  rw [List.map_congr_left fun i hi ↦ by
    have hi := List.mem_range.mp hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hc _ (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]]

end

#guard_axioms Rel.enter

end ProverAsm.Bus.X64.Sort.Cells
