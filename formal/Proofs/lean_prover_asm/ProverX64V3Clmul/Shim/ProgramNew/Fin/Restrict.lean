module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# `bytecode.blocks` read through a restriction

`Program::new`'s result is read through `restrict d (cbl ++ nbl)` (`ProgramNewPost`): the memory
restricted to the program's blocks. `bytecode.blocks`' shape (`BlocksShape`) and blocks
(`bytecodeBlocks`) read only bytes of those blocks, so they read alike through the restriction
when the blocks are among the restriction's (`blocksShape_restrict`, `bytecodeBlocks_restrict`);
so do words in a block (`wordsAt_restrict`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Fin

open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverX64V3Clmul.Shim.ProgramNew

@[expose] public section

/-- The `n` bytes from `a` lie in a block of `bl`. -/
def InBlk (bl : List HeapBlock) (a : BitVec 64) (n : Nat) : Prop :=
  ∃ b ∈ bl, ∃ k, k + n ≤ b.2 ∧ a = b.1 + BitVec.ofNat 64 k

variable {d : DataMem} {bl : List HeapBlock}

/-- **Bytes in a block read alike through the restriction.** -/
theorem InBlk.get? (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {a : BitVec 64} {n : Nat} (h : InBlk bl a n)
    {t : Nat} (ht : t < n) :
    (restrict d bl).get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t) := by
  obtain ⟨b, hb, k, hk, rfl⟩ := h
  rw [addr_add]
  have hkt : k + t < b.2 := by omega
  exact restrict_of_mem hb hkt (Nat.lt_trans hkt (hsz b hb))

/-- Bytes in a block, mapped through the restriction when mapped. -/
theorem InBlk.mapped (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {a : BitVec 64} {n : Nat} (h : InBlk bl a n)
    (hm : Mapped d a n) : Mapped (restrict d bl) a n := fun t ht => by
  rw [h.get? hsz ht]; exact hm t ht

/-- A word in a block reads alike through the restriction. -/
theorem InBlk.u64 (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {a : BitVec 64} {o : Nat}
    (h : InBlk bl (a + BitVec.ofNat 64 o) 8) : u64At (restrict d bl) a o = u64At d a o :=
  wordOf_agree fun _ ht => h.get? hsz ht

/-- The bytes `[o, o + n)` of element `j < cap` of a buffer of `cap` elements of `size` bytes. -/
theorem inBlk_elem {ptr size cap j o n : Nat} (hj : j < cap) (hon : o + n ≤ size)
    (hb : (BitVec.ofNat 64 ptr, size * cap) ∈ bl) :
    InBlk bl (elemAddr ptr size j + BitVec.ofNat 64 o) n := by
  refine ⟨_, hb, size * j + o, ?_, ?_⟩
  · have : size * j + size ≤ size * cap := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    simp only; omega
  · unfold elemAddr; rw [addr_add]

/-- `InBlk` at offset `0`. -/
theorem inBlk_elem0 {ptr size cap j n : Nat} (hj : j < cap) (hn : n ≤ size)
    (hb : (BitVec.ofNat 64 ptr, size * cap) ∈ bl) : InBlk bl (elemAddr ptr size j) n := by
  have := inBlk_elem (o := 0) (n := n) hj (by rw [Nat.zero_add]; exact hn) hb
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- A buffer's block is a `vecBlock` of it. -/
theorem mem_vecBlock {size cap ptr : Nat} (hc : cap ≠ 0) :
    (BitVec.ofNat 64 ptr, size * cap) ∈ vecBlock size cap ptr := by
  simp [vecBlock, hc]

/-- A block of an element of an array is the array's. -/
theorem mem_arrayBlocks {size ptr n : Nat} {f : BitVec 64 → List HeapBlock} {j : Nat} (hj : j < n)
    {b : HeapBlock} (hb : b ∈ f (elemAddr ptr size j)) : b ∈ arrayBlocks size ptr n f :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hb⟩

/-- **`bytecode.blocks`' shape, through the restriction** to blocks holding its blocks. -/
theorem blocksShape_restrict (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {cap ptr len : Nat}
    (h : BlocksShape d cap ptr len) (hbl : ∀ b ∈ bytecodeBlocks d cap ptr len, b ∈ bl) :
    BlocksShape (restrict d bl) cap ptr len := by
  obtain ⟨hlc, hcap, hall⟩ := h
  refine ⟨hlc, hcap, fun j hj => ?_⟩
  have hjc : j < cap := Nat.lt_of_lt_of_le hj hlc
  obtain ⟨hm, hle, hlt, hin⟩ := hall j hj
  have hB : (BitVec.ofNat 64 ptr, 24 * cap) ∈ bl :=
    hbl _ (List.mem_append_right _ (mem_vecBlock (Nat.ne_of_gt (Nat.zero_lt_of_lt hjc))))
  have hu : ∀ o, o + 8 ≤ 24 → u64At (restrict d bl) (elemAddr ptr 24 j) o = u64At d (elemAddr ptr 24 j) o :=
    fun o ho => InBlk.u64 hsz (inBlk_elem hjc ho hB)
  rw [hu 0 (by decide), hu 8 (by decide), hu 16 (by decide)]
  refine ⟨(inBlk_elem0 hjc le_rfl hB).mapped hsz hm, hle, hlt, fun k hk => ?_⟩
  have hkc : k < u64At d (elemAddr ptr 24 j) 0 := Nat.lt_of_lt_of_le hk hle
  obtain ⟨hm', hle', hlt'⟩ := hin k hk
  have hB' : (BitVec.ofNat 64 (u64At d (elemAddr ptr 24 j) 8), 32 * u64At d (elemAddr ptr 24 j) 0) ∈ bl :=
    hbl _ (List.mem_append_left _ (mem_arrayBlocks hj
      (List.mem_append_right _ (mem_vecBlock (Nat.ne_of_gt (Nat.zero_lt_of_lt hkc))))))
  have hu' : ∀ o, o + 8 ≤ 32 → u64At (restrict d bl) (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o =
      u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o :=
    fun o ho => InBlk.u64 hsz (inBlk_elem hkc ho hB')
  rw [hu' 24 (by decide), hu' 8 (by decide)]
  exact ⟨(inBlk_elem0 hkc le_rfl hB').mapped hsz hm', hle', hlt'⟩

/-- **`bytecode.blocks`' blocks, through the restriction** to blocks holding them. -/
theorem bytecodeBlocks_restrict (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {cap ptr len : Nat}
    (h : BlocksShape d cap ptr len) (hbl : ∀ b ∈ bytecodeBlocks d cap ptr len, b ∈ bl) :
    bytecodeBlocks (restrict d bl) cap ptr len = bytecodeBlocks d cap ptr len := by
  obtain ⟨hlc, -, hall⟩ := h
  unfold bytecodeBlocks arrayBlocks
  refine congrArg (· ++ vecBlock 24 cap ptr) (List.flatMap_congr fun j hj => ?_)
  have hj := List.mem_range.mp hj
  have hjc : j < cap := Nat.lt_of_lt_of_le hj hlc
  obtain ⟨-, hle, -, hin⟩ := hall j hj
  have hB : (BitVec.ofNat 64 ptr, 24 * cap) ∈ bl :=
    hbl _ (List.mem_append_right _ (mem_vecBlock (Nat.ne_of_gt (Nat.zero_lt_of_lt hjc))))
  have hu : ∀ o, o + 8 ≤ 24 → u64At (restrict d bl) (elemAddr ptr 24 j) o = u64At d (elemAddr ptr 24 j) o :=
    fun o ho => InBlk.u64 hsz (inBlk_elem hjc ho hB)
  beta_reduce
  rw [hu 0 (by decide), hu 8 (by decide), hu 16 (by decide)]
  refine congrArg (· ++ vecBlock 32 (u64At d (elemAddr ptr 24 j) 0) (u64At d (elemAddr ptr 24 j) 8))
    (List.flatMap_congr fun k hk => ?_)
  have hk := List.mem_range.mp hk
  have hkc : k < u64At d (elemAddr ptr 24 j) 0 := Nat.lt_of_lt_of_le hk hle
  have hB' : (BitVec.ofNat 64 (u64At d (elemAddr ptr 24 j) 8), 32 * u64At d (elemAddr ptr 24 j) 0) ∈ bl :=
    hbl _ (List.mem_append_left _ (mem_arrayBlocks hj
      (List.mem_append_right _ (mem_vecBlock (Nat.ne_of_gt (Nat.zero_lt_of_lt hkc))))))
  have hu' : ∀ o, o + 8 ≤ 32 → u64At (restrict d bl) (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o =
      u64At d (elemAddr (u64At d (elemAddr ptr 24 j) 8) 32 k) o :=
    fun o ho => InBlk.u64 hsz (inBlk_elem hkc ho hB')
  rw [hu' 8 (by decide), hu' 16 (by decide)]

/-- **Words in a block, through the restriction.** -/
theorem wordsAt_restrict (hsz : ∀ b ∈ bl, b.2 < 2 ^ 64) {ptr : Nat} {ws : List Nat}
    (h : WordsAt d ptr ws) (hb : (BitVec.ofNat 64 ptr, 8 * ws.length) ∈ bl) :
    WordsAt (restrict d bl) ptr ws := fun j hj => by
  obtain ⟨hm, hv⟩ := h j hj
  exact ⟨(inBlk_elem0 hj le_rfl hb).mapped hsz hm, by
    have hin : InBlk bl (elemAddr ptr 8 j + BitVec.ofNat 64 0) 8 := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact inBlk_elem0 hj le_rfl hb
    rw [InBlk.u64 hsz hin]
    exact hv⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Fin
