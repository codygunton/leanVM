module

public import ProverAsm.Model.End.CallerRepr
public import ProverAsm.Witness.CallInput
public import ProverX64V3Clmul.Shim.ProgramOf
import ProverX64V3Clmul.Shim.ProgramNew.Fin.Step
import ProverX64V3Clmul.Shim.SpelledOf
import ProverAsm.Heavy

/-!
# A program of the caller's layout in memory

The program of the witnesses' input `wInput`, one `XOR`, with one function range (the function `f`) and one source line, as `callerRepr` lays it out: its 216 bytes at `progAt`,
its six blocks in the heap from `newHeap` on, each with the word of its size before it.

- `wProgram`, `program_of`: the program, and that it is the input's (`ProgramOf`); `spelled`;
- `HasProgram d`: `d` has these bytes;
- **`caller_program`**: such a memory has the program at `progAt`, in the blocks `callerBlocks` (`callerRepr`).

`bytecode.blocks` has one inner `Vec`, and it is empty: the layout says nothing of these values, a real program has some.
-/

namespace ProverAsm.Witness.CallerProgram

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim
open ProverAsm.Model.Execute (Op RHint)
open ProverAsm.Witness.EntryLoaded (wInput wProg nat_add)
open ProverX64V3Clmul.Shim (ProgramOf Spelled)
open ProverX64V3Clmul.Shim.DecodeOp (u64At u32At byteAt OpAt Offs3)

@[expose] public section

/-! ## The program -/

/-- The stacked bytecode of the one instruction. -/
def stackedW : Array Nat := stackBytecode [(encode (.xor 0 0 0)).getD []]

/-- **The program of `wInput`.** -/
def wProgram : ProverAsm.Model.Shim.Program where
  decoded := ⟨[.xor 0 0 0], [], 0, [], (wInput.input.word0, wInput.input.word1)⟩
  stacked := stackedW

/-! ## Its bytes -/

/-- The `n` bytes of the number `v`, little-endian. -/
def numBytes (n v : Nat) : List UInt8 := (List.range n).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

/-- Where the heap has the program's blocks. -/
abbrev newHeap : Nat := 0x10100750

/-- Where the `Program` is. -/
abbrev progAt : Nat := 0x28000400

/-- **The heap's words from `newHeap` on**: six blocks, each after a word `0` and its size. In order: the instruction; the function's name; the function's range; the source line; the
stacked bytecode; the one inner `Vec` of `bytecode.blocks`. -/
def heapWords : List Nat :=
  [0, 48, 0, 0, 0, 0, 0, 0, 0, 1, 0x66, 0, 0, 32, 1, 0x101007A0, 1, 0, 0, 4, 1, 0, 0, 128] ++ stackedW.toList ++ [0, 24, 0, 8, 0, 0]

/-- The heap's bytes from `newHeap` on. -/
def heapBytes : List UInt8 := heapWords.flatMap (numBytes 8)

/-- The first 23 words of the `Program`: `prog`, `fn_ranges`, `src_lines`, the hint map (empty), the main frame, `stacked_bytecode`, `bytecode.blocks` and `bytecode.len`. -/
def progWords : List Nat :=
  [1, 0x10100760, 1, 1, 0x101007C0, 1, 1, 0x101007F0, 1, 16, 0, 0, 0, 0, 0, 0, 16, 0x10100810, 16, 1, 0x101008A0, 1, 16]

/-- The bytes of these words. -/
def headBytes : List UInt8 := progWords.flatMap (numBytes 8)

/-- **The 216 bytes of the `Program`**: the words, then the IV. -/
noncomputable def progBytes : List UInt8 :=
  headBytes ++ LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.Verifier.fiatShamirIv (stackedW.map kOf).toList)

/-- **The program's blocks**, in the order of its drop. -/
def callerBlocks : List HeapBlock :=
  [(0x10100760#64, 48), (0x101007A0#64, 1), (0x101007C0#64, 32), (0x101007F0#64, 4), (0x10100810#64, 128), (0x101008A0#64, 24)]

/-- **`d` has the program's bytes.** -/
structure HasProgram (d : DataMem) : Prop where
  heap : ∀ i < 368, d.get? (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 i) = some (heapBytes.getD i 0)
  prog : ∀ i < 216, d.get? (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i) = some (progBytes.getD i 0)

end

public section

/-! ## The program is the input's -/

theorem program_of : ProgramOf wInput wProgram where
  prog := rfl
  fits := by
    intro o ho
    obtain rfl := List.mem_singleton.1 ho
    exact ⟨by decide, by decide, by decide⟩
  hints := .refl _
  frame := rfl
  witness := rfl
  input := rfl
  stacked := rfl

theorem spelled : Spelled wInput :=
  ProverX64V3Clmul.Shim.spelled_of_program CallInput.valid_input program_of (by decide) .nil (fun _ h ↦ absurd h List.not_mem_nil) (by constructor <;> decide) (by constructor <;> decide)

/-! ## The reads -/

theorem heap_length : heapBytes.length = 368 := by decide +kernel

theorem head_length : headBytes.length = 184 := by decide +kernel

theorem prog_length : progBytes.length = 216 := by
  unfold progBytes
  rw [List.length_append, head_length, ProverX64V3Clmul.Shim.ProgramNew.Fin.digestBytes_length]

/-- A number in bytes of memory is that of the list. -/
theorem word_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {k n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (bs.getD (k + i) 0)) :
    wordOf d a n = bsWord bs k n := by
  unfold wordOf bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.1 hi)]
  rfl

theorem head_word {o n : Nat} (h : o + n ≤ 184) : bsWord progBytes o n = bsWord headBytes o n := by
  unfold bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.1 hi
  unfold progBytes
  rw [List.getD_append _ _ _ _ (by rw [head_length]; omega)]

section
variable {d : DataMem}

/-- A field of the `Program` in memory. -/
theorem field_prog (h : HasProgram d) {a : BitVec 64} {k o : Nat} (e : a + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 progAt + BitVec.ofNat 64 o) (ho : o + 8 ≤ 184) :
    fieldOf d a k = bsWord headBytes o 8 := by
  unfold fieldOf
  rw [e, ← head_word ho]
  refine word_eq fun i hi ↦ ?_
  rw [add_ofNat_add]
  exact h.prog _ (by omega)

/-- Byte `k` of the heap is in a block of the program. -/
def InBlock (k : Nat) : Prop :=
  (0x10 ≤ k ∧ k < 0x40) ∨ k = 0x50 ∨ (0x70 ≤ k ∧ k < 0x90) ∨ (0xA0 ≤ k ∧ k < 0xA4) ∨ (0xC0 ≤ k ∧ k < 0x140) ∨ (0x150 ≤ k ∧ k < 0x168)

theorem heap_split (a k : Nat) (i : Nat) : BitVec.ofNat 64 (a + k) + BitVec.ofNat 64 i = BitVec.ofNat 64 a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.ofNat_add, add_ofNat_add]

/-- **The restriction to the blocks reads the heap's bytes.** -/
theorem read_block (h : HasProgram d) {k : Nat} (hk : InBlock k) :
    (restrict d callerBlocks).get? (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 k) = some (heapBytes.getD k 0) := by
  have key : ∀ (o n i : Nat), (BitVec.ofNat 64 (newHeap + o), n) ∈ callerBlocks → i < n → n ≤ 128 → o + i < 368 →
      (restrict d callerBlocks).get? (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 (o + i)) = some (heapBytes.getD (o + i) 0) := fun o n i hm hi hn ho ↦ by
    rw [← heap_split, restrict_of_mem hm hi (by omega), heap_split]
    exact h.heap _ ho
  rcases hk with hk | rfl | hk | hk | hk | hk
  · have := key 0x10 48 (k - 0x10) (by decide) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hk.1] at this
  · exact key 0x50 1 0 (by decide) (by omega) (by omega) (by omega)
  · have := key 0x70 32 (k - 0x70) (by decide) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hk.1] at this
  · have := key 0xA0 4 (k - 0xA0) (by decide) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hk.1] at this
  · have := key 0xC0 128 (k - 0xC0) (by decide) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hk.1] at this
  · have := key 0x150 24 (k - 0x150) (by decide) (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' hk.1] at this

/-- A number in a block, in the restriction and in the memory. -/
theorem num_block (h : HasProgram d) {a : BitVec 64} {k n : Nat} (e : a = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 k) (hk : ∀ i < n, InBlock (k + i)) :
    Mapped (restrict d callerBlocks) a n ∧ wordOf (restrict d callerBlocks) a n = bsWord heapBytes k n := by
  have hr : ∀ i < n, (restrict d callerBlocks).get? (a + BitVec.ofNat 64 i) = some (heapBytes.getD (k + i) 0) := fun i hi ↦ by
    rw [e, add_ofNat_add]
    exact read_block h (hk i hi)
  exact ⟨fun i hi ↦ by rw [hr i hi]; rfl, word_eq hr⟩

/-- A field in a block, in the memory. -/
theorem field_heap (h : HasProgram d) {a : BitVec 64} {k o : Nat} (e : a + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 o) (ho : o + 8 ≤ 368) :
    fieldOf d a k = bsWord heapBytes o 8 := by
  unfold fieldOf
  rw [e]
  refine word_eq fun i hi ↦ ?_
  rw [add_ofNat_add]
  exact h.heap _ (by omega)

end

/-- The words of the `Program`. -/
theorem head_words : ∀ i < 23, bsWord headBytes (8 * i) 8 = progWords.getD i 0 := by decide +kernel

theorem prog_word {o v : Nat} (i : Nat) (ho : o = 8 * i) (hi : i < 23) (hv : progWords.getD i 0 = v) : bsWord progBytes o 8 = v := by
  subst ho
  rw [head_word (by omega), head_words i hi, hv]

/-- The words of the stacked bytecode. -/
theorem stacked_words : stackedW.toList.length = 16 ∧ ∀ i < 16, bsWord heapBytes (0xC0 + 8 * i) 8 = stackedW.toList.getD i 0 := by decide +kernel

/-! ## The layout -/

section
variable {d : DataMem}

/-- `CallerLayout`, in the restriction to the blocks. -/
theorem layout (h : HasProgram d) : CallerLayout (restrict d callerBlocks) progBytes wProgram callerBlocks := by
  have w0 : bsWord progBytes 0 8 = 1 := prog_word 0 rfl (by decide) rfl
  have w8 : bsWord progBytes 8 8 = 0x10100760 := prog_word 1 rfl (by decide) rfl
  have w16 : bsWord progBytes 16 8 = 1 := prog_word 2 rfl (by decide) rfl
  have w24 : bsWord progBytes 24 8 = 1 := prog_word 3 rfl (by decide) rfl
  have w32 : bsWord progBytes 32 8 = 0x101007C0 := prog_word 4 rfl (by decide) rfl
  have w40 : bsWord progBytes 40 8 = 1 := prog_word 5 rfl (by decide) rfl
  have w48 : bsWord progBytes 48 8 = 1 := prog_word 6 rfl (by decide) rfl
  have w56 : bsWord progBytes 56 8 = 0x101007F0 := prog_word 7 rfl (by decide) rfl
  have w64 : bsWord progBytes 64 8 = 1 := prog_word 8 rfl (by decide) rfl
  have w72 : bsWord progBytes 72 8 = 16 := prog_word 9 rfl (by decide) rfl
  have w80 : bsWord progBytes 80 8 = 0 := prog_word 10 rfl (by decide) rfl
  have w96 : bsWord progBytes 96 8 = 0 := prog_word 12 rfl (by decide) rfl
  have w120 : bsWord progBytes 120 4 = 0 := (head_word (by decide)).trans (by decide +kernel)
  have w128 : bsWord progBytes 128 8 = 16 := prog_word 16 rfl (by decide) rfl
  have w136 : bsWord progBytes 136 8 = 0x10100810 := prog_word 17 rfl (by decide) rfl
  have w144 : bsWord progBytes 144 8 = 16 := prog_word 18 rfl (by decide) rfl
  have w152 : bsWord progBytes 152 8 = 1 := prog_word 19 rfl (by decide) rfl
  have w160 : bsWord progBytes 160 8 = 0x101008A0 := prog_word 20 rfl (by decide) rfl
  have w168 : bsWord progBytes 168 8 = 1 := prog_word 21 rfl (by decide) rfl
  have w176 : bsWord progBytes 176 8 = 16 := prog_word 22 rfl (by decide) rfl
  -- the function's entry, and the inner `Vec`
  have f := num_block (n := 32) h (a := elemAddr 0x101007C0 32 0) (k := 0x70) (by decide) fun i hi ↦ .inr (.inr (.inl (by omega)))
  have f0 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 0 = 1 :=
    (num_block h (k := 0x70) (by decide) fun i hi ↦ .inr (.inr (.inl (by omega)))).2.trans (by decide +kernel)
  have f8 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 8 = 0x101007A0 :=
    (num_block h (k := 0x78) (by decide) fun i hi ↦ .inr (.inr (.inl (by omega)))).2.trans (by decide +kernel)
  have f16 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 16 = 1 :=
    (num_block h (k := 0x80) (by decide) fun i hi ↦ .inr (.inr (.inl (by omega)))).2.trans (by decide +kernel)
  have v := num_block (n := 24) h (a := elemAddr 0x101008A0 24 0) (k := 0x150) (by decide) fun i hi ↦ .inr (.inr (.inr (.inr (.inr (by omega)))))
  have v0 : u64At (restrict d callerBlocks) (elemAddr 0x101008A0 24 0) 0 = 0 :=
    (num_block h (k := 0x150) (by decide) fun i hi ↦ .inr (.inr (.inr (.inr (.inr (by omega)))))).2.trans (by decide +kernel)
  have v8 : u64At (restrict d callerBlocks) (elemAddr 0x101008A0 24 0) 8 = 8 :=
    (num_block h (k := 0x158) (by decide) fun i hi ↦ .inr (.inr (.inr (.inr (.inr (by omega)))))).2.trans (by decide +kernel)
  have v16 : u64At (restrict d callerBlocks) (elemAddr 0x101008A0 24 0) 16 = 0 :=
    (num_block h (k := 0x160) (by decide) fun i hi ↦ .inr (.inr (.inr (.inr (.inr (by omega)))))).2.trans (by decide +kernel)
  have hs : stackedW.size = 16 := by rw [← Array.length_toList]; exact stacked_words.1
  refine ⟨?_, ⟨w16, ?_⟩, ?_, ?_, w120, ?_⟩
  · unfold compiledBlocks siteBlocks stackedBlocks Repr.hintsBlocks Repr.bytecodeBlocks Repr.arrayBlocks
    simp only [w0, w8, w24, w32, w40, w48, w56, w80, w128, w136, w152, w160, w168, List.range_one, List.flatMap_cons, List.flatMap_nil, f0, f8, v0, v8, v16, List.range_zero]
    rfl
  · rw [w0, w8]
    refine ⟨Nat.le_refl 1, by decide, by decide, by decide, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have hm := num_block (n := 48) h (a := elemAddr 0x10100760 48 0) (k := 0x10) (by decide) fun i hi ↦ .inl (by omega)
    refine ⟨hm.1, ?_, ?_, ?_, ?_⟩
    · show ((((restrict d callerBlocks).get? (elemAddr 0x10100760 48 0 + BitVec.ofNat 64 0)).getD 0).toNat = 0)
      rw [show elemAddr 0x10100760 48 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 0x10 by decide, read_block h (.inl (by decide))]
      decide +kernel
    · exact (num_block h (k := 0x14) (by decide) fun i hi ↦ .inl (by omega)).2.trans (by decide +kernel)
    · exact (num_block h (k := 0x18) (by decide) fun i hi ↦ .inl (by omega)).2.trans (by decide +kernel)
    · exact (num_block h (k := 0x1C) (by decide) fun i hi ↦ .inl (by omega)).2.trans (by decide +kernel)
  · unfold SitesShape
    simp only [w24, w32, w40, w48, w64]
    refine ⟨Nat.le_refl 1, by decide, Nat.le_refl 1, by decide, ⟨by decide, by decide, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [List.range_one, List.map_cons, List.map_nil, f16]
      decide
    · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rw [f0, f16]
      exact ⟨f.1, Nat.le_refl 1, by decide⟩
  · rw [w72, w80, w96]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h0 ↦ absurd rfl h0⟩
  · show bsWord progBytes 144 8 = stackedW.size ∧ _
    refine ⟨w144.trans hs.symm, ?_, ?_, ?_, w176.trans hs.symm, ?_⟩
    · rw [w128, w136]
      refine ⟨Nat.le_of_eq stacked_words.1, by decide, by decide, by decide, fun j hj ↦ ?_⟩
      have hj' : j < 16 := by
        have := stacked_words.1
        exact this ▸ hj
      have e : elemAddr 0x10100810 8 j = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 (0xC0 + 8 * j) := heap_split newHeap 0xC0 (8 * j)
      have hn := num_block (n := 8) h e fun i hi ↦ .inr (.inr (.inr (.inr (.inl (by omega)))))
      refine ⟨hn.1, ?_⟩
      show wordOf (restrict d callerBlocks) (elemAddr 0x10100810 8 j + BitVec.ofNat 64 0) 8 = _
      rw [show elemAddr 0x10100810 8 j + BitVec.ofNat 64 0 = elemAddr 0x10100810 8 j from BitVec.add_zero _, hn.2, stacked_words.2 j hj']
      exact List.getD_eq_getElem _ _ hj
    · show _ = (stackedW.size + 2 ^ 14 - 1) / 2 ^ 14
      rw [hs]
      exact w168.trans (by decide)
    · rw [w152, w160, w168]
      refine ⟨Nat.le_refl 1, by decide, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rw [v0, v16]
      exact ⟨v.1, Nat.le_refl 0, by decide, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    · unfold progBytes
      rw [← head_length, List.drop_left]
      rfl

/-- **The program is in the memory**, as a compiler's caller has it. -/
theorem caller_program (h : HasProgram d) : callerRepr.programAt d (BitVec.ofNat 64 progAt) wProgram callerBlocks := by
  have w : ∀ i < 23, fieldOf d (BitVec.ofNat 64 progAt) i = progWords.getD i 0 := fun i hi ↦
    (field_prog h (o := 8 * i) rfl (by omega)).trans (head_words i hi)
  have w9 : ∀ i, 9 + i < 23 → fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 72) i = progWords.getD (9 + i) 0 := fun i hi ↦
    (field_prog h (o := 8 * (9 + i)) (by rw [add_ofNat_add, Nat.mul_add]) (by omega)).trans (head_words _ hi)
  have w19 : ∀ i, 19 + i < 23 → fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 152) i = progWords.getD (19 + i) 0 := fun i hi ↦
    (field_prog h (o := 8 * (19 + i)) (by rw [add_ofNat_add, Nat.mul_add]) (by omega)).trans (head_words _ hi)
  have f : ∀ i < 2, fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) i = [1, 0x101007A0].getD i 0 := fun i hi ↦
    (field_heap h (o := 0x70 + 8 * i) (by rw [show BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0) = BitVec.ofNat 64 (newHeap + 0x70) by decide, heap_split]) (by omega)).trans
      ((by decide +kernel : ∀ i < 2, bsWord heapBytes (0x70 + 8 * i) 8 = [1, 0x101007A0].getD i 0) i hi)
  have v : ∀ i < 3, fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) i = [0, 8, 0].getD i 0 := fun i hi ↦
    (field_heap h (o := 0x150 + 8 * i) (by rw [show BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0) = BitVec.ofNat 64 (newHeap + 0x150) by decide, heap_split]) (by omega)).trans
      ((by decide +kernel : ∀ i < 3, bsWord heapBytes (0x150 + 8 * i) 8 = [0, 8, 0].getD i 0) i hi)
  have m0 : fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 72) 1 = 0 := w9 1 (by decide)
  refine ⟨⟨progBytes, prog_length, fun i hi ↦ ?_, layout h⟩, ⟨fun h0 ↦ absurd m0 h0, ?_, ?_, fun j hj ↦ ?_⟩, ?_⟩
  · rw [h.prog i (prog_length ▸ hi), List.getD_eq_getElem _ _ hi]
  · rw [w 5 (by decide), w 3 (by decide)]
    decide
  · rw [w19 2 (by decide), w19 0 (by decide)]
    decide
  · rw [w19 2 (by decide)] at hj
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [show fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 152) 1 = 0x101008A0 from w19 1 (by decide), v 2 (by decide), v 0 (by decide)]
    decide
  · have p0 : fieldOf d (BitVec.ofNat 64 progAt) 0 = 1 := w 0 (by decide)
    have p1 : fieldOf d (BitVec.ofNat 64 progAt) 1 = 0x10100760 := w 1 (by decide)
    have p3 : fieldOf d (BitVec.ofNat 64 progAt) 3 = 1 := w 3 (by decide)
    have p4 : fieldOf d (BitVec.ofNat 64 progAt) 4 = 0x101007C0 := w 4 (by decide)
    have p5 : fieldOf d (BitVec.ofNat 64 progAt) 5 = 1 := w 5 (by decide)
    have p6 : fieldOf d (BitVec.ofNat 64 progAt) 6 = 1 := w 6 (by decide)
    have p7 : fieldOf d (BitVec.ofNat 64 progAt) 7 = 0x101007F0 := w 7 (by decide)
    have p16 : fieldOf d (BitVec.ofNat 64 progAt) 16 = 16 := w 16 (by decide)
    have p17 : fieldOf d (BitVec.ofNat 64 progAt) 17 = 0x10100810 := w 17 (by decide)
    have q0 : fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 152) 0 = 1 := w19 0 (by decide)
    have q1 : fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 152) 1 = 0x101008A0 := w19 1 (by decide)
    have q2 : fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 152) 2 = 1 := w19 2 (by decide)
    have f0 : fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) 0 = 1 := f 0 (by decide)
    have f1 : fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) 1 = 0x101007A0 := f 1 (by decide)
    have v0 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 0 = 0 := v 0 (by decide)
    have v1 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 1 = 8 := v 1 (by decide)
    have v2 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 2 = 0 := v 2 (by decide)
    unfold programBlocks ProverAsm.Model.End.hintsBlocks ProverAsm.Model.End.bytecodeBlocks ProverAsm.Model.End.arrayBlocks
    simp only [m0, p0, p1, p3, p4, p5, p6, p7, p16, p17, q0, q1, q2, List.range_one, List.flatMap_cons, List.flatMap_nil, f0, f1, v0, v1, v2, List.range_zero]
    rfl

end

end

#guard_axioms program_of
#guard_axioms spelled
#guard_axioms caller_program

end ProverAsm.Witness.CallerProgram
