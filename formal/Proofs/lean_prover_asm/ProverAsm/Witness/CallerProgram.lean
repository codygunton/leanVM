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
- `HasProgram ws d`: `d` has these bytes, with the first words `ws` of the `Program`;
- **`caller_program`**: such a memory has the program at `progAt`, in the blocks `callerBlocks` (`callerRepr`);
- **`shim_program`**: with the words `shimWords`, it has the same program as the C entry makes it, with no function and no line, in the blocks `shimBlocks` (`shimRepr`).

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

/-- The same words of the `Program` that the C entry makes: `fn_ranges` and `src_lines` are empty. -/
def shimWords : List Nat :=
  [1, 0x10100760, 1, 0, 8, 0, 0, 4, 0, 16, 0, 0, 0, 0, 0, 0, 16, 0x10100810, 16, 1, 0x101008A0, 1, 16]

/-- The bytes of the words `ws`. -/
def headBytes (ws : List Nat) : List UInt8 := ws.flatMap (numBytes 8)

/-- **The 216 bytes of a `Program`** with the first words `ws`: the words, then the IV. -/
noncomputable def progBytes (ws : List Nat) : List UInt8 :=
  headBytes ws ++ LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.Verifier.fiatShamirIv (stackedW.map kOf).toList)

/-- **The program's blocks**, in the order of its drop. -/
def callerBlocks : List HeapBlock :=
  [(0x10100760#64, 48), (0x101007A0#64, 1), (0x101007C0#64, 32), (0x101007F0#64, 4), (0x10100810#64, 128), (0x101008A0#64, 24)]

/-- **The blocks of the C entry's program**: those of `callerBlocks` but the function's and the line's. -/
def shimBlocks : List HeapBlock := [(0x10100760#64, 48), (0x10100810#64, 128), (0x101008A0#64, 24)]

/-- **The first words of a `Program` that holds `wProgram`**: the bytes give them back, and off `fn_ranges` and `src_lines` they are those of `progWords`. -/
structure HeadOk (ws : List Nat) : Prop where
  len : (headBytes ws).length = 184
  words : ∀ i < 23, bsWord (headBytes ws) (8 * i) 8 = ws.getD i 0
  frame : bsWord (headBytes ws) 120 4 = 0
  same : ∀ i < 23, i < 3 ∨ 9 ≤ i → ws.getD i 0 = progWords.getD i 0

/-- **`d` has the program's bytes**, with the first words `ws`. -/
structure HasProgram (ws : List Nat) (d : DataMem) : Prop where
  heap : ∀ i < 368, d.get? (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 i) = some (heapBytes.getD i 0)
  prog : ∀ i < 216, d.get? (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i) = some ((progBytes ws).getD i 0)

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

theorem headOk : HeadOk progWords ∧ HeadOk shimWords :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

section
variable {ws : List Nat}

theorem prog_length (hw : HeadOk ws) : (progBytes ws).length = 216 := by
  unfold progBytes
  rw [List.length_append, hw.len, ProverX64V3Clmul.Shim.ProgramNew.Fin.digestBytes_length]

/-- A number in bytes of memory is that of the list. -/
theorem word_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {k n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (bs.getD (k + i) 0)) :
    wordOf d a n = bsWord bs k n := by
  unfold wordOf bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.1 hi)]
  rfl

theorem head_word (hw : HeadOk ws) {o n : Nat} (h : o + n ≤ 184) : bsWord (progBytes ws) o n = bsWord (headBytes ws) o n := by
  unfold bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.1 hi
  unfold progBytes
  rw [List.getD_append _ _ _ _ (by rw [hw.len]; omega)]

/-- A word of the `Program`, by its index. -/
theorem prog_word (hw : HeadOk ws) {o v : Nat} (i : Nat) (ho : o = 8 * i) (hi : i < 23) (hv : ws.getD i 0 = v) : bsWord (progBytes ws) o 8 = v := by
  subst ho
  rw [head_word hw (by omega), hw.words i hi, hv]

/-- A word off the functions and the lines. -/
theorem same_word (hw : HeadOk ws) {o v : Nat} (i : Nat) (ho : o = 8 * i) (hi : i < 23) (h : i < 3 ∨ 9 ≤ i) (hv : progWords.getD i 0 = v) :
    bsWord (progBytes ws) o 8 = v := prog_word hw i ho hi ((hw.same i hi h).trans hv)

variable {d : DataMem}

/-- A field of the `Program` in memory. -/
theorem field_prog (hw : HeadOk ws) (h : HasProgram ws d) {a : BitVec 64} {k i : Nat} (e : a + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 progAt + BitVec.ofNat 64 (8 * i))
    (hi : i < 23) : fieldOf d a k = ws.getD i 0 := by
  unfold fieldOf
  rw [e, ← hw.words i hi, ← head_word hw (by omega)]
  refine word_eq fun j hj ↦ ?_
  rw [add_ofNat_add]
  exact h.prog _ (by omega)

theorem heap_split (a k : Nat) (i : Nat) : BitVec.ofNat 64 (a + k) + BitVec.ofNat 64 i = BitVec.ofNat 64 a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.ofNat_add, add_ofNat_add]

/-- **The restriction to the blocks `bl` reads the heap's bytes** in a block of `bl`. -/
theorem read_block (h : HasProgram ws d) {bl : List HeapBlock} (o n : Nat) {k : Nat} (hm : (BitVec.ofNat 64 (newHeap + o), n) ∈ bl) (h1 : o ≤ k) (h2 : k < o + n)
    (h3 : o + n ≤ 368) : (restrict d bl).get? (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 k) = some (heapBytes.getD k 0) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [← heap_split, restrict_of_mem hm (by omega) (by omega), heap_split]
  exact h.heap _ (by omega)

/-- A number in a block, in the restriction. -/
theorem num_block (h : HasProgram ws d) {bl : List HeapBlock} (o m : Nat) {a : BitVec 64} {k n : Nat} (hm : (BitVec.ofNat 64 (newHeap + o), m) ∈ bl)
    (e : a = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 k) (h1 : o ≤ k) (h2 : k + n ≤ o + m) (h3 : o + m ≤ 368) :
    Mapped (restrict d bl) a n ∧ wordOf (restrict d bl) a n = bsWord heapBytes k n := by
  have hr : ∀ i < n, (restrict d bl).get? (a + BitVec.ofNat 64 i) = some (heapBytes.getD (k + i) 0) := fun i hi ↦ by
    rw [e, add_ofNat_add]
    exact read_block h o m hm (by omega) (by omega) h3
  exact ⟨fun i hi ↦ by rw [hr i hi]; rfl, word_eq hr⟩

/-- A field in a block, in the memory. -/
theorem field_heap (h : HasProgram ws d) {a : BitVec 64} {k o : Nat} (e : a + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 o) (ho : o + 8 ≤ 368) :
    fieldOf d a k = bsWord heapBytes o 8 := by
  unfold fieldOf
  rw [e]
  refine word_eq fun i hi ↦ ?_
  rw [add_ofNat_add]
  exact h.heap _ (by omega)

end

/-- The words of the stacked bytecode. -/
theorem stacked_words : stackedW.toList.length = 16 ∧ ∀ i < 16, bsWord heapBytes (0xC0 + 8 * i) 8 = stackedW.toList.getD i 0 := by decide +kernel

/-! ## The layout -/

section
variable {ws : List Nat} {d : DataMem}

/-- **The compiled program and the stacked bytecode** in the restriction to blocks `bl` that have the three of `shimBlocks`. -/
theorem layout_body (hw : HeadOk ws) (h : HasProgram ws d) {bl : List HeapBlock} (hb : ∀ b ∈ shimBlocks, b ∈ bl) :
    (compiledBlocks (progBytes ws) (restrict d bl) = [(0x10100760#64, 48)] ∧ stackedBlocks (progBytes ws) (restrict d bl) = [(0x10100810#64, 128), (0x101008A0#64, 24)]) ∧
      (bsWord (progBytes ws) 16 8 = wProgram.decoded.prog.length ∧
        VecBody (restrict d bl) 48 8 (OpAt (restrict d bl)) (bsWord (progBytes ws) 0 8) (bsWord (progBytes ws) 8 8) wProgram.decoded.prog) ∧
      HintsAt (restrict d bl) (bsWord (progBytes ws) 72 8) (bsWord (progBytes ws) 80 8) (bsWord (progBytes ws) 96 8) wProgram.decoded.hints ∧
      bsWord (progBytes ws) 120 4 = wProgram.decoded.mainFrame ∧ StackedAt (restrict d bl) (progBytes ws) wProgram.stacked := by
  have w0 : bsWord (progBytes ws) 0 8 = 1 := same_word hw 0 rfl (by decide) (by decide) rfl
  have w8 : bsWord (progBytes ws) 8 8 = 0x10100760 := same_word hw 1 rfl (by decide) (by decide) rfl
  have w16 : bsWord (progBytes ws) 16 8 = 1 := same_word hw 2 rfl (by decide) (by decide) rfl
  have w72 : bsWord (progBytes ws) 72 8 = 16 := same_word hw 9 rfl (by decide) (by decide) rfl
  have w80 : bsWord (progBytes ws) 80 8 = 0 := same_word hw 10 rfl (by decide) (by decide) rfl
  have w96 : bsWord (progBytes ws) 96 8 = 0 := same_word hw 12 rfl (by decide) (by decide) rfl
  have w120 : bsWord (progBytes ws) 120 4 = 0 := (head_word hw (by decide)).trans hw.frame
  have w128 : bsWord (progBytes ws) 128 8 = 16 := same_word hw 16 rfl (by decide) (by decide) rfl
  have w136 : bsWord (progBytes ws) 136 8 = 0x10100810 := same_word hw 17 rfl (by decide) (by decide) rfl
  have w144 : bsWord (progBytes ws) 144 8 = 16 := same_word hw 18 rfl (by decide) (by decide) rfl
  have w152 : bsWord (progBytes ws) 152 8 = 1 := same_word hw 19 rfl (by decide) (by decide) rfl
  have w160 : bsWord (progBytes ws) 160 8 = 0x101008A0 := same_word hw 20 rfl (by decide) (by decide) rfl
  have w168 : bsWord (progBytes ws) 168 8 = 1 := same_word hw 21 rfl (by decide) (by decide) rfl
  have w176 : bsWord (progBytes ws) 176 8 = 16 := same_word hw 22 rfl (by decide) (by decide) rfl
  have b1 : (BitVec.ofNat 64 (newHeap + 0x10), 48) ∈ bl := hb _ (by decide)
  have b2 : (BitVec.ofNat 64 (newHeap + 0xC0), 128) ∈ bl := hb _ (by decide)
  have b3 : (BitVec.ofNat 64 (newHeap + 0x150), 24) ∈ bl := hb _ (by decide)
  -- the inner `Vec`
  have v := num_block (n := 24) h _ _ b3 (a := elemAddr 0x101008A0 24 0) (k := 0x150) (by decide) (by decide) (by decide) (by decide)
  have v0 : u64At (restrict d bl) (elemAddr 0x101008A0 24 0) 0 = 0 :=
    (num_block h _ _ b3 (k := 0x150) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  have v8 : u64At (restrict d bl) (elemAddr 0x101008A0 24 0) 8 = 8 :=
    (num_block h _ _ b3 (k := 0x158) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  have v16 : u64At (restrict d bl) (elemAddr 0x101008A0 24 0) 16 = 0 :=
    (num_block h _ _ b3 (k := 0x160) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  have hs : stackedW.size = 16 := by rw [← Array.length_toList]; exact stacked_words.1
  refine ⟨⟨?_, ?_⟩, ⟨w16, ?_⟩, ?_, w120, ?_⟩
  · unfold compiledBlocks Repr.hintsBlocks
    simp only [w0, w8, w80]
    rfl
  · unfold stackedBlocks Repr.bytecodeBlocks Repr.arrayBlocks
    simp only [w128, w136, w152, w160, w168, List.range_one, List.flatMap_cons, List.flatMap_nil, v0, v8, v16, List.range_zero]
    rfl
  · rw [w0, w8]
    refine ⟨Nat.le_refl 1, by decide, by decide, by decide, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have hm := num_block (n := 48) h _ _ b1 (a := elemAddr 0x10100760 48 0) (k := 0x10) (by decide) (by decide) (by decide) (by decide)
    refine ⟨hm.1, ?_, ?_, ?_, ?_⟩
    · show ((((restrict d bl).get? (elemAddr 0x10100760 48 0 + BitVec.ofNat 64 0)).getD 0).toNat = 0)
      rw [show elemAddr 0x10100760 48 0 + BitVec.ofNat 64 0 = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 0x10 by decide,
        read_block h _ _ b1 (by decide) (by decide) (by decide)]
      decide +kernel
    · exact (num_block h _ _ b1 (k := 0x14) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
    · exact (num_block h _ _ b1 (k := 0x18) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
    · exact (num_block h _ _ b1 (k := 0x1C) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  · rw [w72, w80, w96]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h0 ↦ absurd rfl h0⟩
  · show bsWord (progBytes ws) 144 8 = stackedW.size ∧ _
    refine ⟨w144.trans hs.symm, ?_, ?_, ?_, w176.trans hs.symm, ?_⟩
    · rw [w128, w136]
      refine ⟨Nat.le_of_eq stacked_words.1, by decide, by decide, by decide, fun j hj ↦ ?_⟩
      have hj' : j < 16 := by
        have := stacked_words.1
        exact this ▸ hj
      have e : elemAddr 0x10100810 8 j = BitVec.ofNat 64 newHeap + BitVec.ofNat 64 (0xC0 + 8 * j) := heap_split newHeap 0xC0 (8 * j)
      have hn := num_block (n := 8) h _ _ b2 e (by omega) (by omega) (by decide)
      refine ⟨hn.1, ?_⟩
      show wordOf (restrict d bl) (elemAddr 0x10100810 8 j + BitVec.ofNat 64 0) 8 = _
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
      rw [← hw.len, List.drop_left]
      rfl

/-- `CallerLayout`, in the restriction to the blocks. -/
theorem layout (h : HasProgram progWords d) : CallerLayout (restrict d callerBlocks) (progBytes progWords) wProgram callerBlocks := by
  have hw := headOk.1
  obtain ⟨⟨c1, c2⟩, h1, h2, h3, h4⟩ := layout_body hw h (bl := callerBlocks) (by decide)
  have w24 : bsWord (progBytes progWords) 24 8 = 1 := prog_word hw 3 rfl (by decide) rfl
  have w32 : bsWord (progBytes progWords) 32 8 = 0x101007C0 := prog_word hw 4 rfl (by decide) rfl
  have w40 : bsWord (progBytes progWords) 40 8 = 1 := prog_word hw 5 rfl (by decide) rfl
  have w48 : bsWord (progBytes progWords) 48 8 = 1 := prog_word hw 6 rfl (by decide) rfl
  have w56 : bsWord (progBytes progWords) 56 8 = 0x101007F0 := prog_word hw 7 rfl (by decide) rfl
  have w64 : bsWord (progBytes progWords) 64 8 = 1 := prog_word hw 8 rfl (by decide) rfl
  -- the function's entry
  have b : (BitVec.ofNat 64 (newHeap + 0x70), 32) ∈ callerBlocks := by decide
  have f := num_block (n := 32) h _ _ b (a := elemAddr 0x101007C0 32 0) (k := 0x70) (by decide) (by decide) (by decide) (by decide)
  have f0 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 0 = 1 :=
    (num_block h _ _ b (k := 0x70) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  have f8 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 8 = 0x101007A0 :=
    (num_block h _ _ b (k := 0x78) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  have f16 : u64At (restrict d callerBlocks) (elemAddr 0x101007C0 32 0) 16 = 1 :=
    (num_block h _ _ b (k := 0x80) (by decide) (by decide) (by decide) (by decide)).2.trans (by decide +kernel)
  refine ⟨?_, h1, ?_, h2, h3, h4⟩
  · rw [c1, c2]
    unfold siteBlocks Repr.arrayBlocks
    simp only [w24, w32, w40, w48, w56, List.range_one, List.flatMap_cons, List.flatMap_nil, f0, f8]
    rfl
  · unfold SitesShape
    simp only [w24, w32, w40, w48, w64]
    refine ⟨Nat.le_refl 1, by decide, Nat.le_refl 1, by decide, ⟨by decide, by decide, ?_⟩, fun j hj ↦ ?_⟩
    · simp only [List.range_one, List.map_cons, List.map_nil, f16]
      decide
    · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rw [f0, f16]
      exact ⟨f.1, Nat.le_refl 1, by decide⟩

/-- `ProgLayout`, in the restriction to the blocks. -/
theorem shim_layout (h : HasProgram shimWords d) : ProgLayout (restrict d shimBlocks) (progBytes shimWords) wProgram shimBlocks := by
  have hw := headOk.2
  obtain ⟨⟨c1, c2⟩, h1, h2, h3, h4⟩ := layout_body hw h (bl := shimBlocks) fun _ h ↦ h
  refine ⟨?_, ⟨h1.1, h1.2, prog_word hw 3 rfl (by decide) rfl, prog_word hw 5 rfl (by decide) rfl, prog_word hw 6 rfl (by decide) rfl, prog_word hw 8 rfl (by decide) rfl, h2⟩, h3, h4⟩
  unfold progBlocks
  rw [c1, c2]
  rfl

/-- **The two tables of a `Program` in the memory**, and the blocks that its drop frees off the functions and the lines. -/
theorem program_tables (hw : HeadOk ws) (h : HasProgram ws d) {a : BitVec 64} (ha : a = BitVec.ofNat 64 progAt) :
    (∀ i < 23, fieldOf d a i = ws.getD i 0) ∧ fieldOf d (a + BitVec.ofNat 64 72) 1 = 0 ∧ fieldOf d (a + BitVec.ofNat 64 152) 0 = 1 ∧
      fieldOf d (a + BitVec.ofNat 64 152) 1 = 0x101008A0 ∧ fieldOf d (a + BitVec.ofNat 64 152) 2 = 1 ∧
      ∀ i < 3, fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) i = [0, 8, 0].getD i 0 := by
  subst ha
  have w : ∀ (o k : Nat) {v : Nat}, o + k < 23 → 9 ≤ o + k → progWords.getD (o + k) 0 = v → fieldOf d (BitVec.ofNat 64 progAt + BitVec.ofNat 64 (8 * o)) k = v :=
    fun o k v h1 h2 e ↦ (field_prog hw h (i := o + k) (by rw [add_ofNat_add, Nat.mul_add]) h1).trans ((hw.same _ h1 (.inr h2)).trans e)
  exact ⟨fun i hi ↦ field_prog hw h rfl hi, w 9 1 (by decide) (by decide) rfl, w 19 0 (by decide) (by decide) rfl, w 19 1 (by decide) (by decide) rfl,
    w 19 2 (by decide) (by decide) rfl, fun i hi ↦
      (field_heap h (o := 0x150 + 8 * i) (by rw [show BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0) = BitVec.ofNat 64 (newHeap + 0x150) by decide, heap_split]) (by omega)).trans
        ((by decide +kernel : ∀ i < 3, bsWord heapBytes (0x150 + 8 * i) 8 = [0, 8, 0].getD i 0) i hi)⟩

/-- **The program is in the memory**, as a compiler's caller has it. -/
theorem caller_program (h : HasProgram progWords d) : callerRepr.programAt d (BitVec.ofNat 64 progAt) wProgram callerBlocks := by
  have hw := headOk.1
  obtain ⟨w, m0, q0, q1, q2, v⟩ := program_tables hw h rfl
  have f : ∀ i < 2, fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) i = [1, 0x101007A0].getD i 0 := fun i hi ↦
    (field_heap h (o := 0x70 + 8 * i) (by rw [show BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0) = BitVec.ofNat 64 (newHeap + 0x70) by decide, heap_split]) (by omega)).trans
      ((by decide +kernel : ∀ i < 2, bsWord heapBytes (0x70 + 8 * i) 8 = [1, 0x101007A0].getD i 0) i hi)
  refine ⟨⟨progBytes progWords, prog_length hw, fun i hi ↦ ?_, layout h⟩, ⟨fun h0 ↦ absurd m0 h0, ?_, ?_, fun j hj ↦ ?_⟩, ?_⟩
  · rw [h.prog i (prog_length hw ▸ hi), List.getD_eq_getElem _ _ hi]
  · rw [w 5 (by decide), w 3 (by decide)]
    decide
  · rw [q2, q0]
  · rw [q2] at hj
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [q1, v 2 (by decide), v 0 (by decide)]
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
    have f0 : fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) 0 = 1 := f 0 (by decide)
    have f1 : fieldOf d (BitVec.ofNat 64 0x101007C0 + BitVec.ofNat 64 (32 * 0)) 1 = 0x101007A0 := f 1 (by decide)
    have v0 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 0 = 0 := v 0 (by decide)
    have v1 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 1 = 8 := v 1 (by decide)
    have v2 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 2 = 0 := v 2 (by decide)
    unfold programBlocks ProverAsm.Model.End.hintsBlocks ProverAsm.Model.End.bytecodeBlocks ProverAsm.Model.End.arrayBlocks
    simp only [m0, p0, p1, p3, p4, p5, p6, p7, p16, p17, q0, q1, q2, List.range_one, List.flatMap_cons, List.flatMap_nil, f0, f1, v0, v1, v2, List.range_zero]
    rfl

/-- **The program is in the memory**, as the C entry makes it. -/
theorem shim_program (h : HasProgram shimWords d) : shimRepr.programAt d (BitVec.ofNat 64 progAt) wProgram shimBlocks := by
  have hw := headOk.2
  obtain ⟨w, m0, q0, q1, q2, v⟩ := program_tables hw h rfl
  refine ⟨⟨progBytes shimWords, prog_length hw, fun i hi ↦ ?_, shim_layout h⟩, ⟨fun h0 ↦ absurd m0 h0, ?_, ?_, fun j hj ↦ ?_⟩, ?_⟩
  · rw [h.prog i (prog_length hw ▸ hi), List.getD_eq_getElem _ _ hi]
  · rw [w 5 (by decide), w 3 (by decide)]
    decide
  · rw [q2, q0]
  · rw [q2] at hj
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rw [q1, v 2 (by decide), v 0 (by decide)]
    decide
  · have p0 : fieldOf d (BitVec.ofNat 64 progAt) 0 = 1 := w 0 (by decide)
    have p1 : fieldOf d (BitVec.ofNat 64 progAt) 1 = 0x10100760 := w 1 (by decide)
    have p3 : fieldOf d (BitVec.ofNat 64 progAt) 3 = 0 := w 3 (by decide)
    have p5 : fieldOf d (BitVec.ofNat 64 progAt) 5 = 0 := w 5 (by decide)
    have p6 : fieldOf d (BitVec.ofNat 64 progAt) 6 = 0 := w 6 (by decide)
    have p16 : fieldOf d (BitVec.ofNat 64 progAt) 16 = 16 := w 16 (by decide)
    have p17 : fieldOf d (BitVec.ofNat 64 progAt) 17 = 0x10100810 := w 17 (by decide)
    have v0 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 0 = 0 := v 0 (by decide)
    have v1 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 1 = 8 := v 1 (by decide)
    have v2 : fieldOf d (BitVec.ofNat 64 0x101008A0 + BitVec.ofNat 64 (24 * 0)) 2 = 0 := v 2 (by decide)
    unfold programBlocks ProverAsm.Model.End.hintsBlocks ProverAsm.Model.End.bytecodeBlocks ProverAsm.Model.End.arrayBlocks
    simp only [m0, p0, p1, p3, p5, p6, p16, p17, q0, q1, q2, List.range_one, List.flatMap_cons, List.flatMap_nil, v0, v1, v2, List.range_zero]
    rfl

end

end

#guard_axioms program_of
#guard_axioms spelled
#guard_axioms caller_program
#guard_axioms shim_program

end ProverAsm.Witness.CallerProgram
