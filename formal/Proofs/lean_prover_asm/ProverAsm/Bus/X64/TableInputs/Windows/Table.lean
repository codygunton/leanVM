module

public import ProverAsm.Contract.Bus.WeightsOf
import ProverAsm.Heavy

/-!
# The two tables of windows

`wordWindowsBytes n ws` is `n` rows of 64 bytes, each word's two windows, then `n` counts. For both tables of
`weights_of`: at most two windows to a word (`count_le`), every window in the first `len` bits and within a word
(`window_ok`), and the words that the code reads: word `w`'s count (`count_word`) and the four words of its window `i`
(`window_word`).
-/

namespace ProverAsm.Bus.X64.TableInputs.Windows

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Bus.WeightsOf

@[expose] public section

/-- The label of a table's windows. -/
def dataLabel (t : WeightTable) : Label := if t.words = keccakOutputWords then outputWindowsLabel else inputWindowsLabel

/-- A window's word `j`: slot, first bit, length, the word's bit. -/
def field (w : Window) : Nat → Nat
  | 0 => w.slot | 1 => w.fromBit | 2 => w.len | _ => w.toBit

/-- The bytes of a table. -/
def bytesOf (t : WeightTable) : List UInt8 := wordWindowsBytes t.words t.windows

/-- What `weights_of` needs of a table. -/
def tableOk (t : WeightTable) : Bool :=
  (List.range t.words).all fun w ↦ decide ((t.windows w).length ≤ 2) && (t.windows w).all fun x ↦
    decide (64 * x.slot + x.fromBit + x.len ≤ t.len) && decide (x.toBit + x.len ≤ 64) && decide (x.slot < 64)

/-- The words of a table, as the code reads them. -/
def wordsOk (t : WeightTable) : Bool :=
  (List.range t.words).all fun w ↦
    ((bytesOf t).drop (64 * t.words + 8 * w)).take 8 == wordBytes (t.windows w).length.toUInt64 &&
      (List.range (t.windows w).length).all fun i ↦ (List.range 4).all fun j ↦
        ((bytesOf t).drop (64 * w + 32 * i + 8 * j)).take 8 ==
          wordBytes (field ((t.windows w).getD i default) j).toUInt64

end

public section

theorem tables_ok : ∀ t ∈ weightTables, tableOk t = true := by
  intro t ht
  simp only [weightTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> decide +kernel

theorem words_output : wordsOk outputTable = true := by decide +kernel

theorem words_input : wordsOk inputTable = true := by decide +kernel

theorem words_ok : ∀ t ∈ weightTables, wordsOk t = true := by
  intro t ht
  simp only [weightTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact words_output
  · exact words_input

variable {t : WeightTable} {w : Nat}

/-- At most two windows to a word. -/
theorem count_le (ht : t ∈ weightTables) (hw : w < t.words) : (t.windows w).length ≤ 2 := by
  have h := List.all_eq_true.mp (tables_ok t ht) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **Every window lies in the first `len` bits**, and within a word. -/
theorem window_ok (ht : t ∈ weightTables) (hw : w < t.words) {x : Window} (hx : x ∈ t.windows w) :
    64 * x.slot + x.fromBit + x.len ≤ t.len ∧ x.toBit + x.len ≤ 64 ∧ x.slot < 64 := by
  have h := List.all_eq_true.mp (tables_ok t ht) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **Word `w`'s count** in the table. -/
theorem count_word (ht : t ∈ weightTables) (hw : w < t.words) :
    ((bytesOf t).drop (64 * t.words + 8 * w)).take 8 = wordBytes (t.windows w).length.toUInt64 := by
  have h := List.all_eq_true.mp (words_ok t ht) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- **The four words of window `i`** of word `w`. -/
theorem window_word (ht : t ∈ weightTables) (hw : w < t.words) {i j : Nat} (hi : i < (t.windows w).length)
    (hj : j < 4) : ((bytesOf t).drop (64 * w + 32 * i + 8 * j)).take 8 =
      wordBytes (field ((t.windows w)[i]) j).toUInt64 := by
  have h := List.all_eq_true.mp (words_ok t ht) w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h2

end

end ProverAsm.Bus.X64.TableInputs.Windows
