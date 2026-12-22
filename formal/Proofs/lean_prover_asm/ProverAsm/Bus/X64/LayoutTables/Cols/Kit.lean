module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Cut
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Bus.X64.LayoutTables.ContractForm

/-!
# `cols`' `try_map`: strings, the model's search, and the conditions' values

- `str_eq`, `str_len`: a string is its UTF-8 bytes, as many as its `utf8ByteSize`;
- `colIndex_eq`, `col_next`: `col_index` is the first column equal to the name, and a name among the columns that is
  none of the first `i + 1` is past column `i`;
- `Rd`: bytes the search reads, data memory apart from the stack and the result; `Rd.sub`, part of them;
- the values of the walks' conditions (`zMin_eval`, `neB_eval`, `neJ_eval`, `tEq_eval`, `neI_eval`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

@[expose] public section

/-! ## Strings -/

theorem byteArray_loop (a : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
  induction h : a.size - i generalizing i r with
  | zero =>
    have hle : a.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_sub_eq_zero h
    rw [ByteArray.toList.loop, ite_eq_right_iff.mpr (fun h' => absurd h' (by
      show ¬ i < a.data.size; omega)), List.drop_eq_nil_of_le hle, List.append_nil]
  | succ n ih =>
    have hi : i < a.data.toList.length := by rw [Array.length_toList]; show i < a.size; omega
    rw [ByteArray.toList.loop, ite_eq_left_iff.mpr (fun h' => absurd (show i < a.size by omega) h'),
      ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hi]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    show a.data[i]! = _
    rw [getElem!_pos a.data i (by simpa using hi)]
    simp

theorem byteArray_toList (a : ByteArray) : a.toList = a.data.toList := by
  rw [ByteArray.toList, byteArray_loop]; simp

/-- A string is its UTF-8 bytes. -/
theorem str_eq {x y : String} (h : x.toUTF8.toList = y.toUTF8.toList) : x = y := by
  rw [← String.toByteArray_inj]
  rw [String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray, byteArray_toList, byteArray_toList] at h
  exact ByteArray.ext (Array.ext' h)

/-- A string has `utf8ByteSize` bytes. -/
theorem str_len (x : String) : x.toUTF8.toList.length = x.utf8ByteSize := by
  rw [byteArray_toList, Array.length_toList, String.toUTF8_eq_toByteArray]
  exact String.size_toByteArray

/-- Two strings with as many bytes and the same first `l` bytes, `l` their length, are equal. -/
theorem str_eq_of {x y : String} {l : Nat} (hx : x.utf8ByteSize = l) (hy : y.utf8ByteSize = l)
    (h : ∀ j < l, x.toUTF8.toList[j]? = y.toUTF8.toList[j]?) : x = y := by
  refine str_eq (List.ext_getElem? fun j => ?_)
  by_cases hj : j < l
  · exact h j hj
  · rw [List.getElem?_eq_none (by rw [str_len]; omega), List.getElem?_eq_none (by rw [str_len]; omega)]

/-! ## `col_index` -/

theorem getD_lt {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **`col_index` is the first column equal to the name.** -/
theorem colIndex_eq {cs : List String} {x : String} {i : Nat} (hi : i < cs.length) (he : cs.getD i "" = x)
    (hb : ∀ i' < i, cs.getD i' "" ≠ x) : colIndex cs x = i := by
  unfold colIndex
  rw [List.findIdx_eq hi]
  rw [getD_lt hi] at he
  refine ⟨by simp [he], fun j hj => ?_⟩
  have := hb j hj
  rw [getD_lt (by omega)] at this
  simpa using this

/-- A name among the columns, none of the first `i + 1`, is past column `i`. -/
theorem col_next {cs : List String} {x : String} (hx : x ∈ cs) {i : Nat} (hb : ∀ i' ≤ i, cs.getD i' "" ≠ x) :
    i + 1 < cs.length := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have : i < j := by
    refine Nat.lt_of_not_le fun hle => hb j hle ?_
    rw [getD_lt hj]
  omega

/-! ## Bytes the search reads -/

/-- Bytes the search reads: `l` bytes from `a`, data memory at the entry, not wrapping, apart from the stack and
from the result (`N` bytes at `r`). -/
def Rd (m0 : MachineData) (S : Nat) (r : BitVec 64) (N : Nat) (a : BitVec 64) (l : Nat) : Prop :=
  Mapped m0.dmem a l ∧ NoWrap a l ∧ Apart a l (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ Apart a l r N

/-- **Part of the bytes read.** -/
theorem Rd.sub {m0 : MachineData} {S N : Nat} {r a : BitVec 64} {l o l' : Nat} (h : Rd m0 S r N a l)
    (hl' : 0 < l') (ho : o + l' ≤ l) : Rd m0 S r N (a + BitVec.ofNat 64 o) l' := by
  obtain ⟨hm, hnw, h1, h2⟩ := h
  unfold NoWrap at hnw
  have ht : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [addr_add]; exact hm _ (by omega)
  · unfold NoWrap; rw [ht]; omega
  · unfold Apart at h1 ⊢; rw [ht]; omega
  · unfold Apart at h2 ⊢; rw [ht]; omega

/-! ## The conditions' values -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem ult64' (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem normC_eval (c : SBool) (b : Bool) : c.eval env = b ↔ (normC c b).1.eval env = (normC c b).2 := by
  cases c <;> try exact Iff.rfl
  rename_i c
  show (!c.eval env) = b ↔ c.eval env = !b
  cases c.eval env <;> cases b <;> simp

omit [Kraken.Labels] in
theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ x ∈ l, P x
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact allOf_mem h2 _ h

/-- **A condition of the leaf's**, up to negation. -/
theorem hasC_eval {cs : List (SBool × Bool)} {c : SBool} {b : Bool} (hc : CondsOk env cs)
    (h : hasC cs c b = true) : c.eval env = b := by
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at he
  rw [normC_eval, ← he, ← normC_eval]
  exact allOf_mem hc p hp

/-- The shorter length. -/
theorem minS_eval {s lc ln : Nat} (hc : env.load 2 8 8 = BitVec.ofNat 64 lc) (hn : env.vars (nameL s) =
    BitVec.ofNat 64 ln) (hlc : lc < 2 ^ 64) (hln : ln < 2 ^ 64) :
    (minS s).eval env = BitVec.ofNat 64 (min lc ln) := by
  show (if CmpOp.apply .ult .W64 (env.load 2 8 8) (env.vars (nameL s)) then env.load 2 8 8
    else env.vars (nameL s)) = _
  rw [ult64', hc, hn, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlc, Nat.mod_eq_of_lt hln]
  by_cases h : lc < ln
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- The head's test: the shorter length is zero. -/
theorem zMin_eval {s m : Nat} (hm : (minS s).eval env = BitVec.ofNat 64 m) (hm' : m < 2 ^ 64) :
    (zMin s).eval env = decide (m = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((minS s).eval env) ((minS s).eval env)) (BitVec.ofNat 64 0) = _
  rw [eq64, and64, hm]
  by_cases h : m = 0
  · subst h; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm'] at this
    exact h this

/-- The byte test: the bytes differ. -/
theorem neB_eval {x y : UInt8} (hx : env.load 2 0 1 = BitVec.ofNat 64 x.toNat)
    (hy : env.load 3 0 1 = BitVec.ofNat 64 y.toNat) : neB.eval env = decide (x ≠ y) := by
  show (!CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1)) (env.load 3 0 1)) = _
  rw [hx, hy]
  simp only [CmpOp.apply, UnOp.apply, low, ext, Width.bits]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, not_false_eq_true, decide_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne,
      ne_eq]
    intro he
    apply h
    have := congrArg BitVec.toNat he
    simp at this
    exact UInt8.toNat_inj.mp (by omega)

/-- The byte loop's test: the next byte is not the shorter length. -/
theorem neJ_eval {j m : Nat} (hj : env.vars 55 = BitVec.ofNat 64 j) (hm : env.vars 54 = BitVec.ofNat 64 m)
    (hjm : j < m) (hm' : m < 2 ^ 64) : neJ.eval env = decide (m ≠ j + 1) := by
  show (!CmpOp.apply .eq .W64 (env.vars 54) (BinOp.apply .add .W64 (env.vars 55) (BitVec.ofNat 64 1))) = _
  rw [eq64, hj, hm]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  by_cases h : m = j + 1
  · rw [h]; simp
  · rw [decide_eq_true h]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt (by omega)] at this
    exact h this

/-- The test: the common prefix is the name's length and the column's. -/
theorem tEq_eval (s : Nat) : (tEq s).eval env =
    decide (env.vars 58 = env.vars (nameL s) ∧ env.vars 53 = env.vars 58) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 (env.vars 58) (env.vars (nameL s)))
    (BinOp.apply .xor .W64 (env.vars 53) (env.vars 58))) (BitVec.ofNat 64 0) = _
  rw [eq64]
  simp only [BinOp.apply, low_W64, ext_W64]
  by_cases h : env.vars 58 = env.vars (nameL s) ∧ env.vars 53 = env.vars 58
  · rw [decide_eq_true h, h.1, ← h.1, h.2]; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    apply h
    rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff] at he
    exact he

/-- The test's next column: not past the last. -/
theorem neI_eval {i c : Nat} (hi : env.vars 50 = BitVec.ofNat 64 i) (hc : env.vars 2 = BitVec.ofNat 64 c)
    (hic : i < c) (hc' : c < 2 ^ 64) : neI.eval env = decide (i + 1 ≠ c) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.vars 50) (BitVec.ofNat 64 1)) (env.vars 2)) = _
  rw [eq64, hi, hc]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  by_cases h : i + 1 = c
  · rw [h]; simp
  · rw [decide_eq_true h]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt (by omega)] at this
    exact h this

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
