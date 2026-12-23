module

public import ProverAsm.Layout.Jobs.MemoryImage.Cells
import ProverAsm.Heavy

/-!
# The memory image's invariant is satisfiable

`memoryImageInv_sat`: for every placement of the labels whose `Cell::UNWRITTEN` does not wrap around, a
memory meets `MemoryImageInv` with one page of `2^16` cells at a nonzero `Box` address, `1024` cells (one
block) in the four columns, and an empty `gpow`. So `MemoryImageJobSpec`'s precondition asks for nothing
impossible.

The memory (`dW`) is a block of `N` bytes from `B`, away from `Cell::UNWRITTEN`, and the label's 32 zero
bytes. The block holds `19` words (`wv`) from its start, the environment's chain, then zero: the page
from `4096` (its cells unwritten, zero), the columns from `C`.
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit (off UsizeAt VecAt KsAt)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverAsm.Model.Witness.Columns (Memory Cell pageLog)
open LeanVM.Parameters (K)

@[expose] public section

/-- The block's words, from its start `b`: the environment (`x`, `pl`, `q`, `cp`), the pages' `Vec` (capacity,
buffer, length) and the memory's length, the page's address, the pair (`pl`, `gp`), the page log, `gpow`'s
`Vec`, the columns' addresses. -/
def wv (b : Nat) : List Nat :=
  [b + 32, b + 88, b + 72, b + 120, 1, b + 64, 1, 65536, b + 4096, b + 88, b + 96, 16, 0, b + 120, 0,
    b + 2101248, b + (2101248 + 8192), b + (2101248 + 16384), b + (2101248 + 24576)]

/-- The block's byte `i`: of the words, then zero. -/
def fB (b i : Nat) : UInt8 := if i < 152 then UInt8.ofNat ((wv b).getD (i / 8) 0 / 256 ^ (i % 8)) else 0

/-- The memory: the label's 32 zero bytes at `u`, the block at `B`. -/
def dW (u B : BitVec 64) : DataMem := writeBytes (writeBytes ∅ u (fun _ ↦ 0) 32) B (fB B.toNat) 2134016

/-- The block's start, away from `u`. -/
def wB (u : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (if u.toNat < 2 ^ 61 then 2 ^ 62 else 4096)

/-- The environment. -/
def wy (B : BitVec 64) : MemoryImageEnv where
  data := B + BitVec.ofNat 64 0
  x := B + BitVec.ofNat 64 32
  pl := B + BitVec.ofNat 64 88
  q := B + BitVec.ofNat 64 72
  cp := B + BitVec.ofNat 64 120
  gp := B + BitVec.ofNat 64 96
  gb := B + BitVec.ofNat 64 120
  pages := fun _ ↦ B + BitVec.ofNat 64 4096
  pb := B + BitVec.ofNat 64 64
  cols := [B + BitVec.ofNat 64 2101248, B + BitVec.ofNat 64 (2101248 + 8192), B + BitVec.ofNat 64 (2101248 + 16384),
    B + BitVec.ofNat 64 (2101248 + 24576)]

/-- A page of unwritten cells. -/
def wPage : Array Cell := Array.replicate (2 ^ 16) Cell.unwritten

/-- One page. -/
def wMem : Memory := ⟨#[wPage], 65536⟩

end

/-! ## Bytes -/

theorem wPage_size : wPage.size = 2 ^ 16 := Array.size_replicate

theorem wPage_getD {i : Nat} (hi : i < 2 ^ 16) : wPage.getD i Cell.unwritten = Cell.unwritten := by
  rw [wPage, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hi, Option.getD_some]

theorem wMem_size : wMem.pages.size = 1 := rfl

theorem wMem_page (h : 0 < wMem.pages.size) : wMem.pages[0]'h = wPage := rfl

section
variable {u B : BitVec 64}

theorem wB_spec (u : BitVec 64) :
    (wB u).toNat + 2134016 < 2 ^ 62 + 2 ^ 61 ∧ (wB u).toNat % 8 = 0 ∧ 4096 ≤ (wB u).toNat ∧
      (u.toNat + 32 ≤ (wB u).toNat ∨ (wB u).toNat + 2134016 ≤ u.toNat) := by
  unfold wB
  have := u.isLt
  split <;> rw [BitVec.toNat_ofNat] <;> omega

theorem ad_toNat (hB : B.toNat + 2134016 < 2 ^ 64) {o : Nat} (ho : o ≤ 2134016) :
    (B + BitVec.ofNat 64 o).toNat = B.toNat + o := toNat_add_ofNat _ _ (by have := hB; omega)

/-- A byte of the block. -/
theorem get_blk {o : Nat} (ho : o < 2134016) :
    (dW u B).get? (B + BitVec.ofNat 64 o) = some (fB B.toNat o) := by
  rw [dW, get?_writeBytes _ _ _ _ _ (by omega)]
  have : (B + BitVec.ofNat 64 o - B).toNat = o := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [this, ite_eq_left ho]

/-- A byte of the label. -/
theorem get_lab (hB : B.toNat + 2134016 < 2 ^ 64) (hu : u.toNat + 32 ≤ 2 ^ 64)
    (hap : u.toNat + 32 ≤ B.toNat ∨ B.toNat + 2134016 ≤ u.toNat) {i : Nat} (hi : i < 32) :
    (dW u B).get? (u + BitVec.ofNat 64 i) = some 0 := by
  have hui : (u + BitVec.ofNat 64 i).toNat = u.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [dW, get?_writeBytes _ _ _ _ _ (by omega), ite_eq_right (by rw [BitVec.toNat_sub, hui]; omega),
    get?_writeBytes _ _ _ _ _ (by decide)]
  have : (u + BitVec.ofNat 64 i - u).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [this, ite_eq_left hi]

theorem wv_le (b : Nat) (j : Nat) : (wv b).getD j 0 ≤ b + 2101248 + 24576 ∨ (wv b).getD j 0 ≤ 65536 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (wv b)[j]? with
  | none => right; simp
  | some v =>
    have hv := List.mem_of_getElem? h
    simp only [wv, List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [Option.getD_some]
    omega

/-- Word `j` of the block's start. -/
theorem w_byte {j i : Nat} (hj : j < 19) (hi : i < 8) :
    (dW u B).get? (B + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) =
      some (UInt8.ofNat ((wv B.toNat).getD j 0 / 256 ^ i)) := by
  rw [addr_add, get_blk (by omega), fB, ite_eq_left (by omega), show (8 * j + i) / 8 = j by omega,
    show (8 * j + i) % 8 = i by omega]

theorem w_word (hB : B.toNat + 2134016 < 2 ^ 64) {j : Nat} (hj : j < 19) :
    WordAt (dW u B) (B + BitVec.ofNat 64 (8 * j)) 8 ((wv B.toNat).getD j 0) :=
  wordAt_of_digits (by rcases wv_le B.toNat j with h | h <;> omega) fun i hi ↦ w_byte hj hi

/-- A `usize` from its bytes. -/
theorem usizeAt_of_bytes {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (n / 256 ^ i))) : UsizeAt d a n := by
  refine ⟨hn, fun i hi ↦ ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have hnn : n.toUInt64.toBitVec.toNat = n := by
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  simp only [wordBytes_byteOf, List.getElem_map, List.getElem_range]
  rw [h i hi8, Sym.byteOf, hnn, Nat.pow_mul]

theorem w_usize (hB : B.toNat + 2134016 < 2 ^ 64) {j : Nat} (hj : j < 19) :
    UsizeAt (dW u B) (B + BitVec.ofNat 64 (8 * j)) ((wv B.toNat).getD j 0) :=
  usizeAt_of_bytes (by rcases wv_le B.toNat j with h | h <;> omega) fun i hi ↦ w_byte hj hi

/-- A zero word past the block's words. -/
theorem z_word {o n : Nat} (ho : 152 ≤ o) (hn : o + n ≤ 2134016) :
    WordAt (dW u B) (B + BitVec.ofNat 64 o) n 0 :=
  wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ by
    rw [addr_add, get_blk (by omega), fB, ite_eq_right (by omega)]; simp

end

/-! ## The invariant, by part -/

section
variable {u B : BitVec 64}

theorem w_word' (hB : B.toNat + 2134016 < 2 ^ 64) {j o v : Nat} (hj : j < 19) (ho : o = 8 * j)
    (hv : (wv B.toNat).getD j 0 = v) : WordAt (dW u B) (B + BitVec.ofNat 64 o) 8 v := by
  subst ho hv; exact w_word hB hj

theorem w_usize' (hB : B.toNat + 2134016 < 2 ^ 64) {j o v : Nat} (hj : j < 19) (ho : o = 8 * j)
    (hv : (wv B.toNat).getD j 0 = v) : UsizeAt (dW u B) (B + BitVec.ofNat 64 o) v := by
  subst ho hv; exact w_usize hB hj

theorem mapB {o n : Nat} (h : o + n ≤ 2134016) : Mapped (dW u B) (B + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [addr_add, get_blk (by omega)]; rfl

theorem wy_cols (B : BitVec 64) : (wy B).cols = [B + BitVec.ofNat 64 2101248, B + BitVec.ofNat 64 (2101248 + 8192),
    B + BitVec.ofNat 64 (2101248 + 16384), B + BitVec.ofNat 64 (2101248 + 24576)] := rfl

/-- The environment's words. -/
theorem sat_env (hB : B.toNat + 2134016 < 2 ^ 64) :
    WordAt (dW u B) (wy B).data 8 (wy B).x.toNat ∧ WordAt (dW u B) ((wy B).data + 8#64) 8 (wy B).pl.toNat ∧
      WordAt (dW u B) ((wy B).data + 16#64) 8 (wy B).q.toNat ∧ WordAt (dW u B) ((wy B).data + 24#64) 8 (wy B).cp.toNat ∧
      WordAt (dW u B) (wy B).pl 1 pageLog ∧ WordAt (dW u B) (wy B).q 8 (wy B).pl.toNat ∧
      WordAt (dW u B) ((wy B).q + 8#64) 8 (wy B).gp.toNat := by
  have T : ∀ {o}, o ≤ 2134016 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun ho ↦ ad_toNat hB ho
  refine ⟨w_word' hB (j := 0) (by decide) rfl (by rw [show (wy B).x = B + BitVec.ofNat 64 32 from rfl, T (by decide)]; rfl),
    ?_, ?_, ?_, ?_, w_word' hB (j := 9) (by decide) rfl
      (by rw [show (wy B).pl = B + BitVec.ofNat 64 88 from rfl, T (by decide)]; rfl), ?_⟩
  · show WordAt _ (B + BitVec.ofNat 64 0 + BitVec.ofNat 64 8) 8 _
    rw [addr_add]
    exact w_word' hB (j := 1) (by decide) rfl (by rw [show (wy B).pl = B + BitVec.ofNat 64 88 from rfl, T (by decide)]; rfl)
  · show WordAt _ (B + BitVec.ofNat 64 0 + BitVec.ofNat 64 16) 8 _
    rw [addr_add]
    exact w_word' hB (j := 2) (by decide) rfl (by rw [show (wy B).q = B + BitVec.ofNat 64 72 from rfl, T (by decide)]; rfl)
  · show WordAt _ (B + BitVec.ofNat 64 0 + BitVec.ofNat 64 24) 8 _
    rw [addr_add]
    exact w_word' hB (j := 3) (by decide) rfl (by rw [show (wy B).cp = B + BitVec.ofNat 64 120 from rfl, T (by decide)]; rfl)
  · show WordAt (dW u B) (B + BitVec.ofNat 64 88) 1 16
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [addr_add, get_blk (by decide), fB, ite_eq_left (by decide)]; rfl
  · show WordAt (dW u B) (B + BitVec.ofNat 64 72 + BitVec.ofNat 64 8) 8 _
    rw [addr_add]
    exact w_word' hB (j := 10) (by decide) rfl (by rw [show (wy B).gp = B + BitVec.ofNat 64 96 from rfl, T (by decide)]; rfl)

/-- The columns' addresses. -/
theorem sat_cp (hB : B.toNat + 2134016 < 2 ^ 64) :
    ∀ c < 4, WordAt (dW u B) (off (wy B).cp (8 * c)) 8 ((wy B).cols.getD c 0).toNat := by
  intro c hc
  show WordAt (dW u B) (B + BitVec.ofNat 64 120 + BitVec.ofNat 64 (8 * c)) 8 _
  rw [addr_add, wy_cols]
  refine w_word' hB (j := 15 + c) (by omega) (by omega) ?_
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rw [ad_toNat hB (by decide)] <;> rfl

/-- The memory: its pages' `Vec`, its length, its page of unwritten cells. -/
theorem sat_cells (hB : B.toNat + 2134016 < 2 ^ 64) (hB8 : B.toNat % 8 = 0) : CellsAt (dW u B) (wy B).x wMem (wy B).pages (wy B).pb := by
  have T : ∀ {o}, o ≤ 2134016 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun ho ↦ ad_toNat hB ho
  have hs : wMem.pages.size = 1 := wMem_size
  have x24 : UsizeAt (dW u B) (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 24) wMem.len := by
    rw [addr_add]; exact w_usize' hB (j := 7) (by decide) rfl rfl
  have x8 : UsizeAt (dW u B) (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) (wy B).pb.toNat := by
    rw [addr_add]
    exact w_usize' hB (j := 5) (by decide) rfl (by rw [show (wy B).pb = B + BitVec.ofNat 64 64 from rfl, T (by decide)]; rfl)
  have x16 : UsizeAt (dW u B) (B + BitVec.ofNat 64 32 + BitVec.ofNat 64 16) wMem.pages.size := by
    rw [addr_add, hs]; exact w_usize' hB (j := 6) (by decide) rfl rfl
  refine ⟨x24, ⟨1, w_usize' hB (j := 4) (by decide) rfl rfl, x8, x16, by rw [hs], by decide, fun h ↦ ?_, ?_⟩,
    fun p hp ↦ ?_⟩
  · have := congrArg BitVec.toNat h
    rw [show (wy B).pb = B + BitVec.ofNat 64 64 from rfl, T (by decide)] at this
    simp at this
  · rw [show (wy B).pb = B + BitVec.ofNat 64 64 from rfl, T (by decide)]; omega
  · obtain rfl : p = 0 := by rw [hs] at hp; omega
    rw [wMem_page]
    refine ⟨wPage_size, ?_, ?_, fun i hi ↦ ?_⟩
    · show UsizeAt _ (B + BitVec.ofNat 64 64 + BitVec.ofNat 64 0) _
      rw [addr_add]
      exact w_usize' hB (j := 8) (by decide) rfl
        (by rw [show (wy B).pages 0 = B + BitVec.ofNat 64 4096 from rfl, T (by decide)]; rfl)
    · show (B + BitVec.ofNat 64 4096).toNat ≠ 0
      rw [T (by decide)]; omega
    · rw [wPage_getD hi]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hj' : j < 24 := by simpa [unwritten_bytes] using hj
        show (dW u B).get? (B + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) = _
        rw [addr_add, addr_add, get_blk (by omega), fB, ite_eq_right (by omega)]
        simp only [unwritten_bytes, List.getElem_replicate]
      · show WordAt _ (B + BitVec.ofNat 64 4096 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 24) 4 0
        rw [addr_add, addr_add]
        exact z_word (by omega) (by omega)

/-- `gpow`, empty. -/
theorem sat_gpow (hB : B.toNat + 2134016 < 2 ^ 64) (hB8 : B.toNat % 8 = 0) :
    VecAt (dW u B) (wy B).gp (wy B).gb (#[] : Array K).size ∧ KsAt (dW u B) (wy B).gb (#[] : Array K).toList := by
  have T : ∀ {o}, o ≤ 2134016 → (B + BitVec.ofNat 64 o).toNat = B.toNat + o := fun ho ↦ ad_toNat hB ho
  refine ⟨⟨0, w_usize' hB (j := 12) (by decide) rfl rfl, ?_, ?_, le_rfl, by decide, fun h ↦ ?_, ?_⟩, ?_, fun i hi ↦ ?_⟩
  · show UsizeAt _ (B + BitVec.ofNat 64 96 + BitVec.ofNat 64 8) _
    rw [addr_add]
    exact w_usize' hB (j := 13) (by decide) rfl
      (by rw [show (wy B).gb = B + BitVec.ofNat 64 120 from rfl, T (by decide)]; rfl)
  · show UsizeAt _ (B + BitVec.ofNat 64 96 + BitVec.ofNat 64 16) _
    rw [addr_add]
    exact w_usize' hB (j := 14) (by decide) rfl rfl
  · have := congrArg BitVec.toNat h
    rw [show (wy B).gb = B + BitVec.ofNat 64 120 from rfl, T (by decide)] at this
    simp at this
  · rw [show (wy B).gb = B + BitVec.ofNat 64 120 from rfl, T (by decide)]; omega
  · unfold NoWrap; rw [show (wy B).gb = B + BitVec.ofNat 64 120 from rfl, T (by decide)]; simp; omega
  · exact absurd hi (by simp)

/-- The regions the closure reads, in the block before the columns or the label's. -/
theorem sat_reads [Kraken.Labels] (hB : B.toNat + 2134016 < 2 ^ 64) :
    ∀ r ∈ memoryImageReads (wy B) wMem #[], r = (addrOf unwrittenCellLabel, 32) ∨
      (B.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ B.toNat + 2101248) := by
  have t : ∀ o ∈ [0, 32, 64, 72, 88, 96, 120, 4096], (B + BitVec.ofNat 64 o).toNat = B.toNat + o := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ad_toNat hB (by decide)
  have hs : wMem.pages.size = 1 := wMem_size
  have hg : (#[] : Array K).size = 0 := rfl
  have hpl : (2 : Nat) ^ pageLog = 65536 := rfl
  intro r hr
  simp only [memoryImageReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hr
  have h32 := t 32 (by simp); have h64 := t 64 (by simp); have h72 := t 72 (by simp)
  have h88 := t 88 (by simp); have h96 := t 96 (by simp); have h120 := t 120 (by simp)
  have h4096 := t 4096 (by simp)
  have h0 : (B + BitVec.ofNat 64 0).toNat = B.toNat := t 0 (by simp)
  rcases hr with (h | h | h | h | h | h | h | h | h) | ⟨p, -, h⟩ <;> subst h
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; rw [hs]; omega
  · right; dsimp only [wy]; omega
  · right; dsimp only [wy]; rw [hg]; omega
  · exact .inl rfl
  · right; dsimp only [wy]; rw [hpl]; omega

theorem sat_colsT (hB : B.toNat + 2134016 < 2 ^ 64) :
    ∀ c ∈ (wy B).cols, B.toNat + 2101248 ≤ c.toNat ∧ c.toNat + 8192 ≤ B.toNat + 2134016 := by
  intro c hc
  rw [wy_cols] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> rw [ad_toNat hB (by decide)] <;> omega

/-- The columns: mapped, pairwise apart, apart from what the closure reads. -/
theorem sat_cols [Kraken.Labels] (hB : B.toNat + 2134016 < 2 ^ 64) (hU : addrOf unwrittenCellLabel = u)
    (hu : u.toNat + 32 ≤ 2 ^ 64) (hap : u.toNat + 32 ≤ B.toNat ∨ B.toNat + 2134016 ≤ u.toNat) :
    ColumnsOut (dW u B) (wy B).cols 1024 (memoryImageReads (wy B) wMem #[]) := by
  have colsT := sat_colsT hB
  have readsT := sat_reads hB
  refine ⟨fun c hc ↦ ⟨?_, ?_⟩, ?_, ?_, fun r hr ↦ ?_⟩
  · have := colsT c hc
    rw [wy_cols] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact mapB (by omega)
  · have := colsT c hc; unfold NoWrap; omega
  · have ap : ∀ a a', a ≤ 2134016 → a' ≤ 2134016 → (a + 8192 ≤ a' ∨ a' + 8192 ≤ a) →
        Apart (B + BitVec.ofNat 64 a) (8 * 1024) (B + BitVec.ofNat 64 a') (8 * 1024) := by
      intro a a' ha ha' hne
      unfold Apart
      rw [ad_toNat hB ha, ad_toNat hB ha']
      omega
    rw [wy_cols]
    refine List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons
      (fun r hr ↦ ?_) (List.Pairwise.cons (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil))) <;>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with h | h | h <;> subst h <;> exact ap _ _ (by omega) (by omega) (by omega)
    · rcases hr with h | h <;> subst h <;> exact ap _ _ (by omega) (by omega) (by omega)
    · subst hr; exact ap _ _ (by omega) (by omega) (by omega)
  · rintro p ⟨rc, hrc, hpc⟩ ⟨r, hr, hpr⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hrc
    have hcT := colsT c hc
    simp only at hpc
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hpc
    rcases readsT r hr with rfl | ⟨h1, h2⟩
    · simp only at hpr
      rw [hU, ProverX64V3Clmul.Runtime.inRange_iff hu] at hpr
      omega
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hpr
      omega
  · rcases readsT r hr with rfl | ⟨h1, h2⟩
    · rw [hU]; exact hu
    · unfold NoWrap; omega

end

section
variable [Kraken.Labels]

/-- **The memory image's invariant is satisfiable**, with one page at a nonzero `Box` address and one
block of cells: for every placement of the labels whose `Cell::UNWRITTEN` does not wrap around. -/
theorem memoryImageInv_sat (hu : (addrOf unwrittenCellLabel).toNat + 32 ≤ 2 ^ 64) :
    ∃ (y : MemoryImageEnv) (mem : Memory) (gpow : Array K) (cells : Nat) (d : DataMem),
      0 < mem.pages.size ∧ y.pages 0 ≠ 0 ∧ 0 < cells / 1024 ∧ MemoryImageInv y mem gpow cells d := by
  obtain ⟨u, hU⟩ : ∃ u, addrOf unwrittenCellLabel = u := ⟨_, rfl⟩
  rw [hU] at hu
  obtain ⟨hB1, hB8, hB4, hap⟩ := wB_spec u
  generalize wB u = B at hB1 hB8 hB4 hap
  have hB : B.toNat + 2134016 < 2 ^ 64 := by omega
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := sat_env (u := u) hB
  obtain ⟨g1, g2⟩ := sat_gpow (u := u) hB hB8
  refine ⟨wy B, wMem, #[], 1024, dW u B, by rw [wMem_size]; decide, fun h ↦ ?_, Nat.one_pos,
    e0, e1, e2, e3, e4, e5, e6, rfl, sat_cp hB, sat_cells hB hB8, g1, g2, fun i hi ↦ ?_, sat_cols hB hU hu hap⟩
  · have := congrArg BitVec.toNat h
    rw [show (wy B).pages 0 = B + BitVec.ofNat 64 4096 from rfl, ad_toNat hB (by decide)] at this
    simp at this
  · have hi' : i < 32 := by simpa using hi
    rw [hU, get_lab hB hu hap hi', List.getElem_replicate]

end

#guard_axioms memoryImageInv_sat

end ProverAsm.Layout.Jobs.MemoryImage
