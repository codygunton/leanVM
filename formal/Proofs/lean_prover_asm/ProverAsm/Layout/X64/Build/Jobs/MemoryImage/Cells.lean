module

public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Head

/-!
# The memory image's closure: a line's cells

Line `L` of block `t` reads its eight cells into the line buffer: at cell `j`'s load (`cL j`, region
`9` the cell, in its page or `Cell::UNWRITTEN`) the count's bound check against `gpow`; after it
(`cM j`, region `10` `gpow`'s word of the count) the cell's three limbs and `gpow[count]` into the
buffer's words of cell `j`, then cell `j + 1`'s address.

- `memVal_cell`: the image's words of a cell are its limbs and `gpow[count]`;
- `Ok.cell_at`: cell `i`'s bytes at `cellAddr i`;
- `lh_step`, `l_step`, `m_step`: the steps, each to the next cut or a failed bound check
  (`panic_bounds_check`, a stop).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Columns (Memory Cell cellIn cellValues pageLog)
open LeanVM.Parameters (K E)

@[expose] public section

/-- A cell's four values: its three limbs and `gpow[count]`. -/
def cellVal (gpow : Array K) (c : Cell) (k : Nat) : K :=
  [c.word.limb 0, c.word.limb 1, c.word.limb 2, gpow.getD c.count 0].getD k 0

section
variable [Kraken.Labels]

/-- **At cell `j`'s load** (`cL j`): line `L` of block `t`, the buffer's words of the cells below `j`,
region `9` cell `j`, RAX `gpow`'s `Vec`. -/
def PL (x : Ctx) (t L j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LineG x t L g ∧ BufG x t L j g ∧ g 26 = x.cellAddr (cellNo t L j) ∧ reg d .rax = x.y.gp ∧
    x.MemAt (fun _ ↦ lineOff t L) d.dmem ∧ d.df = false

/-- **After cell `j`'s check** (`cM j`): its count (`41`) below `gpow`'s length, region `10` `gpow`'s
word of it. -/
def PM (x : Ctx) (t L j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LineG x t L g ∧ BufG x t L j g ∧ g 26 = x.cellAddr (cellNo t L j) ∧ reg d .rax = x.y.gp ∧
    (x.cellOf (cellNo t L j)).count < x.gpow.size ∧
    g 41 = BitVec.ofNat 64 (x.cellOf (cellNo t L j)).count ∧
    g 27 = x.y.gb + BitVec.ofNat 64 (8 * (x.cellOf (cellNo t L j)).count) ∧
    x.MemAt (fun _ ↦ lineOff t L) d.dmem ∧ d.df = false

end

/-! ## The image's words of a cell -/

theorem memVal_cell [Kraken.Labels] (x : Ctx) (k i : Nat) :
    memVal x.mem x.gpow k i = kWord (cellVal x.gpow (x.cellOf i) k) := by
  unfold memVal cellVal Ctx.cellOf cellValues
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => rfl

/-! ## A cell's bytes -/

theorem unwritten_bytes : (Cell.unwritten.word.toBytes) = List.replicate 24 (0 : UInt8) := by decide

section
variable [Kraken.Labels] {x : Ctx}

/-- **Cell `i`'s bytes**: at `cellAddr i`, in a region the closure reads, its word's `24` bytes and
its count's `4`. -/
theorem cell_bytes {d : DataMem} (hcs : CellsAt d x.y.x x.mem x.y.pages x.y.pb)
    (hz : BytesAt d (addrOf unwrittenCellLabel) (List.replicate 32 0))
    (i : Nat) :
    (∃ a N o, (a, N) ∈ memoryImageReads x.y x.mem x.gpow ∧ x.cellAddr i = a + BitVec.ofNat 64 o ∧
      o + 28 ≤ N ∧ Mapped d (x.cellAddr i) 28) ∧
    BytesAt d (x.cellAddr i) (x.cellOf i).word.toBytes ∧
    WordAt d (x.cellAddr i + BitVec.ofNat 64 24) 4 (x.cellOf i).count := by
  have hlen : ∀ c : Cell, c.word.toBytes.length = 24 := fun c ↦ by
    simp [E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have hmap : ∀ {a : BitVec 64} {c : Cell}, BytesAt d a c.word.toBytes →
      WordAt d (a + BitVec.ofNat 64 24) 4 c.count → Mapped d a 28 := fun hb hw ↦ by
    refine Mapped.join (m := 24) (n := 4) (fun j hj ↦ ?_) hw.1
    rw [hb j (by rw [hlen]; exact hj)]; rfl
  by_cases hp : i / 2 ^ 16 < x.mem.pages.size
  · have hcell : x.cellOf i = x.mem.pages[i / 2 ^ 16].getD (i % 2 ^ 16) Cell.unwritten := by
      simp only [Ctx.cellOf, cellIn, ProverAsm.Model.Witness.Columns.Memory.page, pageLog,
        Nat.shiftRight_eq_div_pow, Array.getElem?_eq_getElem hp]
      rw [Nat.and_two_pow_sub_one_eq_mod]
    have haddr : x.cellAddr i = x.y.pages (i / 2 ^ 16) + BitVec.ofNat 64 (32 * (i % 2 ^ 16)) := by
      unfold Ctx.cellAddr; exact ite_eq_left hp
    obtain ⟨-, -, -, -, hpages⟩ := hcs
    obtain ⟨-, -, -, -, hcl⟩ := hpages _ hp
    obtain ⟨hb, hw⟩ := hcl (i % 2 ^ 16) (Nat.mod_lt _ (by decide))
    rw [← hcell] at hb hw
    rw [haddr]
    have hw' : WordAt d (x.y.pages (i / 2 ^ 16) + BitVec.ofNat 64 (32 * (i % 2 ^ 16)) +
        BitVec.ofNat 64 24) 4 (x.cellOf i).count := hw
    refine ⟨⟨_, _, 32 * (i % 2 ^ 16), r_page hp, rfl, ?_, hmap hb hw'⟩, hb, hw'⟩
    have := Nat.mod_lt i (show 0 < 2 ^ 16 by decide)
    simp only [pageLog]
    omega
  · have hcell : x.cellOf i = Cell.unwritten := by
      simp only [Ctx.cellOf, cellIn, ProverAsm.Model.Witness.Columns.Memory.page, pageLog,
        Nat.shiftRight_eq_div_pow]
      rw [Array.getElem?_eq_none (by omega)]
    have haddr : x.cellAddr i = addrOf unwrittenCellLabel := by
      unfold Ctx.cellAddr; exact ite_eq_right hp
    have hz24 : BytesAt d (addrOf unwrittenCellLabel) (List.replicate 24 0) := fun j hj ↦ by
      have hj' : j < 24 := by simpa using hj
      rw [hz j (by simp; omega), List.getElem_replicate, List.getElem_replicate]
    have hb : BytesAt d (addrOf unwrittenCellLabel) (x.cellOf i).word.toBytes := by
      rw [hcell, unwritten_bytes]; exact hz24
    have hw : WordAt d (addrOf unwrittenCellLabel + BitVec.ofNat 64 24) 4 (x.cellOf i).count := by
      rw [hcell]
      refine wordAt_of_digits (by decide) fun j hj ↦ ?_
      rw [addr_add, hz (24 + j) (by simp; omega), List.getElem_replicate]
      simp [Cell.unwritten]
    rw [haddr]
    refine ⟨⟨_, _, 0, r_unw, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero], by decide,
      hmap hb hw⟩, hb, hw⟩

/-- **Cell `i`'s bytes** at the entry. -/
theorem Ok.cell_at (hx : Ok x) (i : Nat) :
    (∃ a N o, (a, N) ∈ memoryImageReads x.y x.mem x.gpow ∧ x.cellAddr i = a + BitVec.ofNat 64 o ∧
      o + 28 ≤ N ∧ Mapped x.m0.dmem (x.cellAddr i) 28) ∧
    BytesAt x.m0.dmem (x.cellAddr i) (x.cellOf i).word.toBytes ∧
    WordAt x.m0.dmem (x.cellAddr i + BitVec.ofNat 64 24) 4 (x.cellOf i).count := cell_bytes hx.cellsAt hx.unw i

omit [Kraken.Labels] in
theorem kToBytes_length (a : K) : a.toBytes.length = 8 := by
  simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

omit [Kraken.Labels] in
/-- Byte `8 n + s` of `K` words' bytes is byte `s` of word `n`. -/
theorem flatMap_kBytes_get : ∀ (l : List K) {n s : Nat}, n < l.length → s < 8 →
    (l.flatMap K.toBytes)[8 * n + s]? = (l[n]!).toBytes[s]?
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, n, s, hn, hs => by
    rw [List.flatMap_cons]
    rcases n with _ | n
    · rw [List.getElem?_append_left (by rw [kToBytes_length]; omega)]
      simp
    · rw [List.getElem?_append_right (by rw [kToBytes_length]; omega), kToBytes_length,
        show 8 * (n + 1) + s - 8 = 8 * n + s by omega,
        flatMap_kBytes_get l (by simp at hn; omega) hs]
      simp

/-- `gpow[n]`'s word at `gb + 8 n`. -/
theorem Ok.gpow_at (hx : Ok x) {n : Nat} (hn : n < x.gpow.size) :
    WordAt x.m0.dmem (x.y.gb + BitVec.ofNat 64 (8 * n)) 8 (kWord (x.gpow.getD n 0)).toNat := by
  obtain ⟨-, hb⟩ := hx.ks
  refine wordAt_kBytes fun i hi ↦ ?_
  rw [addr_add]
  have hl : (x.gpow.toList.flatMap LeanVM.Parameters.K.toBytes).length = 8 * x.gpow.size := by
    rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList]
  rw [hb (8 * n + i) (by rw [hl]; omega), ← List.getElem?_eq_getElem,
    flatMap_kBytes_get _ (by simpa using hn) hi]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, List.getElem!_eq_getElem?_getD]


/-! ## Cell addresses -/

omit [Kraken.Labels] in
theorem cellNo_div {t L j : Nat} (hL : L < 128) (hj : j < 8) : cellNo t L j / 2 ^ 16 = t / 64 := by
  simp only [cellNo]; omega

omit [Kraken.Labels] in
theorem cellNo_mod {t L j : Nat} (hL : L < 128) (hj : j < 8) :
    cellNo t L j % 2 ^ 16 = 1024 * (t % 64) + 8 * L + j := by
  simp only [cellNo]; omega

/-- A page that exists is not null. -/
theorem Ok.page_ne (hx : Ok x) {p : Nat} (hp : p < x.mem.pages.size) : x.y.pages p ≠ 0 := hx.pagesNe p hp

theorem Ok.pageW_zero (hx : Ok x) {t : Nat} : x.pageW t = 0 ↔ ¬ t / 64 < x.mem.pages.size := by
  unfold Ctx.pageW
  by_cases h : t / 64 < x.mem.pages.size
  · rw [ite_eq_left h]; exact ⟨fun h0 ↦ absurd h0 (hx.page_ne h), fun h' ↦ absurd h h'⟩
  · rw [ite_eq_right h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Cell `j` of line `L` of block `t` in the block's page. -/
theorem cellAddr_line {t L j : Nat} (hL : L < 128) (hj : j < 8) :
    x.cellAddr (cellNo t L j) = if t / 64 < x.mem.pages.size then
      x.y.pages (t / 64) + BitVec.ofNat 64 (32 * (cellNo t L j % 2 ^ 16)) else addrOf unwrittenCellLabel := by
  unfold Ctx.cellAddr
  rw [cellNo_div hL hj]

end

/-! ## The cells' symbolic values -/

section
variable [Kraken.Labels]

theorem eval_cellIdx {env : Env} {t L j : Nat} (hj : j < 8)
    (h39 : env.vars 39 = BitVec.ofNat 64 (cellNo t L 7)) :
    (cellIdx j).eval env = BitVec.ofNat 64 (cellNo t L j) := by
  unfold cellIdx
  by_cases h7 : j = 7
  · subst h7; rw [ite_eq_left rfl]; exact h39
  · rw [ite_eq_right h7]
    show BinOp.apply .add .W64 (env.vars 39) (BitVec.ofNat 64 (2 ^ 64 - 7 + j)) = _
    simp only [BinOp.apply, low_W64, ext_W64, h39, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show cellNo t L 7 + (2 ^ 64 - 7 + j) = cellNo t L j + 2 ^ 64 by simp only [cellNo]; omega,
      Nat.add_mod_right]

theorem eval_plMask {env : Env} (h : env.load 4 0 1 = BitVec.ofNat 64 16) :
    plMask.eval env = BitVec.ofNat 64 16 := by
  show BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 (env.load 4 0 1)) (BitVec.ofNat 64 63) = _
  rw [h]; exact plMask16

/-- **Cell `j`'s address in its page**, as the walks compute it. -/
theorem eval_cellSym {env : Env} {t L j : Nat} (hj : j < 8)
    (h39 : env.vars 39 = BitVec.ofNat 64 (cellNo t L 7)) (h4 : env.load 4 0 1 = BitVec.ofNat 64 16) :
    (cellSym j).eval env = env.vars 29 + BitVec.ofNat 64 (32 * (cellNo t L j % 2 ^ 16)) := by
  show BinOp.apply .add .W64 (env.vars 29) (BinOp.apply .shl .W64
    (BinOp.apply .bzhi .W64 ((cellIdx j).eval env) (plMask.eval env)) (BitVec.ofNat 64 5)) = _
  rw [eval_cellIdx hj h39, eval_plMask h4, bzhi16,
    shl_ofNat (s := 5) (by have := Nat.mod_lt (cellNo t L j) (show 0 < 65536 by decide); omega) (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 2
  rw [Nat.mul_comm]; rfl

theorem eval_zc29 (env : Env) : zc29.eval env = decide (env.vars 29 = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars 29) (env.vars 29)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; rfl

end

/-! ## A cell's words -/

theorem eToBytes_get {w : E} {c i : Nat} (hc : c < 3) (hi : i < 8) :
    (E.toBytes w)[8 * c + i]? = (K.toBytes (cellVal #[] ⟨w, 0⟩ c))[i]? := by
  match c, hc with
  | 0, _ =>
    simp only [E.toBytes, List.append_assoc]
    rw [List.getElem?_append_left (by rw [kToBytes_length]; omega)]; simp [cellVal]
  | 1, _ =>
    simp only [E.toBytes, List.append_assoc]
    rw [List.getElem?_append_right (by rw [kToBytes_length]; omega), kToBytes_length,
      List.getElem?_append_left (by rw [kToBytes_length]; omega), show 8 * 1 + i - 8 = i by omega]; simp [cellVal]
  | 2, _ =>
    simp only [E.toBytes, List.append_assoc]
    rw [List.getElem?_append_right (by rw [kToBytes_length]; omega), kToBytes_length,
      List.getElem?_append_right (by rw [kToBytes_length]; omega), kToBytes_length,
      show 8 * 2 + i - 8 - 8 = i by omega]; simp [cellVal]

theorem cellVal_lt3 (gpow gpow' : Array K) (c : Cell) {k : Nat} (hk : k < 3) :
    cellVal gpow c k = cellVal gpow' ⟨c.word, 0⟩ k := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ => rfl

theorem cellVal_3 (gpow : Array K) (c : Cell) : cellVal gpow c 3 = gpow.getD c.count 0 := rfl

section
variable [Kraken.Labels] {x : Ctx}

/-- **Cell `i`'s limb `c`**, in memory changed only where the claim may. -/
theorem Ok.limb_at (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) (i : Nat) {c : Nat}
    (hc : c < 3) : WordAt d (x.cellAddr i + BitVec.ofNat 64 (8 * c)) 8 (memVal x.mem x.gpow c i).toNat := by
  obtain ⟨⟨a, N, o, ha, he, hn, -⟩, hb, -⟩ := hx.cell_at i
  rw [memVal_cell, cellVal_lt3 _ #[] _ hc]
  refine wordAt_kBytes fun j hj ↦ ?_
  have hl : (x.cellOf i).word.toBytes.length = 24 := by
    simp [E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [addr_add, he, addr_add, hx.byte_in hs ha (by omega), ← addr_add, ← he,
    hb (8 * c + j) (by rw [hl]; omega), ← List.getElem?_eq_getElem, eToBytes_get hc hj]

/-- **Cell `i`'s count**, in memory changed only where the claim may. -/
theorem Ok.count_at (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) (i : Nat) :
    WordAt d (x.cellAddr i + BitVec.ofNat 64 24) 4 (x.cellOf i).count := by
  obtain ⟨⟨a, N, o, ha, he, hn, -⟩, -, hw⟩ := hx.cell_at i
  refine hw.of_agree fun j hj ↦ ?_
  rw [addr_add, he, addr_add, hx.byte_in hs ha (by omega)]

/-- **`gpow[n]`**, in memory changed only where the claim may. -/
theorem Ok.gpow_in (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) {n : Nat}
    (hn : n < x.gpow.size) :
    WordAt d (x.y.gb + BitVec.ofNat 64 (8 * n)) 8 (kWord (x.gpow.getD n 0)).toNat :=
  hx.word_in hs r_gb (by omega) (hx.gpow_at hn)

/-- `gpow`'s `Vec`: its buffer and its length, in memory changed only where the claim may. -/
theorem Ok.gpVec_in (hx : Ok x) {d : DataMem} (hs : SameOutside x.m0.dmem d x.Mod) :
    WordAt d (x.y.gp + BitVec.ofNat 64 8) 8 x.y.gb.toNat ∧ WordAt d (x.y.gp + BitVec.ofNat 64 16) 8 x.gpow.size ∧
      x.gpow.size < 2 ^ 64 := by
  obtain ⟨cap, -, hp, hl, -⟩ := hx.gpVec
  exact ⟨hx.word_in hs r_gp (by decide) (UsizeAt.wordAt hp), hx.word_in hs r_gp (by decide) (UsizeAt.wordAt hl),
    hl.1⟩

end


/-! ## Tools of the steps -/

theorem beqF {a b : Nat} (h : a ≠ b) : (a == b) = false := by simpa using h

theorem lookup_σMx (v : Sym) (j : Nat) {c : Nat} (hc : c < 4) :
    (σMx v j).lookup (50 + 8 * c + j) = some (bufSym c) := by
  match c, hc with
  | 0, _ => simp only [σMx, List.lookup_cons, beqF (show 50 + 8 * 0 + j ≠ 26 by omega),
      show (50 + 8 * 0 + j == 50 + j) = true by simp]; rfl
  | 1, _ => simp only [σMx, List.lookup_cons, beqF (show 50 + 8 * 1 + j ≠ 26 by omega),
      beqF (show 50 + 8 * 1 + j ≠ 50 + j by omega), show (50 + 8 * 1 + j == 58 + j) = true by simp]; rfl
  | 2, _ => simp only [σMx, List.lookup_cons, beqF (show 50 + 8 * 2 + j ≠ 26 by omega),
      beqF (show 50 + 8 * 2 + j ≠ 50 + j by omega), beqF (show 50 + 8 * 2 + j ≠ 58 + j by omega),
      show (50 + 8 * 2 + j == 66 + j) = true by simp]; rfl
  | 3, _ => simp only [σMx, List.lookup_cons, beqF (show 50 + 8 * 3 + j ≠ 26 by omega),
      beqF (show 50 + 8 * 3 + j ≠ 50 + j by omega), beqF (show 50 + 8 * 3 + j ≠ 58 + j by omega),
      beqF (show 50 + 8 * 3 + j ≠ 66 + j by omega), show (50 + 8 * 3 + j == 74 + j) = true by simp]; rfl

theorem lookup_σMx_none (v : Sym) (j : Nat) {i : Nat} (h26 : i ≠ 26) (h : ∀ c < 4, i ≠ 50 + 8 * c + j) :
    (σMx v j).lookup i = none := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [σMx, List.lookup_cons, List.lookup_nil]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1 h2 h3
  rw [show (i == 26) = false by simpa using h26, show (i == 50 + j) = false by simpa using h0,
    show (i == 58 + j) = false by simp; omega, show (i == 66 + j) = false by simp; omega,
    show (i == 74 + j) = false by simp; omega]


theorem lookup_none {σ : List (Nat × Sym)} {n : Nat} (h : ∀ q ∈ σ, q.1 ≠ n) : (σ.lookup n).isNone = true := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.lookup_cons, show (n == q.1) = false by simpa using (h q List.mem_cons_self).symm]
    exact ih fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')

/-- A word's value is below `256 ^ n`. -/
theorem wordAt_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 2 ^ (8 * n) := by
  rw [← h.2, wordOf_ofBytes]
  have := natOfBytes_lt ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simpa using this

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The loads of a region `r` whose base ghost is `j`. -/
theorem load_at {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n o m v : Nat} (h : B.rs[r]? = some (j, n))
    (hw : WordAt d.dmem (g j + BitVec.ofNat 64 o) m v) : (B.envAt k g d).load r o m = BitVec.ofNat 64 v :=
  load_wordAt (by rw [base_of h]; exact hw)

/-- **An edge into cell `j`'s load**. -/
theorem toL (hx : Ok x) {A : Cut2} (hA0 : A.rs[0]? = some (17, 488)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k x.m0 480 x.Out NoH A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {j : Nat} (hpc : st'.pc = Host.addrOf (k + (cL j).i))
    {σ : List (Nat × Sym)}
    (hok : edgeOkF 18 σ A (cL j) 9 S (limOf S) = true ∧ (A.dirty ++ limOf S).all (covered σ [] A (cL j)) = true)
    (h17 : σ.lookup 17 = none) (hlim : (limOf S).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true)
    {t L : Nat} (hmem : x.MemAt (fun _ ↦ lineOff t L) st.data.dmem) (hdf : st.data.df = false)
    (hline : LineG x t L (gOf σ (A.envAt k g st.data))) (hbuf : BufG x t L j (gOf σ (A.envAt k g st.data)))
    (h26 : gOf σ (A.envAt k g st.data) 26 = x.cellAddr (cellNo t L j)) (hrax : reg st'.data .rax = x.y.gp) :
    At2 k x.m0 480 x.Out NoH (cL j) (PL x t L j) (gOf σ (A.envAt k g st.data)) st' := by
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx hA0 hA hm hlim)
  have g17 : gOf σ (A.envAt k g st.data) 17 = x.fr := by
    rw [gOf_keep h17]; exact hA.fixed.base_eq
  have hfr : Fresh2 x.m0 st'.data x.Out (cL j) (gOf σ (A.envAt k g st.data)) 9 := by
    refine fresh_read hx (hA.kept.trans (hm.kept_ro hA.wf)) (regions0 rfl g17)
      (fun r h9 hr ↦ ⟨by simp [cL, base, rsB, roB] at hr ⊢; omega, by simp [cL, base]⟩)
      (fun r hr hro ↦ by simp [cL, base, rsB, roB] at hr hro ⊢; omega)
      (fun r hr b n hb' ↦ ?_)
    have hr10 : r < 10 := regions_lt (B := (cL j).toCut) hb'
    obtain rfl : r = 9 := by omega
    have e : ((cL j).regions (gOf σ (A.envAt k g st.data)))[9]? = some (gOf σ (A.envAt k g st.data) 26, 28) := rfl
    rw [e] at hb'
    cases hb'
    rw [h26]
    obtain ⟨⟨a, N, o, ha, he, hn, hmap⟩, -⟩ := hx.cell_at (cellNo t L j)
    exact ⟨a, N, o, ha, he, hn, by decide, hmap⟩
  have hal0 := aliasesB_ok (k := k) (B := cL j) rfl (g := gOf σ (A.envAt k g st.data)) (d := st'.data)
    (by rw [hline.g22, hline.g21]; exact (hx.pair_words hmem'.1).1)
    (by rw [hline.g22, hline.g25]; exact (hx.pair_words hmem'.1).2)
  have hal : ∀ q ∈ (cL j).aliases, q.1.eval ((cL j).envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      ((cL j).envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hal0 q hq
    · rw [List.mem_singleton] at hq
      subst hq
      rw [base_of (n := 24) (show (cL j).rs[8]? = some (25, 24) from rfl), hline.g25,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hrax
  exact edge hA hm hpc hok hfr hal (fun q hq ↦ by cases hq)
    ⟨hline, hbuf, h26, hrax, hmem', hm.df.trans hdf⟩

end


/-! ## The steps of a line's cells -/

section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- A cell's index check never fails: the index in its page is below `2 ^ 16`. -/
theorem idxBig_false {env : Env} {t L j : Nat} (hj : j < 8) (h39 : env.vars 39 = BitVec.ofNat 64 (cellNo t L 7))
    (h4 : env.load 4 0 1 = BitVec.ofNat 64 16) : (idxBig j).eval env = false := by
  have hc : cellNo t L j % 65536 < 65536 := Nat.mod_lt _ (by decide)
  show (!(CmpOp.apply .ult .W64 (BinOp.apply .bzhi .W64 ((cellIdx j).eval env) (plMask.eval env))
      (BitVec.ofNat 64 65535)) &&
    !(CmpOp.apply .eq .W64 (BinOp.apply .bzhi .W64 ((cellIdx j).eval env) (plMask.eval env)) (BitVec.ofNat 64 65535))) =
        false
  rw [eval_cellIdx hj h39, eval_plMask h4, bzhi16]
  exact le65535 _ hc

end


section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- The line's environment: RBX `39`, the page `29`, the page log, `gpow`'s `Vec`. -/
theorem line_env (hx : Ok x) {A : Cut2} (hrs : A.rs.take 9 = rsB) {g : Nat → BitVec 64} {d : MachineData} {t L : Nat}
    (hl : LineG x t L g) (hmem : SameOutside x.m0.dmem d.dmem x.Mod) :
    (A.envAt k g d).vars 39 = BitVec.ofNat 64 (cellNo t L 7) ∧ (A.envAt k g d).vars 29 = x.pageW t ∧
      (A.envAt k g d).load 4 0 1 = BitVec.ofNat 64 16 ∧ (A.envAt k g d).load 5 8 8 = x.y.gp ∧
      (A.envAt k g d).load 8 8 8 = x.y.gb ∧ (A.envAt k g d).load 8 16 8 = BitVec.ofNat 64 x.gpow.size := by
  have hr : ∀ r, r < 9 → A.rs[r]? = rsB[r]? := fun r hr ↦ by rw [← hrs, List.getElem?_take_of_lt hr]
  obtain ⟨e4, -, -, e58⟩ := block_env hx (A := A) (d := d) (by rw [← hrs, List.take_take]; rfl) hl.toBaseG hmem
  obtain ⟨hgb, hgl, -⟩ := hx.gpVec_in hmem
  refine ⟨hl.g39, hl.g29, e4, e58, ?_, load_at (n := 24) (hr 8 (by decide)) (by rw [hl.g25]; exact hgl)⟩
  rw [load_at (n := 24) (hr 8 (by decide)) (by rw [hl.g25]; exact hgb), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **From line `L`'s head to its first cell's load**. -/
theorem lh_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) {g : Nat → BitVec 64} {st : MachineState}
    {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH cLH (PLH x t L) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cL 0) (PL x t L 0) g' st') st := by
  obtain ⟨hl, hmem, hdf⟩ := hA.p
  obtain ⟨e39, e29, e4, e58, -, -⟩ := line_env hx (A := cLH) rfl hl hmem.1 (d := st.data)
  have hz := eval_zc29 (cLH.envAt k g st.data)
  rw [e29] at hz
  have hrax : ∀ {S : SState} {d : MachineData}, Match (cLH.envAt k g st.data) S d → S.reg .rax = some (.load 5 8 8) →
      reg d .rax = x.y.gp := fun hm h ↦ (hm.regs .rax _ h).trans e58
  have hne : ∀ j ∈ lineKeys, j ≠ 26 := by decide
  have hkeep : ∀ v : Sym, LineG x t L (gOf [(26, v)] (cLH.envAt k g st.data)) :=
    fun v ↦ hl.keep rfl fun j hj ↦ lookup_none fun q hq ↦ by
      rw [List.mem_singleton] at hq; subst hq; exact (hne j hj).symm
  have hbuf : ∀ v : Sym, BufG x t L 0 (gOf [(26, v)] (cLH.envAt k g st.data)) := fun _ _ _ _ hi ↦ absurd hi (by omega)
  refine At2.walkR hW.lift hp hA (hW.rsIn9 hx hA hl.toBaseG hl.g25 rfl rfl) wLH_leaves ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No page: `Cell::UNWRITTEN`.
    have h1 : zc29.eval (cLH.envAt k g st.data) = true := hc.1
    have h0 : x.pageW t = 0 := by rw [hz] at h1; simpa using h1
    have hnp := (hx.pageW_zero).mp h0
    refine .done _ (⟨_, toL (j := 0) hx rfl hA hm hpc eLHa rfl lim_wLH_0 hmem hdf (hkeep _) (hbuf _) ?_
      (hrax hm wLH_rax.1)⟩)
    rw [gOf_some rfl, cellAddr_line hl.hL (by decide), ite_eq_right hnp]; rfl
  · exfalso
    have h1 : (idxBig 0).eval (cLH.envAt k g st.data) = true := hc.1
    rw [idxBig_false (by decide) e39 e4] at h1
    cases h1
  · have h1 : zc29.eval (cLH.envAt k g st.data) = false := hc.2.1
    have h0 : x.pageW t ≠ 0 := by rw [hz] at h1; simpa using h1
    have hpg : t / 64 < x.mem.pages.size := by
      by_contra h; exact h0 ((hx.pageW_zero).mpr h)
    refine .done _ (⟨_, toL (j := 0) hx rfl hA hm hpc eLHb rfl lim_wLH_2 hmem hdf (hkeep _) (hbuf _) ?_
      (hrax hm wLH_rax.2)⟩)
    rw [gOf_some rfl, eval_cellSym (by decide) e39 e4, e29, cellAddr_line hl.hL (by decide), ite_eq_left hpg]
    simp only [Ctx.pageW, ite_eq_left hpg]

end


section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
theorem mul8 (a : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) =
      a + BitVec.ofNat 64 (8 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, Nat.mul_comm n 8]

/-- The cell's bytes are within `Rd`. -/
theorem Runs.cellIn (hx : Ok x) (hW : Runs x tr Rd Wr) (i : Nat) : ∀ j < 28, Rd (x.cellAddr i + BitVec.ofNat 64 j) := by
  obtain ⟨⟨a, N, o, ha, he, hn, -⟩, -⟩ := hx.cell_at i
  rw [he]
  exact hW.sub hx ha hn

/-- **From cell `j`'s load**: its count's check, which holds (`Ok.bound`), then `gpow`'s word of it. -/
theorem l_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) (hcs : x.cl.stop * 1024 ≤ x.cells) {j : Nat}
    (hj : j < 8) {g : Nat → BitVec 64} {st : MachineState}
    {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH (cL j) (PL x t L j) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cM j) (PM x t L j) g' st') st := by
  obtain ⟨hl, hbuf, h26, hrax, hmem, hdf⟩ := hA.p
  set env := (cL j).envAt k g st.data with henv
  obtain ⟨-, -, -, -, e88, e816⟩ := line_env hx (A := cL j) rfl hl hmem.1 (d := st.data)
  set n := (x.cellOf (cellNo t L j)).count with hn
  have hcw := hx.count_at hmem.1 (cellNo t L j)
  have hn32 : n < 2 ^ 32 := wordAt_lt hcw
  have e924 : env.load 9 24 4 = BitVec.ofNat 64 n :=
    load_at (n := 28) (show (cL j).rs[9]? = some (26, 28) from rfl) (by rw [h26]; exact hcw)
  have hsz := (hx.gpVec_in hmem.1).2.2
  have hcnt : cntBig.eval env = decide (x.gpow.size ≤ n) := by
    show (CmpOp.apply .ult .W64 (env.load 8 16 8) (env.load 9 24 4) ||
      CmpOp.apply .eq .W64 (env.load 8 16 8) (env.load 9 24 4)) = _
    rw [e816, e924]
    exact ule_eval hsz (by omega)
  have hlt : n < x.gpow.size := hx.bound _ (by
    have h1 : (t + 1) * 1024 ≤ x.cl.stop * 1024 := Nat.mul_le_mul_right _ hl.hi
    have := hl.hL
    unfold cellNo; omega)
  have hin : (cL j).In Rd Wr g := by
    refine hW.rsIn hx hA hl.toBaseG (p := 9) (fun _ hr ↦ List.getElem?_append_left hr) (fun _ hr ↦ (roB_lt hr).imp_right
        (List.mem_append_left _))
      (fun _ ↦ hl.g25) fun r hr b m h ↦ ?_
    have hr10 : r < 10 := regions_lt (B := (cL j).toCut) h
    obtain rfl : r = 9 := by omega
    have e : ((cL j).regions g)[9]? = some (g 26, 28) := rfl
    rw [e] at h
    cases h
    exact .inl ⟨by simp [cL, base, roB], by rw [h26]; exact hW.cellIn hx _⟩
  refine At2.walkR hW.lift hp hA hin (wL_leaves hj) ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : cntBig.eval env = true := hc.1
    rw [hcnt] at h1
    exact absurd (of_decide_eq_true h1) (by omega)
  set g' := gOf σLM env with hg'
  have hne : ∀ i ∈ lineKeys, i ≠ 41 ∧ i ≠ 27 := by decide
  have hk : ∀ i, i ≠ 41 → i ≠ 27 → g' i = g i := fun i h1 h2 ↦
    gOf_keep' rfl (lookup_none fun q hq ↦ by
      simp only [σLM, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp <;> omega)
  have hl' : LineG x t L g' := hl.keep rfl fun i hi ↦ lookup_none fun q hq ↦ by
    simp only [σLM, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (hne i hi).1.symm
    · exact (hne i hi).2.symm
  have hbuf' : BufG x t L j g' := fun c hc i hi ↦ by
    rw [hk _ (by omega) (by omega)]; exact hbuf c hc i hi
  have g41 : g' 41 = BitVec.ofNat 64 n := by rw [hg', gOf_some rfl]; exact e924
  have g27 : g' 27 = x.y.gb + BitVec.ofNat 64 (8 * n) := by
    rw [hg', gOf_some rfl]
    show BinOp.apply .add .W64 (env.load 8 8 8) (BinOp.apply .mul .W64 (env.load 9 24 4) (BitVec.ofNat 64 8)) = _
    rw [e88, e924, mul8]
  have g26 : g' 26 = x.cellAddr (cellNo t L j) := by rw [hk 26 (by decide) (by decide)]; exact h26
  have hrax' : reg st'.data .rax = x.y.gp := by
    show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ (wLo_rax hj)]; exact hrax
  have hmem' := hx.memAt_scratch hmem (leaf_scratch hx rfl hA hm (wLo_lim hj))
  have g17 : g' 17 = x.fr := by rw [hk 17 (by decide) (by decide)]; exact hA.fixed.base_eq
  have hgw := hx.gpow_at hlt
  have hfr : Fresh2 x.m0 st'.data x.Out (cM j) g' 10 := by
    refine fresh_read hx (hA.kept.trans (hm.kept_ro hA.wf)) (regions0 rfl g17)
      (fun r h10 hr ↦ ⟨by simp [cM, base, rsB, roB] at hr ⊢; omega, by simp [cM, base]⟩)
      (fun r hr hro ↦ by simp [cM, base, rsB, roB] at hr hro ⊢; omega)
      (fun r hr b m hb' ↦ ?_)
    have hr11 : r < 11 := regions_lt (B := (cM j).toCut) hb'
    obtain rfl : r = 10 := by omega
    have e : ((cM j).regions g')[10]? = some (g' 27, 8) := rfl
    rw [e] at hb'
    cases hb'
    rw [g27]
    exact ⟨_, _, 8 * n, r_gb, rfl, by omega, by decide, hgw.1⟩
  have hal0 := aliasesB_ok (k := k) (B := cM j) rfl (g := g') (d := st'.data)
    (by rw [hl'.g22, hl'.g21]; exact (hx.pair_words hmem'.1).1)
    (by rw [hl'.g22, hl'.g25]; exact (hx.pair_words hmem'.1).2)
  have hal : ∀ q ∈ (cM j).aliases, q.1.eval ((cM j).envAt k g' st'.data) =
      ((cM j).envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hal0 q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [base_of (n := 24) (show (cM j).rs[8]? = some (25, 24) from rfl), hl'.g25,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hrax'
      · rw [base_of (n := 8) (show (cM j).rs[10]? = some (27, 8) from rfl), g27,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        obtain ⟨-, -, -, -, e88', -⟩ := line_env hx (A := cM j) rfl hl' hmem'.1 (d := st'.data)
        show BinOp.apply .add .W64 (((cM j).envAt k g' st'.data).load 8 8 8)
          (BinOp.apply .mul .W64 (g' 41) (BitVec.ofNat 64 8)) = _
        rw [e88', g41, mul8]
  exact .done _ (⟨_, edge (B := cM j) (P' := PM x t L j) hA hm hpc (eLM hj) hfr hal (fun q hq ↦ by cases hq)
    ⟨hl', hbuf', g26, hrax', hlt, g41, g27, hmem', hm.df.trans hdf⟩⟩)

end


section
variable [Host] {k : Nat} {x : Ctx} {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- **The line buffer's words of cell `j`**, the edge's values. -/
theorem bufG_succ {t L j : Nat} {g g' : Nat → BitVec 64} (hb : BufG x t L j g)
    (hk : ∀ c < 4, ∀ i < j, g' (50 + 8 * c + i) = g (50 + 8 * c + i))
    (hn : ∀ c < 4, g' (50 + 8 * c + j) = memVal x.mem x.gpow c (cellNo t L j)) : BufG x t L (j + 1) g' :=
  fun c hc i hi ↦ by
    by_cases h : i < j
    · rw [hk c hc i h]; exact hb c hc i h
    · obtain rfl : i = j := by omega
      exact hn c hc

/-- **Cell `j`'s words**, as the walks load them after its check (`bufSym`): the image's. -/
theorem PM_bufv (hx : Ok x) {j t L : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PM x t L j g d) :
    ∀ c < 4, (bufSym c).eval ((cM j).envAt k g d) = memVal x.mem x.gpow c (cellNo t L j) := by
  obtain ⟨-, -, h26, -, hlt, -, g27, hmem, -⟩ := hP
  set env := (cM j).envAt k g d with henv
  have hr9 : (cM j).rs[9]? = some (26, 28) := rfl
  have hr10 : (cM j).rs[10]? = some (27, 8) := rfl
  have limb : ∀ c < 3, env.load 9 (8 * c) 8 = memVal x.mem x.gpow c (cellNo t L j) := fun c hc ↦ by
    rw [load_at (n := 28) hr9 (by rw [h26]; exact hx.limb_at hmem.1 _ hc), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have gw : env.load 10 0 8 = memVal x.mem x.gpow 3 (cellNo t L j) := by
    have hw : WordAt d.dmem (g 27 + BitVec.ofNat 64 0) 8 (kWord (x.gpow.getD (x.cellOf (cellNo t L j)).count
        0)).toNat := by
      rw [g27, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hx.gpow_in hmem.1 hlt
    rw [load_at (n := 8) hr10 hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, memVal_cell, cellVal_3]
  intro c hc
  match c, hc with
  | 0, _ => exact limb 0 (by decide)
  | 1, _ => exact limb 1 (by decide)
  | 2, _ => exact limb 2 (by decide)
  | 3, _ => exact gw

/-- The regions of `cM j` within `Rd` and `Wr`. -/
theorem Runs.cMIn (hx : Ok x) (hW : Runs x tr Rd Wr) {j t L : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 480 x.Out NoH (cM j) (PM x t L j) g st) : (cM j).In Rd Wr g := by
  obtain ⟨hl, -, h26, -, hlt, -, g27, -, -⟩ := hA.p
  refine hW.rsIn hx hA hl.toBaseG (p := 9) (fun _ hr ↦ List.getElem?_append_left hr) (fun _ hr ↦ (roB_lt hr).imp_right
      (List.mem_append_left _))
    (fun _ ↦ hl.g25) fun r hr b m h ↦ ?_
  have hr11 : r < 11 := regions_lt (B := (cM j).toCut) h
  rcases (show r = 9 ∨ r = 10 by omega) with rfl | rfl
  · have e : ((cM j).regions g)[9]? = some (g 26, 28) := rfl
    rw [e] at h
    cases h
    exact .inl ⟨by simp [cM, base, roB], by rw [h26]; exact hW.cellIn hx _⟩
  · have e : ((cM j).regions g)[10]? = some (g 27, 8) := rfl
    rw [e] at h
    cases h
    exact .inl ⟨by simp [cM, base, roB], by rw [g27]; exact hW.sub hx r_gb (by omega)⟩

/-- **From cell `j`'s check to cell `j + 1`'s load** (`j < 7`): the buffer's words of cell `j`, the next
cell's address. -/
theorem m_step (hp : Placed code k) (hx : Ok x) (hW : Runs x tr Rd Wr) {j : Nat} (hj : j < 7) {g : Nat → BitVec 64}
    {st : MachineState}
    {t L : Nat} (hA : At2 k x.m0 480 x.Out NoH (cM j) (PM x t L j) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 480 x.Out NoH (cL (j + 1)) (PL x t L (j + 1)) g' st') st := by
  obtain ⟨hl, hbuf, -, hrax, -, -, -, hmem, hdf⟩ := hA.p
  set env := (cM j).envAt k g st.data with henv
  obtain ⟨e39, e29, e4, -, -, -⟩ := line_env hx (A := cM j) rfl hl hmem.1 (d := st.data)
  obtain ⟨fa, fb, la, lb⟩ := wM_facts hj
  have hz := eval_zc29 env
  rw [e29] at hz
  have hbufv := PM_bufv (k := k) hx hA.p
  have hne : ∀ i ∈ lineKeys, i ≠ 26 ∧ ∀ c < 4, i ≠ 50 + 8 * c + j := by
    intro i hi; simp only [lineKeys, blockKeys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    exact ⟨by omega, fun c _ ↦ by omega⟩
  -- An edge to cell `j + 1` at address `v`.
  have next : ∀ (v : Sym) {S : SState} {st' : MachineState}, Match env S st'.data →
      st'.pc = Host.addrOf (k + (cL (j + 1)).i) →
      (edgeOkF 18 (σMx v j) (cM j) (cL (j + 1)) 9 S (limOf S) = true ∧
        ((cM j).dirty ++ limOf S).all (covered (σMx v j) [] (cM j) (cL (j + 1))) = true) →
      (limOf S).all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ 480)) = true → S.reg .rax = some (.reg .rax) →
      v.eval env = x.cellAddr (cellNo t L (j + 1)) →
      At2 k x.m0 480 x.Out NoH (cL (j + 1)) (PL x t L (j + 1)) (gOf (σMx v j) env) st' := by
    intro v S st' hm hpc hok hlim hra hv
    have hl' : LineG x t L (gOf (σMx v j) env) := hl.keep rfl fun i hi ↦ by
      rw [lookup_σMx_none v j (hne i hi).1 (hne i hi).2]; rfl
    have hb' : BufG x t L (j + 1) (gOf (σMx v j) env) := bufG_succ hbuf
      (fun c hc i hi ↦ gOf_keep' rfl (by
        rw [lookup_σMx_none v j (by omega) fun c' hc' ↦ by omega]; rfl))
      (fun c hc ↦ by rw [gOf_some (lookup_σMx v j hc)]; exact hbufv c hc)
    have hrax' : reg st'.data .rax = x.y.gp := by
      show st'.data.regs.get64 .rax = _
      rw [hm.regs .rax _ hra]; exact hrax
    refine toL hx rfl hA hm hpc hok (lookup_σMx_none v j (by decide) fun c _ ↦ by omega) hlim hmem hdf hl' hb' ?_ hrax'
    rw [gOf_some (v := v) (by simp [σMx])]; exact hv
  have hret : (cM j).ret = 539 := by
    show (if j = 7 then r1At 0 else 539) = 539
    rw [ite_eq_right (by omega)]
  refine At2.walkR hW.lift hp hA (hW.cMIn hx hA) (wM_leaves hj) ⟨trivial, by
      show (Host.addrOf (k + (cM j).ret)).toBitVec = _; rw [hret], trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : zc29.eval env = true := hc.1
    have h0 : x.pageW t = 0 := by rw [hz] at h1; simpa using h1
    have hnp := (hx.pageW_zero).mp h0
    refine .done _ (⟨_, next _ hm hpc (eMLa hj) la fa ?_⟩)
    rw [cellAddr_line hl.hL (by omega), ite_eq_right hnp]; rfl
  · have h1 : (idxBig (j + 1)).eval env = true := hc.1
    rw [idxBig_false (by omega) e39 e4] at h1
    cases h1
  · have h1 : zc29.eval env = false := hc.2.1
    have h0 : x.pageW t ≠ 0 := by rw [hz] at h1; simpa using h1
    have hpg : t / 64 < x.mem.pages.size := by
      by_contra h; exact h0 ((hx.pageW_zero).mpr h)
    refine .done _ (⟨_, next _ hm hpc (eMLb hj) lb fb ?_⟩)
    rw [eval_cellSym (by omega) e39 e4, e29, cellAddr_line hl.hL (by omega), ite_eq_left hpg]
    simp only [Ctx.pageW, ite_eq_left hpg]

end

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
