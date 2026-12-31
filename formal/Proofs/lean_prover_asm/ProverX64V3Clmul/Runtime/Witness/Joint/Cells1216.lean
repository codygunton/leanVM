module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
public import ProverX64V3Clmul.Execute.ExecOnce.To1216
public import ProverX64V3Clmul.Execute.ExecOnce.SegCall1229
public import ProverX64V3Clmul.Execute.ExecOnce.PostCut
import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# The memory of `execute_once` past its last allocation, for a program of one instruction

The program has one instruction, no hint and no witness stream, and its main frame is empty. At the cut 1216 `execute_once` has
allocated the index table, the counts, the interpreter's memory (the page table, one page) and the g-power table. `puts` is what
these blocks and the frame hold then, as bytes: the frame by words (`fw`), those that the cut names (`w1216`) with the cut's values, the others by
`fx`.

The lemmas read the structures of that point from these bytes: the g-power table (`gpow_at`), the page (`pages_at`), the other words
of the interpreter's memory (`memW_at`), the cut's words (`known_at`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Hints (GPow Index)
open ProverAsm.Model.Execute (Cell CellState)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM.Parameters (K E)

@[expose] public section

/-! ## Words as bytes -/

/-- The bytes of the words `w`. -/
def wf (w : Nat → BitVec 64) (i : Nat) : UInt8 := UInt8.ofNat ((w (i / 8)).toNat / 256 ^ (i % 8))

/-- A value of the cut's words, by the ghosts and the regions' bases. -/
def ev [Kraken.Labels] (g b : Nat → BitVec 64) : Sym → BitVec 64
  | .lit n => BitVec.ofNat 64 n
  | .var i => g i
  | .ptr r o => b r + BitVec.ofInt 64 o
  | .label l => (Kraken.Labels.label! l).toBitVec
  | .bin op w x y => op.apply w (ev g b x) (ev g b y)
  | .un op w x => op.apply w (ev g b x)
  | _ => 0

/-- The values that `ev` reads. -/
def plain : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ x y => plain x && plain y
  | .un _ _ x => plain x
  | _ => false

/-! ## The blocks -/

/-- The bump value before the first block. -/
abbrev bump0 : Nat := 0x101008C0

/-- The blocks' sizes: the index table, the counts, the page table, the strides, the index's slots and tags, the coarse index's, the page. -/
def sizes : List Nat := [4, 4, 32, 32, 256, 16, 256, 16, 2097152]

abbrev idxP : BitVec 64 := 0x101008D0#64
abbrev cntP : BitVec 64 := 0x101008F0#64
abbrev ptP : BitVec 64 := 0x10100910#64
abbrev strP : BitVec 64 := 0x10100940#64
abbrev sl1 : BitVec 64 := 0x10100970#64
abbrev tg1 : BitVec 64 := 0x10100A80#64
abbrev sl2 : BitVec 64 := 0x10100AA0#64
abbrev tg2 : BitVec 64 := 0x10100BB0#64
abbrev pgP : BitVec 64 := 0x10100BD0#64

/-- The g-power table's header and that of the page table. -/
def gh : GPowHdr := ⟨4, strP, ⟨sl1, tg1⟩, ⟨sl2, tg2⟩⟩
def pth : ProverAsm.Statement.TranscriptTier.VecHdr := ⟨4, ptP⟩

/-- The g-power table that covers 3. -/
def tab : GPow := GPow.new 3

/-- An index's slots, as words. -/
def slotW (t : Index) (j : Nat) : BitVec 64 := if j % 2 = 0 then (t.slots.getD (j / 2) (0, 0)).1.lane.toBitVec else BitVec.ofNat 64 (t.slots.getD (j / 2) (0, 0)).2

/-- The page's words. -/
def pageW (cells : Nat → Cell) (j : Nat) : BitVec 64 :=
  let x := cells (j / 4)
  if j % 4 = 0 then x.word.c0.lane.toBitVec else if j % 4 = 1 then x.word.c1.lane.toBitVec else if j % 4 = 2 then x.word.c2.lane.toBitVec
  else BitVec.ofNat 64 (x.count + stateCode x.state * 2 ^ 32)

/-! ## The frame -/

section
variable [Kraken.Labels]

/-- The ghosts that are not the entry's. -/
def gx (s : Bool) (j : Nat) : BitVec 64 :=
  match j with
  | 31 => 1 | 32 => idxP | 34 => 8 | 36 => 2 | 48 => 8 | 52 => addrOf anon15 | 57 => 8 | 60 => 8 | 62 => addrOf anon14 | 70 => 4
  | 156 => addrOf lcpi0 | 168 => cntP | 170 => ptP | 171 => 4 | 172 => 4 | 175 => BitVec.ofNat 64 s.toNat | _ => 0

/-- **The ghosts at 1216**, the flag `segments` in the register: `s`. -/
def gz (s : Bool) (c : Call) (j : Nat) : BitVec 64 := if j < 23 then gE c j else gx s j

/-- The regions. -/
abbrev regs0 (c : Call) : List (BitVec 64 × Nat) := entry.regions (gE c) ++ labRs

/-- Their bases. -/
def bs (c : Call) (r : Nat) : BitVec 64 := (((regs0 c)[r]?).map (·.1)).getD 0

/-- The cut's word at `8 j` in the frame. -/
def fwS (j : Nat) : Option Sym := (w1216.find? fun w ↦ w.r == 0 && w.off == 8 * j && w.n == 8).map (·.v)

/-- The other words of the frame. -/
def fx (c : Call) (j : Nat) : BitVec 64 :=
  if 210 ≤ j ∧ j < 274 then (tab.first.getD (j - 210) 0).lane.toBitVec else
  match j with
  | 187 => 4 | 189 => 1 | 191 => 4 | 193 => 4 | 194 => strP | 195 => 1 | 196 => 16 | 197 => sl1 | 198 => 16 | 199 => 16 | 200 => tg1 | 201 => 16
  | 203 => 16 | 204 => sl2 | 205 => 16 | 206 => 16 | 207 => tg2 | 208 => 16 | 209 => 1 | 274 => addrOf anon14 | 278 => c.prog | 279 => 2 | _ => 0

/-- The frame's word `j`. -/
def fw (s : Bool) (c : Call) (j : Nat) : BitVec 64 := match fwS j with
  | some v => ev (gz s c) (bs c) v
  | none => fx c j

/-- **The bytes of the blocks and of the frame.** -/
def puts (s : Bool) (c : Call) (cells : Nat → Cell) : List Put :=
  [(idxP, 4, fun _ ↦ 0), (cntP, 4, fun _ ↦ 0), (ptP, 32, wf fun _ ↦ pgP), (strP, 32, wf fun j ↦ (tab.strides.getD j 0).lane.toBitVec),
    (sl1, 256, wf (slotW tab.index)), (tg1, 16, fun i ↦ tab.index.tags.getD i 0), (sl2, 256, wf (slotW tab.coarse)), (tg2, 16, fun i ↦ tab.coarse.tags.getD i 0),
    (pgP, 2097152, wf (pageW cells)), (c.fr.base, 2896, wf (fw s c))]

end

end

public section

/-! ## Words from bytes -/

section
variable {d : DataMem} {a : BitVec 64} {w : Nat → BitVec 64} {n : Nat}

/-- **A part of a word.** -/
theorem part_at (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (wf w i)) {j o m v : Nat} (h8 : o + m ≤ 8) (hn : 8 * j + 8 ≤ n)
    (hv : (w j).toNat / 256 ^ o % 256 ^ m = v) : WordAt d (a + BitVec.ofNat 64 (8 * j + o)) m v := by
  subst hv
  refine wordAt_of_digits (Nat.mod_lt _ (Nat.pow_pos (by decide))) fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
  unfold wf
  rw [show (8 * j + o + i) / 8 = j by omega, show (8 * j + o + i) % 8 = o + i by omega]
  congr 1
  apply UInt8.toNat_inj.1
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', show 256 ^ m = 256 ^ i * (256 * 256 ^ (m - i - 1)) by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _), Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- **A word.** -/
theorem word_at (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (wf w i)) {j : Nat} (hn : 8 * j + 8 ≤ n) : WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (w j).toNat :=
  part_at h (j := j) (o := 0) (m := 8) (by decide) hn (by
    have := (w j).isLt
    rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)])

/-- The word at the byte `o`. -/
theorem word_off (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (wf w i)) {o : Nat} {v : BitVec 64} (h8 : o % 8 = 0) (hn : o + 8 ≤ n) (hv : w (o / 8) = v) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v.toNat := by
  have := word_at h (j := o / 8) (by omega)
  rwa [show 8 * (o / 8) = o by omega, hv] at this

end

/-! ## The g-power table -/

theorem tab_eq : tab = ⟨#[1], Array.ofFn (fun i : Fin ProverAsm.Model.Hints.stride ↦ LeanVM.Parameters.g ^ i.val), Index.new, Index.new.insert 1 0⟩ := by
  unfold tab GPow.new GPow.growTo
  exact ite_eq_right (by decide)

theorem tab_index : tab.index = Index.new := by rw [tab_eq]
theorem tab_coarse : tab.coarse = Index.new.insert 1 0 := by rw [tab_eq]
theorem tab_strides : tab.strides = #[1] := by rw [tab_eq]
theorem tab_first : tab.first.size = 64 := by rw [tab_eq]; simp [ProverAsm.Model.Hints.stride]

theorem index_ok : Index.new.slots.size = 16 ∧ Index.new.tags.size = 16 ∧ Index.new.len = 0 ∧ ∀ i < 16, (Index.new.slots.getD i (0, 0)).2 < 2 ^ 32 := by decide +kernel
theorem coarse_ok : (Index.new.insert 1 0).slots.size = 16 ∧ (Index.new.insert 1 0).tags.size = 16 ∧ (Index.new.insert 1 0).len = 1 ∧
    ∀ i < 16, ((Index.new.insert 1 0).slots.getD i (0, 0)).2 < 2 ^ 32 := by decide +kernel

theorem getD_at {α : Type} {t : Array α} {i : Nat} {z : α} (h : i < t.size) : t.getD i z = t[i] := by simp [Array.getD_eq_getD_getElem?, h]

/-- **An index of 16 slots.** -/
theorem index_at {d : DataMem} {a : BitVec 64} {h : IndexHdr} {t : Index} (h1 : t.slots.size = 16) (h2 : t.tags.size = 16) (h3 : ∀ i < 16, (t.slots.getD i (0, 0)).2 < 2 ^ 32)
    (hs : ∀ i < 256, d.get? (h.slots + BitVec.ofNat 64 i) = some (wf (slotW t) i)) (ht : ∀ i < 16, d.get? (h.tags + BitVec.ofNat 64 i) = some (t.tags.getD i 0))
    (v0 : WordAt d a 8 16) (v1 : WordAt d (a + 8#64) 8 h.slots.toNat) (v2 : WordAt d (a + 16#64) 8 16)
    (v3 : WordAt d (a + 24#64) 8 16) (v4 : WordAt d (a + 24#64 + 8#64) 8 h.tags.toNat) (v5 : WordAt d (a + 24#64 + 16#64) 8 16) (v6 : WordAt d (a + 48#64) 8 t.len) : IndexAt d a h t := by
  unfold IndexAt
  simp only [h1]
  refine ⟨⟨v0, v1, v2, Nat.le_refl 16⟩, ⟨v3, v4, v5, Nat.le_refl 16⟩, v6, fun i hi ↦ ?_, h2, fun i hi ↦ ?_⟩
  · have hi' : i < 16 := hi
    have he : t.slots.getD i (0, 0) = t.slots[i] := getD_at (h1 ▸ hi')
    refine ⟨?_, ?_⟩
    · have := word_at hs (j := 2 * i) (by omega)
      rwa [show 8 * (2 * i) = 16 * i by omega, slotW, ite_eq_left (by omega), show 2 * i / 2 = i by omega, he] at this
    · have := part_at hs (j := 2 * i + 1) (o := 0) (m := 4) (v := t.slots[i].2) (by decide) (by omega) (by
        have h := h3 i hi'
        rw [he] at h
        rw [slotW, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega, he, BitVec.toNat_ofNat]
        omega)
      rwa [show 8 * (2 * i + 1) + 0 = 16 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have hi' : i < 16 := by simpa [h2] using hi
    rw [ht i hi']
    simp [Array.getD_eq_getD_getElem?, h2, hi']

/-! ## The frame's words -/

section
variable [Kraken.Labels]

theorem ev_eq (e : Env) : ∀ s : Sym, plain s = true → s.eval e = ev e.vars e.base s
  | .lit _, _ => rfl
  | .var _, _ => rfl
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .bin op w x y, h => by
    simp only [plain, Bool.and_eq_true] at h
    show op.apply w (x.eval e) (y.eval e) = op.apply w _ _
    rw [ev_eq e x h.1, ev_eq e y h.2]
  | .un op w x, h => by
    show op.apply w (x.eval e) = op.apply w _
    rw [ev_eq e x h]
  | .reg _, h => by cases h
  | .load _ _ _, h => by cases h
  | .loadx _ _ _ _, h => by cases h
  | .retAddr, h => by cases h
  | .vreg _ _, h => by cases h
  | .tern _ _ _ _ _, h => by cases h
  | .ite _ _ _, h => by cases h

omit [Kraken.Labels] in
/-- The cut's words in the frame. -/
theorem w1216_cases : ∀ w ∈ w1216, (w.r = 0 ∧ w.n = 8 ∧ w.off % 8 = 0 ∧ w.off + 8 ≤ 2896 ∧ fwS (w.off / 8) = some w.v ∧ plain w.v = true) ∨ w = ⟨0, 2896, 8, .var 16⟩ ∨
    w = ⟨0, 1080, 4, .lit 0⟩ ∨ w = ⟨0, 1084, 4, .lit 0⟩ ∨ w = ⟨0, 1088, 4, .un .trunc .W32 (.var 30)⟩ ∨ (w.r ≠ 0 ∧ (w ∈ gotWs ∨ w ∈ anonWords)) := by
  decide +kernel

omit [Kraken.Labels] in
/-- The words that the cut does not name. -/
theorem fwS_none : (∀ j ∈ [135, 136, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 274, 275, 276, 277, 278, 279, 282], fwS j = none) ∧
    (∀ j < 64, fwS (210 + j) = none) ∧ fwS 188 = some (.var 170) := by
  decide +kernel

variable {c : Call} {s : Bool}

theorem fw_none {j : Nat} (h : fwS j = none) : fw s c j = fx c j := by
  unfold fw
  rw [h]

theorem fw_188 : fw s c 188 = ptP := by
  unfold fw
  rw [fwS_none.2.2]
  rfl

variable {d : DataMem}

/-- A word that the cut does not name. -/
theorem fx_word (hf : ∀ i < 2896, d.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw s c) i)) {o : Nat} {v : BitVec 64}
    (hm : o / 8 ∈ [135, 136, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 274, 275, 276, 277, 278, 279, 282])
    (h8 : o % 8 = 0) (hn : o + 8 ≤ 2896) (hv : fx c (o / 8) = v) : WordAt d (c.fr.base + BitVec.ofNat 64 o) 8 v.toNat :=
  word_off hf h8 hn ((fw_none (fwS_none.1 _ hm)).trans hv)

theorem fx_first {i : Nat} (hi : i < 64) : fx c (210 + i) = (tab.first.getD i 0).lane.toBitVec := by
  unfold fx
  exact (ite_eq_left ⟨by omega, by omega⟩).trans (by rw [Nat.add_sub_cancel_left])

/-- **The interpreter's memory: the words that nothing writes before the walk.** -/
theorem memW_at (hf : ∀ i < 2896, d.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw s c) i)) : MemW c d where
  rdC := fx_word hf (o := 1520) (v := 0) (by decide) (by decide) (by decide) rfl
  rdP := fx_word hf (o := 1528) (v := 4) (by decide) (by decide) (by decide) rfl
  rdL := fx_word hf (o := 1536) (v := 0) (by decide) (by decide) (by decide) rfl
  lkC := fx_word hf (o := 2192) (by decide) (by decide) (by decide) rfl
  lkM := fx_word hf (o := 2200) (v := 0) (by decide) (by decide) (by decide) rfl
  lkG := fx_word hf (o := 2208) (v := 0) (by decide) (by decide) (by decide) rfl
  lkI := fx_word hf (o := 2216) (v := 0) (by decide) (by decide) (by decide) rfl
  prog := fx_word hf (o := 2224) (by decide) (by decide) (by decide) rfl
  cnt := fx_word hf (o := 2256) (v := 0) (by decide) (by decide) (by decide) rfl

/-- **The g-power table.** -/
theorem gpow_at (hf : ∀ i < 2896, d.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw s c) i))
    (hst : ∀ i < 32, d.get? (strP + BitVec.ofNat 64 i) = some (wf (fun j ↦ (tab.strides.getD j 0).lane.toBitVec) i))
    (hs1 : ∀ i < 256, d.get? (sl1 + BitVec.ofNat 64 i) = some (wf (slotW tab.index) i)) (ht1 : ∀ i < 16, d.get? (tg1 + BitVec.ofNat 64 i) = some (tab.index.tags.getD i 0))
    (hs2 : ∀ i < 256, d.get? (sl2 + BitVec.ofNat 64 i) = some (wf (slotW tab.coarse) i)) (ht2 : ∀ i < 16, d.get? (tg2 + BitVec.ofNat 64 i) = some (tab.coarse.tags.getD i 0)) :
    GPowAt d (c.fr.base + BitVec.ofNat 64 1544) gh tab := by
  have w : ∀ (o : Nat) (v : BitVec 64), (1544 + o) / 8 ∈ [135, 136, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 274, 275, 276, 277, 278, 279, 282] →
      (1544 + o) % 8 = 0 → 1544 + o + 8 ≤ 2896 → fx c ((1544 + o) / 8) = v → WordAt d (c.fr.base + BitVec.ofNat 64 1544 + BitVec.ofNat 64 o) 8 v.toNat := fun o v h1 h2 h3 h4 ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fx_word hf h1 h2 h3 h4
  have w2 : ∀ (o p : Nat) (v : BitVec 64), (1544 + (o + p)) / 8 ∈ [135, 136, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 274, 275, 276, 277, 278, 279, 282] →
      (1544 + (o + p)) % 8 = 0 → 1544 + (o + p) + 8 ≤ 2896 → fx c ((1544 + (o + p)) / 8) = v →
      WordAt d (c.fr.base + BitVec.ofNat 64 1544 + BitVec.ofNat 64 o + BitVec.ofNat 64 p) 8 v.toNat := fun o p v h1 h2 h3 h4 ↦ by
    rw [BitVec.add_assoc (c.fr.base + BitVec.ofNat 64 1544), ← BitVec.ofNat_add]
    exact w (o + p) v h1 h2 h3 h4
  have w3 : ∀ (o p q : Nat) (v : BitVec 64), (1544 + (o + (p + q))) / 8 ∈ [135, 136, 187, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 274, 275, 276, 277, 278, 279, 282] →
      (1544 + (o + (p + q))) % 8 = 0 → 1544 + (o + (p + q)) + 8 ≤ 2896 → fx c ((1544 + (o + (p + q))) / 8) = v →
      WordAt d (c.fr.base + BitVec.ofNat 64 1544 + BitVec.ofNat 64 o + BitVec.ofNat 64 p + BitVec.ofNat 64 q) 8 v.toNat := fun o p q v h1 h2 h3 h4 ↦ by
    rw [BitVec.add_assoc (c.fr.base + BitVec.ofNat 64 1544 + BitVec.ofNat 64 o), ← BitVec.ofNat_add]
    exact w2 o (p + q) v h1 h2 h3 h4
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have ts : tab.strides.size = 1 := by rw [tab_strides]; rfl
  refine ⟨⟨by have := w 0 4 (by decide) (by decide) (by decide) rfl; rwa [z] at this, w 8 strP (by decide) (by decide) (by decide) rfl,
    by rw [ts]; exact w 16 1 (by decide) (by decide) (by decide) rfl, by rw [ts]; decide⟩, by decide, fun j hj ↦ ?_, ?_, ?_, tab_first, fun i hi ↦ ?_⟩
  · have := word_at hst (j := j) (by omega)
    rwa [getD_at hj] at this
  · obtain ⟨i1, i2, i3, i4⟩ := index_ok
    refine index_at (h := gh.index) (by rw [tab_index]; exact i1) (by rw [tab_index]; exact i2) (by rw [tab_index]; exact i4) hs1 ht1 (w 24 16 (by decide) (by decide) (by decide) rfl)
      (w2 24 8 sl1 (by decide) (by decide) (by decide) rfl) (w2 24 16 16 (by decide) (by decide) (by decide) rfl) (w2 24 24 16 (by decide) (by decide) (by decide) rfl)
      (w3 24 24 8 tg1 (by decide) (by decide) (by decide) rfl) (w3 24 24 16 16 (by decide) (by decide) (by decide) rfl) ?_
    rw [tab_index, i3]
    exact w2 24 48 0 (by decide) (by decide) (by decide) rfl
  · obtain ⟨i1, i2, i3, i4⟩ := coarse_ok
    refine index_at (h := gh.coarse) (by rw [tab_coarse]; exact i1) (by rw [tab_coarse]; exact i2) (by rw [tab_coarse]; exact i4) hs2 ht2 (w 80 16 (by decide) (by decide) (by decide) rfl)
      (w2 80 8 sl2 (by decide) (by decide) (by decide) rfl) (w2 80 16 16 (by decide) (by decide) (by decide) rfl) (w2 80 24 16 (by decide) (by decide) (by decide) rfl)
      (w3 80 24 8 tg2 (by decide) (by decide) (by decide) rfl) (w3 80 24 16 16 (by decide) (by decide) (by decide) rfl) ?_
    rw [tab_coarse, i3]
    exact w2 80 48 1 (by decide) (by decide) (by decide) rfl
  · have hi' : i < 64 := by rw [tab_first] at hi; exact hi
    have h1 : fw s c (210 + i) = tab.first[i].lane.toBitVec :=
      (fw_none (fwS_none.2.1 i hi')).trans ((fx_first hi').trans (congrArg (·.lane.toBitVec) (getD_at hi)))
    have := word_at hf (j := 210 + i) (by omega)
    rw [h1] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1544 + (firstOff + 8 * i) = 8 * (210 + i) by unfold firstOff; omega]
    exact this

/-- **The page**, and the page table. -/
theorem pages_at {cells : Nat → Cell} (hf : ∀ i < 2896, d.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw s c) i))
    (hp : ∀ i < 32, d.get? (ptP + BitVec.ofNat 64 i) = some (wf (fun _ ↦ pgP) i)) (hg : ∀ i < 2097152, d.get? (pgP + BitVec.ofNat 64 i) = some (wf (pageW cells) i))
    (hc : ∀ i, (cells i).count < 2 ^ 32) : PagesAt d (memA c) pth (fun _ ↦ pgP) 1 cells := by
  refine ⟨⟨fx_word hf (o := 1496) (v := 4) (by decide) (by decide) (by decide) rfl, ?_⟩, ?_, by decide, fun i hi ↦ word_at hp (j := i) (by omega), fun i hi ↦ ?_⟩
  · rw [memA, BitVec.add_assoc]
    exact word_off hf (o := 1504) (by decide) (by decide) fw_188
  · rw [memA, BitVec.add_assoc]
    exact fx_word hf (o := 1512) (v := 1) (by decide) (by decide) (by decide) rfl
  · have hi : i < 65536 := by simpa [pageCells] using hi
    have e : cellAddr (fun _ ↦ pgP) i = pgP + BitVec.ofNat 64 (32 * i) := by
      unfold cellAddr
      rw [show i % pageCells = i from Nat.mod_eq_of_lt hi]
      rfl
    have w : ∀ r < 4, WordAt d (pgP + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * r)) 8 (pageW cells (4 * i + r)).toNat := fun r hr ↦ by
      have := word_at hg (j := 4 * i + r) (by omega)
      rwa [show 8 * (4 * i + r) = 32 * i + 8 * r by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have p : ∀ r < 4, pageW cells (4 * i + r) = (if r = 0 then (cells i).word.c0.lane.toBitVec else if r = 1 then (cells i).word.c1.lane.toBitVec else if r = 2 then (cells i).word.c2.lane.toBitVec
        else BitVec.ofNat 64 ((cells i).count + stateCode (cells i).state * 2 ^ 32)) := fun r hr ↦ by
      unfold pageW
      rw [show (4 * i + r) / 4 = i by omega, show (4 * i + r) % 4 = r by omega]
    have hs : stateCode (cells i).state < 3 := by cases (cells i).state <;> decide
    have hk := hc i
    have p3 : (pageW cells (4 * i + 3)).toNat = (cells i).count + stateCode (cells i).state * 2 ^ 32 := by
      rw [p 3 (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := w 0 (by decide)
      rw [p 0 (by decide)] at this
      exact (BitVec.add_zero (pgP + BitVec.ofNat 64 (32 * i))) ▸ this
    · have := w 1 (by decide)
      rw [p 1 (by decide)] at this
      exact this
    · have := w 2 (by decide)
      rw [p 2 (by decide)] at this
      exact this
    · have := part_at hg (j := 4 * i + 3) (o := 0) (m := 4) (v := (cells i).count) (by decide) (by omega) (by rw [p3]; omega)
      rwa [show 8 * (4 * i + 3) + 0 = 32 * i + 24 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have := part_at hg (j := 4 * i + 3) (o := 4) (m := 1) (v := stateCode (cells i).state) (by decide) (by omega) (by rw [p3]; omega)
      rwa [show 8 * (4 * i + 3) + 4 = 32 * i + 28 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **The cut's words.** -/
theorem known_at {e : Env} (hv : e.vars = gz s c) (hb : e.base = bs c) (hf : ∀ i < 2896, d.get? (c.fr.base + BitVec.ofNat 64 i) = some (wf (fw s c) i))
    (hret : ∀ i < 8, d.get? (c.fr.base + BitVec.ofNat 64 (2896 + i)) = some (Sym.byteOf (gE c 16) i)) :
    ∀ w ∈ w1216, w.r = 0 → ∀ i < w.n, d.get? (c.fr.base + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval e) i) := fun w hw h0 i hi ↦ by
  have hz : ∀ i < 16, d.get? (c.fr.base + BitVec.ofNat 64 (1080 + i)) = some (Sym.byteOf 0#64 (i % 4)) := fun i hi ↦ by
    have h1 : fw s c ((1080 + i) / 8) = 0#64 := by
      have : (1080 + i) / 8 = 135 ∨ (1080 + i) / 8 = 136 := by omega
      rcases this with e | e <;> rw [e, fw_none (fwS_none.1 _ (by decide))] <;> rfl
    rw [hf _ (by omega), wf, h1]
    have : i % 4 < 4 := Nat.mod_lt _ (by decide)
    simp [ProverAsm.Runtime.LibcWitness.byteOf_eq]
  rcases w1216_cases w hw with ⟨-, h1, h2, h3, h4, h5⟩ | rfl | rfl | rfl | rfl | ⟨h, -⟩
  · have hi' : i < 8 := h1 ▸ hi
    rw [hf _ (by omega), wf, show (w.off + i) / 8 = w.off / 8 by omega, show (w.off + i) % 8 = i by omega, ev_eq e _ h5, hv, hb, ProverAsm.Runtime.LibcWitness.byteOf_eq]
    unfold fw
    rw [h4]
  · refine (hret i hi).trans ?_
    show _ = some (Sym.byteOf (e.vars 16) i)
    rw [hv]
    rfl
  · have hi : i < 4 := hi
    rw [hz i (by omega), Nat.mod_eq_of_lt hi]
    rfl
  · have hi : i < 4 := hi
    have := hz (4 + i) (by omega)
    rw [show (4 + i) % 4 = i by omega, ← Nat.add_assoc] at this
    exact this
  · have hi : i < 4 := hi
    have := hz (8 + i) (by omega)
    rw [show (8 + i) % 4 = i by omega, ← Nat.add_assoc] at this
    refine this.trans ?_
    show _ = some (Sym.byteOf (UnOp.apply .trunc .W32 (e.vars 30)) i)
    rw [hv, show gz s c 30 = 0#64 from rfl, show UnOp.apply .trunc .W32 0#64 = 0#64 by decide]
  · exact absurd h0 h

end

end

end ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216
