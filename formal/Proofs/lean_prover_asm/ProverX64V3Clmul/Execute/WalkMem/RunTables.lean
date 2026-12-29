module

public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverAsm.Contract.Prove.RunRepr
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The walk's rows as the build reads them

The walk's `RowSet` holds the steps' rows (`stepRows`), field by field. Here they are the rows of `cpu::trace::Trace`:

- `runTables es`: the six tables of the steps `es`, each row with the access counts and the bytecode count of the steps
  before it;
- `rowsBody_of`: one table, `Contract.Prove.RowsBody`;
- `tables_of`: the six tables, and `rowSet_traceBlocks`: their blocks, in the order of `traceBlocks`.

The chunks' addresses are not null and 8-byte aligned by `RowSetForm`; that no row wraps around is a fact of the live
blocks.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym (addr_add toNat_add_ofNat)
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Contract.Layout (XrowAt SrowAt DrowAt JrowAt KrowAt U32At ownedBlock rowsBlocks traceBlocks)
open ProverAsm.Contract.Prove (RowsBody)
open ProverAsm.Model.Trace (Emit esCnt esBc rowCounts countsOf rowCounts_length)

@[expose] public section

/-- **Table `j`'s rows of the steps `es'`**, after the steps `es`, each as `f` gives it from the step, its access counts and its
bytecode count (`stepRows` is `stepTable` of `rowFields`). -/
def stepTable {α : Type} (j : Nat) (f : Emit → List Nat → Nat → α) : List Emit → List Emit → List α
  | _, [] => []
  | es, e :: es' =>
    (if tableOf e.ins = j then [f e (rowCounts e (esCnt es)) (esBc es e.pc.toNat)] else []) ++
      stepTable j f (es ++ [e]) es'

/-- An `Xrow` of a step. -/
def xrowOf (e : Emit) (cs : List Nat) (br : Nat) : ProverAsm.Model.Witness.Tables.Xrow :=
  ⟨e.pc.toNat, e.fp.toNat, cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, br⟩

/-- An `Srow` of a step. -/
def srowOf (e : Emit) (cs : List Nat) (br : Nat) : ProverAsm.Model.Witness.Tables.Srow :=
  ⟨e.pc.toNat, e.fp.toNat, cs.getD 0 0, br⟩

/-- A `Drow` of a step. -/
def drowOf (e : Emit) (cs : List Nat) (br : Nat) : ProverAsm.Model.Witness.Tables.Drow :=
  ⟨e.pc.toNat, e.fp.toNat, cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, br⟩

/-- A `Jrow` of a step. -/
def jrowOf (e : Emit) (cs : List Nat) (br : Nat) : ProverAsm.Model.Witness.Tables.Jrow :=
  ⟨e.pc.toNat, e.fp.toNat, cs.getD 0 0, cs.getD 1 0, cs.getD 2 0, br⟩

/-- A `Krow` of a step. -/
def krowOf (e : Emit) (cs : List Nat) (br : Nat) : ProverAsm.Model.Witness.Tables.Krow :=
  ⟨e.pc.toNat, e.fp.toNat, cs.toArray, br, e.fill, e.placed.toArray⟩

/-- **The six tables of the steps `es`**, as the build reads them. -/
def runTables (es : List Emit) : ProverAsm.Model.Witness.Tables.Trace :=
  ⟨(stepTable 0 xrowOf [] es).toArray, (stepTable 1 xrowOf [] es).toArray, (stepTable 2 srowOf [] es).toArray,
    (stepTable 3 drowOf [] es).toArray, (stepTable 4 jrowOf [] es).toArray, (stepTable 5 krowOf [] es).toArray⟩

end

public section

/-! ## The steps' rows, one by one -/

section
variable {α : Type} {j : Nat} {f : Emit → List Nat → Nat → α}

theorem stepTable_length {es es' : List Emit} : (stepTable j f es es').length = (stepRows j es es').length := by
  induction es' generalizing es with
  | nil => rfl
  | cons e es' ih =>
    simp only [stepTable, stepRows, List.length_append, ih]
    split <;> rfl

/-- Row `i`: the step that it is of, and its fields in `stepRows`. -/
theorem stepTable_get {es es' : List Emit} {i : Nat} (hi : i < (stepTable j f es es').length) :
    ∃ e cs br, tableOf e.ins = j ∧ cs.length = countsOf e.ins ∧ (stepTable j f es es')[i] = f e cs br ∧
      (stepRows j es es')[i]? = some (rowFields e cs br) := by
  induction es' generalizing es i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons e es' ih =>
    by_cases ht : tableOf e.ins = j
    · simp only [stepTable, stepRows, ht, ↓reduceIte, List.singleton_append] at hi ⊢
      cases i with
      | zero => exact ⟨e, _, _, ht, rowCounts_length _ _, rfl, rfl⟩
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
        exact ih (by simpa using hi)
    · simp only [stepTable, stepRows, ht, ↓reduceIte, List.nil_append] at hi ⊢
      exact ih hi

end

/-! ## A row's fields -/

section
variable {d : DataMem} {a : BitVec 64} {e : Emit} {cs : List Nat} {br : Nat}

theorem word_of_field (h : ∀ q ∈ rowFields e cs br, WordAt d (a + BitVec.ofNat 64 q.1) q.2.1 q.2.2) {o n v : Nat}
    (hq : (o, n, v) ∈ rowFields e cs br) : WordAt d (off a o) n v := h _ hq

theorem word_zero' {n v : Nat} (h : WordAt d (off a 0) n v) : WordAt d a n v := by
  rwa [ProverAsm.Contract.Layout.off_zero] at h

/-- The fields of a step with three access counts. -/
theorem fields_three (hk : tableOf e.ins ≠ 5) (hc : cs.length = 3) :
    rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0), (12, 4, cs.getD 1 0),
      (16, 4, cs.getD 2 0), (20, 4, br)] := by
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  match cs, hc with
  | [x, y, z], _ => cases ins <;> first | rfl | exact absurd rfl hk

/-- The fields of a step with one access count. -/
theorem fields_one (hk : tableOf e.ins ≠ 5) (hc : cs.length = 1) :
    rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0), (12, 4, br)] := by
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  match cs, hc with
  | [x], _ => cases ins <;> first | rfl | exact absurd rfl hk

theorem counts_of_table (h : tableOf e.ins < 5) : countsOf e.ins = if tableOf e.ins = 2 then 1 else 3 := by
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  cases ins <;> first | rfl | exact absurd h (by simp [tableOf])

variable (h : ∀ q ∈ rowFields e cs br, WordAt d (a + BitVec.ofNat 64 q.1) q.2.1 q.2.2)
include h

theorem xrowAt_of (ht : tableOf e.ins < 2) (hc : cs.length = countsOf e.ins) : XrowAt d a (xrowOf e cs br) := by
  rw [counts_of_table (by omega), ite_eq_right (by omega)] at hc
  have w := fun {o n v} ↦ word_of_field (d := d) (a := a) h (o := o) (n := n) (v := v)
  rw [fields_three (by omega) hc] at w
  exact ⟨word_zero' (w (by simp [xrowOf])), w (by simp [xrowOf]), w (by simp [xrowOf]), w (by simp [xrowOf]), w (by simp [xrowOf]), w (by simp [xrowOf])⟩

theorem srowAt_of (ht : tableOf e.ins = 2) (hc : cs.length = countsOf e.ins) : SrowAt d a (srowOf e cs br) := by
  rw [counts_of_table (by omega), ite_eq_left ht] at hc
  have w := fun {o n v} ↦ word_of_field (d := d) (a := a) h (o := o) (n := n) (v := v)
  rw [fields_one (by omega) hc] at w
  exact ⟨word_zero' (w (by simp [srowOf])), w (by simp [srowOf]), w (by simp [srowOf]), w (by simp [srowOf])⟩

theorem drowAt_of (ht : tableOf e.ins = 3) (hc : cs.length = countsOf e.ins) : DrowAt d a (drowOf e cs br) := by
  rw [counts_of_table (by omega), ite_eq_right (by omega)] at hc
  have w := fun {o n v} ↦ word_of_field (d := d) (a := a) h (o := o) (n := n) (v := v)
  rw [fields_three (by omega) hc] at w
  exact ⟨word_zero' (w (by simp [drowOf])), w (by simp [drowOf]), w (by simp [drowOf]), w (by simp [drowOf]), w (by simp [drowOf]), w (by simp [drowOf])⟩

theorem jrowAt_of (ht : tableOf e.ins = 4) (hc : cs.length = countsOf e.ins) : JrowAt d a (jrowOf e cs br) := by
  rw [counts_of_table (by omega), ite_eq_right (by omega)] at hc
  have w := fun {o n v} ↦ word_of_field (d := d) (a := a) h (o := o) (n := n) (v := v)
  rw [fields_three (by omega) hc] at w
  exact ⟨word_zero' (w (by simp [jrowOf])), w (by simp [jrowOf]), w (by simp [jrowOf]), w (by simp [jrowOf]), w (by simp [jrowOf]), w (by simp [jrowOf])⟩

theorem krowAt_of (ht : tableOf e.ins = 5) (hc : cs.length = countsOf e.ins) : KrowAt d a (krowOf e cs br) := by
  have w := fun {o n v} ↦ word_of_field (d := d) (a := a) h (o := o) (n := n) (v := v)
  clear h
  obtain ⟨pc, fp, ins, cells, fill, placed⟩ := e
  cases ins <;> simp [tableOf] at ht
  have h30 : cs.length = 30 := hc
  simp only [rowFields, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at w
  refine ⟨by simp [krowOf], fun i hi ↦ w (.inl (.inl ⟨i, hi, rfl, rfl, ?_⟩)), by simp [krowOf, h30], fun i hi ↦
    w (.inl (.inr ⟨i, by omega, rfl, rfl, ?_⟩)), w (.inr (by simp [krowOf])), w (.inr (by simp [krowOf])),
    w (.inr (by simp [krowOf])), w (.inr (by simp [krowOf]))⟩
  · simp [krowOf, hi]
  · simp [krowOf]

end

/-! ## A table -/

section
variable {d : DataMem} {a : BitVec 64} {h : RowsHdr} {n size : Nat}

theorem usize_of_word {v : Nat} (hw : WordAt d a 8 v) : UsizeAt d a v :=
  ProverAsm.Bus.X64.usizeAt_of_wordAt hw (hw.2 ▸ ProverAsm.Runtime.wordOf_lt_pow d a 8)

/-- A `Vec` whose buffer is not null and aligned, as the build reads it. -/
theorem vecAt_of_hdr {v : VecHdr} (hv : VecHdrAt d a v n) (h63 : v.cap.toNat < 2 ^ 63)
    (hp : v.ptr ≠ 0 ∧ v.ptr.toNat % 8 = 0) : VecAt d a v.ptr n :=
  ⟨_, usize_of_word hv.1, usize_of_word hv.2.1, usize_of_word hv.2.2.1, hv.2.2.2, h63, hp⟩

/-- The block that a `Vec` owns. -/
theorem ownedBlock_hdr {v : VecHdr} (hv : VecHdrAt d a v n) (elem : Nat) : ownedBlock d a elem = v.block elem := by
  rw [ProverAsm.Contract.Layout.ownedBlock_of (usize_of_word hv.1) (usize_of_word hv.2.1)]
  unfold VecHdr.block
  by_cases h0 : v.cap = 0
  · simp [h0]
  · have h1 : v.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq e)
    rw [ite_eq_right h1, ite_eq_right h0]

theorem flatMap_range {α β : Type} {f : Nat → List β} {g : α → List β} : ∀ {l : List α},
    (∀ i (hi : i < l.length), f i = g l[i]) → (List.range l.length).flatMap f = l.flatMap g := by
  intro l
  induction l generalizing f with
  | nil => exact fun _ ↦ rfl
  | cons x l ih =>
    intro hl
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    exact congrArg₂ (· ++ ·) (hl 0 (Nat.succ_pos _))
      (ih (f := fun i ↦ f (i + 1)) fun i hi ↦ hl (i + 1) (Nat.succ_lt_succ hi))

/-- **A table's blocks**, read from memory. -/
theorem rowsBlocks_hdr (H : RowsAt d a h n) : rowsBlocks d a size = h.blocks size := by
  obtain ⟨ho, -, -, hch⟩ := H
  have h2 := ho.2.1.2
  have h3 := ho.2.2.1.2
  unfold rowsBlocks RowsHdr.blocks
  dsimp only
  rw [ownedBlock_hdr ho, show wordOf d (off a 8) 8 = h.outer.ptr.toNat from h2,
    show wordOf d (off a 16) 8 = h.chunks.length from h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact congrArg _ (flatMap_range fun i hi ↦ ownedBlock_hdr (hch i hi).2 size)

/-- **A table of the walk as the build reads it**: `hf` says that a row's fields are the row. -/
theorem rowsBody_of {α : Type} {j : Nat} {f : Emit → List Nat → Nat → α} {rowAt : DataMem → BitVec 64 → α → Prop}
    {es : List Emit} (H : RowsAt d a h (stepRows j [] es).length) (hF : h.Form)
    (hB : ∀ b ∈ h.blocks size, NoWrap b.1 b.2 ∧ b.2 < 2 ^ 63) (hs : 0 < size)
    (hw : ∀ i fs, (stepRows j [] es)[i]? = some fs → ∀ q ∈ fs,
      WordAt d (rowAddr h size i + BitVec.ofNat 64 q.1) q.2.1 q.2.2)
    (hf : ∀ b e cs br, tableOf e.ins = j → cs.length = countsOf e.ins →
      (∀ q ∈ rowFields e cs br, WordAt d (b + BitVec.ofNat 64 q.1) q.2.1 q.2.2) → rowAt d b (f e cs br)) :
    RowsBody size rowAt d a (stepTable j f [] es).toArray := by
  obtain ⟨ho, hn, hlen, hch⟩ := H
  have hcap : ∀ {v : VecHdr} {k : Nat}, 0 < k → (∀ b ∈ v.block k, b ∈ h.blocks size) → v.cap ≠ 0 →
      NoWrap v.ptr (k * v.cap.toNat) ∧ k * v.cap.toNat < 2 ^ 63 := fun {v k} _ hv h0 ↦
    hB (v.ptr, k * v.cap.toNat) (hv _ (by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _))
  have ho63 : h.outer.cap.toNat < 2 ^ 63 := by
    by_cases h0 : h.outer.cap = 0
    · rw [h0]; decide
    · have := (hcap (by decide) (fun b hb ↦ List.mem_append_left _ hb) h0).2
      omega
  refine ⟨?_, h.outer.ptr, h.chunks.length, vecAt_of_hdr ho ho63 hF.1, fun i hi ↦ ?_⟩
  · rw [List.size_toArray, stepTable_length]
    exact usize_of_word hn
  have hi' : i < (stepRows j [] es).length := by rwa [List.size_toArray, stepTable_length] at hi
  have hc : i / 2 ^ 14 < h.chunks.length := by
    rw [hlen]
    show _ < (_ + 16384 - 1) / 16384
    omega
  obtain ⟨hc1, hc2⟩ := hch _ hc
  have hc0 : h.chunks[i / 2 ^ 14].cap ≠ 0 := fun e ↦ by rw [e] at hc1; exact absurd hc1 (by decide)
  have hmem : ∀ b ∈ h.chunks[i / 2 ^ 14].block size, b ∈ h.blocks size := fun b hb ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hc, hb⟩)
  obtain ⟨nw, -⟩ := hcap hs hmem hc0
  rw [hc1] at nw
  have ho0 : h.outer.cap ≠ 0 := fun e ↦ by
    have := ho.2.2.2
    rw [e] at this
    have h1 : h.chunks.length ≤ 0 := by simpa using this
    omega
  obtain ⟨nwo, -⟩ := hcap (by decide) (fun b hb ↦ List.mem_append_left _ hb) ho0
  have hle := ho.2.2.2
  refine ⟨hc, ?_, h.chunks[i / 2 ^ 14].ptr, _, vecAt_of_hdr hc2 (by rw [hc1]; decide)
    (hF.2 _ (List.getElem_mem hc)), ?_, ?_, ?_⟩
  · unfold NoWrap at nwo ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  · unfold chunkRows
    omega
  · have hm : i % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by decide)
    have hsz : size * (i % 2 ^ 14) + size ≤ size * chunkRows := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hm
    unfold NoWrap at nw ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  · have hi2 : i < (stepTable j f [] es).length := by rwa [List.size_toArray] at hi
    obtain ⟨e, cs, br, ht, hcs, heq, hfs⟩ := stepTable_get hi2
    rw [List.getElem_toArray, heq]
    refine hf _ e cs br ht hcs fun q hq ↦ ?_
    have := hw i _ hfs q hq
    unfold rowAddr at this
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i / chunkRows < h.chunks.length from hc),
      Option.getD_some] at this

end

/-! ## The six tables -/

section
variable {d : DataMem} {a : BitVec 64} {rh : List RowsHdr} {es : List Emit}

/-- **The walk's six tables as the build reads them**, at `a`. -/
theorem tables_of (H : RowSetHolds d a rh fun j ↦ stepRows j [] es) (hF : RowSetForm rh)
    (hB : ∀ b ∈ rowSetBlocks rh, NoWrap b.1 b.2 ∧ b.2 < 2 ^ 63) :
    RowsBody 24 XrowAt d (off a 0) (runTables es).xor ∧ RowsBody 24 XrowAt d (off a 32) (runTables es).mul ∧
      RowsBody 16 SrowAt d (off a 64) (runTables es).set ∧ RowsBody 24 DrowAt d (off a 96) (runTables es).deref ∧
      RowsBody 24 JrowAt d (off a 128) (runTables es).jump ∧ RowsBody 176 KrowAt d (off a 160) (runTables es).keccak := by
  obtain ⟨hl, H⟩ := H
  match rh, hl with
  | [r0, r1, r2, r3, r4, r5], _ =>
    have hb : ∀ p ∈ [(r0, 24), (r1, 24), (r2, 16), (r3, 24), (r4, 24), (r5, 176)], ∀ b ∈ RowsHdr.blocks p.1 p.2,
        NoWrap b.1 b.2 ∧ b.2 < 2 ^ 63 := fun p hp b hbp ↦ hB b (List.mem_flatMap.mpr ⟨p, hp, hbp⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact rowsBody_of (H 0 (by decide)).1 (hF r0 (by simp)) (hb (r0, 24) (by simp)) (by decide) (H 0 (by decide)).2
        fun b e cs br ht hc hw ↦ xrowAt_of hw (by omega) hc
    · exact rowsBody_of (H 1 (by decide)).1 (hF r1 (by simp)) (hb (r1, 24) (by simp)) (by decide) (H 1 (by decide)).2
        fun b e cs br ht hc hw ↦ xrowAt_of hw (by omega) hc
    · exact rowsBody_of (H 2 (by decide)).1 (hF r2 (by simp)) (hb (r2, 16) (by simp)) (by decide) (H 2 (by decide)).2
        fun b e cs br ht hc hw ↦ srowAt_of hw ht hc
    · exact rowsBody_of (H 3 (by decide)).1 (hF r3 (by simp)) (hb (r3, 24) (by simp)) (by decide) (H 3 (by decide)).2
        fun b e cs br ht hc hw ↦ drowAt_of hw ht hc
    · exact rowsBody_of (H 4 (by decide)).1 (hF r4 (by simp)) (hb (r4, 24) (by simp)) (by decide) (H 4 (by decide)).2
        fun b e cs br ht hc hw ↦ jrowAt_of hw ht hc
    · exact rowsBody_of (H 5 (by decide)).1 (hF r5 (by simp)) (hb (r5, 176) (by simp)) (by decide) (H 5 (by decide)).2
        fun b e cs br ht hc hw ↦ krowAt_of hw ht hc

/-- **The trace's blocks**: the `RowSet`'s, then the counts' buffer. -/
theorem rowSet_traceBlocks {F : Nat → List (List (Nat × Nat × Nat))} (H : RowSetHolds d a rh F) {hc : VecHdr} {n : Nat}
    (hv : VecHdrAt d (off a 192) hc n) : traceBlocks d a = rowSetBlocks rh ++ hc.block 4 := by
  obtain ⟨hl, H⟩ := H
  match rh, hl with
  | [r0, r1, r2, r3, r4, r5], _ =>
    have e0 := rowsBlocks_hdr (size := 24) (H 0 (by decide)).1
    rw [show a + BitVec.ofNat 64 (32 * 0) = a from BitVec.add_zero a] at e0
    unfold traceBlocks
    rw [ownedBlock_hdr hv, e0, show rowsBlocks d (off a 32) 24 = _ from rowsBlocks_hdr (H 1 (by decide)).1,
      show rowsBlocks d (off a 64) 16 = _ from rowsBlocks_hdr (H 2 (by decide)).1,
      show rowsBlocks d (off a 96) 24 = _ from rowsBlocks_hdr (H 3 (by decide)).1,
      show rowsBlocks d (off a 128) 24 = _ from rowsBlocks_hdr (H 4 (by decide)).1,
      show rowsBlocks d (off a 160) 176 = _ from rowsBlocks_hdr (H 5 (by decide)).1]
    simp only [rowSetBlocks, rowBytes, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rfl

end

end

#guard_axioms tables_of
#guard_axioms rowSet_traceBlocks

end ProverX64V3Clmul.Execute.WalkMem
