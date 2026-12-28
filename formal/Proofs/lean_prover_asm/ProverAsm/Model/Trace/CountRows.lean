module

public import ProverAsm.Model.Trace.Counts

/-!
# The trace's rows over `Nat`

A row as `Nat`s (`CountRow`): the step's emit, its reads' access counts in flush order and its pc's
bytecode count. `countRows es mc bc`: the rows of the steps `es` from the cells' counts `mc` and the
pcs' `bc`, each step's reads advancing its cells (`cntAdd`) and its pc's count (`cntBump`).

`record_eq_countRows`: where no count reaches `2^32` and the counters cover the steps' cells and
pcs, `Trace.record`'s rows are its `countRows` pushed as `u32`s (`pushRow`). Each read's count is
its `Nat` count (`readCounts_nat`).

`readCountsN_add`: reads from counts `f + D` are those from `f`, each plus `D` of its cell, which is
how `finish`'s fixups make a segment's counts serial.
-/

namespace ProverAsm.Model.Trace

@[expose] public section

/-- **A row as `Nat`s**: the step's emit, its reads' access counts in flush order and its pc's
bytecode count. -/
structure CountRow where
  emit : Emit
  reads : List Nat
  br : Nat

/-- The counts `mc` with the reads of `cells` added. -/
def cntAdd (mc : Nat → Nat) (cells : List Nat) : Nat → Nat := fun c ↦ mc c + cells.count c

/-- **The rows of the steps `es`** from the cells' counts `mc` and the pcs' counts `bc`. -/
def countRows : List Emit → (Nat → Nat) → (Nat → Nat) → List CountRow
  | [], _, _ => []
  | e :: es, mc, bc => ⟨e, readCountsN e.cells mc, bc e.pc.toNat⟩ ::
      countRows es (cntAdd mc e.cells) (cntBump bc e.pc.toNat)

theorem countRows_append (es es' : List Emit) (mc bc : Nat → Nat) :
    countRows (es ++ es') mc bc = countRows es mc bc ++
      countRows es' (fun c ↦ mc c + esCnt es c) (fun i ↦ bc i + esBc es i) := by
  induction es generalizing mc bc with
  | nil => simp [countRows, esCnt, esBc]
  | cons e es ih =>
    simp only [List.cons_append, countRows, ih, List.cons.injEq, List.append_cancel_left_eq,
      true_and]
    congr 1
    · funext c; simp only [cntAdd, esCnt, List.flatMap_cons, List.count_append]; omega
    · funext i
      simp only [cntBump, esBc, List.countP_cons, decide_eq_true_eq]
      by_cases hi : i = e.pc.toNat
      · subst hi; simp; omega
      · simp only [hi, ↓reduceIte, Ne.symm hi, Nat.add_zero]

/-- **Reads from shifted counts**: where `g` is `f + D` on the cells read, the reads' counts from
`g` are those from `f`, each plus `D` of its cell. -/
theorem readCountsN_add : ∀ (cs : List Nat) {f g D : Nat → Nat}, (∀ k ∈ cs, g k = f k + D k) →
    readCountsN cs g = List.zipWith (· + ·) (readCountsN cs f) (cs.map D)
  | [], _, _, _, _ => rfl
  | c :: cs, f, g, D, h => by
    simp only [readCountsN, List.map_cons, List.zipWith_cons_cons]
    rw [h c List.mem_cons_self,
      readCountsN_add cs (f := cntBump f c) (g := cntBump g c) (D := D) fun k hk ↦ ?_]
    by_cases hkc : k = c
    · subst hkc
      simp only [cntBump, ↓reduceIte, h k List.mem_cons_self]
      omega
    · simp only [cntBump, hkc, ↓reduceIte]
      exact h k (List.mem_cons_of_mem _ hk)

/-- `readCountsN` depends only on the counts of the cells read. -/
theorem readCountsN_congr : ∀ (cs : List Nat) {f g : Nat → Nat}, (∀ k ∈ cs, g k = f k) →
    readCountsN cs g = readCountsN cs f
  | [], _, _, _ => rfl
  | c :: cs, f, g, h => by
    simp only [readCountsN]
    rw [h c List.mem_cons_self, readCountsN_congr cs (f := cntBump f c) (g := cntBump g c)
      fun k hk ↦ by unfold cntBump; rw [h c List.mem_cons_self, h k (List.mem_cons_of_mem _ hk)]]

/-! ## The rows as `u32`s -/

/-- **`Rec.step`'s push of a row**, its counts and bytecode count as `u32`s. -/
def pushRow (rows : RowSet) (r : CountRow) : RowSet :=
  let e := r.emit
  let k (j : Nat) : UInt32 := UInt32.ofNat (r.reads.getD j 0)
  let br := UInt32.ofNat r.br
  match e.ins with
  | .xor .. => { rows with xor := rows.xor.push ⟨e.pc, e.fp, k 0, k 1, k 2, br⟩ }
  | .mulNative .. => { rows with mul := rows.mul.push ⟨e.pc, e.fp, k 0, k 1, k 2, br⟩ }
  | .setConstant .. => { rows with set := rows.set.push ⟨e.pc, e.fp, k 0, br⟩ }
  | .deref .. => { rows with deref := rows.deref.push ⟨e.pc, e.fp, k 0, k 1, k 2, br⟩ }
  | .jump .. => { rows with jump := rows.jump.push ⟨e.pc, e.fp, k 0, k 1, k 2, br⟩ }
  | .keccak .. =>
    { rows with keccak := rows.keccak.push ⟨e.pc, e.fp, Vector.ofFn fun j ↦ k j.val, br, e.fill,
      e.placed⟩ }

theorem getD_modify_succ (a : Array UInt32) {c : Nat} (x : Nat) (hc : c < a.size) :
    (a.modify c (· + 1)).getD x 0 = if x = c then a.getD c 0 + 1 else a.getD x 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : x = c
  · subst h; simp [Array.getElem?_eq_getElem hc]
  · simp [Ne.symm h, h]

theorem toNat_add_one {a : UInt32} (h : a.toNat + 1 < 2 ^ 32) : (a + 1).toNat = a.toNat + 1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by simpa using h)]

/-- **`readCounts` over `Nat`**: below `2^32`, the reads' counts are `readCountsN`'s, and the
counters advance by the reads. -/
theorem readCounts_nat : ∀ (cs : List Nat) (mc : Array UInt32), (∀ c ∈ cs, c < mc.size) →
    (∀ c, (mc.getD c 0).toNat + cs.count c < 2 ^ 32) →
    (readCounts cs mc).1.map UInt32.toNat = readCountsN cs (fun c ↦ (mc.getD c 0).toNat) ∧
      (readCounts cs mc).2.size = mc.size ∧
      ∀ c, ((readCounts cs mc).2.getD c 0).toNat = (mc.getD c 0).toNat + cs.count c
  | [], mc, _, _ => ⟨rfl, rfl, fun c ↦ by simp [readCounts]⟩
  | c :: cs, mc, hs, hb => by
    have hc : c < mc.size := hs c List.mem_cons_self
    set mc1 := mc.modify c (· + 1) with hmc1
    have h1 : ∀ x, (mc1.getD x 0).toNat = (mc.getD x 0).toNat + if x = c then 1 else 0 := by
      intro x
      rw [hmc1, getD_modify_succ mc x hc]
      by_cases hx : x = c
      · subst hx
        have := hb x
        simp only [List.count_cons_self] at this
        simp only [↓reduceIte]
        exact toNat_add_one (by omega)
      · simp [hx]
    have hs1 : ∀ c' ∈ cs, c' < mc1.size := fun c' h ↦ by
      rw [hmc1, Array.size_modify]; exact hs c' (List.mem_cons_of_mem _ h)
    have hb1 : ∀ x, (mc1.getD x 0).toNat + cs.count x < 2 ^ 32 := fun x ↦ by
      have := hb x
      rw [h1 x]
      rw [List.count_cons] at this
      split <;> simp_all <;> omega
    obtain ⟨ih1, ih2, ih3⟩ := readCounts_nat cs mc1 hs1 hb1
    simp only [readCounts]
    refine ⟨?_, ?_, fun x ↦ ?_⟩
    · simp only [List.map_cons, readCountsN, ← hmc1, ih1]
      congr 1
      congr 1
      funext x
      rw [h1 x, cntBump]
      split <;> simp_all
    · rw [ih2, hmc1, Array.size_modify]
    · rw [ih3 x, h1 x, List.count_cons]
      split <;> simp_all <;> omega

theorem cntBump_add (f : Nat → Nat) (p i x : Nat) :
    cntBump f p i + x = f i + (x + if p = i then 1 else 0) := by
  unfold cntBump
  by_cases h : i = p
  · subst h; simp; omega
  · simp [h, Ne.symm h]

theorem getD_modify_bc (a : Array UInt32) {c : Nat} (hc : c < a.size)
    (hb : (a.getD c 0).toNat + 1 < 2 ^ 32) (x : Nat) :
    ((a.modify c (· + 1)).getD x 0).toNat = cntBump (fun i ↦ (a.getD i 0).toNat) c x := by
  rw [getD_modify_succ a x hc, cntBump]
  by_cases hx : x = c
  · subst hx; simp only [↓reduceIte]; exact toNat_add_one hb
  · simp [hx]

/-- **`Trace.record`'s rows over `Nat`**: where the counters cover the steps' cells and pcs and no
count reaches `2^32`, recording the steps `es` pushes their `countRows`, from the counters'
values. -/
theorem record_eq_countRows : ∀ (es : List Emit) (rows : RowSet) (bc mc : Array UInt32),
    (∀ e ∈ es, e.pc.toNat < bc.size) → (∀ e ∈ es, ∀ c ∈ e.cells, c < mc.size) →
    (∀ c, (mc.getD c 0).toNat + esCnt es c < 2 ^ 32) →
    (∀ i, (bc.getD i 0).toNat + esBc es i < 2 ^ 32) →
    (record es ⟨rows, bc, mc⟩).rows =
      (countRows es (fun c ↦ (mc.getD c 0).toNat) (fun i ↦ (bc.getD i 0).toNat)).foldl pushRow rows
  | [], _, _, _, _, _, _, _ => rfl
  | e :: es, rows, bc, mc, hpc, hcell, hm, hb => by
    have hmc : ∀ c, (mc.getD c 0).toNat + e.cells.count c < 2 ^ 32 := fun c ↦ by
      have := hm c
      simp only [esCnt, List.flatMap_cons, List.count_append] at this
      omega
    obtain ⟨r1, r2, r3⟩ := readCounts_nat e.cells mc (hcell e List.mem_cons_self) hmc
    have hpc0 : e.pc.toNat < bc.size := hpc e List.mem_cons_self
    have hbc0 : (bc.getD e.pc.toNat 0).toNat + 1 < 2 ^ 32 := by
      have := hb e.pc.toNat
      simp only [esBc, List.countP_cons, decide_eq_true_eq, ↓reduceIte] at this
      omega
    set bc1 := bc.modify e.pc.toNat (· + 1) with hbc1
    set p := readCounts e.cells mc with hp
    have ih := record_eq_countRows es (Rec.step ⟨rows, bc, mc⟩ e).rows bc1 p.2
      (fun e' h ↦ by rw [hbc1, Array.size_modify]; exact hpc e' (List.mem_cons_of_mem _ h))
      (fun e' h c hc ↦ by rw [r2]; exact hcell e' (List.mem_cons_of_mem _ h) c hc)
      (fun c ↦ by
        have := hm c
        rw [r3 c]
        simp only [esCnt, List.flatMap_cons, List.count_append] at this ⊢
        omega)
      (fun i ↦ by
        have := hb i
        rw [hbc1, getD_modify_bc bc hpc0 hbc0 i, cntBump_add]
        simpa only [esBc, List.countP_cons, decide_eq_true_eq, Nat.add_assoc] using this)
    have hrec : record (e :: es) ⟨rows, bc, mc⟩ = record es (Rec.step ⟨rows, bc, mc⟩ e) := rfl
    have hstep : Rec.step ⟨rows, bc, mc⟩ e = ⟨(Rec.step ⟨rows, bc, mc⟩ e).rows, bc1, p.2⟩ := rfl
    rw [hrec, hstep, ih, countRows, List.foldl_cons]
    congr 1
    · -- the pushed row
      have hk : ∀ j, (p.1.getD j 0) = UInt32.ofNat ((readCountsN e.cells
          fun c ↦ (mc.getD c 0).toNat).getD j 0) := fun j ↦ by
        rw [← r1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        rcases p.1[j]? with _ | v
        · rfl
        · simp
      simp only [Rec.step, pushRow, ← hp, hk, UInt32.ofNat_toNat]
      rcases e with ⟨pc, fp, ins, cells, fill, placed⟩
      cases ins <;> rfl
    · congr 1
      · funext c; rw [r3 c, cntAdd]
      · funext i; rw [hbc1, getD_modify_bc bc hpc0 hbc0 i]

/-- **`Trace.record`'s bytecode counts over `Nat`**: where the counter covers the steps' pcs and no
count reaches `2^32`, each pc's count is the counter's plus the steps at it, and the counter keeps
its size. -/
theorem record_bc : ∀ (es : List Emit) (rows : RowSet) (bc mc : Array UInt32),
    (∀ e ∈ es, e.pc.toNat < bc.size) → (∀ i, (bc.getD i 0).toNat + esBc es i < 2 ^ 32) →
    (record es ⟨rows, bc, mc⟩).bytecodeCount.size = bc.size ∧
      ∀ i, ((record es ⟨rows, bc, mc⟩).bytecodeCount.getD i 0).toNat =
        (bc.getD i 0).toNat + esBc es i
  | [], _, _, _, _, _ => ⟨rfl, fun i ↦ by simp [record, esBc]⟩
  | e :: es, rows, bc, mc, hpc, hb => by
    have hpc0 : e.pc.toNat < bc.size := hpc e List.mem_cons_self
    have hbc0 : (bc.getD e.pc.toNat 0).toNat + 1 < 2 ^ 32 := by
      have := hb e.pc.toNat
      simp only [esBc, List.countP_cons, decide_eq_true_eq, ↓reduceIte] at this
      omega
    have hrec : record (e :: es) ⟨rows, bc, mc⟩ = record es (Rec.step ⟨rows, bc, mc⟩ e) := rfl
    have hstep : Rec.step ⟨rows, bc, mc⟩ e = ⟨(Rec.step ⟨rows, bc, mc⟩ e).rows,
        bc.modify e.pc.toNat (· + 1), (readCounts e.cells mc).2⟩ := rfl
    have ih := record_bc es (Rec.step ⟨rows, bc, mc⟩ e).rows (bc.modify e.pc.toNat (· + 1))
      (readCounts e.cells mc).2
      (fun e' h ↦ by rw [Array.size_modify]; exact hpc e' (List.mem_cons_of_mem _ h))
      (fun i ↦ by
        have := hb i
        rw [getD_modify_bc bc hpc0 hbc0 i, cntBump_add]
        simpa only [esBc, List.countP_cons, decide_eq_true_eq, Nat.add_assoc] using this)
    rw [hrec, hstep]
    refine ⟨by rw [ih.1, Array.size_modify], fun i ↦ ?_⟩
    rw [ih.2 i, getD_modify_bc bc hpc0 hbc0 i, cntBump_add]
    simp only [esBc, List.countP_cons, decide_eq_true_eq]

/-- **`Trace.record` from empty rows and zero counters** of sizes `2^logSize` (the pcs) and `2^κ`
(the cells), over `Nat`: where the steps' pcs and cells fit and no count reaches `2^32`, its rows
are the steps' `countRows` from zero counts pushed on empty rows, and each pc's bytecode count is
the steps at it. -/
theorem record_zero (es : List Emit) (logSize κ : Nat)
    (hpc : ∀ e ∈ es, e.pc.toNat < 2 ^ logSize) (hcell : ∀ e ∈ es, ∀ c ∈ e.cells, c < 2 ^ κ)
    (hm : ∀ c, esCnt es c < 2 ^ 32) (hb : ∀ i, esBc es i < 2 ^ 32) :
    (record es ⟨RowSet.new, Array.replicate (2 ^ logSize) 0, Array.replicate (2 ^ κ) 0⟩).rows =
        (countRows es (fun _ ↦ 0) (fun _ ↦ 0)).foldl pushRow RowSet.new ∧
      (record es ⟨RowSet.new, Array.replicate (2 ^ logSize) 0,
        Array.replicate (2 ^ κ) 0⟩).bytecodeCount.size = 2 ^ logSize ∧
      ∀ i, ((record es ⟨RowSet.new, Array.replicate (2 ^ logSize) 0,
        Array.replicate (2 ^ κ) 0⟩).bytecodeCount.getD i 0).toNat = esBc es i := by
  have hz : ∀ n i, ((Array.replicate n (0 : UInt32)).getD i 0).toNat = 0 := fun n i ↦ by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have hr := record_eq_countRows es RowSet.new (Array.replicate (2 ^ logSize) 0)
    (Array.replicate (2 ^ κ) 0) (fun e h ↦ by simpa using hpc e h)
    (fun e h c hc ↦ by simpa using hcell e h c hc) (fun c ↦ by rw [hz]; simpa using hm c)
    (fun i ↦ by rw [hz]; simpa using hb i)
  have hbc := record_bc es RowSet.new (Array.replicate (2 ^ logSize) 0)
    (Array.replicate (2 ^ κ) 0) (fun e h ↦ by simpa using hpc e h)
    (fun i ↦ by rw [hz]; simpa using hb i)
  refine ⟨?_, by simpa using hbc.1, fun i ↦ by rw [hbc.2 i, hz, Nat.zero_add]⟩
  rw [hr]
  congr 1
  congr 1 <;> funext x <;> exact hz _ x

end

end ProverAsm.Model.Trace
