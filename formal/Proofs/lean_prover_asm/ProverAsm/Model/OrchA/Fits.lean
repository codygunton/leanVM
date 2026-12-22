module

public import ProverAsm.Model.OrchA.Stages
public import ProverAsm.Model.Witness.Tables.Equiv
public import Common.Log2Ceil
import ProverAsm.Heavy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
public meta import Spec.Verifier.Layout

/-!
# The stack fits

`stackLog_le_of_witness`: a witness's stack has at most `2^maxLogStack` words. The stack holds
the placed columns' blocks (`placementsOf`), whose words add up to the run's committed size
(`placed_sum`, `committedSizeOf`), which `witness?` bounds by `maxCommitted = 2^30`.
`layoutFits_of`: so the end theorem's `LayoutFits` holds of `layout_of`'s layout, the
orchestration's `layout_of` being lane A's model.
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction ProverAsm.Model.Orch ProverAsm.Model.End

@[expose] public section

/-! ## The tables' rows are the opcodes' counts -/

/-- **Each table has a row per step of its opcode.** -/
theorem entriesOf_size (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (logSize : Nat) (steps : Array Step) (op : Opcode) :
    ((Witness.Tables.entriesOf memIdx img logSize steps).tabs.getD (opTableIdx op) #[]).size =
      opCount steps op := by
  unfold Witness.Tables.entriesOf opCount
  rw [← Array.foldl_toList, ← Array.countP_toList]
  suffices h : ∀ (l : List Step) (acc : Witness.Tables.Entries), acc.tabs.size = 6 →
      (l.foldl (Witness.Tables.stepEntries memIdx img) acc).tabs.size = 6 ∧
      ((l.foldl (Witness.Tables.stepEntries memIdx img) acc).tabs.getD (opTableIdx op) #[]).size =
        (acc.tabs.getD (opTableIdx op) #[]).size + l.countP fun st ↦ decide (st.ins.opcode = op) by
    rw [(h _ _ (by simp)).2]
    have : opTableIdx op < 6 := by cases op <;> decide
    simp [Array.getD_eq_getD_getElem?, this]
  intro l
  induction l with
  | nil => intro acc h; exact ⟨h, by simp⟩
  | cons st l ih =>
    intro acc h
    rw [List.foldl_cons]
    obtain ⟨tabs, mem, bc⟩ := acc
    simp only at h
    have hs : (Witness.Tables.stepEntries memIdx img ⟨tabs, mem, bc⟩ st).tabs.size = 6 := by
      simp only [Witness.Tables.stepEntries, Array.size_modify]; exact h
    obtain ⟨h1, h2⟩ := ih _ hs
    refine ⟨h1, ?_⟩
    rw [h2, List.countP_cons]
    have hlt : opTableIdx op < tabs.size := by rw [h]; cases op <;> decide
    have hstep : ((Witness.Tables.stepEntries memIdx img ⟨tabs, mem, bc⟩ st).tabs.getD
        (opTableIdx op) #[]).size =
        (tabs.getD (opTableIdx op) #[]).size + if st.ins.opcode = op then 1 else 0 := by
      simp only [Witness.Tables.stepEntries,
        ProverAsm.Model.Witness.Tables.getD_modify]
      by_cases ho : st.ins.opcode = op
      · subst ho; simp [hlt]
      · have hne : opTableIdx st.ins.opcode ≠ opTableIdx op := by
          cases op <;> cases h' : st.ins.opcode <;> simp_all [opTableIdx]
        simp [hne, ho]
    rw [hstep]
    by_cases ho : st.ins.opcode = op
    · simp [ho]; omega
    · simp [ho]

/-! ## The placed words -/

/-- The columns the stack places a block for: neither on a slot of `q_keccak` nor virtual. -/
def blockCols : List Nat :=
  (List.range 210).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns

theorem blockCols_eq : blockCols =
    List.range 73 ++ [87, 88, 89, 90] ++ List.range' 179 31 := by
  heavy_decide

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by heavy_decide

theorem tables_widths_opcodes :
    tables.map (fun t ↦ (t.width, t.opcode)) =
      [(15, 0), (15, 1), (8, 2), (15, 3), (14, 4), (137, 5)] := by heavy_decide

/-- The columns' log-sizes, column by column. -/
theorem columnKappas_eq' (m lb : Nat) (hs : List Nat) :
    columnKappas m lb hs =
      [m, m, m, m, lb, hs.getD opKeccak 0 + qkeccakSlotBits] ++
        (List.replicate 15 (hs.getD 0 0) ++ (List.replicate 15 (hs.getD 1 0) ++
          (List.replicate 8 (hs.getD 2 0) ++ (List.replicate 15 (hs.getD 3 0) ++
          (List.replicate 14 (hs.getD 4 0) ++ List.replicate 137 (hs.getD 5 0)))))) := by
  have : tables.flatMap (fun t ↦ List.replicate t.width (hs.getD t.opcode 0)) =
      (tables.map fun t ↦ (t.width, t.opcode)).flatMap
        fun p ↦ List.replicate p.1 (hs.getD p.2 0) := by
    rw [List.flatMap_map]
  unfold columnKappas
  rw [this, tables_widths_opcodes]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The placed columns' log-sizes. -/
theorem blockKappas (m lb : Nat) (hs : List Nat) :
    blockCols.map (fun c ↦ (columnKappas m lb hs).getD c 0) =
      [m, m, m, m, lb, hs.getD 5 0 + 6] ++ List.replicate 15 (hs.getD 0 0) ++
        List.replicate 15 (hs.getD 1 0) ++ List.replicate 8 (hs.getD 2 0) ++
        List.replicate 15 (hs.getD 3 0) ++ List.replicate 14 (hs.getD 4 0) ++
        List.replicate 35 (hs.getD 5 0) := by
  rw [blockCols_eq, columnKappas_eq', qkeccakSlotBits_eq]
  rfl

/-- **The placed words**: the memory's four columns, the bytecode's counters, `q_keccak` and each
table's committed columns, `KECCAK`'s on no slot. -/
theorem placed_sum (m lb : Nat) (hs : List Nat) :
    (blockCols.map fun c ↦ 2 ^ (columnKappas m lb hs).getD c 0).sum =
      4 * 2 ^ m + 2 ^ lb + 15 * 2 ^ hs.getD 0 0 + 15 * 2 ^ hs.getD 1 0 + 8 * 2 ^ hs.getD 2 0 +
        15 * 2 ^ hs.getD 3 0 + 14 * 2 ^ hs.getD 4 0 + 35 * 2 ^ hs.getD 5 0 +
        2 ^ 6 * 2 ^ hs.getD 5 0 := by
  rw [show (blockCols.map fun c ↦ 2 ^ (columnKappas m lb hs).getD c 0) =
      (blockCols.map fun c ↦ (columnKappas m lb hs).getD c 0).map (2 ^ ·) by
    rw [List.map_map]; rfl, blockKappas]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.sum_append,
    List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul, Nat.pow_add]
  ring

/-! ## The stack's log-size -/

/-- `stackOffsets`' log-size is that of the blocks' words. -/
theorem stackOffsets_snd (sizes : List Nat) :
    (stackOffsets sizes).2 = log2Ceil (sizes.map (2 ^ ·)).sum := by
  unfold stackOffsets
  dsimp only
  generalize hord : List.mergeSort (List.range sizes.length) _ = order
  have hperm : order.Perm (List.range sizes.length) := by rw [← hord]; exact List.mergeSort_perm _ _
  have hfold : ∀ (l : List Nat) (acc : List Nat × Nat),
      (l.foldl (fun (acc : List Nat × Nat) i ↦
        (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).2 =
        acc.2 + (l.map fun i ↦ 2 ^ sizes.getD i 0).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons]
      omega
  rw [hfold, Nat.zero_add, (hperm.map _).sum_eq]
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using h1 : i < sizes.length), Option.getD_some]

/-- `log2Ceil` is at most `k` on at most `2^k`. -/
theorem log2Ceil_le {n k : Nat} (h : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  rw [log2Ceil_eq_clog]
  exact (Nat.clog_le_iff_le_pow (by decide)).2 h

/-- `placementsOf`'s columns with a block of their own are `blockCols`. -/
theorem placementsOf_stackLog (m lb : Nat) (hs : List Nat) :
    (placementsOf (columnKappas m lb hs)).2.1 = max Whir.minLogStack
      (log2Ceil (blockCols.map fun c ↦ 2 ^ (columnKappas m lb hs).getD c 0).sum) := by
  unfold placementsOf
  dsimp only
  rw [stackOffsets_snd, columnKappas_length, List.map_map]
  rfl

/-- The tables' log-heights, one a table. -/
theorem heights_getD (rows : List Nat) (h6 : rows.length = 6) {i : Nat} (hi : i < 6) :
    (List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) rows tableLogFloors).getD i 0 =
      max (log2Ceil (rows.getD i 0)) (tableLogFloors.getD i 0) := by
  match rows, h6 with
  | [_, _, _, _, _, _], _ => interval_cases i <;> rfl

/-- **A witness's stack has at most `2^maxLogStack` words**: its placed words are the run's
committed size, at most `maxCommitted = 2^30`. -/
theorem stackLog_le_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : W.layout.stackLog ≤ Whir.maxLogStack := by
  unfold witness? at hW
  split at hW
  · dsimp only at hW
    split at hW
    · rename_i steps _
      split at hW
      · rename_i hcap
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hW
        show L.stackLog ≤ _
        obtain ⟨hlen, -, hH, -, hP⟩ := Layout.buildLayout_some hL
        have hst : L.stackLog =
            (placementsOf (columnKappas t.logMemorySize L.logBytecode L.tableLogHeights)).2.1 := by
          rw [hP]
        rw [hst, placementsOf_stackLog, placed_sum, (Bus.Balance.buildLayout_bytecodeWords hL).2]
        refine max_le (by decide) (log2Ceil_le ?_)
        -- the tables' rows are the opcodes' counts
        have hrow : ∀ i, (((rowsOf (powIndex t.logMemorySize) t.memory prog.logSize
            steps).tabs.toList.map (·.size)).getD i 0) =
            ((Witness.Tables.entriesOf (powIndex t.logMemorySize) t.memory prog.logSize
              steps).tabs.getD i #[]).size := by
          intro i
          rw [Witness.Tables.rowsOf_tabs]
          simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_map,
            Array.toList_map, Array.getElem?_toList]
          cases (Witness.Tables.entriesOf (powIndex t.logMemorySize) t.memory prog.logSize
            steps).tabs[i]? <;> simp
        have h6 : ((rowsOf (powIndex t.logMemorySize) t.memory prog.logSize
            steps).tabs.toList.map (·.size)).length = 6 := hlen
        have hc := fun op ↦ entriesOf_size (powIndex t.logMemorySize) t.memory prog.logSize steps op
        have c0 := hc .xor
        have c1 := hc .mulNative
        have c2 := hc .setConstant
        have c3 := hc .deref
        have c4 := hc .jump
        have c5 := hc .keccak
        simp only [opTableIdx] at c0 c1 c2 c3 c4 c5
        rw [hH, heights_getD _ h6 (by decide), heights_getD _ h6 (by decide),
          heights_getD _ h6 (by decide), heights_getD _ h6 (by decide),
          heights_getD _ h6 (by decide), heights_getD _ h6 (by decide),
          hrow, hrow, hrow, hrow, hrow, hrow, c0, c1, c2, c3, c4, c5]
        unfold committedSizeOf maxCommitted at hcap
        simp only [tableLogFloors, keccakMinStepsLog, List.getD_cons_zero, List.getD_cons_succ,
          Nat.max_zero] at hcap ⊢
        have : Whir.maxLogStack = 30 := rfl
        rw [this]
        omega
      · cases hW
    · cases hW
  · cases hW

variable {T : Types}

/-- **The stack fits** (`LayoutFits`): `layout_of`'s stack, on the run's sizes, is the witness's,
of at most `2^maxLogStack` words, the orchestration's `layout_of` being lane A's model and the
executor's sizes the specification's. -/
theorem layoutFits_of (C : Callees T) {blk : Layout.Block → T.Block}
    (hlayout : C.layoutOf = layoutOfA blk) {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) {program : T.Program} {exec : Orch.Execution T}
    (hlb : C.logBytecode program = prog.logSize) (hlm : C.logMemLen exec.mem = t.logMemorySize)
    (hrows : C.rowCounts exec.trace = W.rows) : LayoutFits C program exec := by
  have hL := buildLayout_of_witness hW
  unfold LayoutFits layoutOfRun
  rw [hlayout, hlb, hlm, hrows, ← (Bus.Balance.witness_layout hW).2,
    (layoutOfA_spec blk hL).2.2.2]
  exact stackLog_le_of_witness hW

end

end ProverAsm.Model.OrchA
