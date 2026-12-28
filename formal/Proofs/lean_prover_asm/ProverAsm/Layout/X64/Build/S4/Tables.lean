module

public import ProverAsm.Layout.X64.Build.S4.Cuts
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Contract.Layout.TableFill
public import ProverAsm.Model.Witness.Tables.FillWins
public import ProverAsm.Model.Witness.Columns.SplitFits
public import ProverAsm.Model.Witness.Columns.Stages

/-!
# The tables' fills (S4): the model

- `kindOf`, `tableKinds_at`: table `t`'s kind and vtable.
- `fillsTo`: the model's buffers after the fills of tables `0` to `t - 1`. `bufsAt_fillTable`: table `t`'s fill in
memory.
- `cols_of_post`: the columns that `Table::fill` leaves are `build`'s.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Witness.Columns
open ProverAsm.Model.Witness.Tables (TableKind)
open ProverAsm.Layout.X64.Build.Back (bufsAt_iff SameLen)

set_option Elab.async false

@[expose] public section

/-- Table `t`'s kind, `tables()`' `t`th. -/
def kindOf (t : Nat) : TableKind := ProverAsm.Model.Witness.Tables.tables.getD t .set

/-- **Table `t < 6`'s vtable and kind** are a pair of `tableKinds`, its methods the vtable's. -/
theorem tableKinds_at {t : Nat} (ht : t < 6) :
    ∃ v, (v, kindOf t) ∈ tableKinds ∧ ∀ f : TableVtable → Label, methodOf t f = f v := by
  unfold methodOf kindOf
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables], fun _ => rfl⟩

/-- Table `t < 6`'s padding row is nonempty. -/
theorem padding_pos {t : Nat} (ht : t < 6) : 0 < (kindOf t).padding.size := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindOf, ProverAsm.Model.Witness.Tables.tables, ProverAsm.Model.Witness.Tables.TableKind.padding,
      ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns, ProverAsm.Model.Witness.Tables.keccakN]

/-- Table `t < 6`'s padding row's bytes are none of S2's blocks' sizes. -/
theorem padding_sz {t : Nat} (ht : t < 6) :
    8 * (kindOf t).padding.size ≠ 864 ∧ 8 * (kindOf t).padding.size ≠ 648 ∧
      8 * (kindOf t).padding.size ≠ 16 * nCols := by
  have : 16 * nCols = 3360 := rfl
  rw [this]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindOf, ProverAsm.Model.Witness.Tables.tables, ProverAsm.Model.Witness.Tables.TableKind.padding,
      ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns, ProverAsm.Model.Witness.Tables.keccakN]
  decide

theorem nc_width {t : Nat} (ht : t < 6) : (kindOf t).nCommittedColumns = tableWidths.getD t 0 := by
  rw [ProverAsm.Model.Witness.Columns.tableWidths_eq]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem kindOf_get {t : Nat} (ht : t < 6) : ProverAsm.Model.Witness.Tables.tables[t]? = some (kindOf t) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The fills in the model -/

/-- The model's buffers after the fills of tables `0` to `t - 1`. -/
def fillsTo (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) : Bufs :=
  Nat.fold t (fun t' _ b ↦ fillTable wins fill t' b) b

theorem fillsTo_succ (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    fillsTo b wins fill (t + 1) = fillTable wins fill t (fillsTo b wins fill t) :=
  Nat.fold_succ _ _ _

theorem fillsTo_six (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) :
    fillsTo b wins fill 6 = fillTables b wins fill := rfl

/-- Slot `j` of `buf` lies in window `w`, within the buffer of `b`. -/
def Covers (b : Bufs) (w : Win) (buf : Buf) (j : Nat) : Prop :=
  buf = w.buf ∧ w.off ≤ j ∧ j < w.off + w.len ∧ j < b.len buf

/-- **Table `t`'s fill, slot by slot**: a slot written after `fill_table(t)` holds what `Q` says, if `Q` holds of
each slot a window of the table writes, with its column's value, and of each written slot no window of the table
covers, with its value before. -/
theorem fillTable_get (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat)
    (Q : Buf → Nat → K → Prop)
    (hnew : ∀ i < tableWidths.getD t 0, ∀ jj < (tableWin wins t i).len,
      (tableWin wins t i).off + jj < b.len (tableWin wins t i).buf →
      Q (tableWin wins t i).buf ((tableWin wins t i).off + jj) ((fill t i).getD jj 0))
    (hold : ∀ buf j v, b.get buf j = some v → (∀ i < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i) buf j) →
      Q buf j v) :
    ∀ buf j v, (fillTable wins fill t b).get buf j = some v → Q buf j v := by
  classical
  have key := fold_inv (fun i (b' : Bufs) ↦ (∀ bf, b'.len bf = b.len bf) ∧ ∀ buf j v, b'.get buf j = some v →
      Q buf j v ∨ (∃ i', i ≤ i' ∧ i' < tableWidths.getD t 0 ∧ Covers b (tableWin wins t i') buf j) ∨
      (b.get buf j = some v ∧ ∀ i' < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i') buf j))
    (tableWidths.getD t 0) (fun i _ b' ↦ fillColumn wins fill t i b') b
    ⟨fun _ ↦ rfl, fun buf j v h ↦ by
      by_cases hc : ∃ i' < tableWidths.getD t 0, Covers b (tableWin wins t i') buf j
      · obtain ⟨i', hi', hc⟩ := hc
        exact .inr (.inl ⟨i', Nat.zero_le _, hi', hc⟩)
      · exact .inr (.inr ⟨h, fun i' hi' hc' ↦ hc ⟨i', hi', hc'⟩⟩)⟩
    fun i hi b' ⟨hl, ih⟩ ↦ ⟨fun bf ↦ (Bufs.len_writeRun _ _ _ _ bf).trans (hl bf), fun buf j v h ↦ by
      simp only [fillColumn] at h
      rw [Bufs.get_writeRun, hl] at h
      split_ifs at h with hw
      · obtain ⟨rfl, h1, h2, h3⟩ := hw
        cases h
        refine .inl ?_
        have := hnew i hi (j - (wins.getD (globalColumnBases.getD t 0 + i) Win.empty).off)
          (by simp only [tableWin]; omega) (by simp only [tableWin]; omega)
        rwa [Nat.add_sub_cancel' h1] at this
      · rcases ih buf j v h with hq | ⟨i', hi1, hi2, hc⟩ | hr
        · exact .inl hq
        · refine .inr (.inl ⟨i', ?_, hi2, hc⟩)
          rcases Nat.lt_or_ge i i' with h' | h'
          · exact h'
          · obtain rfl : i' = i := by omega
            exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩ hw
        · exact .inr (.inr hr)⟩
  intro buf j v h
  rcases key.2 buf j v h with hq | ⟨i', hi1, hi2, -⟩ | ⟨hb, hn⟩
  · exact hq
  · omega
  · exact hold buf j v hb hn

/-- **A slot no nonempty window covers** holds after the fills of tables `0` to `t - 1` what it held before. -/
theorem fillsTo_get_apart {b : Bufs} {wins : Array Win} {fill : Nat → Nat → Array K} {buf : Buf} {p : Nat}
    (hap : ∀ c (hc : c < wins.size), wins[c].len ≠ 0 → wins[c].buf = buf →
      ¬ (wins[c].off ≤ p ∧ p < wins[c].off + wins[c].len)) :
    ∀ t, (fillsTo b wins fill t).get buf p = b.get buf p := by
  intro t
  induction t with
  | zero => simp [fillsTo]
  | succ t ih =>
    rw [fillsTo_succ, ← ih]
    exact fold_inv (fun _ (b' : Bufs) ↦ b'.get buf p = (fillsTo b wins fill t).get buf p) (tableWidths.getD t 0)
      (fun i _ b' ↦ fillColumn wins fill t i b') _ rfl fun i _ b' hb' ↦ by
      simp only [fillColumn]
      rw [Bufs.get_writeRun, hb']
      split_ifs with hw
      swap
      · rfl
      exfalso
      obtain ⟨hb, h1, h2, -⟩ := hw
      by_cases hc : globalColumnBases.getD t 0 + i < wins.size
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some] at hb h1 h2
        exact hap _ hc (by omega) hb.symm ⟨h1, h2⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at h1 h2
        simp only [Win.empty] at h1 h2
        omega

/-! ## The fills in memory -/

/-- **Word `k` of the words at `a`** is a word at `8 k` on. -/
theorem KsAt.slot {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {k : Nat} (hk : k < xs.length) :
    KsAt d (off a (8 * k)) [xs[k]] := by
  have hnw : NoWrap a (8 * xs.length) := h.1
  rw [ProverAsm.Layout.FillJob.Block.ksAt_iff hnw] at h
  refine (ProverAsm.Layout.FillJob.Block.ksAt_iff ?_).2 fun j hj u hu => ?_
  · unfold NoWrap at hnw ⊢
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [List.length_singleton]
    omega
  · obtain rfl : j = 0 := by simpa using hj
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa using h k hk u hu

/-- **The words at `a`** from each word at its slot. -/
theorem ksAt_of_slots {d : DataMem} {a : BitVec 64} {xs : List K} (hnw : NoWrap a (8 * xs.length))
    (h : ∀ k (hk : k < xs.length), KsAt d (off a (8 * k)) [xs[k]]) : KsAt d a xs := by
  refine (ProverAsm.Layout.FillJob.Block.ksAt_iff hnw).2 fun k hk u hu => ?_
  have hs := (ProverAsm.Layout.FillJob.Block.ksAt_iff (h k hk).1).1 (h k hk) 0 (by simp) u hu
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hs
  simpa using hs

/-- **A window's column in memory, slot by slot**: the column `col` at the window's address, of at least its length,
holds its word `jj` at the window's slot `jj`. -/
theorem ksAt_window {d : DataMem} {ba : BufAddrs} {w : Win} {col : Array K}
    (h : KsAt d (ba.at w.buf + BitVec.ofNat 64 (8 * w.off)) col.toList) (hl : w.len ≤ col.size) {jj : Nat}
    (hj : jj < w.len) : KsAt d (off (ba.at w.buf) (8 * (w.off + jj))) [col.getD jj 0] := by
  have hs := KsAt.slot h (k := jj) (by simpa using (show jj < col.size by omega))
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at hs
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show jj < col.size by omega)] using hs

/-- **Table `t`'s fill in memory**: the buffers at `ba` hold `fillTable`'s from `d'` on if each slot a window of the
table writes holds its column's word (`hnew`) and each other written slot keeps its word (`hold`). -/
theorem bufsAt_fillTable {d d' : DataMem} {ba : BufAddrs} {b : Bufs} {wins : Array Win}
    {fill : Nat → Nat → Array K} {t : Nat} (hb : BufsAt d ba b)
    (hnew : ∀ i < tableWidths.getD t 0, ∀ jj < (tableWin wins t i).len,
      (tableWin wins t i).off + jj < b.len (tableWin wins t i).buf →
      KsAt d' (off (ba.at (tableWin wins t i).buf) (8 * ((tableWin wins t i).off + jj))) [(fill t i).getD jj 0])
    (hold : ∀ buf j v, b.get buf j = some v → (∀ i < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i) buf j) →
      KsAt d (off (ba.at buf) (8 * j)) [v] → KsAt d' (off (ba.at buf) (8 * j)) [v]) :
    BufsAt d' ba (fillTable wins fill t b) :=
  bufsAt_iff.2 (fillTable_get b wins fill t _ hnew fun buf j v h hn => hold buf j v h hn (bufsAt_iff.1 hb buf j v h))


/-! ## The columns -/

/-- **A column `Table::fill` writes** into a window of the height (`TableFillPost`'s `kind.fill (a.ctx kind) a.out`)
is `build`'s column of the table (`tableFill`), on the same arguments at the height `2^{taus[t]}`: `tableFill`'s
windows differ only where the call's are empty or, for `KECCAK`, on its input lanes, which the window `i` is not. -/
theorem fill_tableFill {a : FillArgs} {kind : ProverAsm.Model.Witness.Tables.TableKind} {taus : List Nat} {t i : Nat}
    (hk : ProverAsm.Model.Witness.Tables.tables[t]? = some kind) (hh : a.height = 2 ^ taus.getD t 0)
    (hws : a.windows.length = kind.nCommittedColumns) (hi : i < a.windows.length) (hn : a.windows[i].2 ≠ 0)
    (hkin : kind = .keccak → ¬ (keccakIn ≤ i ∧ i < keccakOut)) :
    (kind.fill (a.ctx kind) a.out).getD i #[] = ProverAsm.Contract.Layout.tableFill a.trace a.mem a.gpow a.prog a.inputs
    taus t i := by
  have hpos : 0 < a.height := by rw [hh]; exact Nat.two_pow_pos _
  unfold ProverAsm.Contract.Layout.tableFill
  rw [hk]
  simp only
  have hctx : a.ctx kind = ⟨a.trace, fun c ↦ (a.mem.cell c).word, a.gpow, a.prog, a.inputs, 2 ^ taus.getD t 0,
      kind.padding⟩ := by
    rw [← hh]
    rfl
  rw [← hctx]
  have hic : i < kind.nCommittedColumns := hws ▸ hi
  refine ProverAsm.Model.Witness.Tables.fill_getD_congr kind (a.ctx kind) (by simp [FillArgs.out, hws])
    (by simp) (fun c hc => ?_) (fun c hc => ?_) hic ?_ ?_
  · simp only [FillArgs.out, Array.getElem_map, List.getElem_toArray]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx])
  · simp only [Array.getElem_ofFn]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx, hh])
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [FillArgs.out]; exact hi)]
    simp only [Option.getD_some, FillArgs.out, Array.getElem_map, List.getElem_toArray, hn, ↓reduceIte,
      Array.isEmpty_replicate]
    exact decide_eq_false (by omega)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; exact hic)]
    simp only [Option.getD_some, Array.getElem_ofFn]
    split
    · rename_i hc
      exact absurd ⟨hc.2.1, hc.2.2⟩ (hkin hc.1)
    · simp only [Array.isEmpty_replicate]
      exact decide_eq_false (by have := Nat.two_pow_pos (taus.getD t 0); omega)

/-- **The columns `Table::fill` leaves** (`TableFillPost`'s, in its windows of the height) are `build`'s
(`tableFill`) at the height `2^{taus[t]}`, each at least its window's length. -/
theorem cols_of_post {d : DataMem} {a : FillArgs} {kind : ProverAsm.Model.Witness.Tables.TableKind} {taus : List Nat}
    {t : Nat} (hk : ProverAsm.Model.Witness.Tables.tables[t]? = some kind) (hh : a.height = 2 ^ taus.getD t 0)
    (hws : a.windows.length = kind.nCommittedColumns) (hw0 : ∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height)
    (hkin : ∀ i < a.windows.length, kind = .keccak → keccakIn ≤ i → i < keccakOut → a.windows[i]!.2 = 0)
    (hcols : ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
      KsAt d a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList)
    {i : Nat} (hi : i < a.windows.length) (hn : a.windows[i].2 ≠ 0) :
    KsAt d a.windows[i].1 (ProverAsm.Contract.Layout.tableFill a.trace a.mem a.gpow a.prog a.inputs taus t i).toList ∧
      a.windows[i].2 ≤ (ProverAsm.Contract.Layout.tableFill a.trace a.mem a.gpow a.prog a.inputs taus t i).size := by
  have hkin' : kind = .keccak → ¬ (keccakIn ≤ i ∧ i < keccakOut) := fun hkk hc => hn (by
    have := hkin i hi hkk hc.1 hc.2
    rwa [getElem!_pos a.windows i hi] at this)
  have heq := fill_tableFill hk hh hws hi hn hkin'
  have hwh : a.windows[i].2 = a.height := (hw0 _ (List.getElem_mem hi)).resolve_left hn
  refine ⟨heq ▸ hcols i hi hwh, ?_⟩
  rw [← heq, ProverAsm.Model.Witness.Tables.fill_getD_size kind (a.ctx kind) (by simp [FillArgs.out, hws])
    (fun c hc => ?_) (hws ▸ hi) ?_]
  · exact hwh.le
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [FillArgs.out]; exact hi)]
    simp only [Option.getD_some, FillArgs.out, Array.getElem_map, List.getElem_toArray, hn, ↓reduceIte,
      Array.isEmpty_replicate]
    exact decide_eq_false (by have : 0 < a.height := by rw [hh]; exact Nat.two_pow_pos _
                              omega)
  · simp only [FillArgs.out, Array.getElem_map, List.getElem_toArray]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx])

/-- The fills keep the buffers' lengths. -/
theorem fillsTo_same (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    SameLen b (fillsTo b wins fill t) :=
  (SameLen.refl b).fold fun t _ b' hb => by
    unfold fillTable
    refine hb.fold fun i _ b hb ↦ ?_
    unfold fillColumn
    exact hb.writeRun _ _ _

end

end ProverAsm.Layout.X64.Build.S4
