import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Inputs
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Places
import ProverAsm.Heavy

/-!
# The arguments of the table sumcheck's call

`callArgs`: the six tables with their columns and forms, and where they are in memory. `BusValues`: the facts on values of an honest run that the call needs. `callArgs_inputs`: the tables are the
specification's. `input_at`: an input is in the array. `regions_tags`: the call's regions are those of the tags.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Stages
open ProverAsm.Model.Bus.Balance (BusForm tableSpans)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

set_option maxRecDepth 2000

/-- The first column of table `t`. -/
abbrev staOf (t : Nat) : Nat := globalColumnBases.getD t 0

/-- The table `t`: its height, its columns, and the sum of its three forms. -/
def callTable (a : BalanceArgs) (s : BusState) (xi : E) (t : Nat) : TableInputData where
  tau := a.L.tableLogHeights.getD t 0
  cols := (a.cols.drop (staOf t)).take (widthOf t)
  coeffs := (inputForm a s xi t).coeffs.toList
  prods := (inputForm a s xi t).prods
  constant := (inputForm a s xi t).constant

/-- Where the table `t` is: the form's buffers, and a part of the columns' slices. -/
def callBufs (a : BalanceArgs) (b : LiveBlocks) (g : Nat → Bufs3) (t : Nat) : TableInputBufs where
  coeffs := (g t).cp
  prods := (g t).pp
  slice := b.slices + BitVec.ofNat 64 (16 * staOf t)
  cols := (a.colBufs.drop (staOf t)).take (widthOf t)

/-- **The arguments of the call.** -/
def callArgs (a : BalanceArgs) (s : BusState) (xi : E) (b : LiveBlocks) (g : Nat → Bufs3) (ps : PsArgs) : TableArgs where
  ts := (List.range 6).map (callTable a s xi)
  bufs := (List.range 6).map (callBufs a b g)
  zeta := s.point
  ps := ps

/-- **The values of an honest run** at the call. -/
structure BusValues (W : Witness) (a : BalanceArgs) (s : BusState) : Prop where
  honest : ∃ (prog : LeanIsaProgram) (input : PublicInput) (e : LeanVM.Semantics.Execution prog), witness? prog input e = some W
  layout : a.L = W.layout
  cols : a.colsA = W.cols
  count : a.cols.length = W.layout.placements.length
  point : s.point.length = ProverAsm.Model.Bus.Stages.busDepth a.L
  bounded : LayoutBounded a.L

theorem getD_range {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i default = f i := by simp [List.getD_eq_getElem?_getD, hi]

/-- A part of a list. -/
theorem part_get {α : Type} {l : List α} {s w i : Nat} (hi : i < w) (d : α) : ((l.drop s).take w).getD i d = l.getD (s + i) d := by
  simp [List.getD_eq_getElem?_getD, hi, List.getElem?_drop]

theorem part_length {α : Type} {l : List α} {s w : Nat} (h : s + w ≤ l.length) : ((l.drop s).take w).length = w := by
  rw [List.length_take, List.length_drop]
  omega

theorem foldl_max_le {B : Nat} : ∀ (l : List Nat) (x : Nat), x ≤ B → (∀ y ∈ l, y ≤ B) → l.foldl max x ≤ B
  | [], _, hx, _ => hx
  | y :: l, x, hx, h => foldl_max_le l (max x y) (Nat.max_le.mpr ⟨hx, h y List.mem_cons_self⟩) fun z hz ↦ h z (List.mem_cons_of_mem _ hz)

section
variable {W : Witness} {a : BalanceArgs} {s : BusState} (V : BusValues W a s) (xi : E)
include V

theorem BusValues.blocks : busBlocks a.L.tableLogHeights W.rows = (a.L.push, a.L.pull, a.L.count) ∧ a.L.tableLogHeights.length = 6 ∧ W.rows.length = 6 ∧ a.cols.length = 210 := by
  obtain ⟨_, _, _, hW⟩ := V.honest
  obtain ⟨h1, h2, h3, h4⟩ := honest_layout hW
  rw [V.layout]
  exact ⟨h3, h1, h2, V.count.trans h4⟩

/-- A table's columns are some of the 210. -/
theorem BusValues.span {t : Nat} (ht : t < 6) : 0 < widthOf t ∧ staOf t + widthOf t ≤ a.cols.length := by
  have h := widths.1 t ht
  rw [V.blocks.2.2.2]
  exact ⟨h.1, h.2.1⟩

/-- **A table's form**: a coefficient for each column, products of its columns, one at least and few. -/
theorem BusValues.form {t : Nat} (ht : t < 6) : (inputForm a s xi t).coeffs.size = widthOf t ∧ (∀ p ∈ (inputForm a s xi t).prods, p.1 < widthOf t ∧ p.2.1 < widthOf t) ∧ 0 < (inputForm a s xi t).prods.length ∧
    (inputForm a s xi t).prods.length ≤ 3 * 2 ^ 20 := by
  obtain ⟨h1, h2, h3, -⟩ := V.blocks
  obtain ⟨⟨k1, k2⟩, k3⟩ := sumUp_width xi ⟨_, _, h1⟩ V.point ht 2 le_rfl
  exact ⟨k1, k2, input_prods_pos xi h2 h3 h1 ht, k3⟩

/-- **A table's height** is at most the point's length, and small. -/
theorem BusValues.height {t : Nat} (ht : t < 6) : a.L.tableLogHeights.getD t 0 ≤ s.point.length ∧ a.L.tableLogHeights.getD t 0 ≤ 37 := by
  obtain ⟨h1, h2, h3, -⟩ := V.blocks
  have := (heights_le h2 h3 h1 ht).1
  rw [V.point]
  exact ⟨this, this.trans (depth_le V.bounded)⟩

/-- A column of table `t` has a word for each of its rows. -/
theorem BusValues.column {t i : Nat} (ht : t < 6) (hi : i < widthOf t) : (a.cols.getD (staOf t + i) []).length = 2 ^ a.L.tableLogHeights.getD t 0 := by
  obtain ⟨_, _, _, hW⟩ := V.honest
  rw [col_length V.cols, V.layout]
  exact (honest_cols hW t ht).2 i hi

theorem callArgs_inputs (b : LiveBlocks) (g : Nat → Bufs3) (ps : PsArgs) : (callArgs a s xi b g ps).ts.map ProverAsm.Contract.Bus.toInput = busInputs a s xi := by
  rw [busInputs_eq xi ⟨_, _, V.blocks.1⟩ V.point]
  show ((List.range 6).map _).map _ = _
  rw [List.map_map]
  refine List.map_congr_left fun t _ ↦ ?_
  show (⟨_, ((a.cols.drop (staOf t)).take (widthOf t)).map List.toArray, _⟩ : ProverAsm.Model.Table.TableInput) = _
  unfold BalanceArgs.colsA
  rw [List.map_take, List.map_drop]
  rfl

/-- **What the callee asks of the tables' sizes.** -/
theorem callArgs_sizes (b : LiveBlocks) (g : Nat → Bufs3) (ps : PsArgs) :
    (∀ t ∈ (callArgs a s xi b g ps).ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) ∧
      (∀ t ∈ (callArgs a s xi b g ps).ts, t.cols ≠ [] ∧ t.cols.length < 2 ^ 52) ∧ (callArgs a s xi b g ps).n ≤ s.point.length ∧ (∀ t ∈ (callArgs a s xi b g ps).ts, t.prods.length < 2 ^ 32) ∧
      ∀ t ∈ (callArgs a s xi b g ps).ts, t.cols.length * 2 ^ t.tau < 2 ^ 56 := by
  have key : ∀ {P : TableInputData → Prop}, (∀ t < 6, P (callTable a s xi t)) → ∀ t ∈ (callArgs a s xi b g ps).ts, P t := fun h t ht ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact h i (List.mem_range.mp hi)
  have len : ∀ t < 6, (callTable a s xi t).cols.length = widthOf t := fun t ht ↦ part_length (V.span ht).2
  have clen : ∀ t < 6, (callTable a s xi t).coeffs.length = widthOf t := fun t ht ↦ (Array.length_toList).trans (V.form xi ht).1
  refine ⟨key fun t ht ↦ ⟨(V.height ht).2.trans (by decide), (clen t ht).trans (len t ht).symm, fun c hc ↦ ?_, fun p hp ↦ ?_⟩, key fun t ht ↦ ⟨fun h ↦ ?_, ?_⟩, foldl_max_le _ _ (Nat.zero_le _) fun y hy ↦ ?_, key fun t ht ↦ ?_, key fun t ht ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < widthOf t := len t ht ▸ hi
    have e : (callTable a s xi t).cols.getD i [] = _ := part_get (l := a.cols) (s := staOf t) hi' []
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at e
    rw [e]
    exact V.column ht hi'
  · rw [clen t ht]
    exact (V.form xi ht).2.1 p hp
  · have := len t ht
    rw [h] at this
    exact absurd this.symm (Nat.pos_iff_ne_zero.mp (V.span ht).1)
  · have := (V.span ht).2
    rw [len t ht]
    have := V.blocks.2.2.2
    omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact key (P := fun t ↦ t.tau ≤ s.point.length) (fun t ht ↦ (V.height ht).1) t ht
  · have := (V.form xi ht).2.2.2
    show (inputForm a s xi t).prods.length < _
    omega
  · rw [len t ht]
    have h1 := (V.span ht).2
    have h2 := V.blocks.2.2.2
    have h3 : 2 ^ (callTable a s xi t).tau ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (V.height ht).2
    calc widthOf t * 2 ^ (callTable a s xi t).tau ≤ 210 * 2 ^ 37 := Nat.mul_le_mul (by omega) h3
      _ < 2 ^ 56 := by decide

end

/-! ## The array -/

/-- A part of the columns' slices. -/
theorem colsAt_part {d : DataMem} {p : BitVec 64} {cs : List (BitVec 64)} {cols : List (List K)} (h : ColsAt d p cs cols) (hp : p.toNat + 16 * cols.length < 2 ^ 64) {k w : Nat} (hk : k + w ≤ cols.length) :
    ColsAt d (p + BitVec.ofNat 64 (16 * k)) ((cs.drop k).take w) ((cols.drop k).take w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have l1 : ((cols.drop k).take w).length = w := part_length hk
  refine ⟨?_, by rw [l1]; exact part_length (by omega), fun i hi ↦ ?_⟩
  · rw [l1]
    unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hi' : i < w := l1 ▸ hi
    have e := part_get (l := cols) (s := k) hi' []
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + i < cols.length by omega), Option.getD_some] at e
    have := h3 (k + i) (by omega)
    rw [part_get hi', e]
    have o : ∀ o, off (p + BitVec.ofNat 64 (16 * k)) (16 * i + o) = off p (16 * (k + i) + o) := fun o ↦ by
      show p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (16 * i + o) = p + BitVec.ofNat 64 (16 * (k + i) + o)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + (16 * i + o) = 16 * (k + i) + o by omega]
    have o0 := o 0
    rw [Nat.add_zero, Nat.add_zero] at o0
    rw [o0, o 8]
    exact this

/-- **The input `t` is in the array.** -/
theorem input_at [Kraken.Labels] {W : Witness} {a : BalanceArgs} {s : BusState} (V : BusValues W a s) (xi : E) {P : Nat → BitVec 64} {b : LiveBlocks} {pow arr : BitVec 64} {g : Nat → Bufs3} {d : DataMem} {t : Nat} (ht : t < 6)
    (D : Done (busLoop a s xi P b pow) arr g 6 d) (hs : ColsAt d b.slices a.colBufs a.cols) (h8 : b.slices.toNat % 8 = 0) (h0 : b.slices ≠ 0) (hw : b.slices.toNat + 16 * a.cols.length < 2 ^ 64) (ha : arr.toNat + 576 ≤ 2 ^ 64) :
    TableInputAt d (off arr (tableInputBytes * t)) (callBufs a b g t) (callTable a s xi t) := by
  obtain ⟨X, F⟩ := D t ht
  rw [busLoop_sum] at X F
  obtain ⟨k1, -, -, k3⟩ := V.form xi ht
  obtain ⟨n1, n2⟩ := V.span ht
  have n3 := V.blocks.2.2.2
  have U : ∀ {o v : Nat} {w : BitVec 64}, WordAt d (arr + BitVec.ofNat 64 (96 * t + o)) 8 w.toNat → w.toNat = v → UsizeAt d (off (off arr (tableInputBytes * t)) o) v := fun {o v w} h e ↦ by
    subst e
    have := ProverAsm.Bus.X64.usizeAt_of_wordAt h w.isLt
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have N : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have u0 := U (o := 0) (X.words 0 (by omega)) (N (show widthOf t < 2 ^ 64 by omega))
  have u1 := U (o := 8) (X.words 1 (by omega)) rfl
  have u2 := U (o := 16) (X.words 2 (by omega)) (N (show widthOf t < 2 ^ 64 by omega))
  have hcap := F.cap
  have u3 := U (o := 24) (X.words 3 (by omega)) (N (show (g t).cap < 2 ^ 64 by omega))
  have u4 := U (o := 32) (X.words 4 (by omega)) rfl
  have u5 := U (o := 40) (X.words 5 (by omega)) (N (show (inputForm a s xi t).prods.length < 2 ^ 64 by omega))
  have oo : ∀ x y, off (off (off arr (tableInputBytes * t)) x) y = off (off arr (tableInputBytes * t)) (x + y) := fun x y ↦ off_add _ _ _
  have cl : (callTable a s xi t).coeffs.length = widthOf t := (Array.length_toList).trans k1
  have ll : (callTable a s xi t).cols.length = widthOf t := part_length n2
  have sl : (callBufs a b g t).slice.toNat = b.slices.toNat + 16 * staOf t := by
    show (b.slices + BitVec.ofNat 64 (16 * staOf t)).toNat = _
    rw [BitVec.toNat_add, N (by omega), Nat.mod_eq_of_lt (by omega)]
  have sp : 0 < b.slices.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
  refine ⟨⟨⟨widthOf t, ?_, u1, cl ▸ u2, cl.le, by omega, F.cptr⟩, F.coeffs⟩, ⟨⟨(g t).cap, u3, ?_, ?_, F.fits, by omega, F.pptr⟩, F.prods⟩, ?_, ⟨U X.slice rfl, ?_, fun h ↦ ?_, by rw [sl]; omega, colsAt_part hs hw n2⟩, ?_⟩
  · rw [show off (off arr (tableInputBytes * t)) 0 = off arr (tableInputBytes * t) from BitVec.add_zero _] at u0
    exact u0
  · rw [oo]; exact u4
  · rw [oo]; exact u5
  · refine const_bytes ?_ fun j hj ↦ ?_
    · show (off (off arr (tableInputBytes * t)) 48).toNat + 24 ≤ _
      have : off (off arr (tableInputBytes * t)) 48 = arr + BitVec.ofNat 64 (96 * t + 48) := off_add _ _ _
      rw [this, BitVec.toNat_add, N (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have h := X.words (6 + j) (by omega)
      have e : off (off arr (tableInputBytes * t)) 48 + BitVec.ofNat 64 (8 * j) = arr + BitVec.ofNat 64 (96 * t + 8 * (6 + j)) := by
        rw [off_add, show (48 + 8 * j) = 8 * (6 + j) by omega]
        exact off_add _ _ _
      rw [e]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      · exact h
      · exact h
      · exact h
  · rw [ll]
    exact U X.wid (N (show widthOf t < 2 ^ 64 by omega))
  · have h : (callBufs a b g t).slice.toNat = 0 := by rw [h]; rfl
    omega
  · have := (V.height ht).2
    exact U X.tau (N (show a.L.tableLogHeights.getD t 0 < 2 ^ 64 by omega))

/-! ## The regions -/

/-- **The call's regions are those of the tags**, at places whose regions are right. -/
theorem regions_tags [Kraken.Labels] {W : Witness} {a : BalanceArgs} {s : BusState} (V : BusValues W a s) (xi : E) {b : LiveBlocks} {g : Nat → Bufs3} {ps : PsArgs} {m : MachineData} (hl : a.colBufs.length = a.cols.length) {R : Tag → BitVec 64 × Nat}
    (h1 : R .res = (reg m .rdi, 24)) (h2 : R .ps = (reg m .r8, TranscriptTier.psSize)) (h3 : ∀ c, R (.heap c) = c) (h4 : R .arr = (reg m .rsi, 6 * tableInputBytes)) (h5 : R .point = (reg m .rdx, 24 * s.point.length))
    (h6 : ∀ t < 6, R (.coeffs t) = ((g t).cp, 24 * widthOf t) ∧ R (.prods t) = ((g t).pp, 40 * (inputForm a s xi t).prods.length) ∧ R (.slice t) = (b.slices + BitVec.ofNat 64 (16 * staOf t), 16 * widthOf t))
    (h7 : ∀ t < 6, ∀ i < widthOf t, R (.col (staOf t + i)) = (a.colBufs.getD (staOf t + i) 0, 8 * (a.cols.getD (staOf t + i) []).length)) : (callArgs a s xi b g ps).regions m = (tags ps.heap.blocks staOf widthOf).map R := by
  unfold TableArgs.regions TableArgs.written PsArgs.regions tags
  rw [List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_map, h1, h2]
  refine congr (congrArg _ (congr (congrArg _ (congrArg _ (congrArg _ ?_))) ?_)) ?_
  · exact ((List.map_congr_left fun c _ ↦ h3 c).trans (List.map_id _)).symm
  · show _ = [R .arr, R .point]
    rw [h4, h5]
    rfl
  · show ((((List.range 6).map (callBufs a b g)).zip ((List.range 6).map (callTable a s xi))).flatMap _) = _
    rw [List.zip_map', List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun t ht ↦ ?_
    have ht := List.mem_range.mp ht
    obtain ⟨k1, k2, k3⟩ := h6 t ht
    obtain ⟨f1, -, f2, -⟩ := V.form xi ht
    have n2 := (V.span ht).2
    have cl : (callTable a s xi t).coeffs.length = widthOf t := (Array.length_toList).trans f1
    have ll : (callTable a s xi t).cols.length = widthOf t := part_length n2
    have bl : (callBufs a b g t).cols.length = widthOf t := part_length (by rw [hl]; exact n2)
    have pf : [((callBufs a b g t).prods, 40 * (callTable a s xi t).prods.length)].filter (fun r : BitVec 64 × Nat ↦ 0 < r.2) = [((callBufs a b g t).prods, 40 * (callTable a s xi t).prods.length)] :=
      List.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        have f2 : 0 < (callTable a s xi t).prods.length := f2
        simpa using f2
    unfold TableInputBufs.regions
    rw [pf, cl, ll, List.map_cons, List.map_cons, List.map_cons, k1, k2, k3, List.map_map]
    refine congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _) ?_))
    refine List.ext_getElem (by simp [ll, bl]) fun i hi _ ↦ ?_
    have hi : i < widthOf t := by simpa [ll, bl] using hi
    have e1 := part_get (l := a.colBufs) (s := staOf t) hi 0
    have e2 := part_get (l := a.cols) (s := staOf t) hi []
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact bl.symm ▸ hi), Option.getD_some] at e1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by exact ll.symm ▸ hi), Option.getD_some] at e2
    rw [List.getElem_map, List.getElem_zip, List.getElem_map, List.getElem_range]
    show (_, _) = R (.col (staOf t + i))
    rw [h7 t ht i hi, ← e1, ← e2]
    rfl

#guard_axioms callArgs_inputs
#guard_axioms callArgs_sizes
#guard_axioms input_at
#guard_axioms regions_tags

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
