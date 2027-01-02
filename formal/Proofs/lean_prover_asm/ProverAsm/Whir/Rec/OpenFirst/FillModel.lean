module

public import ProverAsm.Whir.Rec.OpenFirst.State
public import ProverX64V3Clmul.Whir.Open.Nums
import ProverAsm.Whir.Rec.OpenFirst.Packet
import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Commit.X64.Keep.SegArriveRep
import ProverAsm.Commit.X64.Rows.Whole
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Contract.Layout.ArgsUnique
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: the scalars of the rows, in the model

- `ks_has`, `es_of_has`: words in memory as numbers, and scalars from their words.
- `leaf_of`: each query is a leaf, and the leaves ascend.
- `zeroRows_length`, `zeroRows_at`: scalar `64 t + i` of the opened rows is the word `w - 1 - i` of the row of query `t`'s leaf for each lane `i`, then zeros.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Commit.X64.Rows (rowsOut length_rowsOut)
open ProverAsm.Model.Merkle (CutTree)
open ProverAsm.Model.Whir.Recursive (rowLanes0)

public section

/-! ## Words in memory -/

section
variable {d : MachineData} {p : BitVec 64}

theorem shift (p : BitVec 64) (i j : Nat) : p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem k_len (x : K) : x.toBytes.length = 8 := NativeRustc.length_wordBytes _

theorem ks_len (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := ProverAsm.Contract.Commit.length_flatMap_toBytes xs

/-- The words of a buffer as numbers. -/
theorem ks_has {xs : List K} (h : KsAt d.dmem p xs) : Has xs.length (fun i ↦ (xs.getD i 0).lane.toNat) p d := fun i hi ↦ by
  have hs : xs.flatMap K.toBytes = (xs.take i).flatMap K.toBytes ++ xs[i].toBytes ++ (xs.drop (i + 1)).flatMap K.toBytes := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  have h := h.2
  rw [hs] at h
  have := ProverAsm.Contract.Layout.bytes_mid h
  rw [ks_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)] at this
  have := ProverAsm.Contract.Layout.usizeAt_of_wordBytes (w := xs[i].lane) this
  show _ = (xs.getD i 0).lane.toNat
  rw [List.getD_eq_getElem _ _ hi]
  exact (ProverAsm.Bus.X64.wordAt_of_usizeAt this).2

theorem k_bytes {x : K} (hm : Mapped d.dmem p 8) (h : wordOf d.dmem p 8 = x.lane.toNat) : BytesAt d.dmem p x.toBytes := by
  have := (ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨hm, h⟩ x.lane.toNat_lt).2
  rwa [show x.lane.toNat.toUInt64 = x.lane from UInt64.ofNat_toNat] at this

/-- Word `j` of a list of scalars. -/
@[expose] def eWords (xs : List E) (j : Nat) : Nat := (ProverAsm.Statement.limbWords (xs.getD (j / 3) 0)).getD (j % 3) 0

/-- **Scalars from their words.** -/
theorem es_of_has : ∀ {xs : List E} {p : BitVec 64}, Has (3 * xs.length) (eWords xs) p d → Mapped d.dmem p (24 * xs.length) → BytesAt d.dmem p (xs.flatMap E.toBytes)
  | [], _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | x :: xs, p, h, hm => by
    have hl : 24 * (x :: xs).length = 24 * xs.length + 24 := by rw [List.length_cons, Nat.mul_succ]
    have hl3 : 3 * (x :: xs).length = 3 * xs.length + 3 := by rw [List.length_cons, Nat.mul_succ]
    have hx : ∀ c < 3, Mapped d.dmem (p + BitVec.ofNat 64 (8 * c)) 8 := fun c hc i hi ↦ by
      rw [shift]
      exact hm _ (by omega)
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have b0 := k_bytes (x := x.c0) (hx 0 (by decide)) h0
    have b1 := k_bytes (x := x.c1) (hx 1 (by decide)) h1
    have b2 := k_bytes (x := x.c2) (hx 2 (by decide)) h2
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at b0
    have hb : BytesAt d.dmem p x.toBytes := by
      show BytesAt d.dmem p (x.c0.toBytes ++ x.c1.toBytes ++ x.c2.toBytes)
      refine ProverAsm.Commit.X64.Finish.bytesAt_append (ProverAsm.Commit.X64.Finish.bytesAt_append b0 ?_) ?_
      · rw [k_len]; exact b1
      · rw [List.length_append, k_len, k_len]; exact b2
    have hel : x.toBytes.length = 24 := by
      show (x.c0.toBytes ++ x.c1.toBytes ++ x.c2.toBytes).length = 24
      rw [List.length_append, List.length_append, k_len, k_len, k_len]
    rw [List.flatMap_cons]
    refine ProverAsm.Commit.X64.Finish.bytesAt_append hb ?_
    rw [hel]
    refine es_of_has (fun j hj ↦ ?_) fun i hi ↦ ?_
    · have := h (j + 3) (by omega)
      rw [shift, show 24 + 8 * j = 8 * (j + 3) by omega, this]
      unfold eWords
      rw [show (j + 3) / 3 = j / 3 + 1 by omega, show (j + 3) % 3 = j % 3 by omega, List.getD_cons_succ]
    · rw [shift]
      exact hm _ (by omega)

end

/-! ## Lists of rows -/

theorem flat_len {α β : Type} {f : α → List β} {w : Nat} : ∀ {xs : List α}, (∀ x ∈ xs, (f x).length = w) → (xs.flatMap f).length = w * xs.length
  | [], _ => rfl
  | x :: xs, hf => by
    rw [List.flatMap_cons, List.length_append, hf x List.mem_cons_self, flat_len fun y hy ↦ hf y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Entry `j` of row `s`, where each row has `w`. -/
theorem flat_get {α β : Type} {f : α → List β} {w : Nat} {z : β} : ∀ {xs : List α} (_ : ∀ x ∈ xs, (f x).length = w) {s j : Nat} (hs : s < xs.length) (_ : j < w), (xs.flatMap f).getD (w * s + j) z = (f xs[s]).getD j z
  | x :: xs, hf, 0, j, _, hj => by
    have := hf x List.mem_cons_self
    rw [Nat.mul_zero, Nat.zero_add, List.flatMap_cons, List.getD_append _ _ _ _ (by omega)]
    rfl
  | x :: xs, hf, s + 1, j, hs, hj => by
    have hx := hf x List.mem_cons_self
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hx, Nat.mul_succ]; omega), hx, show w * (s + 1) + j - w = w * s + j by rw [Nat.mul_succ]; omega]
    exact flat_get (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hs) hj

section
variable {a : RecArgs} {qs : List Nat}

/-- **The leaves**: they ascend, and each query is one. -/
theorem leaf_of : (leaves a qs).Pairwise (· < ·) ∧ ∀ q ∈ qs, q ∈ leaves a qs :=
  ⟨CutTree.groupPositions_sorted _ qs, fun q hq ↦ (CutTree.mem_groupPositions _ qs q).mpr ⟨q, hq, rfl⟩⟩

theorem groupWords_length : (groupWords a qs).length = rowWordsOf a.nLanes * (leaves a qs).length := length_rowsOut _

/-- Word `j` of the row of leaf `s`. -/
theorem groupWords_at {s j : Nat} (hs : s < (leaves a qs).length) (hj : j < rowWordsOf a.nLanes) :
    (groupWords a qs).getD (rowWordsOf a.nLanes * s + j) 0 = codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) (leaves a qs)[s] j := by
  unfold groupWords rowsOut
  rw [flat_get (fun _ _ ↦ by rw [List.length_map, List.length_range]) hs hj, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj), List.getElem_map, List.getElem_range]

variable (hd : dom a ≤ 63) (hn : a.nLanes ≤ rowWordsOf a.nLanes) (hw : rowWordsOf a.nLanes ≤ 64) (hlen : a.stack.length = a.nLanes * 2 ^ (a.μ - 6))
include hd hn hw hlen

/-- The scalars of a leaf. -/
theorem lanes_at {q i : Nat} (hq : q < 2 ^ dom a) : (rowLanes0 a.nLanes 64 (stackWordFast a.μ a.ρ a.stack.toArray q)).length = 64 ∧
    (i < 64 → (rowLanes0 a.nLanes 64 (stackWordFast a.μ a.ρ a.stack.toArray q)).getD i 0 =
      if i < a.nLanes then ofK (codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q (rowWordsOf a.nLanes - 1 - i)) else 0) := by
  have e : stackWordFast a.μ a.ρ a.stack.toArray q = List.replicate (64 - rowWordsOf a.nLanes) 0 ++
      (List.range (rowWordsOf a.nLanes)).map (codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q) :=
    (ProverAsm.Model.Merkle.stackWord_eq (μ := a.μ) (R := a.ρ) (stack := a.stack.toArray) (message := a.stack.toArray) (nLanes := a.nLanes) (rowWords := rowWordsOf a.nLanes) (p := q)
      (by rw [List.size_toArray]; exact hlen) (fun _ ↦ rfl) hd hn hw hq).trans (congrArg _ (List.map_congr_left fun l _ ↦ ProverAsm.Commit.X64.Keep.encodeBuf_codeword hd a.stack _ _ q l hq))
  rw [e]
  generalize codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q = c
  generalize rowWordsOf a.nLanes = w at hn hw
  generalize a.nLanes = n at hn
  have hl : (List.replicate (64 - w) (0 : K) ++ (List.range w).map c).length = 64 := by simp; omega
  unfold rowLanes0
  rw [hl]
  have h1 : (((List.replicate (64 - w) (0 : K) ++ (List.range w).map c).drop (64 - n)).reverse.map ofK).length = n := by simp; omega
  refine ⟨by rw [List.length_append, h1, List.length_replicate]; omega, fun hi ↦ ?_⟩
  split
  · rename_i hin
    rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_reverse, List.getElem_drop, List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
    congr 2
    simp
    omega
  · rw [List.getD_append_right _ _ _ _ (by omega), h1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem zeroRows_length (hqs : ∀ q ∈ qs, q < 2 ^ dom a) : (zeroRows a qs).length = 64 * qs.length := by
  unfold zeroRows
  exact flat_len fun q hq ↦ (lanes_at (i := 0) hd hn hw hlen (hqs q hq)).1

/-- **Scalar `64 t + i` of the opened rows**, for the query `t` whose leaf is number `s`. -/
theorem zeroRows_at (hqs : ∀ q ∈ qs, q < 2 ^ dom a) {t i s : Nat} (ht : t < qs.length) (hi : i < 64) (hs : s < (leaves a qs).length) (he : (leaves a qs)[s] = qs[t]) :
    (zeroRows a qs).getD (64 * t + i) 0 = if i < a.nLanes then ofK ((groupWords a qs).getD (rowWordsOf a.nLanes * s + (rowWordsOf a.nLanes - 1 - i)) 0) else 0 := by
  unfold zeroRows
  rw [flat_get (fun q hq ↦ (lanes_at (i := 0) hd hn hw hlen (hqs q hq)).1) ht hi, (lanes_at hd hn hw hlen (hqs _ (List.getElem_mem ht))).2 hi]
  split
  · rw [groupWords_at hs (by omega), he]
  · rfl

end

end

#guard_axioms es_of_has
#guard_axioms zeroRows_at

end ProverAsm.Whir.Rec.OpenFirst
