module

public import ProverAsm.Bus.X64.Balance.Leaves.Parts
public import ProverAsm.Model.Bus.Leaves.Final
public import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Bus.X64.Balance.Leaves.Stretch
import Mathlib.Tactic.Ring
import ProverAsm.Heavy

/-!
# The serial pass of `build_leaves`, as the code runs it

`small a s l j`: side `l`'s leaves and the least offset after the first `j` `LeafBlock`s. `valsM`, `foursM`, `sixteensM`: the three levels of a side after the pass, in the order of the code's writes; they are those of
`build_leaves` (`tree_vals` and its like). `padAt cur i`: the product of the four elements from `4 i` on, fewer at the end.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open LeanVM.Parameters LeanVM.Prover ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Model.Bus.Stages (BusState)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks push pull count)

@[expose] public section

/-- The product of the elements from `4 i` on, at most four. -/
def padAt (cur : List E) (i : Nat) : E := ((cur.drop (4 * i)).take 4).foldl (· * ·) 1

/-- Block `b` is one that the serial pass fills for side `l`. -/
def isSmall (l : Nat) (b : LeafBlock) : Bool := decide (b.side = l) && decide (b.kappa < chunked)

/-- **Side `l`'s leaves and the least offset after the first `j` blocks.** -/
def small (a : BalanceArgs) (s : BusState) (l j : Nat) : Array (Option E) × Nat :=
  (((lbsOf a s).take j).filter (isSmall l)).foldl (smallStep (allCols a)) ((levels1 a s).values l, lenOf a s l)

/-- The leaves after the pass: a side with no block has one leaf, `1`. -/
def valsM (a : BalanceArgs) (s : BusState) (l : Nat) : Array (Option E) :=
  if ((sidesM a s).getD l default).1.isEmpty then (small a s l (lbsOf a s).length).1.set! 0 (some 1) else (small a s l (lbsOf a s).length).1

/-- Where the products of the pass start. -/
def tailM (a : BalanceArgs) (s : BusState) (l : Nat) : Nat := (small a s l (lbsOf a s).length).2

/-- The products that the pass writes to the second level. -/
def foursP (a : BalanceArgs) (s : BusState) (l : Nat) : Array (Option E) :=
  paddedProducts ((valsM a s l).extract (tailM a s l) (valsM a s l).size) (((levels1 a s).fours l).extract (tailM a s l / 4) ((levels1 a s).fours l).size)

def foursM (a : BalanceArgs) (s : BusState) (l : Nat) : Array (Option E) := writeAt ((levels1 a s).fours l) (tailM a s l / 4) (foursP a s l)

def sixteensM (a : BalanceArgs) (s : BusState) (l : Nat) : Array (Option E) :=
  writeAt ((levels1 a s).sixteens l) (tailM a s l / 16) (paddedProducts (foursP a s l) (((levels1 a s).sixteens l).extract (tailM a s l / 16) ((levels1 a s).sixteens l).size))

end

public section

/-! ## Products of at most four -/

theorem prodOpt_map (l : List E) : prodOpt (l.map some) = some (l.foldl (· * ·) 1) := prodOpt_some l

theorem padAt_four {cur : List E} {i : Nat} (hi : 4 * i + 3 < cur.length) : padAt cur i = cur[4 * i] * cur[4 * i + 1] * (cur[4 * i + 2] * cur[4 * i + 3]) := by
  unfold padAt
  have e : (cur.drop (4 * i)).take 4 = [cur[4 * i], cur[4 * i + 1], cur[4 * i + 2], cur[4 * i + 3]] := by
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    have hj : j < 4 := by simpa using h2
    rw [List.getElem_take, List.getElem_drop]
    interval_cases j <;> rfl
  rw [e]
  simp only [List.foldl_cons, List.foldl_nil, one_mul]
  ring

/-- **`padded_products`** of scalars, slot by slot. -/
theorem padded_get {cur : List E} {dst : Array (Option E)} (hsz : dst.size ≤ cur.length / 4 + 1) {i : Nat} (hi : i < dst.size) : (paddedProducts (cur.map some).toArray dst)[i]? = some (some (padAt cur i)) := by
  rw [getElem?_paddedProducts, Array.getElem?_eq_getElem hi, Option.map_some]
  have hs : (cur.map some).toArray.size = cur.length := by simp
  rw [hs]
  by_cases h : i < cur.length / 4
  · have g : ∀ j, (hj : 4 * i + j < cur.length) → (cur.map some).toArray[4 * i + j]! = some cur[4 * i + j] := fun j hj ↦ by rw [getElem!_pos _ _ (by rw [hs]; exact hj)]; simp
    have g0 := g 0 (by omega)
    simp only [Nat.add_zero] at g0
    rw [ite_eq_left h, g0, g 1 (by omega), g 2 (by omega), g 3 (by omega), padAt_four (by omega)]
    rfl
  · have h2 : i = cur.length / 4 := by omega
    rw [ite_eq_right h, ite_eq_left h2]
    subst h2
    have e : ((cur.map some).toArray.extract (4 * (cur.length / 4)) cur.length).toList = ((cur.drop (4 * (cur.length / 4))).take 4).map some := by
      apply List.ext_getElem (by simp; omega)
      intro j h1 h2
      simp
    rw [e, prodOpt_map]
    rfl

/-- **The two halvings of `products_into`**, slot by slot. -/
theorem into_get (cur : List E) {i : Nat} (hi : i < cur.length / 4) : (mulPairsA (mulPairsA cur.toArray)).toList[i]? = some (padAt cur i) := by
  have h1 : (mulPairsA cur.toArray).size = cur.length / 2 := by rw [ProverAsm.Model.Gkr.size_mulPairsA]; simp
  have h2 : (mulPairsA (mulPairsA cur.toArray)).size = cur.length / 4 := by rw [ProverAsm.Model.Gkr.size_mulPairsA, h1]; omega
  have e1 := ProverAsm.Model.Gkr.getD_mulPairsA (mulPairsA cur.toArray) (i := i) (by omega) 0
  have hc : cur.toArray.size = cur.length := by simp
  have q1 := ProverAsm.Model.Gkr.getD_mulPairsA cur.toArray (i := 2 * i) (by omega) 0
  have q2 := ProverAsm.Model.Gkr.getD_mulPairsA cur.toArray (i := 2 * i + 1) (by omega) 0
  have g : ∀ j, (hj : j < cur.length) → cur.toArray.getD j 0 = cur[j] := fun j hj ↦ by simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hj]
  rw [g _ (by omega), g _ (by omega)] at q1 q2
  rw [q1, q2] at e1
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
  have e2 : (mulPairsA (mulPairsA cur.toArray)).getD i 0 = (mulPairsA (mulPairsA cur.toArray))[i]'(by omega) := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [← e2, e1, padAt_four (by omega)]
  congr 3 <;> [congr 1; congr 1; congr 1; congr 1] <;> omega

/-! ## The side's loop -/

section
variable (a : BalanceArgs) (s : BusState) (l : Nat)

theorem colsA_size : a.colsA.size = a.cols.length := by simp [BalanceArgs.colsA]

theorem small_zero : small a s l 0 = ((levels1 a s).values l, lenOf a s l) := rfl

theorem small_skip {j : Nat} (hj : j < (lbsOf a s).length) (h : isSmall l (lbsOf a s)[j] = false) : small a s l (j + 1) = small a s l j := by
  unfold small
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, h]
  simp

theorem small_fill {j : Nat} (hj : j < (lbsOf a s).length) (h : isSmall l (lbsOf a s)[j] = true) : small a s l (j + 1) = smallStep (allCols a) (small a s l j) (lbsOf a s)[j] := by
  unfold small
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.filter_singleton, h]
  simp [List.foldl_append]

theorem values1_size : ((levels1 a s).values l).size = lenOf a s l := by
  have := levels1_size a s 0 l
  exact this.trans (by simp [levelAt, levels0])

theorem fours1_size : ((levels1 a s).fours l).size = (lenOf a s l + 3) / 4 := by
  have := levels1_size a s 1 l
  exact this.trans (by simp [levelAt, levels0])

theorem sixteens1_size : ((levels1 a s).sixteens l).size = (lenOf a s l + 15) / 16 := by
  have := levels1_size a s 2 l
  exact this.trans (by simp [levelAt, levels0])

theorem step_size (cols : Array (Array LeanVM.Parameters.K)) : ∀ (bs : List LeafBlock) (vt : Array (Option E) × Nat), (bs.foldl (smallStep cols) vt).1.size = vt.1.size
  | [], _ => rfl
  | b :: bs, vt => by rw [List.foldl_cons, step_size cols bs]; exact size_writeAt _ _ _

theorem small_size (j : Nat) : (small a s l j).1.size = lenOf a s l := by
  unfold small
  rw [step_size]
  exact values1_size a s l

theorem step_le (cols : Array (Array LeanVM.Parameters.K)) : ∀ (bs : List LeafBlock) (vt : Array (Option E) × Nat), (bs.foldl (smallStep cols) vt).2 = bs.foldl (fun x b ↦ min x b.offset) vt.2
  | [], _ => rfl
  | b :: bs, vt => by rw [List.foldl_cons, step_le cols bs, List.foldl_cons]; rfl

theorem small_le (j : Nat) : (small a s l j).2 ≤ lenOf a s l := by
  unfold small
  rw [step_le]
  exact foldl_min_le_init _ _

theorem valsM_size : (valsM a s l).size = lenOf a s l := by
  unfold valsM
  split
  · simp [Array.set!_eq_setIfInBounds, small_size]
  · exact small_size a s l _

/-! ## The levels of `build_leaves` -/

theorem tree_eq : treeM a s l = ⟨valsM a s l, foursM a s l, sixteensM a s l, onesOf ((lbsOf a s).filter fun b ↦ b.side = l)⟩ := by
  have hf : ((lbsOf a s).filter fun b ↦ decide (b.side = l)).filter (fun b ↦ decide (b.kappa < chunked)) = (lbsOf a s).filter (isSmall l) := by
    rw [List.filter_filter]
    congr 1
    funext b
    unfold isSmall
    rw [Bool.and_comm]
  unfold treeM
  rw [buildLeaves_eq, colsA_size]
  show (TreeLeaves.mk _ _ _ _) = _
  have hN : (lbsOf a s).take (lbsOf a s).length = lbsOf a s := List.take_length
  unfold sixteensM foursM foursP tailM valsM small
  rw [hN, ← hf]
  rw [serialSide_eq]
  rfl

theorem tree_vals : (levels2 a s).values l = valsM a s l := congrArg TreeLeaves.values (tree_eq a s l)
theorem tree_fours : (levels2 a s).fours l = foursM a s l := congrArg TreeLeaves.fours (tree_eq a s l)
theorem tree_sixteens : (levels2 a s).sixteens l = sixteensM a s l := congrArg TreeLeaves.sixteens (tree_eq a s l)

/-- **Every slot is written.** -/
theorem tree_full : ∃ v f : Nat → E, (∀ p < lenOf a s l, (valsM a s l)[p]? = some (some (v p))) ∧ (foursM a s l).size = (lenOf a s l + 3) / 4 ∧ ∀ p < (lenOf a s l + 3) / 4, (foursM a s l)[p]? = some (some (f p)) := by
  have h := buildLeaves_target (sidesM a s) a.colsA (publicCols a.L.bytecode.toArray) (sides_offsets a s) l
  have e := tree_eq a s l
  unfold treeM at e
  simp only [e] at h
  exact ⟨_, _, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **Where the products start**: at a multiple of 16, or behind the one leaf of a side with no block. -/
theorem tail_cases : tailM a s l ≤ lenOf a s l ∧ (16 ∣ tailM a s l ∨ lenOf a s l = 1 ∧ tailM a s l = 1) := by
  refine ⟨small_le a s l _, ?_⟩
  have ht := tiling_leafBlocks (sidesM a s) a.cols.length (sides_offsets a s)
  have e : tailM a s l = ((lbsOf a s).filter (isSmall l)).foldl (fun x b ↦ min x b.offset) (lenOf a s l) := by
    unfold tailM small
    rw [step_le, List.take_length]
  by_cases hne : ∃ b ∈ lbsOf a s, b.side = l
  · left
    obtain ⟨A, hA16, hAle, hbig, hsmall, hlast⟩ := ht.split l hne
    suffices h : tailM a s l = A by rw [h]; exact hA16
    rw [e]
    apply Nat.le_antisymm
    · rcases hlast with h | ⟨b, hb, hs, hk, ho⟩
      · rw [h]; exact foldl_min_le_init _ _
      · rw [← ho]
        exact foldl_min_le _ _ b (List.mem_filter.mpr ⟨hb, by simp [isSmall, hs, hk]⟩)
    · refine foldl_min_ge _ _ hAle fun b hb ↦ ?_
      have := List.mem_filter.mp hb
      simp only [isSmall, Bool.and_eq_true, decide_eq_true_eq] at this
      exact hsmall b this.1 this.2.1 this.2.2
  · right
    have h1 : lenOf a s l = 1 := ht.empty l fun b hb hs ↦ hne ⟨b, hb, hs⟩
    refine ⟨h1, ?_⟩
    have h2 : (lbsOf a s).filter (isSmall l) = [] := List.filter_eq_nil_iff.mpr fun b hb h ↦ by
      simp only [isSmall, Bool.and_eq_true, decide_eq_true_eq] at h
      exact hne ⟨b, hb, h.1⟩
    rw [e, h2]
    exact h1

/-- The side has no block if and only if the call gives none. -/
theorem side_empty (hl : l < 3) : ((sidesM a s).getD l default).1.isEmpty = decide ((sideBlks a l).length = 0) := by
  have : ∀ (xs : List ProverAsm.Model.Bus.Balance.Block), (xs.map ofBalanceBlock).isEmpty = decide (xs.length = 0) := fun xs ↦ by cases xs <;> rfl
  interval_cases l
  · exact this (push a)
  · exact this (pull a)
  · exact this (count a)

/-- **A block lies in its side's leaves.** -/
theorem block_inside {j : Nat} (hj : j < (lbsOf a s).length) : (lbsOf a s)[j].offset + 2 ^ (lbsOf a s)[j].kappa ≤ lenOf a s (lbsOf a s)[j].side :=
  (tiling_leafBlocks (sidesM a s) a.cols.length (sides_offsets a s)).inside _ (List.getElem_mem hj)

end

/-- What the pass writes at a level, slot by slot. -/
theorem write_get {f : Array (Option E)} {cur : List E} {t : Nat} (ht : t ≤ f.size) (hsz : f.size - t ≤ cur.length / 4 + 1) {i : Nat} (hi : i < f.size) :
    (writeAt f t (paddedProducts (cur.map some).toArray (f.extract t f.size)))[i]? = if i < t then f[i]? else some (some (padAt cur (i - t))) := by
  have hx : (f.extract t f.size).size = f.size - t := by simp
  split
  · rename_i h
    exact getElem?_writeAt_lo h
  · rename_i h
    exact getElem?_writeAt_hi (by omega) (by rw [size_paddedProducts, hx]; omega) hi (padded_get (by rw [hx]; exact hsz) (by rw [hx]; omega))

#guard_axioms tree_eq
#guard_axioms tail_cases
#guard_axioms write_get
#guard_axioms into_get
#guard_axioms block_inside

end

end ProverAsm.Bus.X64.Balance.Serial
