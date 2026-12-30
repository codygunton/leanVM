module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.RunCongr
import ProverAsm.Heavy

/-!
# `run_group`, one output at a time

Each output `i < 65` of the extension has a slot of its own (`slot_inj`), so each pass of `SkipBlock.runGroup` updates a
slot's sums once. For the block after the call:

- `runGroup_factors`: the factors `i` are the extensions of positions `2` and `4` at `i`;
- `runGroup_cofactors`: the cofactors are `cofactor`'s of the group's packs;
- `runGroup_row`: the sums at the slot of `i` are one step of the first pass (`firstRow`), then for each word `k < 4` one
  step of the second pass (`secondWord`);
- `runGroup_other`: the sums at another slot are the block's as it was.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- Pack `q` of position `x` of group `half`. -/
def packReg (sb : SkipBlock) (half x q : ℕ) : Ymm := fun s ↦ sb.packs x (16 * half + q) s

/-- Position `x`'s packs of group `half`, extended, at output `i`. -/
def packExt (sb : SkipBlock) (half x i : ℕ) : Ymm :=
  fun s ↦ extendAt (· ^^^ ·) (fun q ↦ sb.packs x (16 * half + q) s) i

/-- Word `k` of cofactor `c`, extended, at output `i`. -/
def cofExt (cof : ℕ → ℕ → ℕ → Ymm) (c k i : ℕ) : Ymm := fun s ↦ extendAt (· ^^^ ·) (fun q ↦ cof c k q s) i

/-- The second pass's sum at a word: `a` with the products of the factors `F` and the cofactors' words `c0`, `c1`. -/
def secondWord (F : Ymm × Ymm) (c0 c1 a : Ymm) : Ymm :=
  (a.xor ((Ymm.clmul 0x00 F.1 c0).xor (Ymm.clmul 0x11 F.1 c0))).xor
    ((Ymm.clmul 0x00 F.2 c1).xor (Ymm.clmul 0x11 F.2 c1))

end

public section

/-- The outputs of a group have different slots. -/
private theorem slot_inj {half i j : ℕ} (hh : half < 2) (hi : i < 65) (hj : j < 65) (h : slot half i = slot half j) : i = j := by
  unfold slot at h
  split_ifs at h <;> omega

/-! ## Folds of updates at different keys -/

section
variable {γ R : Type} (key : γ → ℕ) (g : γ → R → R)

/-- A fold of updates leaves a key that it does not write. -/
theorem foldl_rows_other : ∀ (l : List γ) (acc : ℕ → R) (p : ℕ), p ∉ l.map key →
    (l.foldl (fun acc o ↦ Function.update acc (key o) (g o (acc (key o)))) acc) p = acc p
  | [], _, _, _ => rfl
  | o :: l, acc, p, hp => by
    simp only [List.map_cons, List.mem_cons, not_or] at hp
    rw [List.foldl_cons, foldl_rows_other l _ p hp.2, Function.update_of_ne hp.1]

/-- **A fold of updates at different keys updates each key once.** -/
theorem foldl_rows_once : ∀ (l : List γ), (l.map key).Nodup → ∀ (acc : ℕ → R), ∀ o ∈ l,
    (l.foldl (fun acc o ↦ Function.update acc (key o) (g o (acc (key o)))) acc) (key o) = g o (acc (key o))
  | a :: l, hn, acc, o, ho => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [foldl_rows_other key g l _ _ hn.1, Function.update_self]
    · have hne : key o ≠ key a := fun e ↦ hn.1 (e ▸ List.mem_map_of_mem ho)
      rw [foldl_rows_once l hn.2 _ o ho, Function.update_of_ne hne]

end

/-! ## A pass over the extension -/

theorem extend_slots_nodup {half : ℕ} (hh : half < 2) (v : ℕ → ℕ → Ymm) :
    ((extendGroup v).map fun o ↦ slot half o.1).Nodup := by
  have h : ((extendGroup v).map fun o ↦ slot half o.1) = extendIndices.map (slot half) := by
    rw [← extendGroup_fst v, List.map_map]
    rfl
  rw [h]
  exact (extendIndices_perm.nodup_iff.mpr List.nodup_range).map_on fun _ hi _ hj e ↦
    slot_inj hh (extendIndices_lt hi) (extendIndices_lt hj) e

/-- The output `i` of a group. -/
theorem output_mem (v : ℕ → ℕ → Ymm) {i : ℕ} (hi : i < 65) :
    (i, fun f s ↦ extendAt (· ^^^ ·) (fun q ↦ v f q s) i) ∈ extendGroup v := by
  rw [extendGroup_eq]
  exact List.mem_map.mpr ⟨i, extendIndices_perm.mem_iff.mpr (List.mem_range.mpr hi), rfl⟩

/-- A pass updates the slot of output `i` once. -/
theorem pass_row {half : ℕ} (hh : half < 2) (v : ℕ → ℕ → Ymm) (g : ℕ × (ℕ → Ymm) → (ℕ → Ymm) → ℕ → Ymm)
    (acc : ℕ → ℕ → Ymm) {i : ℕ} (hi : i < 65) :
    ((extendGroup v).foldl (fun acc o ↦ Function.update acc (slot half o.1) (g o (acc (slot half o.1)))) acc) (slot half i) =
      g (i, fun f s ↦ extendAt (· ^^^ ·) (fun q ↦ v f q s) i) (acc (slot half i)) :=
  foldl_rows_once (fun o : ℕ × (ℕ → Ymm) ↦ slot half o.1) g _ (extend_slots_nodup hh v) acc _ (output_mem v hi)

/-- A pass leaves a slot that is no output's. -/
theorem pass_other {half p : ℕ} (hp : ∀ i < 65, slot half i ≠ p) (v : ℕ → ℕ → Ymm)
    (g : ℕ × (ℕ → Ymm) → (ℕ → Ymm) → ℕ → Ymm) (acc : ℕ → ℕ → Ymm) :
    ((extendGroup v).foldl (fun acc o ↦ Function.update acc (slot half o.1) (g o (acc (slot half o.1)))) acc) p = acc p :=
  foldl_rows_other (fun o : ℕ × (ℕ → Ymm) ↦ slot half o.1) g _ acc p fun h ↦ by
    obtain ⟨o, ho, e⟩ := List.mem_map.mp h
    exact hp o.1 (mem_extendGroup ho).1 e

/-! ## `run_group` -/

section
variable (sb : SkipBlock) (half : ℕ) (w : ℕ → ℕ → Ymm)

/-- The sums after the first pass. -/
private def acc1 : ℕ → ℕ → Ymm :=
  (extendGroup fun f q s ↦ sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s).foldl
    (fun acc o ↦ Function.update acc (slot half o.1) (firstRow w o (acc (slot half o.1)))) sb.acc

private theorem runGroup_factors_eq : (sb.runGroup half w).factors =
    (extendGroup fun f q s ↦ sb.packs ([0, 1, 2, 4].getD f 0) (16 * half + q) s).foldl
      (fun (f : ℕ → Ymm × Ymm) o ↦ Function.update f o.1 (o.2 2, o.2 3)) sb.factors := by
  unfold SkipBlock.runGroup
  simp only [foldl_firstOutput]

private theorem runGroup_acc_eq : (sb.runGroup half w).acc = (List.range 4).foldl (fun acc k ↦
    (extendGroup fun c ↦ (sb.runGroup half w).cofactors c k).foldl (fun acc o ↦ Function.update acc (slot half o.1)
      (secondRow k (sb.runGroup half w).factors o (acc (slot half o.1)))) acc) (acc1 sb half w) := by
  unfold SkipBlock.runGroup acc1
  simp only [foldl_firstOutput, secondOutput_eq]

/-- **The factors after the call**: positions `2` and `4`, extended. -/
theorem runGroup_factors {i : ℕ} (hi : i < 65) :
    (sb.runGroup half w).factors i = (packExt sb half 2 i, packExt sb half 4 i) := by
  rw [runGroup_factors_eq]
  refine foldl_update_det Prod.fst (fun o : ℕ × (ℕ → Ymm) ↦ (o.2 2, o.2 3))
    (fun i ↦ (packExt sb half 2 i, packExt sb half 4 i)) _ (fun o ho ↦ ?_) _ i ?_
  · obtain ⟨_, hval⟩ := mem_extendGroup ho
    ext s <;> simp [hval, packExt]
  · rw [extendGroup_fst, extendIndices_perm.mem_iff]
    exact List.mem_range.2 hi

/-- **The cofactors after the call.** -/
theorem runGroup_cofactors {c k q : ℕ} (hc : c < 2) (hk : k < 4) (hq : q < 16) :
    (sb.runGroup half w).cofactors c k q =
      if c = 0 then cofactor (packReg sb half 1 q) (w 0) (packReg sb half 3 q) (w 1) k
      else cofactor (packReg sb half 3 q) (w 2) (packReg sb half 0 q) (w 3) k := by
  unfold SkipBlock.runGroup
  dsimp only
  refine (foldl_cofactors (fun q c ↦
    if c = 0 then cofactor (packReg sb half 1 q) (w 0) (packReg sb half 3 q) (w 1)
    else cofactor (packReg sb half 3 q) (w 2) (packReg sb half 0 q) (w 3)) sb.cofactors hc hk hq).trans ?_
  split <;> rfl

/-- **The sums at the slot of output `i`**: one step of the first pass, then one of the second at each word. -/
theorem runGroup_row (hh : half < 2) {i k : ℕ} (hi : i < 65) (hk : k < 4) :
    (sb.runGroup half w).acc (slot half i) k =
      secondWord ((sb.runGroup half w).factors i) (cofExt (sb.runGroup half w).cofactors 0 k i)
        (cofExt (sb.runGroup half w).cofactors 1 k i)
        (firstRow w (i, fun f ↦ packExt sb half ([0, 1, 2, 4].getD f 0) i) (sb.acc (slot half i)) k) := by
  rw [runGroup_acc_eq]
  generalize (sb.runGroup half w).factors = F
  generalize (sb.runGroup half w).cofactors = C
  -- The four words' passes at this slot are a fold on its row, each at its own word.
  rw [← List.foldl_hom (f := fun acc : ℕ → ℕ → Ymm ↦ acc (slot half i))
    (g₂ := fun row k ↦ Function.update row k (secondWord (F i) (cofExt C 0 k i) (cofExt C 1 k i) (row k)))
    fun acc k ↦ (pass_row hh (fun c ↦ C c k) (secondRow k F) acc hi).symm]
  have h := foldl_rows_once id (fun k ↦ secondWord (F i) (cofExt C 0 k i) (cofExt C 1 k i)) (List.range 4)
    (by simpa using List.nodup_range) (acc1 sb half w (slot half i)) k (List.mem_range.mpr hk)
  refine h.trans (congrArg _ ?_)
  exact congrFun (pass_row hh _ (firstRow w) sb.acc hi) k

/-- **The other sums are kept.** -/
theorem runGroup_other {p : ℕ} (hp : ∀ i < 65, slot half i ≠ p) : (sb.runGroup half w).acc p = sb.acc p := by
  rw [runGroup_acc_eq]
  generalize (sb.runGroup half w).factors = F
  generalize (sb.runGroup half w).cofactors = C
  have h : ∀ (l : List ℕ) (acc : ℕ → ℕ → Ymm), (l.foldl (fun acc k ↦ (extendGroup fun c ↦ C c k).foldl (fun acc o ↦
      Function.update acc (slot half o.1) (secondRow k F o (acc (slot half o.1)))) acc) acc) p = acc p := by
    intro l
    induction l with
    | nil => exact fun _ ↦ rfl
    | cons k l ih => exact fun acc ↦ (ih _).trans (pass_other hp _ (secondRow k F) acc)
  exact (h _ _).trans (pass_other hp _ (firstRow w) sb.acc)

end

end

#guard_axioms runGroup_factors
#guard_axioms runGroup_cofactors
#guard_axioms runGroup_row
#guard_axioms runGroup_other

end ProverAsm.Model.KeccakGkr.Clmul
