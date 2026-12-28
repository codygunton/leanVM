module

public import ProverAsm.Model.KeccakGkr.Clmul.SkipGroup

/-!
# `run_group`'s sums read only the sums, the group's packs and the weights

`runGroup_acc_congr`: the sums `run_group` leaves at the slots (`p < 130`, words `k < 4`) are a
function of the sums there, the group's packs (`x < 5`, `16 half + q` for `q < 16`) and the
weights (`x < 5`, `k < 3`): the cofactors and the factors are written before they are read. So the
machine's sums follow the model's whatever the box's cofactors and factors hold.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

@[expose] public section

/-- The sums agree at the slots. -/
def AccEq (a b : ℕ → ℕ → Ymm) : Prop := ∀ p < 130, ∀ k < 4, a p k = b p k

end

public section

/-- **The register form's outputs as a map** of the outputs' indices. -/
theorem extendGroup_eq (v : ℕ → ℕ → Ymm) : extendGroup v =
    extendIndices.map fun i ↦ (i, fun f s ↦ extendAt (· ^^^ ·) (fun q ↦ v f q s) i) := by
  have hfst := extendGroup_fst v
  have hall : ∀ o ∈ extendGroup v, o = (o.1, fun f s ↦ extendAt (· ^^^ ·) (fun q ↦ v f q s) o.1) :=
    fun o ho ↦ Prod.ext rfl (funext fun f ↦ funext fun s ↦ (mem_extendGroup ho).2 f s)
  rw [← hfst, List.map_map]
  conv_lhs => rw [← List.map_id (extendGroup v)]
  exact List.map_congr_left fun o ho ↦ hall o ho

theorem foldl_rel {α β γ : Type} (R : β → γ → Prop) (f : β → α → β) (g : γ → α → γ) :
    ∀ (l : List α), (∀ a ∈ l, ∀ x y, R x y → R (f x a) (g y a)) → ∀ x y, R x y →
      R (l.foldl f x) (l.foldl g y)
  | [], _, _, _, h => h
  | a :: l, hl, x, y, h => foldl_rel R f g l (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)) _ _
      (hl a List.mem_cons_self x y h)

theorem slot_lt {half i : ℕ} (hh : half < 2) (hi : i < 65) : slot half i < 130 := by
  unfold slot; split <;> omega

theorem extendIndices_lt {i : ℕ} (hi : i ∈ extendIndices) : i < 65 :=
  List.mem_range.mp (extendIndices_perm.mem_iff.mp hi)

/-- An update of a row at a slot keeps the sums agreeing, when the rows agree. -/
theorem AccEq.update {a b : ℕ → ℕ → Ymm} (h : AccEq a b) {p : ℕ} (hp : p < 130) {ra rb : ℕ → Ymm}
    (hr : ∀ k < 4, ra k = rb k) : AccEq (Function.update a p ra) (Function.update b p rb) := by
  intro p' hp' k hk
  by_cases e : p' = p
  · subst e; simp [hr k hk]
  · simp [Function.update_of_ne e, h p' hp' k hk]

theorem cofactor_congr (a b : Ymm) {wa wa' wb wb' : ℕ → Ymm} (ha : ∀ k < 3, wa k = wa' k)
    (hb : ∀ k < 3, wb k = wb' k) (n : ℕ) : cofactor a wa b wb n = cofactor a wa' b wb' n := by
  unfold cofactor
  simp only [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), hb 0 (by omega), hb 1 (by omega),
    hb 2 (by omega)]

/-- The second pass keeps the sums agreeing, on factors and cofactors that agree where it reads
them. -/
theorem second_pass_rel {half : ℕ} (hh : half < 2) {F1 F2 : ℕ → Ymm × Ymm}
    {C1 C2 : ℕ → ℕ → ℕ → Ymm} (hF : ∀ i < 65, F1 i = F2 i)
    (hC : ∀ c < 2, ∀ k < 4, ∀ q < 16, C1 c k q = C2 c k q) {x y : ℕ → ℕ → Ymm} (hxy : AccEq x y) :
    AccEq ((List.range 4).foldl (fun acc k ↦ (extendGroup fun c ↦ C1 c k).foldl
        (SkipBlock.secondOutput half k F1) acc) x)
      ((List.range 4).foldl (fun acc k ↦ (extendGroup fun c ↦ C2 c k).foldl
        (SkipBlock.secondOutput half k F2) acc) y) := by
  refine foldl_rel AccEq _ _ _ (fun k hk a b hab ↦ ?_) x y hxy
  have hk4 : k < 4 := List.mem_range.mp hk
  rw [extendGroup_eq, extendGroup_eq, List.foldl_map, List.foldl_map]
  refine foldl_rel AccEq _ _ _ (fun i hi a b hab ↦ ?_) a b hab
  have hi65 := extendIndices_lt hi
  have hc : ∀ c < 2, ∀ s : Fin 4, extendAt (· ^^^ ·) (fun q ↦ C1 c k q s) i =
      extendAt (· ^^^ ·) (fun q ↦ C2 c k q s) i := fun c hc s ↦
    extendAt_congr (fun q hq ↦ by rw [hC c hc k hk4 q hq]) i
  simp only [SkipBlock.secondOutput, hF i hi65]
  refine hab.update (slot_lt hh hi65) fun k' hk' ↦ ?_
  by_cases e : k' = k
  · subst e
    simp only [Function.update_self, hab _ (slot_lt hh hi65) k' hk']
    have h0 : (fun s ↦ extendAt (· ^^^ ·) (fun q ↦ C1 0 k' q s) i : Ymm) =
        fun s ↦ extendAt (· ^^^ ·) (fun q ↦ C2 0 k' q s) i := funext (hc 0 (by omega))
    have h1 : (fun s ↦ extendAt (· ^^^ ·) (fun q ↦ C1 1 k' q s) i : Ymm) =
        fun s ↦ extendAt (· ^^^ ·) (fun q ↦ C2 1 k' q s) i := funext (hc 1 (by omega))
    rw [h0, h1]
  · simp only [Function.update_of_ne e, hab _ (slot_lt hh hi65) k' hk']

/-- **`run_group`'s sums** depend only on the sums, the group's packs and the weights. -/
theorem runGroup_acc_congr {sb1 sb2 : SkipBlock} {half : ℕ} (hh : half < 2) {w1 w2 : ℕ → ℕ → Ymm}
    (hacc : AccEq sb1.acc sb2.acc)
    (hpk : ∀ x < 5, ∀ q < 16, ∀ s : Fin 4, sb1.packs x (16 * half + q) s = sb2.packs x (16 * half + q) s)
    (hw : ∀ x < 5, ∀ k < 3, w1 x k = w2 x k) :
    AccEq (sb1.runGroup half w1).acc (sb2.runGroup half w2).acc := by
  set e1 : ℕ → ℕ → Ymm := fun x q s ↦ sb1.packs x (16 * half + q) s with he1
  set e2 : ℕ → ℕ → Ymm := fun x q s ↦ sb2.packs x (16 * half + q) s with he2
  have he : ∀ x < 5, ∀ q < 16, e1 x q = e2 x q := fun x hx q hq ↦ by
    funext s
    simp only [he1, he2, hpk x hx q hq s]
  set vals1 : ℕ → ℕ → ℕ → Ymm := fun q c ↦
    if c = 0 then cofactor (e1 1 q) (w1 0) (e1 3 q) (w1 1) else cofactor (e1 3 q) (w1 2) (e1 0 q) (w1 3)
    with hvals1
  set vals2 : ℕ → ℕ → ℕ → Ymm := fun q c ↦
    if c = 0 then cofactor (e2 1 q) (w2 0) (e2 3 q) (w2 1) else cofactor (e2 3 q) (w2 2) (e2 0 q) (w2 3)
    with hvals2
  set cofs1 := (List.range 16).foldl (fun cof q ↦ fun c k q' ↦
      if c < 2 ∧ k < 4 ∧ q' = q then vals1 q c k else cof c k q') sb1.cofactors with hcofs1
  set cofs2 := (List.range 16).foldl (fun cof q ↦ fun c k q' ↦
      if c < 2 ∧ k < 4 ∧ q' = q then vals2 q c k else cof c k q') sb2.cofactors with hcofs2
  set v1 : ℕ → ℕ → Ymm := fun f ↦ e1 ([0, 1, 2, 4].getD f 0) with hv1
  set v2 : ℕ → ℕ → Ymm := fun f ↦ e2 ([0, 1, 2, 4].getD f 0) with hv2
  set st1 := (extendGroup v1).foldl (SkipBlock.firstOutput half w1) (sb1.acc, sb1.factors) with hst1
  set st2 := (extendGroup v2).foldl (SkipBlock.firstOutput half w2) (sb2.acc, sb2.factors) with hst2
  have hacc1 : (sb1.runGroup half w1).acc = (List.range 4).foldl (fun acc k ↦
      (extendGroup fun c ↦ cofs1 c k).foldl (SkipBlock.secondOutput half k st1.2) acc) st1.1 := rfl
  have hacc2 : (sb2.runGroup half w2).acc = (List.range 4).foldl (fun acc k ↦
      (extendGroup fun c ↦ cofs2 c k).foldl (SkipBlock.secondOutput half k st2.2) acc) st2.1 := rfl
  -- The first pass's outputs are the same.
  have hget : ∀ f, [0, 1, 2, 4].getD f 0 < 5 := fun f ↦ by
    rcases f with _ | _ | _ | _ | f <;> simp
  have hL : extendGroup v1 = extendGroup v2 := by
    rw [extendGroup_eq, extendGroup_eq]
    refine List.map_congr_left fun i _ ↦ Prod.ext rfl (funext fun f ↦ funext fun s ↦ ?_)
    exact extendAt_congr (fun q hq ↦ by simp only [hv1, hv2, he _ (hget f) q hq]) i
  rw [hacc1, hacc2]
  refine second_pass_rel hh (fun i hi ↦ ?_) (fun c hc k hk q hq ↦ ?_) ?_
  · -- The factors: every output's, the same on both sides.
    rw [hst1, hst2, hL, foldl_firstOutput, foldl_firstOutput]
    have hdet : ∀ (fac : ℕ → Ymm × Ymm), ((extendGroup v2).foldl (fun (f : ℕ → Ymm × Ymm) o ↦
        Function.update f o.1 (o.2 2, o.2 3)) fac) i =
        (fun s ↦ extendAt (· ^^^ ·) (fun q ↦ v2 2 q s) i, fun s ↦ extendAt (· ^^^ ·) (fun q ↦ v2 3 q s) i) :=
      fun fac ↦ foldl_update_det Prod.fst (fun o : ℕ × (ℕ → Ymm) ↦ (o.2 2, o.2 3))
        (fun i ↦ (fun s ↦ extendAt (· ^^^ ·) (fun q ↦ v2 2 q s) i,
          fun s ↦ extendAt (· ^^^ ·) (fun q ↦ v2 3 q s) i)) _
        (fun o ho ↦ by
          obtain ⟨_, hval⟩ := mem_extendGroup ho
          ext s <;> simp [hval]) fac i
        (by rw [extendGroup_fst, extendIndices_perm.mem_iff]; exact List.mem_range.2 hi)
    simp only [hdet]
  · -- The cofactors: written before they are read.
    rw [hcofs1, hcofs2, foldl_cofactors vals1 sb1.cofactors hc hk hq,
      foldl_cofactors vals2 sb2.cofactors hc hk hq]
    simp only [hvals1, hvals2, he 0 (by omega) q hq, he 1 (by omega) q hq, he 3 (by omega) q hq]
    split
    · exact cofactor_congr _ _ (hw 0 (by omega)) (hw 1 (by omega)) k
    · exact cofactor_congr _ _ (hw 2 (by omega)) (hw 3 (by omega)) k
  · -- The first pass's sums.
    rw [hst1, hst2, hL, foldl_firstOutput, foldl_firstOutput]
    refine foldl_rel AccEq
      (fun acc o ↦ Function.update acc (slot half o.1) (firstRow w1 o (acc (slot half o.1))))
      (fun acc o ↦ Function.update acc (slot half o.1) (firstRow w2 o (acc (slot half o.1))))
      (extendGroup v2) (fun o ho a b hab ↦ ?_) _ _ hacc
    have hi65 := (mem_extendGroup ho).1
    refine hab.update (slot_lt hh hi65) fun k hk ↦ ?_
    simp only [firstRow, hab _ (slot_lt hh hi65) k hk]
    split
    · rw [hw 4 (by omega) k (by omega)]
    · rfl

end

end ProverAsm.Model.KeccakGkr.Clmul
