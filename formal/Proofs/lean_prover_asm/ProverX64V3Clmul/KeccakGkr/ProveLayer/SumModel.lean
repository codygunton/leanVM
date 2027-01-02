module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartJoin
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals

/-!
# The workers' sums of `pack_products_buckets`

- `uW`: the words of a vector of unreduced sums, as memory holds them; `uW_xor`; `SlotHolds.arr`: a full slot's;
- `accF`: the total after the first workers;
- `pack_sums`: the total of all workers, reduced, is the layer's `packProducts`, whichever worker ran which task.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Model.KeccakGkr
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Stage (layerView)
open ProverX64V3Clmul.KeccakGkr.RowsSums (coef coef_xor half_xor)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

set_option Elab.async false

@[expose] public section

/-- Word `n` of the unreduced sums `u`: six for each, a coefficient's low word first. -/
def uW (u : ℕ → F192Unreduced) (n : Nat) : Nat := (RowsSums.half (decide (n % 2 = 1)) (coef (u (n / 6)) (n % 6 / 2))).toNat

/-- **The total of the workers below `w`**, whose sums are `v`. -/
def accF (v : ℕ → ℕ → F192Unreduced) : ℕ → ℕ → F192Unreduced
  | 0 => zeroSums
  | w + 1 => fun n ↦ (accF v w n).xor (v w n)

/-- The tasks of some claims, in order. -/
def tasksOf (cs : List Claim) : List Nat := cs.flatMap fun c ↦ List.range' c.start (c.stop - c.start)

/-- What task `t` adds to sum `n`, reduced. -/
def termM (M : PartModel) (t n : Nat) : E := (M.wt t).toE * (elemW (rowsOf M.ord M.st (payloadsLoop (M.block t) fun _ ↦ partZero)) (n / 64) (n % 64)).toE

end

public section

theorem uW_lt (u : ℕ → F192Unreduced) (n : Nat) : uW u n < 2 ^ 64 := BitVec.isLt _

theorem uW_xor (u v : ℕ → F192Unreduced) (n : Nat) : uW (fun n ↦ (u n).xor (v n)) n = uW u n ^^^ uW v n := by
  unfold uW
  rw [coef_xor, half_xor, BitVec.toNat_xor]

theorem uW_zero (n : Nat) : uW zeroSums n = 0 := by
  have h : ∀ b : Bool, ∀ k : Nat, RowsSums.half b (coef ⟨0, 0, 0⟩ k) = 0 := fun b k ↦ by
    unfold coef
    split
    · cases b <;> rfl
    · split <;> cases b <;> rfl
  exact congrArg BitVec.toNat (h _ _)

/-- A full slot's sums as words. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Layer.Buckets.SlotHolds.arr {E : PartEnv} {i : Nat} {v : ℕ → F192Unreduced} {d : DataMem} (h : SlotHolds E i v d) : Arr 8 d (slotPlace d E i).sums 9216 (uW v) := fun n hn ↦ by
  have := h.2.1 (n / 6) (by omega) (n % 6) (Nat.mod_lt _ (by decide))
  rw [Prove.add_add_ofNat, show 48 * (n / 6) + 8 * (n % 6) = 8 * n by omega] at this
  have e : ((([(v (n / 6)).d0, (v (n / 6)).d1, (v (n / 6)).d2].getD (n % 6 / 2) 0) >>> (64 * (n % 6 % 2))).toNat % 2 ^ 64) = uW v n := by
    unfold uW RowsSums.half coef
    have h6 : n % 6 < 6 := Nat.mod_lt _ (by decide)
    have h2 : n % 2 = n % 6 % 2 := by omega
    rw [h2]
    generalize n % 6 = k at h6
    interval_cases k <;> simp
  rwa [e] at this

/-! ## The reduced sums -/

theorem accF_red (v : ℕ → ℕ → F192Unreduced) (n : Nat) : ∀ T, (accF v T n).reduce.toE = ∑ w ∈ Finset.range T, (v w n).reduce.toE
  | 0 => by rw [Finset.sum_range_zero]; exact toE_zero_unreduced
  | T + 1 => by rw [accF, toE_reduce_xor, accF_red v n T, Finset.sum_range_succ]

theorem task_red (M : PartModel) (s : ℕ → F192Unreduced) (t : Nat) {n : Nat} (hn : n < 1536) : (partTask M s t n).reduce.toE = (s n).reduce.toE + termM M t n := by
  unfold partTask termM
  rw [sumsLoop_eq, addTask, ite_eq_left (show n < 64 * 24 from hn), toE_reduce_xor]
  refine congrArg _ ((toE_mul _ _).trans ?_)
  rw [toE_toF]

theorem fold_red (M : PartModel) {n : Nat} (hn : n < 1536) : ∀ (l : List Nat) (s : ℕ → F192Unreduced), (l.foldl (partTask M) s n).reduce.toE = (s n).reduce.toE + (l.map fun t ↦ termM M t n).sum
  | [], s => by simp
  | t :: l, s => by rw [List.foldl_cons, fold_red M hn l, task_red M s t hn, List.map_cons, List.sum_cons, add_assoc]

theorem val_tasks (E : PartEnv) (M : PartModel) (ks : List Claim) : (partSlot E M).val ks = (tasksOf ks).foldl (partTask M) zeroSums := by
  unfold Layer.WSlot.val tasksOf
  rw [List.foldl_flatMap]
  rfl

theorem val_red (E : PartEnv) (M : PartModel) (ks : List Claim) {n : Nat} (hn : n < 1536) : ((partSlot E M).val ks n).reduce.toE = ((tasksOf ks).map fun t ↦ termM M t n).sum := by
  rw [val_tasks, fold_red M hn, show (zeroSums n).reduce.toE = 0 from toE_zero_unreduced, zero_add]

/-- A sum over the workers' tasks is the sum over all. -/
theorem sum_workers (f : Nat → E) {T : Nat} : ∀ cs : List Claim, (∀ c ∈ cs, c.worker < T) → ∑ w ∈ Finset.range T, ((tasksOf (cs.filter (·.worker == w))).map f).sum = ((tasksOf cs).map f).sum
  | [], _ => by simp [tasksOf]
  | c :: cs, h => by
    have ih := sum_workers f cs fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have hw : ∀ w, ((tasksOf ((c :: cs).filter (·.worker == w))).map f).sum = (if c.worker = w then ((List.range' c.start (c.stop - c.start)).map f).sum else 0) + ((tasksOf (cs.filter (·.worker == w))).map f).sum := fun w ↦ by
      by_cases e : c.worker = w
      · rw [List.filter_cons_of_pos (by simpa using e), ite_eq_left e]; simp [tasksOf]
      · rw [List.filter_cons_of_neg (by simpa using e), ite_eq_right e, zero_add]
    rw [Finset.sum_congr rfl fun w _ ↦ hw w, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (h c List.mem_cons_self))]
    simp [tasksOf]

theorem tiles_tasks {T n : Nat} : ∀ {a : Nat} {cs : List Claim}, Tiles T a n cs → tasksOf cs = List.range' a (n - a)
  | a, [], h => by
    have h : n ≤ a := h
    rw [Nat.sub_eq_zero_of_le h]; rfl
  | a, c :: cs, ⟨h1, h2, h3, _, h5⟩ => by
    have ih := tiles_tasks h5
    show List.range' c.start (c.stop - c.start) ++ tasksOf cs = _
    rw [ih, ← h1, show n - c.start = (c.stop - c.start) + (n - c.stop) by omega, ← List.range'_append_1, show c.start + (c.stop - c.start) = c.stop by omega]

/-- **The total of the workers' sums, reduced**: each task's share once. -/
theorem total_red (E : PartEnv) (M : PartModel) {T : Nat} {cs : List Claim} (h : Tiles T 0 M.tasks cs) {n : Nat} (hn : n < 1536) :
    (accF (fun w ↦ (partSlot E M).val (cs.filter (·.worker == w))) T n).reduce.toE = ∑ t ∈ Finset.range M.tasks, termM M t n := by
  rw [accF_red, Finset.sum_congr rfl fun w _ ↦ val_red E M _ hn, sum_workers _ _ fun c hc ↦ h.worker_lt c hc, tiles_tasks h, Nat.sub_zero, ← List.range_eq_range']
  generalize M.tasks = m
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section
variable [Kraken.Labels] {c : LCall} {P d : Nat} {V : WitLayer.WitV}

theorem view_nBlocks (N : Nums c P d) : (layerView c.w).shape.nBlocks = 2 ^ (P - 5) := by
  show 2 ^ c.w.shape.nLog / 512 = _
  rw [N.nLog, show P + 4 = P - 5 + 9 by have := N.low; omega, Nat.pow_add]
  exact Nat.mul_div_cancel _ (by decide)

theorem view_held (N : Nums c P d) : Layer.held (layerView c.w) = heldOf c.w.written (2 ^ (P - 5)) := by
  unfold Layer.held heldOf
  rw [view_nBlocks N]
  rfl

theorem view_rounds (N : Nums c P d) : (layerView c.w).rounds d = [12 - d, 24 - d] := by
  have h : (layerView c.w).shape.depth = 12 := N.depth
  unfold Layer.LayerWitness.rounds Layer.Shape.segments Layer.Shape.round
  rw [h]
  rfl

/-- A task's weight is the specification's. -/
theorem taskW_eq (N : Nums c P d) {t : Nat} (ht : t < c.tk P) : taskW (eqF c) c.w.written (2 ^ (P - 5)) t = (Layer.taskWeights (layerView c.w) 2 (eqTable (c.cl.point.drop (Layer.skipVars + 1)))).getD t 0 := by
  have hlen : (c.cl.point.drop 5).length = P - 4 := by rw [List.length_drop, N.point]; omega
  have h2 : 2 ^ (P - 4) = 2 * 2 ^ (P - 5) := by rw [show P - 4 = P - 5 + 1 by have := N.low; omega, Nat.pow_succ, Nat.mul_comm]
  have hle := held_le N.written
  have ht' : t < 2 * heldOf c.w.written (2 ^ (P - 5)) := ht
  have hpos : 0 < heldOf c.w.written (2 ^ (P - 5)) := by omega
  have hq : t / heldOf c.w.written (2 ^ (P - 5)) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr ht'
  have hr := Nat.mod_lt t hpos
  have e : ∀ i < 2 * 2 ^ (P - 5), (eqTable (c.cl.point.drop (Layer.skipVars + 1))).getD i 0 = eqF c i := fun i hi ↦ ProverAsm.Mle.eqTable_getD _ (by rw [show Layer.skipVars + 1 = 5 from rfl, hlen, h2]; exact hi)
  unfold Layer.taskWeights
  dsimp only
  rw [ProverAsm.Mle.getD_ofFn _ _ (show t < 2 * Layer.held (layerView c.w) by rw [view_held N]; exact ht')]
  dsimp only
  simp only [view_held N, view_nBlocks N, show (layerView c.w).written = c.w.written from rfl]
  unfold taskW sumF
  generalize t / heldOf c.w.written (2 ^ (P - 5)) = s at hq
  generalize t % heldOf c.w.written (2 ^ (P - 5)) = g at hr
  have hs : 2 ^ (P - 5) * s ≤ 2 ^ (P - 5) := by interval_cases s <;> omega
  split
  · rw [e _ (by omega)]
  · rw [Layer.sumRange_eq, Layer.sumRange_eq]
    exact Finset.sum_congr rfl fun j hj ↦ (e _ (by have := Finset.mem_range.mp hj; omega)).symm

/-- **A task's share is the specification's.** -/
theorem term_eq (N : Nums c P d) (W : WitM c P V) {t : Nat} (ht : t < c.tk P) (n : Nat) : termM (partM c P d V) t n =
    (Layer.taskWeights (layerView c.w) 2 (eqTable (c.cl.point.drop (Layer.skipVars + 1)))).getD t 0 *
      (elemW (rowsW (fun j ↦ c.cl.weights.toArray.getD j 0) (payloadsLoop (blocksOf (layerView c.w) (([12 - d, 24 - d] : List Nat).getD (t / heldOf c.w.written (2 ^ (P - 5))) 0) (t % heldOf c.w.written (2 ^ (P - 5)))) fun _ ↦ partZero)) (n / 64) (n % 64)).toE := by
  have hh := partM_held (c := c) (P := P) (d := d) (V := V) N.low
  have ht' : t < 2 * heldOf c.w.written (2 ^ (P - 5)) := ht
  have hpos : 0 < heldOf c.w.written (2 ^ (P - 5)) := by omega
  have hq : t / heldOf c.w.written (2 ^ (P - 5)) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr ht'
  have hr := Nat.mod_lt t hpos
  have hle := held_le N.written
  have hB : (partM c P d V).block t = blocksOf (layerView c.w) (([12 - d, 24 - d] : List Nat).getD (t / heldOf c.w.written (2 ^ (P - 5))) 0) (t % heldOf c.w.written (2 ^ (P - 5))) := by
    unfold PartModel.block
    rw [hh]
    funext i
    have hrd : (([12 - d, 24 - d] : List Nat).getD (t / heldOf c.w.written (2 ^ (P - 5))) 0) ≤ 24 := by
      generalize t / heldOf c.w.written (2 ^ (P - 5)) = s at hq
      (interval_cases s <;> simp); omega
    refine ((W.has _ hrd _ (Nat.lt_of_lt_of_le hr hle)).2 i).trans ?_
    show _ = BitVec.ofNat 64 (c.w.layer _ _ i).toNat
    simp
  unfold termM
  rw [hB, show ((partM c P d V).wt t).toE = taskW (eqF c) c.w.written (2 ^ (P - 5)) t from rfl, taskW_eq N ht]
  refine congrArg _ (congrArg (fun r ↦ (elemW r (n / 64) (n % 64)).toE) ?_)
  rw [show (partM c P d V).ord = fun g ↦ ordOf (digF c g) from funext fun g ↦ funext fun p ↦ partM_ord g p, show (partM c P d V).st = fun g ↦ startsOf (digF c g) from funext fun g ↦ funext fun p ↦ partM_st g p]
  funext r
  unfold Layer.Buckets.rowsOf rowsW digF wF
  rfl

/-- **The total, reduced, is the layer's sums of products per pack.** -/
theorem pack_sums (N : Nums c P d) (W : WitM c P V) (E : PartEnv) {cs : List Claim} (h : Tiles c.X.T 0 (c.tk P) cs) {q j : Nat} (hq : q < 32) (hj : j < 47) :
    (accF (fun w ↦ (partSlot E (partM c P d V)).val (cs.filter (·.worker == w))) c.X.T (48 * q + j)).reduce.toE = ((Layer.packProducts (layerView c.w) d c.cl).getD q #[]).getD j 0 := by
  have htk : (partM c P d V).tasks = c.tk P := partM_tasks N.low
  rw [total_red E _ (htk ▸ h) (by omega), htk, ← packProductsW_eq (layerView c.w) (fun r g k ↦ (c.w.layer r g k).toNat_lt)]
  unfold packProductsW
  dsimp only
  rw [Layer.getD_ofFn_lt _ (show q < Layer.blockPacks from hq)]
  dsimp only
  rw [Layer.getD_ofFn_lt _ (show j < LeanVM.Protocol.Verifier.productBits from hj)]
  dsimp only
  rw [toE_tasks _ _ _ (show 48 * q + j < 64 * 24 by omega) _ le_rfl, view_rounds N, view_held N]
  exact Finset.sum_congr rfl fun t ht ↦ term_eq N W (Finset.mem_range.mp ht) _

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.pack_sums
