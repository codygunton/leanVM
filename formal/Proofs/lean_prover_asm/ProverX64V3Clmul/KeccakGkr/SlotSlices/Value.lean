module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Job
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Enter
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Elem
public import ProverAsm.Model.KeccakGkr.Open.SlotSlices
import ProverAsm.Runtime.Reduce

/-!
# `slot_slices`' vectors add up to the model's `slotSlices`

- `TaskEnv.Model`: the environment holds the model's data: the committed block, the low table's `BitFold`, the high table.
- `sums_byte`: the 64 sums are the model's `BitFold::fold_columns` of the window's columns.
- `val_delta`: what task `t` adds. `slots_total`: the workers' vectors add up, in `E`, to `slotSlices`.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Model.KeccakGkr (BitFold Shape slotSlices bitTranspose64Bytes)
open LeanVM.Prover (eqTable)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (wb trByte)

@[expose] public section

/-- **The environment holds the model's data**: `committed`, the shape's sizes, and the tables of the step point `point`. -/
structure TaskEnv.Model (v : TaskEnv) (sh : Shape) (committed : Array K) (point : List E) : Prop where
  cnt : v.cnt = 2 ^ sh.slotLog
  n : v.n = sh.n
  fit : 2 ^ sh.slotLog * sh.n < 2 ^ 64
  cl : 2 ^ sh.slotLog * sh.n ≤ v.cl
  hl : sh.n >>> 8 ≤ v.hl
  f48 : v.f48 = 32
  f40 : v.f40 = 768
  cb : ∀ i, v.cb i = ((committed.getD (i / 8) 0).lane >>> (8 * (i % 8)).toUInt64).toUInt8
  hb : ∀ i, v.hb i = ProverAsm.Mle.byteOf ((eqTable (point.drop 8)).getD (i / 24) 0) (i % 24)
  nibs : v.nibs = (ProverAsm.Mle.bitFoldNew (eqTable (point.take 8))).nibbles

end

public section

/-- **The model's environment fits the job's tasks**, `256` rows of one slot each. -/
theorem TaskEnv.Model.fits {v : TaskEnv} {sh : Shape} {committed : Array K} {point : List E} (h : v.Model sh committed point) :
    v.Fits (2 ^ sh.slotLog) ((sh.n >>> 8) * 2 ^ sh.slotLog) where
  cnt := h.cnt
  n48 := h.f48
  n40 := h.f40
  high t ht := by rw [h.cnt]; exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ht) h.hl
  win t ht := by
    have h1 : t / 2 ^ sh.slotLog < sh.n >>> 8 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ht
    have h2 : t % 2 ^ sh.slotLog < 2 ^ sh.slotLog := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h3 : sh.n >>> 8 * 256 ≤ sh.n := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
    have h4 := Nat.mul_le_mul_right sh.n (Nat.succ_le_of_lt h2)
    have h5 := h.cl
    rw [Nat.succ_mul] at h4
    rw [h.cnt, h.n]
    omega

/-! ## The sums -/

/-- **The 64 sums are the model's fold of the columns.** -/
theorem sums_byte {ws : Array E} (hws : ws.size = 256) {inp : Nat → UInt8} {cols : Array (Array UInt8)} (hsz : cols.size = 32)
    (hc : ∀ g < 32, ∀ z < 64, (cols.getD g #[]).getD z 0 = colB inp g z) {z i : Nat} (hz : z < 64) (hi : i < 24) :
    sumB (ProverAsm.Mle.bitFoldNew ws).nibbles inp (24 * z + i) = ProverAsm.Mle.byteOf (((BitFold.new ws).foldColumns cols).getD z 0) i := by
  unfold sumB wb trByte
  rw [show (24 * z + i) % 24 / 8 = i / 8 by omega, show (24 * z + i) / 24 = z by omega, show (24 * z + i) % 8 = i % 8 by omega,
    show (512 * (i / 8) + 8 * z + i % 8) / 512 = i / 8 by omega, show (512 * (i / 8) + 8 * z + i % 8) % 512 / 256 = z / 32 by omega,
    show (512 * (i / 8) + 8 * z + i % 8) % 256 % 8 = i % 8 by omega, show (512 * (i / 8) + 8 * z + i % 8) % 256 / 8 = z % 32 by omega,
    ProverAsm.Mle.columnAcc_byte _ _ _ (by omega) (by omega) (by omega), show 32 * (z / 32) + z % 32 = z by omega, show 8 * (i / 8) + i % 8 = i by omega,
    ProverAsm.Model.KeccakGkr.foldColumns_getD _ _ hz, hsz]
  show ProverAsm.Mle.byteOf _ i = _
  congr 1
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg : g < 32 := Finset.mem_range.1 hg
  rw [ProverAsm.Model.KeccakGkr.tables_new_getD, ite_eq_left (by rw [hws]; omega), hc g hg z hz, ProverAsm.Mle.byteSums_getD _ (UInt8.toNat_lt _)]

/-! ## A task -/

variable {v : TaskEnv} {sh : Shape} {committed : Array K} {point : List E}

/-- The columns that the model's task `t` folds. -/
@[expose] def colsM (sh : Shape) (committed : Array K) (t : Nat) : Array (Array UInt8) := Array.ofFn (n := 32) fun g ↦
  bitTranspose64Bytes (ProverAsm.Model.KeccakGkr.leBytes fun x ↦
    (committed.getD (t % 2 ^ sh.slotLog * sh.n + t / 2 ^ sh.slotLog * 256 + 8 * g.val + x) 0).lane)

/-- What the model's task `t` adds to its slot's slice `z`. -/
@[expose] def taskE (sh : Shape) (committed : Array K) (point : List E) (t z : Nat) : E :=
  (eqTable (point.drop 8)).getD (t / 2 ^ sh.slotLog) 0 * ((BitFold.new (eqTable (point.take 8))).foldColumns (colsM sh committed t)).getD z 0

theorem cols_eq (hM : v.Model sh committed point) {t : Nat} (ht : t < (sh.n >>> 8) * 2 ^ sh.slotLog) {g z : Nat} (hg : g < 32) :
    ((colsM sh committed t).getD g #[]).getD z 0 = colB (v.inp t) g z := by
  have hpos : 0 < 2 ^ sh.slotLog := Nat.two_pow_pos _
  have h1 : t % 2 ^ sh.slotLog < 2 ^ sh.slotLog := Nat.mod_lt _ hpos
  have h2 : t / 2 ^ sh.slotLog < sh.n / 256 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rwa [Nat.shiftRight_eq_div_pow] at ht
  have hbase : v.base t = t % 2 ^ sh.slotLog * sh.n + t / 2 ^ sh.slotLog * 256 := by
    unfold TaskEnv.base
    rw [hM.cnt, hM.n]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt hM.fit))
    have := Nat.mul_le_mul_right sh.n (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega
  have e : ProverAsm.Model.KeccakGkr.leBytes (fun x ↦ (committed.getD (t % 2 ^ sh.slotLog * sh.n + t / 2 ^ sh.slotLog * 256 + 8 * g + x) 0).lane) =
      Array.ofFn (n := 64) fun i ↦ v.inp t (64 * g + i.val) := by
    unfold ProverAsm.Model.KeccakGkr.leBytes
    refine congrArg Array.ofFn (funext fun i ↦ ?_)
    have hi := i.isLt
    unfold TaskEnv.inp
    rw [hM.cb, hbase]
    generalize t % 2 ^ sh.slotLog * sh.n + t / 2 ^ sh.slotLog * 256 = b
    rw [show (8 * b + (64 * g + i.val)) / 8 = b + 8 * g + i.val / 8 by omega, show (8 * b + (64 * g + i.val)) % 8 = i.val % 8 by omega]
  unfold colsM colB
  rw [ProverAsm.Model.KeccakGkr.getD_ofFn_lt _ hg]
  exact congrArg (fun a ↦ (bitTranspose64Bytes a).getD z 0) e

/-- **What task `t` adds, in `E`.** -/
theorem val_delta (hM : v.Model sh committed point) (hpt : 8 ≤ point.length) {t : Nat} (ht : t < (sh.n >>> 8) * 2 ^ sh.slotLog) (j : Nat) :
    valE (v.delta t) j = if j / 64 = t % 2 ^ sh.slotLog then taskE sh committed point t (j % 64) else 0 := by
  have hws : (eqTable (point.take 8)).size = 256 := by
    rw [ProverAsm.Model.KeccakGkr.size_eqTable, List.length_take, Nat.min_eq_left hpt]
    rfl
  by_cases h : j / 64 = t % 2 ^ sh.slotLog
  · rw [ite_eq_left h]
    have e : valE (v.delta t) j = valE (prodB v.hb (t / v.cnt) (sumB v.nibs (v.inp t))) (j % 64) := valE_congr fun i hi ↦ by
      unfold TaskEnv.delta
      rw [show (48 * j + i) / 3072 = j / 64 by omega, hM.cnt, ite_eq_left h, show (48 * j + i) % 3072 = 48 * (j % 64) + i by omega]
    rw [e, hM.cnt, hM.nibs]
    refine val_prod (fun i hi ↦ ?_) fun i hi ↦
      sums_byte hws (by simp [colsM]) (fun g hg z _ ↦ cols_eq hM ht hg) (Nat.mod_lt _ (by decide)) hi
    rw [hM.hb, show (24 * (t / 2 ^ sh.slotLog) + i) / 24 = t / 2 ^ sh.slotLog by omega, show (24 * (t / 2 ^ sh.slotLog) + i) % 24 = i by omega]
  · rw [ite_eq_right h, ← valE_zero j]
    refine valE_congr fun i hi ↦ ?_
    unfold TaskEnv.delta
    rw [show (48 * j + i) / 3072 = j / 64 by omega, hM.cnt, ite_eq_right h]

/-! ## The claims, and the workers -/

theorem valE_runs (δ : Nat → Nat → UInt8) (j : Nat) : ∀ (n t : Nat) (a : Nat → UInt8),
    valE (runs δ n t a) j = ProverAsm.Runtime.fold (· + ·) (valE a j) ((List.range' t n).map fun t ↦ valE (δ t) j)
  | 0, _, _ => rfl
  | n + 1, t, a => by
    rw [runs, valE_runs δ j n, valE_xor]
    rfl

theorem valE_acc (δ : Nat → Nat → UInt8) (j : Nat) (ks : List Claim) : valE (accOf δ ks) j =
    ks.foldl (fun a c ↦ ProverAsm.Runtime.fold (· + ·) a ((List.range' c.start (c.stop - c.start)).map fun t ↦ valE (δ t) j)) 0 := by
  rw [← valE_zero j]
  unfold accOf
  generalize (fun _ ↦ 0 : Nat → UInt8) = a
  induction ks generalizing a with
  | nil => rfl
  | cons c ks ih => rw [List.foldl_cons, List.foldl_cons, ih, valE_runs]

/-- Entry `j` of the model's `slotSlices` is the sum of its tasks. -/
theorem slotSlices_tasks {j : Nat} (hj : j < 64 * 2 ^ sh.slotLog) : (slotSlices sh committed point).getD j 0 =
    ((List.range ((sh.n >>> 8) * 2 ^ sh.slotLog)).map fun t ↦ if j / 64 = t % 2 ^ sh.slotLog then taskE sh committed point t (j % 64) else 0).sum := by
  unfold slotSlices
  dsimp only
  rw [ProverAsm.Model.KeccakGkr.adds_foldl_getD (fun task ↦ ProverAsm.Model.KeccakGkr.adds_foldl fun z ↦ ProverAsm.Model.KeccakGkr.adds_modify _ _)
    (by rw [Array.size_replicate]; omega), ProverAsm.Model.KeccakGkr.getD_replicate_zero, zero_add]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rw [ProverAsm.Model.KeccakGkr.sum_range_list]
  by_cases h : j / 64 = t % 2 ^ sh.slotLog
  · rw [ite_eq_left h, Finset.sum_eq_single (j % 64)]
    · unfold taskE colsM
      exact ite_eq_left (by omega)
    · intro z hz hne
      have := Finset.mem_range.1 hz
      exact ite_eq_right (by omega)
    · intro h'; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by decide))) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have := Finset.mem_range.1 hz
    exact ite_eq_right (by omega)

/-- **The workers' vectors add up to the model's slices.** -/
theorem slots_total (hM : v.Model sh committed point) (hpt : 8 ≤ point.length) {T : Nat} {cs : List Claim}
    (ht : Tiles T 0 ((sh.n >>> 8) * 2 ^ sh.slotLog) cs) {j : Nat} (hj : j < 64 * 2 ^ sh.slotLog) :
    ((List.range T).map fun w ↦ valE (accOf v.delta (cs.filter (·.worker == w))) j).sum = (slotSlices sh committed point).getD j 0 := by
  have := Slots.total (op := (· + ·)) (e := (0 : E)) ⟨add_assoc, add_comm, zero_add⟩ (fun t ↦ valE (v.delta t) j) ht fun w _ ↦ valE_acc v.delta j _
  rw [slotSlices_tasks hj, List.sum_eq_foldl]
  refine this.trans ?_
  rw [ProverAsm.Runtime.fold, ← List.sum_eq_foldl]
  congr 1
  exact List.map_congr_left fun t h ↦ val_delta hM hpt (List.mem_range.1 h) j

#guard_axioms slots_total

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
