module

public import ProverX64V3Clmul.Whir.Project.Body.PatFacts
public import ProverX64V3Clmul.Whir.LanesDot.Terms
public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Contract
public import ProverAsm.Model.Whir.StackOpen.ProjectFinish
import ProverAsm.Model.RingSwitch.Bits

/-!
# The closure of `Terms::project`: the finish in the model

- `e3`, `acW`: an element as three words; the six words of the unreduced sum of `n` products. `red_acW`: reduced, they are the limbs of the sum.
- `rowC`, `rowP`, `rowR`: the row before pattern `p`, after `i` of its claims, and after `w` of the ring's terms. `finish_rows`: the last one is `Projection.finish`. `claimStep_eq`: a claim adds `cSum`.
- `kbit`: bit `b` of word `w` of the transposed sums, after the elements below `i`, and element `i` for the words below `n`. `Cur`: the bits of a limb that are left; `Cur.step`: the lowest one is taken.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverX64V3Clmul.Whir.LanesDot (dotU uW uW_xor uW_zero toE_dotU)
open ProverX64V3Clmul.KeccakGkr.RowsSums (half coef half_xor half_clmul wd)
open ProverAsm.Field.Lanes (red pl ph red_xor mul_c0 mul_c1 mul_c2 lw0 lw1 lw2)
open ProverAsm.Model.Whir.StackOpen

@[expose] public section

/-! ## The definitions -/

/-- An element as three words. -/
def e3 (e : E) : F192 := ⟨limb e 0, limb e 1, limb e 2⟩

/-- Word `i < 6` of the unreduced sum of the first `n` products: the low and the high word of each coefficient. -/
def acW (F G : Nat → E) (n i : Nat) : BitVec 64 := uW (dotU (fun j ↦ e3 (F j)) (fun j ↦ e3 (G j)) n) i

section
variable (y : Project.Lay) (Q : Projection)

/-- The claim's range inside the projection's. -/
def cLo (c : Nat) : Nat := max (y.T.ranges.getD c (0, 0)).1 Q.start
def cHi (c : Nat) : Nat := min (y.T.ranges.getD c (0, 0)).2 (Q.start + Q.len)
def cF (c i : Nat) : E := y.T.gamma.getD (c * y.T.nBlocks + cLo y Q c + i) 0
def cG (p c i : Nat) : E := Q.q.getD (p * Q.len + (cLo y Q c - Q.start) + i) 0
/-- The claim's sum. -/
def cSum (p c : Nat) : E := ∑ i ∈ Finset.range (cHi y Q c - cLo y Q c), cF y Q c i * cG y Q p c i

/-- A claim's step. -/
def claimStep (p : Nat) (row : Array E) (c : Nat) : Array E :=
  let rc := y.T.ranges.getD c (0, 0)
  let lo := max rc.1 (Q.start, Q.start + Q.len).1
  let hi := min rc.2 (Q.start, Q.start + Q.len).2
  if lo < hi then
    let gamma := (y.T.gamma.extract (c * y.T.nBlocks) ((c + 1) * y.T.nBlocks)).extract lo hi
    let q := Q.q.extract (p * Q.len + (lo - (Q.start, Q.start + Q.len).1)) (p * Q.len + (hi - (Q.start, Q.start + Q.len).1))
    row.modify c (· + rangeSum gamma q)
  else row

/-- The row before pattern `p`, and after `i` of its claims. -/
def rowP (p : Nat) : Array E := (y.T.patterns.zipIdx.take p).foldl (fun row pp ↦ pp.1.claims.foldl (claimStep y Q pp.2) row) (Array.replicate y.T.nTerms 0)
def rowC (p i : Nat) : Array E := ((y.pat p).claims.take i).foldl (claimStep y Q p) (rowP y Q p)

/-- The ring's terms. -/
def ksW (w : Nat) : K := (transposeSHat Q.sigmas).getD w 0
def rowR (w : Nat) : Array E := (List.range w).foldl (fun row w ↦ row.modify (y.ring.first + w) (· + ofK (ksW Q w))) (rowP y Q y.P)

end

/-- Bit `b` of word `w` of the transposed sums `S`, after the elements below `i`, and element `i` for the words below `n`. -/
def kbit (S : Nat → E) (i n w b : Nat) : Bool := eBit (S b) w && (decide (b < i) || (decide (b = i) && decide (w < n)))

/-- **The bits from `j` on of limb `l`** of element `i`. -/
def Cur (S : Nat → E) (i l j : Nat) (x : BitVec 64) : Prop := ∀ b < 64, x.getLsbD b = (decide (j ≤ b) && eBit (S i) (64 * l + b))

end

public section

/-! ## The sums of products -/

theorem limb_e3 (e : E) {l : Nat} (hl : l < 3) : KeccakGkr.RowsSums.limb (e3 e) l = limb e l := by interval_cases l <;> rfl

theorem toE_e3 (e : E) : (e3 e).toE = e := limb_ext fun _ hl ↦ (FoldMsg.limb_toE _ _).trans (limb_e3 e hl)

theorem acW_zero (F G : Nat → E) {i : Nat} (hi : i < 6) : acW F G 0 i = 0 := uW_zero hi

theorem red_mulU (a b : F192) {l : Nat} (hl : l < 3) : red (uW (mulUnreduced a b) (2 * l)) (uW (mulUnreduced a b) (2 * l + 1)) = limb (a.toE * b.toE) l := by
  have e : ∀ x y : BitVec 64, half false (BitVec.clmul x y) = pl x y ∧ half true (BitVec.clmul x y) = ph x y := fun x y ↦ ⟨rfl, rfl⟩
  have h1 : ∀ h : Bool, ∀ u, uW u (2 * l + h.toNat) = half h (coef u l) := fun h u ↦ by
    unfold uW; cases h <;> simp [show (2 * l + 1) / 2 = l by omega, show (2 * l + 1) % 2 = 1 by omega]
  rw [show uW (mulUnreduced a b) (2 * l) = half false (coef (mulUnreduced a b) l) from h1 false _, show uW (mulUnreduced a b) (2 * l + 1) = half true (coef (mulUnreduced a b) l) from h1 true _, mulUnreduced_eq]
  have q0 : lw0 a.toE = a.c0 ∧ lw1 a.toE = a.c1 ∧ lw2 a.toE = a.c2 := ⟨rfl, rfl, rfl⟩
  have q1 : lw0 b.toE = b.c0 ∧ lw1 b.toE = b.c1 ∧ lw2 b.toE = b.c2 := ⟨rfl, rfl, rfl⟩
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · show _ = lw0 (a.toE * b.toE)
    rw [mul_c0]
    simp only [coef, ite_true, half_xor, (e _ _).1, (e _ _).2, q0, q1]
    congr 1 <;> ac_rfl
  · show _ = lw1 (a.toE * b.toE)
    rw [mul_c1]
    simp only [coef, ite_true, Nat.one_ne_zero, ite_false, half_xor, (e _ _).1, (e _ _).2, q0, q1]
    congr 1 <;> ac_rfl
  · show _ = lw2 (a.toE * b.toE)
    rw [mul_c2]
    simp only [coef, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false, half_xor, (e _ _).1, (e _ _).2, q0, q1]

/-- **The sum's words, reduced, are its limbs.** -/
theorem red_acW (F G : Nat → E) {l : Nat} (hl : l < 3) : ∀ n, red (acW F G n (2 * l)) (acW F G n (2 * l + 1)) = limb (∑ i ∈ Finset.range n, F i * G i) l
  | 0 => by rw [acW_zero F G (by omega), acW_zero F G (by omega), Finset.range_zero, Finset.sum_empty, limb_zero]; simp [ProverAsm.Field.Lanes.red_def]
  | n + 1 => by
    have h : ∀ i, acW F G (n + 1) i = acW F G n i ^^^ uW (mulUnreduced (e3 (F n)) (e3 (G n))) i := fun i ↦ uW_xor _ _ _
    rw [h, h, red_xor, red_acW F G hl n, red_mulU _ _ hl, toE_e3, toE_e3, Finset.sum_range_succ, limb_add]

/-! ## The rows -/

section
variable {y : Project.Lay} {Q : Projection}

theorem rowP_zero : rowP y Q 0 = Array.replicate y.nT 0 := rfl
theorem rowC_zero (p : Nat) : rowC y Q p 0 = rowP y Q p := rfl

theorem rowC_succ {p i : Nat} (hi : i < (y.pat p).claims.length) : rowC y Q p (i + 1) = claimStep y Q p (rowC y Q p i) ((y.pat p).claims.getD i 0) := by
  unfold rowC
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append, List.getD_eq_getElem _ _ hi]; rfl

theorem rowC_last {p : Nat} (hp : p < y.P) : rowC y Q p (y.pat p).claims.length = rowP y Q (p + 1) := by
  have hl : p < y.T.patterns.zipIdx.length := by rw [List.length_zipIdx]; exact hp
  have e : y.T.patterns.zipIdx[p] = (y.pat p, p) := by
    rw [List.getElem_zipIdx, Nat.zero_add]; congr 1; exact (List.getD_eq_getElem _ _ hp).symm
  unfold rowC rowP
  rw [List.take_length, List.take_add_one, List.getElem?_eq_getElem hl, e, List.foldl_append]; rfl

theorem rowR_zero : rowR y Q 0 = rowP y Q y.P := rfl
theorem rowR_succ (w : Nat) : rowR y Q (w + 1) = (rowR y Q w).modify (y.ring.first + w) (· + ofK (ksW Q w)) := by
  unfold rowR; rw [List.range_succ, List.foldl_append]; rfl

/-- **The finish, row by row**, of a projection that `flush` makes `Q`. -/
theorem finish_rows {P : Projection} (hQ : P.flush = Q) (h1 : y.T.rings.length = 1) (hs : Q.sigmas.size = 64) : P.finish y.T (Array.replicate y.T.nTerms 0) = rowR y Q degreeE := by
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp h1
  have e1 : y.ring = r := by unfold Project.Lay.ring; rw [hr]; rfl
  have e2 : Q.sigmas.extract (0 * rows) ((0 + 1) * rows) = Q.sigmas := by
    rw [show 0 * rows = 0 by decide, show (0 + 1) * rows = Q.sigmas.size by rw [hs]; decide]; exact Array.extract_size
  have e3 : y.T.patterns.zipIdx.take y.P = y.T.patterns.zipIdx := List.take_of_length_le (by simp [Project.Lay.P])
  unfold Projection.finish rowR rowP ksW
  rw [hQ, hr, e1, e3]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  rw [e2]; rfl

theorem claimStep_eq {p c : Nat} (row : Array E) (hg : (c + 1) * y.T.nBlocks ≤ y.T.gamma.size) (hl : Q.start + Q.len ≤ y.T.nBlocks) (hq : (p + 1) * Q.len ≤ Q.q.size) :
    claimStep y Q p row c = if cLo y Q c < cHi y Q c then row.modify c (· + cSum y Q p c) else row := by
  show (if cLo y Q c < cHi y Q c then _ else row) = _
  refine if_ctx_congr Iff.rfl (fun h ↦ ?_) fun _ ↦ rfl
  have h1 : cHi y Q c ≤ Q.start + Q.len := Nat.min_le_right _ _
  have h2 : Q.start ≤ cLo y Q c := Nat.le_max_right _ _
  rw [Nat.succ_mul] at hg hq
  have e : rangeSum ((y.T.gamma.extract (c * y.T.nBlocks) ((c + 1) * y.T.nBlocks)).extract (cLo y Q c) (cHi y Q c))
      (Q.q.extract (p * Q.len + (cLo y Q c - Q.start)) (p * Q.len + (cHi y Q c - Q.start))) = cSum y Q p c := by
    rw [rangeSum_eq]
    have hz : ((y.T.gamma.extract (c * y.T.nBlocks) ((c + 1) * y.T.nBlocks)).extract (cLo y Q c) (cHi y Q c)).size = cHi y Q c - cLo y Q c := by
      simp only [Array.size_extract, Nat.succ_mul]; omega
    rw [hz]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := Finset.mem_range.mp hi
    congr 1
    · rw [show cHi y Q c = cLo y Q c + (cHi y Q c - cLo y Q c) by omega, ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hi (by simp only [Array.size_extract, Nat.succ_mul]; omega),
        Nat.succ_mul, ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ (by omega) hg]
      unfold cF; rw [Nat.add_assoc]
    · rw [show p * Q.len + (cHi y Q c - Q.start) = p * Q.len + (cLo y Q c - Q.start) + (cHi y Q c - cLo y Q c) by omega, ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hi (by omega)]
      rfl
  exact congrArg (fun s ↦ row.modify c (· + s)) e

theorem claimStep_size (p : Nat) (row : Array E) (c : Nat) : (claimStep y Q p row c).size = row.size := by
  unfold claimStep; dsimp only; split <;> simp

theorem foldl_size {α : Type} (f : Array E → α → Array E) (hf : ∀ r a, (f r a).size = r.size) : ∀ (l : List α) (r : Array E), (l.foldl f r).size = r.size
  | [], _ => rfl
  | a :: l, r => by rw [List.foldl_cons, foldl_size f hf l, hf]

theorem rowP_size (p : Nat) : (rowP y Q p).size = y.nT := by
  unfold rowP
  rw [foldl_size _ (fun r a ↦ foldl_size _ (fun r a ↦ claimStep_size _ r a) _ _)]; simp [Project.Lay.nT]
theorem rowC_size (p i : Nat) : (rowC y Q p i).size = y.nT := by
  unfold rowC; rw [foldl_size _ (fun r a ↦ claimStep_size _ r a), rowP_size]
theorem rowR_size (w : Nat) : (rowR y Q w).size = y.nT := by
  unfold rowR; rw [foldl_size _ (fun r a ↦ by simp), rowP_size]

end

/-! ## The bits -/

section
variable {S : Nat → E} {i l j n n' w b : Nat} {x : BitVec 64}

theorem kbit_start : kbit S 0 0 w b = false := by simp [kbit]

theorem kbit_row (hw : w < 192) : kbit S i 192 w b = kbit S (i + 1) 0 w b := by
  unfold kbit
  rcases Nat.lt_trichotomy b i with h | h | h
  · simp [h, show b < i + 1 by omega]
  · simp [h, hw]
  · simp [show ¬ b < i by omega, show ¬ b = i by omega, show ¬ b < i + 1 by omega]

theorem kbit_end (hb : b < 64) : kbit S 64 0 w b = eBit (S b) w := by simp [kbit, hb]

/-- Zero bits change nothing. -/
theorem kbit_skip (h : n ≤ n') (hz : ∀ w, n ≤ w → w < n' → eBit (S i) w = false) (w b : Nat) : kbit S i n w b = kbit S i n' w b := by
  unfold kbit
  by_cases hb : b = i
  · subst hb
    by_cases h1 : n ≤ w ∧ w < n'
    · rw [hz w h1.1 h1.2]; rfl
    · rw [show decide (w < n) = decide (w < n') by rw [decide_eq_decide]; omega]
  · simp [hb]

/-- **A bit is set** in its word. -/
theorem kbit_set {v : BitVec 64} (hi : i < 64) (hv : ∀ b < 64, v.getLsbD b = kbit S i n w b) (h1 : eBit (S i) n = true) :
    ∀ b < 64, (if w = n then v ||| 1#64 <<< i else v).getLsbD b = kbit S i (n + 1) w b := fun b hb ↦ by
  by_cases h : w = n
  · subst h
    rw [ite_eq_left rfl, BitVec.getLsbD_or, hv b hb, show (1#64 <<< i).getLsbD b = decide (b = i) by
      rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]; simp only [hb, decide_true, Bool.true_and]
      by_cases e : b = i
      · simp [e]
      · simp only [e, decide_false, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not]; omega]
    unfold kbit
    by_cases e : b = i
    · subst e; simp [h1]
    · simp [e]
  · rw [ite_eq_right h, hv b hb]
    unfold kbit
    rw [show decide (w < n) = decide (w < n + 1) by rw [decide_eq_decide]; omega]

theorem eBit_limb (v : E) (hl : l < 3) (hb : b < 64) : eBit v (64 * l + b) = (limb v l).getLsbD b := by
  unfold eBit
  rw [show (64 * l + b) / 64 = l by omega, show (64 * l + b) % 64 = b by omega]
  rw [K.testBit_lane_toNat]
  interval_cases l <;> rfl

theorem Cur.start (hl : l < 3) : Cur S i l 0 (limb (S i) l) := fun b hb ↦ by rw [eBit_limb _ hl hb]; simp

/-- No bit is left. -/
theorem Cur.zero (h : Cur S i l j 0) (w b : Nat) : kbit S i (64 * l + j) w b = kbit S i (64 * l + max j 64) w b := kbit_skip (by omega) (fun w h1 h2 ↦ by
  have := h (w - 64 * l) (by omega)
  rw [show 64 * l + (w - 64 * l) = w by omega] at this
  simpa [show j ≤ w - 64 * l by omega] using this.symm) w b

/-- **The lowest bit that is left**, and the ones after it. -/
theorem Cur.step (h : Cur S i l j x) (h0 : x ≠ 0) : ∃ c < 64, j ≤ c ∧ UnOp.apply .ctz .W64 x = BitVec.ofNat 64 c ∧ eBit (S i) (64 * l + c) = true ∧
    (∀ w b, kbit S i (64 * l + j) w b = kbit S i (64 * l + c) w b) ∧ Cur S i l (c + 1) (x &&& (x - 1#64)) := by
  have hc : x.ctz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr h0
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero h0
  have h2 := h _ hc
  rw [h1] at h2
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hlow : ∀ b < x.ctz.toNat, x.getLsbD b = false := fun b hb ↦ BitVec.getLsbD_false_of_lt_ctz hb
  refine ⟨x.ctz.toNat, hc, h2.1, ?_, h2.2, fun w b ↦ kbit_skip (by omega) (fun w h3 h4 ↦ ?_) w b, fun b hb ↦ ?_⟩
  · show BitVec.setWidth 64 (BitVec.setWidth 64 x).ctz = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have := h (w - 64 * l) (by omega)
    rw [hlow _ (by omega), show 64 * l + (w - 64 * l) = w by omega] at this
    simpa [show j ≤ w - 64 * l by omega] using this.symm
  · rw [ProverAsm.Model.RingSwitch.getLsbD_and_sub_one h0, h b hb]
    rcases Nat.lt_trichotomy b x.ctz.toNat with h3 | h3 | h3
    · have := h b hb
      rw [hlow b h3] at this
      rw [← this]; simp [show ¬ x.ctz.toNat + 1 ≤ b by omega]
    · subst h3; simp
    · simp [show j ≤ b by omega, show x.ctz.toNat + 1 ≤ b by omega, show b ≠ x.ctz.toNat by omega]

/-- **The transposed sums' words.** -/
theorem ks_of_bits {Q : Projection} {v : BitVec 64} (hw : w < 192) (h : ∀ b < 64, v.getLsbD b = kbit (fun i ↦ Q.sigmas.getD i 0) 64 0 w b) : v = (ksW Q w).lane.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e := testBit_transposeSHat Q.sigmas w b hw hb
  unfold ksW
  generalize (transposeSHat Q.sigmas).getD w 0 = z at e ⊢
  rw [h b hb, kbit_end hb]
  show eBit (Q.sigmas.getD b 0) w = _
  rw [← e, K.testBit_lane_toNat]; rfl

end

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
