module

public import ProverX64V3Clmul.Whir.FillStrips.Steps
public import ProverX64V3Clmul.Whir.FillStrips.Dedup
public import ProverX64V3Clmul.Whir.FillStrips.Scatter

/-!
# The sparse transform's first pass: a window's ten steps

- `denT`, `sprT`: the model's rest of the window, from a dense step and from a sparse one. `win_eq`: from the first step on it is the window's transform.
- `allSteps`: **the ten steps**, from the first one's start to the elements of the model in `data`.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverAsm.Model.Ntt (AdditiveNtt)
open ProverAsm.Model.Whir.Induce (transposeButterflyExt windowSparse windowDense transposeWindow)

@[expose] public section

/-- **The dense steps from `s` on.** -/
def denT (D : FillData) (w s : Nat) (T : Array E) : Array E := windowDense (AdditiveNtt.standard D.dim) (w <<< 10) D.dim 10 s T

/-- **The window's steps from `s` on**, sparse while the blocks are few. -/
def sprT (D : FillData) (w r s : Nat) (T : Array E) : Array E :=
  let q := windowSparse (AdditiveNtt.standard D.dim) (locL D w) (w <<< 10) D.dim 10 r s T
  denT D w q.2 q.1

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s s0 r : Nat} {g : Nat → BitVec 64} {T : Array E}

theorem denT_end : denT D w 10 T = T := rfl

theorem denT_step (hs : s < 10) (hT : T.size = 1024) : denT D w s T = denT D w (s + 1) ((List.range (2 ^ (9 - s))).foldl (bf D w s) T) := by
  have hD : D.dim = D.R + D.k + 10 := rfl
  unfold denT windowDense
  rw [show 10 - s = (10 - (s + 1)) + 1 by omega, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have e2 : D.dim - (D.dim - 1 - (s + 0)) = s + 1 := by omega
  have e3 : T.size / 2 ^ (D.dim - (D.dim - 1 - (s + 0))) = 2 ^ (9 - s) := by
    rw [e2, hT, show 1024 = 2 ^ (9 - s) * 2 ^ (s + 1) by rw [← Nat.pow_add, show 9 - s + (s + 1) = 10 by omega], Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have first : (List.range (T.size / 2 ^ (D.dim - (D.dim - 1 - (s + 0))))).foldl (fun data b ↦ transposeButterflyExt ((AdditiveNtt.standard D.dim).twiddle (D.dim - 1 - (s + 0)) (w <<< 10 / 2 ^ (D.dim - (D.dim - 1 - (s + 0))) + b)) data
      (b * 2 ^ (D.dim - (D.dim - 1 - (s + 0)))) (2 ^ (D.dim - (D.dim - 1 - (s + 0))) / 2)) T = (List.range (2 ^ (9 - s))).foldl (bf D w s) T := by
    rw [e3]
    congr 1
    funext T' j
    unfold bf bn
    rw [e2, show j * 2 ^ (s + 1) = 2 * j * 2 ^ s by rw [Nat.pow_succ]; ring, show 2 ^ (s + 1) / 2 = 2 ^ s by rw [Nat.pow_succ]; omega]; rfl
  show List.foldl _ ((List.range (T.size / 2 ^ (D.dim - (D.dim - 1 - (s + 0))))).foldl _ T) _ = _
  rw [first]
  congr 1
  funext T' i
  rw [show s + Nat.succ i = s + 1 + i by omega]

theorem sprT_end : sprT D w 0 10 T = T := rfl

theorem spr_eq (hs : s < 10) : windowSparse (AdditiveNtt.standard D.dim) (locL D w) (w <<< 10) D.dim 10 (r + 1) s T = if T.size < 2 * ((bls D w s).length <<< (s + 1)) then (T, s) else
    windowSparse (AdditiveNtt.standard D.dim) (locL D w) (w <<< 10) D.dim 10 r (s + 1) ((bls D w s).foldl (bf D w s) T) := by
  have e : (fun d b ↦ transposeButterflyExt ((AdditiveNtt.standard D.dim).twiddle (D.dim - 1 - s) ((w <<< 10) >>> (s + 1) + b)) d (2 * b * 2 ^ s) (2 ^ s)) = bf D w s := by
    funext T' j; unfold bf bn; rw [Nat.shiftRight_eq_div_pow]
  rw [windowSparse, ite_eq_left hs, e]; rfl

/-- A step whose blocks are more than half the window. -/
theorem sprT_dense (hs : s < 10) (hT : T.size = 1024) (hb : 1024 < 2 * ((bls D w s).length <<< (s + 1))) : sprT D w (r + 1) s T = denT D w s T := by
  unfold sprT
  rw [spr_eq hs, ite_eq_left (by rw [hT]; exact hb)]

theorem sprT_step (hs : s < 10) (hT : T.size = 1024) (hb : 2 * ((bls D w s).length <<< (s + 1)) ≤ 1024) : sprT D w (r + 1) s T = sprT D w r (s + 1) ((bls D w s).foldl (bf D w s) T) := by
  unfold sprT
  rw [spr_eq hs, ite_eq_right (by rw [hT]; omega)]

theorem fold_size {α : Type} (f : Array E → α → Array E) (hf : ∀ T a, (f T a).size = T.size) : ∀ (l : List α) (T : Array E), (l.foldl f T).size = T.size
  | [], _ => rfl
  | a :: l, T => (fold_size f hf l (f T a)).trans (hf T a)

/-- **The steps are the window's transform.** -/
theorem win_eq (hl : (D.own w).length = cnt' D w) : sprT D w 10 0 (scT D w (cnt' D w)) = D.win w := by
  unfold FillData.win transposeWindow scT
  rw [← hl, List.take_length]
  have e : (Array.replicate 1024 (0 : E)).size.log2 = 10 := by rw [Array.size_replicate]; decide
  rw [e]; rfl

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k Q : Nat} {st : MachineState} {f : Nat → BitVec 64}
variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S)
include hp h hb hS

/-- **The dense steps.** -/
theorem denseAll : ∀ r s T g st, s + r = 9 → s0 ≤ s → T.size = 1024 → AT2 A D c m S k b b1 b2 b3 d (cL s (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 s g ∧ DT A D c b1 b3 w f 0 T d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (denT D w s T) d) g st) st := by
  intro r
  induction r with
  | zero | succ r ih =>
    intro s T g st hr h0 hT hA
    have hs : s < 10 := by omega
    refine Eventually.bindR (denseStep hp h hb hS hs h0 hT hA) fun st1 h1 ↦ ?_
    rw [denT_step hs hT]
    rcases h1 with ⟨h9, g1, h1⟩ | ⟨rfl, g1, h1⟩
    · first
      | omega
      | exact ih (s + 1) _ g1 st1 (by omega) (by omega) ((fold_size _ (fun T j ↦ bf_size T j) _ _).trans hT) h1
    · exact .done _ ⟨g1, h1⟩

/-- **The steps from `s` on.** -/
theorem stepsFrom (hq : SortUsizeIn rt Q) (hSQ : 1136 + Q ≤ S) : ∀ r s T g st, s + r = 9 → T.size = 1024 → AT2 A D c m S k b b1 b2 b3 d (cT s (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (sprT D w (r + 1) s T) d) g st) st := by
  intro r
  induction r with
  | zero | succ r ih =>
    intro s T g st hr hT hA
    have hs : s < 10 := by omega
    refine Eventually.bindR (stepBlocks hp h hs hq hSQ hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨hf, g1, h1⟩ | ⟨hf, g1, h1⟩
    · refine Eventually.bindR (sparseStep hp h hb hS hs hT h1) fun st2 ⟨g2, h2⟩ ↦ ?_
      rw [sprT_step hs hT hf]
      first
      | (have e9 : ¬ s < 9 := by omega
         rw [ite_eq_right e9] at h2
         obtain rfl : s = 9 := Nat.le_antisymm (Nat.le_of_lt_succ hs) (Nat.le_of_not_lt e9)
         exact .done _ ⟨g2, h2⟩)
      | (rw [ite_eq_left (by omega)] at h2
         exact ih (s + 1) _ g2 st2 (by omega) ((fold_size _ (fun T j ↦ bf_size T j) _ _).trans hT) h2)
    · rw [sprT_dense hs hT hf]
      refine Eventually.bindR (startD (f := fun _ ↦ 0) hp h hs (weaken h1 fun q ↦ ⟨q.1, ⟨q.2.kd, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩, q.2.dw⟩)) fun st2 ⟨g2, h2⟩ ↦ ?_
      exact denseAll hp h hb hS (9 - s) s T g2 st2 (by omega) (Nat.le_refl _) hT h2

/-- **The window's ten steps.** -/
theorem allSteps (hq : SortUsizeIn rt Q) (hSQ : 1136 + Q ≤ S) (hA : AT2 A D c m S k b b1 b2 b3 d (cT 0 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (scT D w (cnt' D w)) d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (D.win w) d) g st) st := by
  rw [← win_eq h.own_len]
  exact stepsFrom hp h hb hS hq hSQ 9 0 _ g st rfl (scT_size D w _) hA

#guard_axioms allSteps

end

end

end ProverX64V3Clmul.Whir.FillStrips
