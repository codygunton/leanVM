module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.InnerRun
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract

/-!
# An iteration's pairs are the model's

The four entries of an iteration of `quad_sums` sit at positions `p0 + e` of the weights and the
constants and `q1 + e`, `q2 + e` of the rows (`e < 4`, one per word of a register). Where the
iteration's loads are those words (`LanesOk`), the pairs it stores are `quadTerms`' at each entry
(`laneTerms`, `quadSumsPortable`'s body): `pairV_toNat`. Their polynomials then add up as the
model's sums do (`pair_poly`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.KeccakGkr.Power

@[expose] public section

/-- **`quad_sums`' terms at an entry**: the weights' split constants at `p0 + e`, the rows' `T1`
at `q1 + e`, `T2` at `q2 + e`, the constants at `p0 + e`. -/
def laneTerms (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (p0 q1 q2 e : ℕ) :
    Fin 8 → (ℕ → ℕ) × (ℕ → ℕ) :=
  let w : ℕ → ℕ → ℕ := fun k ↦ get (fun n ↦ a (3 * k * width + n)) width (p0 + e)
  let b : Fin 4 → ℕ → ℕ := fun i ↦ F.mulSplit (get (t i) width (q1 + e)) w
  let y : Fin 4 → ℕ → ℕ := fun i ↦ get (t i) width (q2 + e)
  PowerField.quadTerms b y (get c width (p0 + e))

/-- **The iteration's loads are the model's words**: Barrett's third word, the modulus' words
(broadcast in the frame), the rows', the split weights' and the constants' words at the entries. -/
structure LanesOk [Kraken.Labels] (env : Env) (F : PowerField) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ)
    (p0 q1 q2 : ℕ) : Prop where
  b2 : ∀ j < 4, (bcS b2Off j).eval env = BitVec.ofNat 64 (F.barrett 2)
  md : ∀ k < 3, ∀ j < 4, (bcS (mdOff k) j).eval env = BitVec.ofNat 64 (F.modulus k)
  t1 : ∀ i : Fin 4, ∀ k < 3, ∀ j < 4, (aS i k j).eval env = BitVec.ofNat 64 (t i (k * width + (q1 + j)))
  t2 : ∀ i : Fin 4, ∀ k < 3, ∀ j < 4, (yS i k j).eval env = BitVec.ofNat 64 (t i (k * width + (q2 + j)))
  sp : ∀ k < 3, ∀ m < 3, ∀ j < 4,
    (spS k m j).eval env = BitVec.ofNat 64 (a (3 * k * width + (m * width + (p0 + j))))
  cw : ∀ k < 3, ∀ j < 4, (cS k j).eval env = BitVec.ofNat 64 (c (k * width + (p0 + j)))
  wb : F.barrett 2 < 2 ^ 64
  wm : ∀ k < 3, F.modulus k < 2 ^ 64
  wt : ∀ i, Words (3 * width) (t i)
  wa : Words (9 * width) a
  wc : Words (3 * width) c
  p0 : p0 + 4 ≤ width
  q1 : q1 + 4 ≤ width
  q2 : q2 + 4 ≤ width

end

public section

/-- `mul_split` reads three words of its first argument and of the first three split
constants. -/
theorem mulSplit_congr₂ (F : PowerField) {a a' : ℕ → ℕ} {sp sp' : ℕ → ℕ → ℕ} (ha : ∀ k < 3, a k = a' k)
    (h : ∀ k < 3, ∀ kk < 3, sp k kk = sp' k kk) : F.mulSplit a sp = F.mulSplit a' sp' := by
  rw [F.mulSplit_congr h]
  simp only [PowerField.mulSplit, PowerField.addSplit, show List.range 3 = [0, 1, 2] from rfl, List.foldl_cons,
    List.foldl_nil, ha 0 (by decide), ha 1 (by decide), ha 2 (by decide)]

variable [Kraken.Labels] {env : Env} {F : PowerField} {a c : ℕ → ℕ} {t : Fin 4 → ℕ → ℕ}
  {p0 q1 q2 : ℕ}

omit [Kraken.Labels] in
theorem width_eq : width = 1600 := rfl

omit [Kraken.Labels] in
theorem toNat_ofNat_word {x : ℕ} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **Row `i`'s product, entry `e`**: `mul_split`'s words. -/
theorem msOut_toNat (H : LanesOk env F a c t p0 q1 q2) {i : Fin 4} {e k : ℕ} (he : e < 4)
    (hk : k < 3) :
    ((msOut i k e).eval env).toNat = F.mulSplit (get (t i) width (q1 + e))
      (fun k ↦ get (fun n ↦ a (3 * k * width + n)) width (p0 + e)) k := by
  have hA : MsAtoms env i e (BitVec.ofNat 64 (F.barrett 2)) (fun k ↦ BitVec.ofNat 64 (F.modulus k))
      (fun k ↦ BitVec.ofNat 64 (t i (k * width + (q1 + e))))
      (fun k m ↦ BitVec.ofNat 64 (a (3 * k * width + (m * width + (p0 + e))))) :=
    { a := fun k hk ↦ H.t1 i k hk e he
      sp := fun k hk m hm ↦ H.sp k hk m hm e he
      b2 := H.b2 e he
      md := fun k hk ↦ H.md k hk e he }
  rw [eval_msOut hA hk, mulSplitLane_toNat F (toNat_ofNat_word H.wb).symm
    (fun k hk ↦ (toNat_ofNat_word (H.wm k hk)).symm) _ _ hk]
  refine congrFun (mulSplit_congr₂ F (fun k hk ↦ ?_) fun k hk kk hkk ↦ ?_) k
  · rw [toNat_ofNat_word (H.wt i _ (by have := H.q1; rw [width_eq] at this ⊢; omega))]
    simp only [ProverAsm.Model.KeccakGkr.Power.get]
  · rw [toNat_ofNat_word (H.wa _ (by have := H.p0; rw [width_eq] at this ⊢; omega))]
    simp only [ProverAsm.Model.KeccakGkr.Power.get]

/-- **The pairs are the model's terms**: word `k` of pair `m`'s sides at entry `e`. -/
theorem pairV_toNat (H : LanesOk env F a c t p0 q1 q2) (m : Fin 8) {e k : ℕ} (he : e < 4)
    (hk : k < 3) :
    (pairV env m 0 e k).toNat = (laneTerms F a c t p0 q1 q2 e m).1 k ∧
      (pairV env m 1 e k).toNat = (laneTerms F a c t p0 q1 q2 e m).2 k := by
  simp only [pairV, ↓reduceIte, one_ne_zero]
  refine eval_termS (fun i k hk ↦ msOut_toNat H he hk) (fun i k hk ↦ ?_) (fun k hk ↦ ?_) m hk
  · rw [H.t2 i k hk e he, toNat_ofNat_word (H.wt i _ (by have := H.q2; rw [width_eq] at this ⊢; omega))]
    simp only [ProverAsm.Model.KeccakGkr.Power.get]
  · rw [H.cw k hk e he, toNat_ofNat_word (H.wc _ (by have := H.p0; rw [width_eq] at this ⊢; omega))]
    simp only [ProverAsm.Model.KeccakGkr.Power.get]


open ProverAsm.Model.KeccakGkr.Clmul in
/-- **An iteration adds the model's products to an accumulator**: if accumulator `m`'s words were
`acc` (the frame's) and are `accAfter` after, its polynomial gained the four entries' products of
`quadTerms`' pair `m`. -/
theorem accPoly_lanes (H : LanesOk env F a c t p0 q1 q2) (m : Fin 8) {acc acc' : ℕ → Ymm}
    (h0 : ∀ t < 5, ∀ w : Fin 4, acc t w = env.load 0 (accOff m t w) 8)
    (h : ∀ t < 5, ∀ w : Fin 4, acc' t w = accAfter env m t w) :
    accPoly acc' = accPoly acc + ∑ e ∈ Finset.range 4,
      wordsAt 3 (laneTerms F a c t p0 q1 q2 e m).1 x * wordsAt 3 (laneTerms F a c t p0 q1 q2 e m).2 x := by
  have hp : ∀ e ∈ Finset.range 4, ∀ s < 2,
      wordsPoly 3 (pairV env m s e) = wordsAt 3 (fun k ↦ (pairV env m s e k).toNat) x :=
    fun e _ s _ ↦ wordsPoly_eq_wordsAt 3 _
  rw [accPoly_step (l := fun e ↦ pairV env m 0 e) (r := fun e ↦ pairV env m 1 e) fun t ht ↦
    ⟨by rw [h t ht 0, accAfter, ← h0 t ht 0]; rfl, by rw [h t ht 1, accAfter, ← h0 t ht 1]; rfl,
      by rw [h t ht 2, accAfter, ← h0 t ht 2]; rfl, by rw [h t ht 3, accAfter, ← h0 t ht 3]; rfl⟩]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he4 := Finset.mem_range.mp he
  rw [hp e he 0 (by decide), hp e he 1 (by decide),
    wordsAt_congr (w := (laneTerms F a c t p0 q1 q2 e m).1) (fun k hk ↦ (pairV_toNat H m he4 hk).1),
    wordsAt_congr (w := (laneTerms F a c t p0 q1 q2 e m).2) (fun k hk ↦ (pairV_toNat H m he4 hk).2)]

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
