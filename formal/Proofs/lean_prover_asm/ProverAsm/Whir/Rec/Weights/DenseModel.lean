module

public import ProverAsm.Whir.Rec.Weights.DenseQueries
public import ProverX64V3Clmul.Whir.InduceBasis.Contract
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Contract.Prove.CommitArgs
import ProverAsm.Bus.X64.ProductsInto.Facts

/-!
# The dense expansion of the queries: the buffers against the model

- `lowA`, `highA`: the model's two arrays of tensors. `low_ks`, `high_ks`: the words that the loop over the queries writes are theirs.
- `packs_of`: packs from their bytes. `induced_eq`: the model's outputs are the table of the queries.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Whir.Induce ProverAsm.Statement.Commit
open ProverX64V3Clmul.Whir.Open (Has)
open ProverX64V3Clmul.Whir.InduceBasis (PacksAt packs_length length_packBytes)
open ProverX64V3Clmul.Whir.InducePacked (packBytes)
open LeanVM.Parameters LeanVM.Prover Finset

@[expose] public section

/-- The low tensors of the queries, as the model has them. -/
def lowA (mu : Nat) (qs : List Nat) : Array K := (lowHigh mu (evalSkAtVks mu) qs ((qs.length + 7) / 8 * 8)).1

/-- The high tensors. -/
def highA (mu : Nat) (qs : List Nat) : Array K := (lowHigh mu (evalSkAtVks mu) qs ((qs.length + 7) / 8 * 8)).2

/-- The scaled weights, packed by eights. -/
def packA (mu : Nat) (qs : List Nat) (ws : List E) : Array Weights8 := packWeights ws (highA mu qs) (mu - mu / 2) ((qs.length + 7) / 8)

end

public section

/-- **A tensor's entry** is the product over its bits. -/
theorem tens_prod (X : Nat → K) : ∀ t i, i < 2 ^ t → tens X t i = ∏ c ∈ range t, if i.testBit c then X c else 1
  | 0, _, _ => rfl
  | t + 1, i, h => by
    rw [prod_range_succ, tens]
    by_cases hi : i < 2 ^ t
    · rw [ite_of_pos hi, tens_prod X t i hi, Nat.testBit_lt_two_pow hi]
      simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      have hr : r < 2 ^ t := by rw [Nat.pow_succ] at h; omega
      rw [ite_of_neg hi, Nat.add_sub_cancel_left, tens_prod X t r hr]
      have hb : ∀ c, (2 ^ t + r).testBit c = if c < t then r.testBit c else (1 : Nat).testBit (c - t) := fun c ↦ by
        have := Nat.testBit_two_pow_mul_add 1 hr c
        rwa [Nat.mul_one] at this
      congr 1
      · refine prod_congr rfl fun c hc ↦ ?_
        rw [hb, ite_of_pos (mem_range.mp hc)]
      · rw [hb, ite_of_neg (Nat.lt_irrefl t), Nat.sub_self]
        rfl

theorem tens_novel {lo j q : Nat} (h : j < 2 ^ lo) : tens (fun c ↦ hatAt c q) lo j = novelK lo j q := tens_prod _ _ _ h

theorem tens_high {lo mu j q : Nat} (h : j < 2 ^ (mu - lo)) : tens (fun c ↦ hatAt (lo + c) q) (mu - lo) j = highK lo mu j q := tens_prod _ _ _ h

theorem low_size {mu : Nat} {qs : List Nat} (hmu : mu < 64) : (lowA mu qs).size = lowN mu qs.length :=
  (lowHigh_spec mu hmu qs _ (by omega) qs.length (Nat.le_refl _)).1

theorem high_size {mu : Nat} {qs : List Nat} (hmu : mu < 64) : (highA mu qs).size = highN mu qs.length :=
  (lowHigh_spec mu hmu qs ((qs.length + 7) / 8 * 8) (by omega) qs.length (Nat.le_refl _)).2.2.1

theorem low_word {mu : Nat} {qs : List Nat} (hmu : mu < 64) (hq : 0 < qs.length) {x : Nat} (hx : x < lowN mu qs.length) :
    lowF (fun i ↦ qs.getD i 0) (mu / 2) (padOf qs.length) qs.length x = kn ((lowA mu qs).getD x 0) := by
  have h := (lowHigh_spec mu hmu qs ((qs.length + 7) / 8 * 8) (by omega) qs.length (Nat.le_refl _)).2.1
  have hp : 0 < padOf qs.length := by unfold padOf; omega
  have hd : x / padOf qs.length < 2 ^ (mu / 2) := Nat.div_lt_of_lt_mul hx
  have := h _ hd _ (Nat.mod_lt x hp)
  rw [show x / padOf qs.length * ((qs.length + 7) / 8 * 8) + x % ((qs.length + 7) / 8 * 8) = x from Nat.div_add_mod' x _] at this
  replace this : (lowA mu qs).getD x 0 = if x % padOf qs.length < qs.length then novelK (mu / 2) (x / padOf qs.length) (qs.getD (x % padOf qs.length) 0) else 0 := this
  refine Eq.trans ?_ (congrArg kn this.symm)
  unfold lowF
  by_cases h1 : x % padOf qs.length < qs.length
  · rw [ite_of_pos h1, ite_of_pos h1, tens_novel hd]
  · rw [ite_of_neg h1, ite_of_neg h1]
    rfl

theorem high_word' {mu : Nat} {qs : List Nat} (hmu : mu < 64) {x : Nat} (hx : x < highN mu qs.length) :
    highF (fun i ↦ qs.getD i 0) (mu / 2) (mu - mu / 2) x = kn ((highA mu qs).getD x 0) := by
  have h := (lowHigh_spec mu hmu qs ((qs.length + 7) / 8 * 8) (by omega) qs.length (Nat.le_refl _)).2.2.2
  have h2 := Nat.two_pow_pos (mu - mu / 2)
  have hd : x / 2 ^ (mu - mu / 2) < qs.length := (Nat.div_lt_iff_lt_mul h2).mpr hx
  have := h _ hd _ (Nat.mod_lt x h2)
  rw [Nat.div_add_mod'] at this
  refine Eq.trans ?_ (congrArg kn this.symm)
  unfold highF
  rw [tens_high (Nat.mod_lt x h2)]

/-- **Words in memory as an array of field elements.** -/
theorem ks_of_has {d : MachineData} {b : BitVec 64} {n : Nat} {F : Nat → Nat} {xs : Array K} (hm : Mapped d.dmem b (8 * n)) (hw : b.toNat + 8 * n < 2 ^ 64) (h : Has n F b d) (hs : xs.size = n)
    (e : ∀ x < n, F x = kn (xs.getD x 0)) : KsAt d.dmem b xs.toList := by
  refine ⟨by rw [Array.length_toList, hs]; exact Nat.le_of_lt hw, ProverAsm.Contract.Prove.ks_bytes _ _ fun i hi ↦ ?_⟩
  rw [Array.length_toList, hs] at hi
  refine ProverAsm.Whir.Rec.OpenFirst.k_bytes (fun j hj ↦ ?_) ((h i hi).trans ((e i hi).trans ?_))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  · show kn _ = kn _
    congr 1
    simp [Array.getD_eq_getD_getElem?, hs, hi]

/-- **Packs from their bytes.** -/
theorem packs_of {d : DataMem} {a : BitVec 64} {w : Array Weights8} (hw : NoWrap a (192 * w.size))
    (h : ∀ j < w.size, ∀ i < 192, d.get? (a + BitVec.ofNat 64 (192 * j + i)) = some ((packBytes fun q ↦ (w.getD j (Vector.replicate 8 0)).toList.getD q 0).getD i 0)) : PacksAt d a w := by
  refine ⟨hw, fun i hi ↦ ?_⟩
  have hl := packs_length w
  have hj : i / 192 < w.size := by omega
  have e := h (i / 192) hj (i % 192) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  rw [e, ← List.getElem?_eq_getElem hi]
  conv_rhs => rw [← Nat.div_add_mod i 192]
  rw [ProverAsm.Bus.X64.ProductsInto.flatMap_getElem?_uniform _ (fun v ↦ length_packBytes _) _ (Nat.mod_lt _ (by decide)), Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.bind_some,
    List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  rw [List.getElem?_eq_getElem (by rw [length_packBytes]; exact Nat.mod_lt _ (by decide)), Option.getD_some]

theorem pack_size {mu : Nat} {qs : List Nat} {ws : List E} : (packA mu qs ws).size = (qs.length + 7) / 8 * 2 ^ (mu - mu / 2) := by
  simp [packA, packWeights, Nat.shiftLeft_eq]

theorem induced_eq {mu : Nat} {qs : List Nat} {ws : List E} (hmu : mu < 64) (h : ws.length = qs.length) : induceBasis mu (evalSkAtVks mu) qs ws = queryTableA mu qs ws := induceBasis_eq mu hmu qs ws h

#guard_axioms low_word
#guard_axioms high_word'
#guard_axioms ks_of_has
#guard_axioms packs_of

end

end ProverAsm.Whir.Rec.Weights
