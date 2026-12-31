import Spec.Prover.Whir
import ProverAsm.Fast
import Mathlib.Tactic.IntervalCases

import ProverAsm.Model.Ntt.HatFastVan0
import ProverAsm.Model.Ntt.HatFastVan1
import ProverAsm.Model.Ntt.HatFastVan2
import ProverAsm.Model.Ntt.HatFastVan3
import ProverAsm.Model.Ntt.HatFastHat0
import ProverAsm.Model.Ntt.HatFastHat1
import ProverAsm.Model.Ntt.HatFastHat2
import ProverAsm.Model.Ntt.HatFastHat3

/-!
# The specification's `Ŵ` table as a constant

`hatTable` (`Spec/Prover/Ntt.lean`) takes about 48 G instructions to evaluate in a `#guard`, once per
`#guard`, and every `hatAt` reads it, so the checks of the NTT, of its drivers and of the induction
spent most of their cost there. `hatTable64` is the same table as a literal, proved equal once
(`hatTable64_eq`), and `hatAtFast`, `nttTwiddlesFast` and `queryTableAFast` read it; each equals the
specification's function (`hatAtFast_eq`, `nttTwiddlesFast_eq`, `queryTableAFast_eq`), so a check may
evaluate the fast form. Nothing in the specification or in a proof depends on this module. The kernel checks the
equality row by row (`decide +kernel`, about three seconds a row).

The rows' checks are in `HatFastDefs`, `HatFastVan0` to `HatFastHat3`, so that they build side by side.
-/

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each row of `vanRow` is the previous one's image: `v ↦ v² + root·v`, `root` the entry `c`. The
rows are checked one step at a time, not each from row `0`, and each by its own decision, so that
the kernel's check of each is small. -/
theorem vanStep : ∀ c, c < 63 →
    (rowOf vanBits c).map (fun v ↦ v * v + (rowOf vanBits c).getD c 0 * v) = rowOf vanBits (c + 1) := by
  intro c hc
  by_cases h0 : c < 16
  · exact vanStep_0 c (Nat.zero_le _) h0
  by_cases h1 : c < 32
  · exact vanStep_16 c (by omega) h1
  by_cases h2 : c < 48
  · exact vanStep_32 c (by omega) h2
  exact vanStep_48 c (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vanRow_eq : ∀ c, c < 64 → vanRow c = rowOf vanBits c := by
  intro c
  induction c with
  | zero => intro _; decide +kernel
  | succ c ih =>
    intro hc
    rw [vanRow, ih (by omega)]
    exact vanStep c (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Row `c` of `hatTable` is the scaled row of `vanRow`. -/
theorem hatStep : ∀ c, c < 64 →
    (let r := rowOf vanBits c
      let inv := (r.getD c 0)⁻¹
      r.map (· * inv)) = rowOf hatBits c := by
  intro c hc
  by_cases h0 : c < 16
  · exact hatStep_0 c (Nat.zero_le _) h0
  by_cases h1 : c < 32
  · exact hatStep_16 c (by omega) h1
  by_cases h2 : c < 48
  · exact hatStep_32 c (by omega) h2
  exact hatStep_48 c (by omega) (by omega)

/-- **The literal is the specification's table.** -/
theorem hatTable64_eq : hatTable64 = hatTable := by
  have h : ∀ c : Fin 64, rowOf hatBits c.val = hatRow c.val := fun c ↦ by
    rw [hatRow, vanRow_eq c.val c.isLt]
    exact (hatStep c.val c.isLt).symm
  simp only [hatTable64, hatTable, h]

/-- `hatAt`, reading `hatTable64`. -/
def hatAtFast (c n : Nat) : K :=
  let row := hatTable64.getD c #[]
  (List.range 64).foldl (fun acc m ↦ if n.testBit m then acc + row.getD m 0 else acc) 0

theorem hatAtFast_eq (c n : Nat) : hatAtFast c n = hatAt c n := by
  rw [hatAtFast, hatAt, hatTable64_eq]

/-- `stageTwiddles`, from `hatAtFast`. -/
def stageTwiddlesFast (N i : Nat) : Array K :=
  Array.ofFn (n := 2 ^ (N - (i + 1))) fun b ↦ hatAtFast i (b.val * 2 ^ (i + 1))

/-- `nttTwiddles`, from `hatAtFast`. -/
def nttTwiddlesFast (N κ : Nat) : Array (Array K) :=
  Array.ofFn (n := κ) fun i ↦ stageTwiddlesFast N i.val

theorem nttTwiddlesFast_eq (N κ : Nat) : nttTwiddlesFast N κ = nttTwiddles N κ := by
  simp only [nttTwiddlesFast, nttTwiddles, stageTwiddlesFast, stageTwiddles, hatAtFast_eq]

/-- `queryTableA`, from `hatAtFast`. -/
def queryTableAFast (m : Nat) (queries : List Nat) (queryWeights : List E) : Array E :=
  (List.zip queryWeights queries).foldl (fun acc wq ↦
      let t := tensorA ((List.range m).map fun c ↦ hatAtFast c wq.2)
      Array.zipWith (fun a b ↦ a + wq.1 * ofK b) acc t)
    (Array.replicate (2 ^ m) 0)

theorem queryTableAFast_eq (m : Nat) (queries : List Nat) (queryWeights : List E) :
    queryTableAFast m queries queryWeights = queryTableA m queries queryWeights := by
  simp only [queryTableAFast, queryTableA, hatAtFast_eq]

end ProverAsm.Model.Ntt
