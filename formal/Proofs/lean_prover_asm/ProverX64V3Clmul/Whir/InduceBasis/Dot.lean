module

public import ProverX64V3Clmul.Whir.InducePacked.Contract

/-!
# A mixed dot by its unreduced sums

The code adds the `128`-bit products of a dot's terms limb by limb and reduces once.

- `ent`: entry `i` of an array of packs. `xs`: an XOR of words. `dot_limb`: a limb of `dotBase` is the reduction of the XORs of the products' halves.
- `PacksAt`, `packs_word`: the packs in memory, and their words; `wd`: the word of weight `q`'s limb `l` in a pack.
-/

namespace ProverX64V3Clmul.Whir.InduceBasis

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.InducePacked
open ProverAsm.Model.Whir.Induce (Weights8 dotBase)
open ProverAsm.Field.Lanes (red pl ph rp red_xor)

@[expose] public section

/-- Entry `i` of the packs `w`, eight in a pack. -/
def ent (w : Array Weights8) (i : Nat) : E := (w.getD (i / 8) (Vector.replicate 8 0)).toList.getD (i % 8) 0

/-- `f 0 ^ … ^ f (n - 1)`. -/
def xs (f : Nat → BitVec 64) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => xs f n ^^^ f n

/-- The packs `w` from `a`, `192` bytes each. -/
def PacksAt (d : DataMem) (a : BitVec 64) (w : Array Weights8) : Prop :=
  NoWrap a (192 * w.size) ∧ BytesAt d a (w.toList.flatMap fun v ↦ packBytes fun q ↦ v.toList.getD q 0)

/-- The word of limb `l` of weight `q` in a pack. -/
def wd (q l : Nat) : Nat := if l = 2 then 16 + q else if q % 2 = 0 then q + l else q + 7 + l

end

public section

theorem xs_congr {f f' : Nat → BitVec 64} : ∀ {n : Nat}, (∀ i < n, f i = f' i) → xs f n = xs f' n
  | 0, _ => rfl
  | n + 1, h => by rw [xs, xs, xs_congr fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- **A limb of a sum of products**, reduced once. -/
theorem sum_limb (e : Nat → E) (y : Nat → K) {l : Nat} (h3 : l < 3) (n : Nat) :
    limb ((List.range n).foldl (fun acc i ↦ acc + e i * ofK (y i)) 0) l =
      red (xs (fun i ↦ pl (limb (e i) l) (y i).lane.toBitVec) n) (xs (fun i ↦ ph (limb (e i) l) (y i).lane.toBitVec) n) := by
  induction n with
  | zero => rw [List.range_zero, List.foldl_nil, limb_zero]; simp [xs, ProverAsm.Field.Lanes.red_def]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, limb_add, ih, mulK_limb _ _ h3, xs, xs, red_xor]

theorem ent_get (w : Array Weights8) (i : Nat) : ent w i = (w.getD (i / 8) (Vector.replicate 8 0))[i % 8]'(Nat.mod_lt _ (by decide)) := by
  have h : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [ent, List.getD_eq_getElem _ _ (by simpa using h)]
  simp

/-- **A limb of the dot** of `G` packs from `s` with `8 G` words from `s'`. -/
theorem dot_limb (w : Array Weights8) (low : Array K) {G s s' : Nat} (hs : s + G ≤ w.size) (hs' : s' + 8 * G ≤ low.size) {l : Nat} (h3 : l < 3) :
    limb (dotBase (w.extract s (s + G)) (low.extract s' (s' + 8 * G))) l =
      red (xs (fun i ↦ pl (limb (ent w (8 * s + i)) l) (low.getD (s' + i) 0).lane.toBitVec) (8 * G))
        (xs (fun i ↦ ph (limb (ent w (8 * s + i)) l) (low.getD (s' + i) 0).lane.toBitVec) (8 * G)) := by
  have hz : (w.extract s (s + G)).size = G := by simp; omega
  have hf : dotBase (w.extract s (s + G)) (low.extract s' (s' + 8 * G)) =
      (List.range (8 * G)).foldl (fun acc i ↦ acc + ent (w.extract s (s + G)) i * ofK ((low.extract s' (s' + 8 * G)).getD i 0)) 0 := by
    unfold dotBase
    rw [hz]
    simp only [ent_get]
  have he : ∀ i < 8 * G, ent (w.extract s (s + G)) i = ent w (8 * s + i) := fun i hi ↦ by
    unfold ent
    rw [ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ (by omega) hs, show (8 * s + i) / 8 = s + i / 8 by omega, show (8 * s + i) % 8 = i % 8 by omega]
  have hy : ∀ i < 8 * G, (low.extract s' (s' + 8 * G)).getD i 0 = low.getD (s' + i) 0 := fun i hi ↦
    ProverAsm.Model.Whir.Induce.getD_extract _ _ _ _ _ hi hs'
  rw [hf, sum_limb _ _ h3]
  congr 1 <;> exact xs_congr fun i hi ↦ by simp only [he i hi, hy i hi]

/-! ## The packs in memory -/

theorem length_packBytes (e : Nat → E) : (packBytes e).length = 192 := by
  simp only [packBytes, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.length_append, length_kBytes, List.length_nil]

theorem packs_length (w : Array Weights8) : (w.toList.flatMap fun v ↦ packBytes fun q ↦ v.toList.getD q 0).length = 192 * w.size := by
  simp [List.length_flatMap, length_packBytes, Nat.mul_comm]

theorem wd_inv : ∀ q < 8, ∀ l < 3, wd q l < 24 ∧
    (if wd q l < 8 then wd q l / 2 * 2 else if wd q l < 16 then wd q l / 2 * 2 - 7 else wd q l - 16) = q ∧ (if wd q l < 16 then wd q l % 2 else 2) = l := by
  decide

/-- **A word of a pack** in memory. -/
theorem packs_word {d : DataMem} {a : BitVec 64} {w : Array Weights8} (h : PacksAt d a w) {e q l : Nat} (he : e < w.size) (hq : q < 8) (hl : l < 3) :
    WordAt d (a + BitVec.ofNat 64 (192 * e + 8 * wd q l)) 8 (limb (ent w (8 * e + q)) l).toNat := wordAt_of_bytes fun j hj ↦ by
  obtain ⟨h1, h2, h3⟩ := wd_inv q hq l hl
  have hlt : 192 * e + (8 * wd q l + j) < (w.toList.flatMap fun v ↦ packBytes fun q ↦ v.toList.getD q 0).length := by rw [packs_length]; omega
  rw [add_ofNat_add, Nat.add_assoc, h.2 _ hlt, ← List.getD_eq_getElem (d := 0), flatMap_eq_range w.toList (Vector.replicate 8 0),
    flat_get _ 192 (fun _ ↦ length_packBytes _) _ e (by simpa using he) _ (by omega), packBytes_get _ h1 hj, h2, h3,
    ProverAsm.Model.Whir.Induce.array_getD_toList w e (Vector.replicate 8 0), ent, show (8 * e + q) / 8 = e by omega, show (8 * e + q) % 8 = q by omega]

end

end ProverX64V3Clmul.Whir.InduceBasis
