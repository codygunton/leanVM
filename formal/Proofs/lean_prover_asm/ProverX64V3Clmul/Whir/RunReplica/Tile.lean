module

public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverAsm.Model.Whir.Induce.Pass2

/-!
# `run_replica`: its tile as words

- `tw`: word `i` of a tile, limb `i % 3` of element `i / 3`.
- `rowsT`, `rowsT_get`: the tile after the copy of the rows. `steps`, `blocks`: after `j` steps, and after `b` blocks of a step. `runReplica_eq`.
- `bw`: the words after `m` words of each half of a butterfly, of `h` words at `b`; `bw_zero`, `bw_top`, `bw_done`.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open LeanVM.Parameters ProverX64V3Clmul.Whir.ChunkWalk ProverAsm.Model.Whir.Induce
open ProverAsm.Field.Lanes (rp)

@[expose] public section

/-- Word `i` of a tile. -/
def tw (T : Array E) (i : Nat) : BitVec 64 := limb (T.getD (i / 3) 0) (i % 3)

/-- The element `e` of row `r`, strip `c`, replica `rep`. -/
def rowE (occ : Array Bool) (stage : Array E) (rows c rep r e : Nat) : E :=
  if occ.getD (rep * rows + r) false then stage.getD (rep * (rows * 1024) + (c * rows + r) * 16 + e) 0 else 0

/-- The tile after the copy of the rows. -/
def rowsT (occ : Array Bool) (stage : Array E) (rows c rep : Nat) (tile : Array E) : Array E :=
  (List.range rows).foldl (fun tile r ↦ (List.range 16).foldl (fun tile e ↦ tile.set! (r * 16 + e) (rowE occ stage rows c rep r e)) tile) tile

/-- The elements of a block of step `j`. -/
def len (j : Nat) : Nat := 2 * (2 ^ j * 16)

/-- The tile after the blocks `bs` of step `j`. -/
def blocks (j : Nat) (bs : List (Nat × K)) (T : Array E) : Array E :=
  bs.foldl (fun T bt ↦ transposeButterflyExt bt.2 T (bt.1 * len j) (2 ^ j * 16)) T

/-- The tile after `j` steps. -/
def steps (plan : List (List (Nat × K))) (T : Array E) : Nat → Array E
  | 0 => T
  | j + 1 => blocks j (plan.getD j []) (steps plan T j)

/-- **The words after `m` words of each half** of the butterfly of the `2 h` words at `b`, by the twiddle `t`. -/
def bw (w : Nat → BitVec 64) (t : BitVec 64) (b h m i : Nat) : BitVec 64 :=
  if b ≤ i ∧ i < b + m then w i ^^^ w (i + h) else if b + h ≤ i ∧ i < b + h + m then rp (w (i - h) ^^^ w i) t ^^^ w i else w i

end

public section

theorem butterfly_size (t : K) (T : Array E) (lo half : Nat) : (transposeButterflyExt t T lo half).size = T.size := by
  unfold transposeButterflyExt
  split
  · generalize List.range half = l
    induction l generalizing T with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih]; simp
  · generalize List.range half = l
    induction l generalizing T with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih]; simp [transposeButterflyExt.bfStep]

theorem blocks_size (j : Nat) : ∀ (bs : List (Nat × K)) (T : Array E), (blocks j bs T).size = T.size
  | [], _ => rfl
  | b :: bs, T => by
    show (blocks j bs _).size = _
    rw [blocks_size j bs, butterfly_size]

theorem steps_size (plan : List (List (Nat × K))) (T : Array E) : ∀ j, (steps plan T j).size = T.size
  | 0 => rfl
  | j + 1 => (blocks_size ..).trans (steps_size plan T j)

theorem rowsT_size (occ : Array Bool) (stage : Array E) (rows c rep : Nat) (tile : Array E) : (rowsT occ stage rows c rep tile).size = tile.size :=
  size_foldl2_set ..

/-- **The tile after the copy.** -/
theorem rowsT_get (occ : Array Bool) (stage : Array E) (rows c rep : Nat) (tile : Array E) (hs : tile.size = rows * 16) {r e : Nat} (hr : r < rows) (he : e < 16) :
    (rowsT occ stage rows c rep tile).getD (r * 16 + e) 0 = rowE occ stage rows c rep r e := by
  have h := (foldl2_set_getD rows 16 (fun r e ↦ r * 16 + e) (rowE occ stage rows c rep) (fun i ↦ rowE occ stage rows c rep (i / 16) (i % 16)) 0 tile
    (fun r hr e he ↦ by rw [hs]; omega)
    (fun r _ e he ↦ by simp only [show (r * 16 + e) / 16 = r by omega, show (r * 16 + e) % 16 = e by omega]) (r * 16 + e)).1 ⟨r, hr, e, he, rfl⟩
  rw [show (r * 16 + e) / 16 = r by omega, show (r * 16 + e) % 16 = e by omega] at h
  exact h

/-- **`runReplica` by steps.** -/
theorem runReplica_eq (occ : Array Bool) (stage : Array E) (plans : List (List (List (Nat × K)))) (k c rep : Nat) (tile : Array E)
    (hs : tile.size = 2 ^ k * 16) (hl : (plans.getD rep []).length = k) :
    runReplica occ stage plans k (2 ^ k) (2 ^ k * 1024) 16 c tile rep = steps (plans.getD rep []) (rowsT occ stage (2 ^ k) c rep tile) k := by
  generalize hp : plans.getD rep [] = plan at hl
  have hT : (rowsT occ stage (2 ^ k) c rep tile).size = 2 ^ k * 16 := (rowsT_size ..).trans hs
  have h0 : runReplica occ stage plans k (2 ^ k) (2 ^ k * 1024) 16 c tile rep = transposeRows (rowsT occ stage (2 ^ k) c rep tile) k plan := by
    rw [runReplica, hp]; rfl
  rw [h0]
  generalize rowsT occ stage (2 ^ k) c rep tile = T at hT
  rw [transposeRows, zip_range_eq plan [], hl, List.foldl_map]
  suffices ∀ J ≤ k, (List.range J).foldl (fun tile j ↦ (plan.getD j []).foldl (fun t bt ↦ transposeButterflyExt bt.2 t (bt.1 * (tile.size >>> (k - 1 - j)))
      ((tile.size >>> (k - 1 - j)) / 2)) tile) T = steps plan T J from this k le_rfl
  intro J
  induction J with
  | zero => intro _; rfl
  | succ J ih =>
    intro hJ
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    have hlen : (steps plan T J).size >>> (k - 1 - J) = len J := by
      rw [steps_size, hT, Nat.shiftRight_eq_div_pow, show 2 ^ k = 2 ^ (k - 1 - J) * (2 * 2 ^ J) by
        rw [← pow_succ', ← pow_add]; congr 1; omega, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_assoc]; rfl
    rw [hlen, show len J / 2 = 2 ^ J * 16 by unfold len; omega]
    rfl

/-! ## A butterfly in words -/

variable {w : Nat → BitVec 64} {t : BitVec 64} {b h m : Nat}

theorem bw_zero : bw w t b h 0 = w := by
  funext i; unfold bw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Words of the halves that are not done are as they were. -/
theorem bw_rest {q : Nat} (hm : m ≤ q) (hq : q < h) : bw w t b h m (b + q) = w (b + q) ∧ bw w t b h m (b + h + q) = w (b + h + q) := by
  unfold bw
  exact ⟨by rw [ite_eq_right (by omega), ite_eq_right (by omega)], by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

/-- Words off the next ones are as they were. -/
theorem bw_off {n i : Nat} (h1 : ¬ (b + m ≤ i ∧ i < b + m + n)) (h2 : ¬ (b + h + m ≤ i ∧ i < b + h + m + n)) (hn : m + n ≤ h) :
    bw w t b h (m + n) i = bw w t b h m i := by
  unfold bw
  by_cases c1 : b ≤ i ∧ i < b + m
  · rw [ite_eq_left (by omega), ite_eq_left c1]
  · rw [ite_eq_right (by omega), ite_eq_right c1]
    by_cases c2 : b + h ≤ i ∧ i < b + h + m
    · rw [ite_eq_left (by omega), ite_eq_left c2]
    · rw [ite_eq_right (by omega), ite_eq_right c2]

/-- The next words. -/
theorem bw_next {n q : Nat} (hq : q < n) (hn : m + n ≤ h) :
    bw w t b h (m + n) (b + (m + q)) = w (b + (m + q)) ^^^ w (b + h + (m + q)) ∧
      bw w t b h (m + n) (b + h + (m + q)) = rp (w (b + (m + q)) ^^^ w (b + h + (m + q))) t ^^^ w (b + h + (m + q)) := by
  unfold bw
  refine ⟨by rw [ite_eq_left (by omega), show b + (m + q) + h = b + h + (m + q) by omega], ?_⟩
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show b + h + (m + q) - h = b + (m + q) by omega]

/-- **A butterfly of the tile**, in words. -/
theorem bw_done (y : K) (T : Array E) (lo half : Nat) (hs : lo + 2 * half ≤ T.size) :
    bw (tw T) y.lane.toBitVec (3 * lo) (3 * half) (3 * half) = tw (transposeButterflyExt y T lo half) := by
  funext i
  have h3 := Nat.mod_lt i (show 0 < 3 by decide)
  unfold bw tw
  rw [transposeButterflyExt_getD y T lo half _ hs, bfAfter]
  by_cases c1 : 3 * lo ≤ i ∧ i < 3 * lo + 3 * half
  · rw [ite_eq_left c1, ite_eq_left (by omega), limb_add, show (i + 3 * half) / 3 = i / 3 + half by omega, show (i + 3 * half) % 3 = i % 3 by omega]
  · by_cases c2 : 3 * lo + 3 * half ≤ i ∧ i < 3 * lo + 3 * half + 3 * half
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), ite_eq_left (by omega), limb_add, mul_comm (ofK y), mulK_limb _ _ h3, limb_add,
        show (i - 3 * half) / 3 = i / 3 - half by omega, show (i - 3 * half) % 3 = i % 3 by omega]
    · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rp_zero (x : BitVec 64) : rp x 0 = 0 := by
  have h := mulK_limb (⟨⟨UInt64.ofBitVec x⟩, 0, 0⟩ : E) 0 (l := 0) (by decide)
  rw [show ofK 0 = (0 : E) from rfl, mul_zero, limb_zero] at h
  exact h.symm

/-- Without a twiddle the lower half stays. -/
theorem bw_next0 {n q : Nat} (hq : q < n) (hn : m + n ≤ h) :
    bw w 0 b h (m + n) (b + (m + q)) = w (b + (m + q)) ^^^ w (b + h + (m + q)) ∧ bw w 0 b h (m + n) (b + h + (m + q)) = w (b + h + (m + q)) := by
  obtain ⟨h1, h2⟩ := bw_next (w := w) (t := 0) (b := b) hq hn
  exact ⟨h1, by rw [h2, rp_zero]; exact BitVec.zero_xor⟩

end

end ProverX64V3Clmul.Whir.RunReplica
