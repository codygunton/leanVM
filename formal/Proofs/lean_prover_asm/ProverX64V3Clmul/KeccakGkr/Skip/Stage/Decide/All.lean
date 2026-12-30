module

public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Embed0
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Embed1
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Embed2
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Embed3
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next00
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next01
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next02
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next03
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next10
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next11
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next12
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next13
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next20
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next21
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next22
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next23
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next30
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next31
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next32
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next33
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next40
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next41
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next42
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Next43
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Single
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways00
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways01
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways10
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways11
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways20
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways21
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways30
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways31
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways40
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Decide.Ways41

/-! # The staging's checks, for every slice group -/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

public section

/-- A check of `n` slice groups from `a` on, at one of them. -/
private theorem at_part {p : ℕ → Bool} {n a : ℕ} (h : ((List.range n).all fun i ↦ p (a + i)) = true) {zs : ℕ} (h1 : a ≤ zs) (h2 : zs < a + n) : p zs = true := by
  have := List.all_eq_true.mp h (zs - a) (List.mem_range.mpr (by omega))
  rwa [show a + (zs - a) = zs by omega] at this

private theorem at_ways {p : ℕ → Bool} (h0 : ((List.range 8).all fun i ↦ p (0 + i)) = true) (h1 : ((List.range 8).all fun i ↦ p (8 + i)) = true) : ∀ zs < 16, p zs = true := fun zs hzs ↦
  (Nat.lt_or_ge zs 8).elim (fun h ↦ at_part h0 (Nat.zero_le _) (by omega)) fun h ↦ at_part h1 h (by omega)

private theorem at_next {p : ℕ → Bool} (h0 : ((List.range 4).all fun i ↦ p (0 + i)) = true) (h1 : ((List.range 4).all fun i ↦ p (4 + i)) = true)
    (h2 : ((List.range 4).all fun i ↦ p (8 + i)) = true) (h3 : ((List.range 4).all fun i ↦ p (12 + i)) = true) : ∀ zs < 16, p zs = true := by
  intro zs hzs
  rcases (show zs < 4 ∨ (4 ≤ zs ∧ zs < 8) ∨ (8 ≤ zs ∧ zs < 12) ∨ 12 ≤ zs by omega) with h | h | h | h
  exacts [at_part h0 (Nat.zero_le _) (by omega), at_part h1 h.1 (by omega), at_part h2 h.1 (by omega), at_part h3 h (by omega)]

theorem headB_all : ∀ r < 5, ∀ zs < 16, nextHeadB r zs = true := by
  intro r hr
  interval_cases r
  exacts [at_ways headB_00 headB_01, at_ways headB_10 headB_11, at_ways headB_20 headB_21, at_ways headB_30 headB_31, at_ways headB_40 headB_41]

theorem midB_all : ∀ r < 5, ∀ zs < 16, midB r zs = true := by
  intro r hr
  interval_cases r
  exacts [at_ways midB_00 midB_01, at_ways midB_10 midB_11, at_ways midB_20 midB_21, at_ways midB_30 midB_31, at_ways midB_40 midB_41]

theorem lastB_all : ∀ r < 5, ∀ zs < 16, lastB r zs = true := by
  intro r hr
  interval_cases r
  exacts [at_ways lastB_00 lastB_01, at_ways lastB_10 lastB_11, at_ways lastB_20 lastB_21, at_ways lastB_30 lastB_31, at_ways lastB_40 lastB_41]

theorem nextB_all : ∀ r < 5, ∀ zs < 16, ((List.range 19).all fun k ↦ nextB r zs k) = true := by
  intro r hr
  interval_cases r
  exacts [at_next (p := fun zs ↦ (List.range 19).all fun k ↦ nextB 0 zs k) nextB_00 nextB_01 nextB_02 nextB_03,
    at_next (p := fun zs ↦ (List.range 19).all fun k ↦ nextB 1 zs k) nextB_10 nextB_11 nextB_12 nextB_13,
    at_next (p := fun zs ↦ (List.range 19).all fun k ↦ nextB 2 zs k) nextB_20 nextB_21 nextB_22 nextB_23,
    at_next (p := fun zs ↦ (List.range 19).all fun k ↦ nextB 3 zs k) nextB_30 nextB_31 nextB_32 nextB_33,
    at_next (p := fun zs ↦ (List.range 19).all fun k ↦ nextB 4 zs k) nextB_40 nextB_41 nextB_42 nextB_43]

/-- **The embedding loop's checks hold.** -/
theorem bodiesOk : BodiesOk where
  embed := ⟨embedB_ok, embedV_0, embedV_1, embedV_2, embedV_3⟩
  store := fun x hx s hs ↦ List.all_eq_true.mp (List.all_eq_true.mp storeB_all x (List.mem_range.mpr hx)) s (List.mem_range.mpr hs)
  next := fun r hr zs hzs k hk ↦ List.all_eq_true.mp (nextB_all r hr zs hzs) k (List.mem_range.mpr hk)
  last := lastB_all

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
