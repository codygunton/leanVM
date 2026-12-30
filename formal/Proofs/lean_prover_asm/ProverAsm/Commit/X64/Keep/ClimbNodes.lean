module

public import ProverAsm.Commit.X64.Absorb.SiteBytes
public import ProverAsm.Commit.X64.Complete.Acc
public import ProverAsm.Commit.X64.Complete.Vals
import ProverAsm.Heavy

/-!
# The nodes of one climb

`complete` climbs a group: `n` nodes of a level `L` from the node `F`. It hashes them, their parents, and so on up to a
height, and then counts at a `lock xadd` or returns. On that climb it touches only the group's nodes and their ancestors
up to the height.

- `climbSet`: the bytes of those nodes, as a set of nodes of the tree. The height is the one of the code: to the root
  for a group that is a whole level, else `climbHeight`.
- `climbSet_range`, `climbSet_of`: the ranges that the machine touches (`Complete.Call.groupNd`) are in the set.
- `climbSet_buf`: the set is in the nodes' buffer. `climbSet_builder`: each byte is one of the builder's nodes.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The nodes of the climb of a group**, `n` nodes of level `L` from `F`, in a tree of `N` leaves cut at `cut` with
its nodes at `np`: the group's nodes and their ancestors, up to the root for a group that is a whole level, else as high
as `complete` climbs before its next `lock xadd`. -/
def climbSet (np : BitVec 64) (N cut L F n : Nat) (q : BitVec 64) : Prop :=
  ∃ j i, InTree N cut j i ∧ (L ≤ j ∧ j ≤ L + (if n = N >>> L then Nat.log2 n else Builder.climbHeight 4 n)) ∧
    (F >>> (j - L) ≤ i ∧ i < F >>> (j - L) + n >>> (j - L)) ∧ InRange (nodeAddr np N cut j i) 32 q

/-- The height of the code's climb is in the set's, for a group with a node. -/
theorem climbHeight_set {N L n : Nat} (hn : 0 < n) :
    Builder.climbHeight 4 n ≤ if n = N >>> L then Nat.log2 n else Builder.climbHeight 4 n := by
  split
  · exact (ProverAsm.Commit.X64.Complete.climbHeight_le n).resolve_right (Nat.ne_of_gt hn)
  · exact Nat.le_refl _

/-- **The range of a group's ancestors `t` levels up is in the set**, for a group inside its level. -/
theorem climbSet_range {np q : BitVec 64} {N cut L F n h t : Nat} (hN : N = 2 ^ h) (hcL : cut ≤ L)
    (hin : F + n ≤ N >>> L) (ht : t ≤ if n = N >>> L then Nat.log2 n else Builder.climbHeight 4 n)
    (hq : InRange (off np (32 * (flatStart N (L + t) - flatStart N cut + F >>> t))) (32 * (n >>> t)) q) :
    climbSet np N cut L F n q := by
  have hk : (q - off np (32 * (flatStart N (L + t) - flatStart N cut + F >>> t))).toNat < 32 * (n >>> t) := hq
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  generalize (q - off np (32 * (flatStart N (L + t) - flatStart N cut + F >>> t))).toNat = k at hk e
  -- the group is inside its level at each height
  have hle : F >>> t + n >>> t ≤ N >>> (L + t) := by
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow F t, Nat.shiftRight_eq_div_pow n t,
      Nat.shiftRight_eq_div_pow (N >>> L) t]
    refine Nat.le_trans ((Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr ?_) (Nat.div_le_div_right hin)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  have hi : F >>> t + k / 32 < N >>> (L + t) := by
    generalize N >>> (L + t) = X at hle ⊢
    generalize F >>> t = f at hle ⊢
    generalize n >>> t = w at hk hle
    omega
  have hj : L + t ≤ Nat.log2 N := by
    rw [hN, Nat.log2_two_pow]
    refine Nat.le_of_not_lt fun hlt ↦ ?_
    rw [hN, Nat.shiftRight_eq_div_pow (2 ^ h) (L + t), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)] at hi
    exact Nat.not_lt_zero _ hi
  have hcj : cut ≤ L + t := Nat.le_trans hcL (Nat.le_add_right _ _)
  refine ⟨L + t, F >>> t + k / 32, ⟨hcj, hj, hi⟩, ⟨Nat.le_add_right _ _, Nat.add_le_add_left ht L⟩, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    generalize F >>> t = f
    generalize n >>> t = w at hk ⊢
    omega
  · have e2 : off np (32 * (flatStart N (L + t) - flatStart N cut + F >>> t)) + BitVec.ofNat 64 k =
        off np (32 * (flatStart N (L + t) - flatStart N cut + (F >>> t + k / 32))) + BitVec.ofNat 64 (k % 32) := by
      unfold off
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      generalize flatStart N (L + t) - flatStart N cut = b
      generalize F >>> t = f
      omega
    rw [Absorb.nodeAddr_eq np hcj, e, e2]
    exact ProverAsm.Runtime.inRange_add (Nat.mod_lt _ (by decide))

/-- **What a call of `complete` touches on one climb is in the set** (`Complete.Call.groupNd`). -/
theorem climbSet_of {c : Complete.Call} {L F n H h : Nat} (hN : c.N = 2 ^ h) (hcL : c.cut ≤ L)
    (hin : F + n ≤ c.N >>> L) (hH : H ≤ if n = c.N >>> L then Nat.log2 n else Builder.climbHeight 4 n)
    {q : BitVec 64} (hq : c.groupNd L F n H q) : climbSet c.np c.N c.cut L F n q := by
  obtain ⟨t, ht, hq⟩ := hq
  exact climbSet_range hN hcL hin (Nat.le_trans ht hH) hq

/-- The set is in the nodes' buffer. -/
theorem climbSet_buf {np q : BitVec 64} {N cut L F n h : Nat} (hN : N = 2 ^ h) (hq : climbSet np N cut L F n q) :
    InRange np (32 * ((2 * N) >>> cut - 1)) q := by
  obtain ⟨j, i, ⟨hcj, hj, hi⟩, -, -, hr⟩ := hq
  rw [hN, Nat.log2_two_pow] at hj
  rw [hN, Nat.shiftRight_eq_div_pow, Nat.pow_div hj (by decide)] at hi
  have hlt := Complete.idx_lt_len hN hcj hj hi
  rw [Absorb.nodeAddr_eq np hcj] at hr
  have hk : (q - off np (32 * (flatStart N j - flatStart N cut + i))).toNat < 32 := hr
  have e := ProverAsm.Runtime.eq_add_of_inRange hr
  generalize (q - off np (32 * (flatStart N j - flatStart N cut + i))).toNat = k at hk e
  have e2 : off np (32 * (flatStart N j - flatStart N cut + i)) + BitVec.ofNat 64 k =
      np + BitVec.ofNat 64 (32 * (flatStart N j - flatStart N cut + i) + k) := by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, e2]
  have hlt : flatStart N j - flatStart N cut + i < (2 * N) >>> cut - 1 := hlt
  refine ProverAsm.Runtime.inRange_add ?_
  generalize (2 * N) >>> cut - 1 = X at hlt ⊢
  generalize flatStart N j - flatStart N cut + i = y at hlt ⊢
  omega

/-- Each byte of the set is a node's of the builder. -/
theorem climbSet_builder {np q : BitVec 64} {N cut L F n : Nat} {uptr : Nat → BitVec 64}
    (hq : climbSet np N cut L F n q) : InBuilder np uptr N cut q := by
  obtain ⟨j, i, hin, -, -, hr⟩ := hq
  exact .inl ⟨j, i, hin, hr⟩

end

#guard_axioms climbSet_range
#guard_axioms climbSet_of
#guard_axioms climbSet_buf
#guard_axioms climbSet_builder

end ProverAsm.Commit.X64.Keep
