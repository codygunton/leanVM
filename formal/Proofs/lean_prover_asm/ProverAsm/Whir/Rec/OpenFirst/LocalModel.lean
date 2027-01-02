module

public import ProverAsm.Whir.Rec.OpenFirst.Stay
public import ProverAsm.Commit.X64.Absorb.ALoop
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Commit.X64.Absorb.Leaves
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Heavy

/-!
# The openings of level 0: the local tree's nodes, level by level

- `localSt a qs t`: the local tree after `t` levels. `localOf_eq`: after the cut's levels it is the local tree.
- `leaves_level`: what `LeafHasher::hash` writes is level 0. `next_level`: what `hash_many_from_state_uninit` writes from level `t` is level `t + 1`.
- `local_at`: all levels below the cut, in the flat buffer.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit.Merkle (rowsOf)
open ProverAsm.Model.Merkle (Builder LeafHasher openLocal flatStart zeroPrefix)
open ProverAsm.Commit.X64.Absorb (LevelAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Prover

@[expose] public section

/-- The hasher of a row: its own zero lanes are hashed before. -/
def rowHasher (a : RecArgs) : LeafHasher := LeafHasher.new (8 * rowWordsOf a.nLanes) (8 * rowWordsOf a.nLanes) (8 * 64)

/-- The local tree after `t` levels. -/
def localSt (a : RecArgs) (qs : List Nat) (t : Nat) : Builder :=
  ((⟨(rowsB a qs).length, 0, rowHasher a, 1, fun _ _ ↦ none, fun _ _ ↦ 0⟩ : Builder).hashLeaves keccakF1600 0 (rowsB a qs)).climb keccakF1600 0 0 (rowsB a qs).length t

/-- Whether the hasher copies a row into a larger image. -/
def stagedOf (a : RecArgs) : Bool := decide ((rowHasher a).image ≠ 8 * rowWordsOf a.nLanes)

end

public section

variable {a : RecArgs} {qs : List Nat}

theorem localOf_eq : localOf a qs = localSt a qs (cutOf (dom a)) := rfl

theorem rowsB_length (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64) : (rowsB a qs).length = (leaves a qs).length := by
  obtain ⟨j, j1, -, hj, -⟩ := row_bounds h1 h2
  unfold rowsB ProverAsm.Contract.Commit.Merkle.rowsOf
  rw [List.length_map, List.length_range, ProverAsm.Contract.Commit.length_flatMap_toBytes, groupWords_length, ← Nat.mul_assoc]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- The hasher's numbers, for a row of `8 j` words. -/
theorem hasher_eq {j : Nat} (hj : rowWordsOf a.nLanes = 8 * j) (h8 : j ≤ 8) : (rowHasher a).rowBytes = 64 * j ∧ (rowHasher a).zeroBlocks = (512 - 64 * j) / 136 ∧ (rowHasher a).image = 512 - (512 - 64 * j) / 136 * 136 := by
  unfold rowHasher LeafHasher.new
  rw [hj]
  refine ⟨by show 8 * (8 * j) = _; omega, ?_, ?_⟩
  · show (8 * 64 - 8 * (8 * j)) / 136 = _
    rw [show 8 * 64 - 8 * (8 * j) = 512 - 64 * j by omega]
  · show 8 * 64 - (8 * 64 - 8 * (8 * j)) / 136 * 136 = _
    rw [show 8 * 64 - 8 * (8 * j) = 512 - 64 * j by omega]

theorem localSt_leaves (t : Nat) : (localSt a qs t).leaves = rowHasher a := by
  unfold localSt
  simp

/-- A later level does not change an earlier one. -/
theorem localSt_low {l i : Nat} : ∀ {t : Nat}, l ≤ t → (localSt a qs t).nodes l i = (localSt a qs l).nodes l i
  | 0, h => by obtain rfl : l = 0 := by omega
               rfl
  | t + 1, h => by
    by_cases he : l = t + 1
    · rw [he]
    · have e : localSt a qs (t + 1) = (localSt a qs t).climbLevel keccakF1600 (0 + t) (0 >>> t) ((rowsB a qs).length >>> t) := ProverAsm.Model.Merkle.Builder.climb_succ t _ 0 0 _
      rw [e, ProverAsm.Model.Merkle.Builder.climbLevel_nodes, ite_eq_right (by omega)]
      exact localSt_low (by omega)

theorem level_low {d : DataMem} {l f m t : Nat} {X : BitVec 64} (h : l ≤ t) : LevelAt d (localSt a qs t) l f m X ↔ LevelAt d (localSt a qs l) l f m X := by
  unfold LevelAt
  simp only [localSt_low h]

/-- **The leaves**: what `LeafHasher::hash` writes. -/
theorem leaves_level {d : DataMem} {X : BitVec 64} (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64)
    (h : BytesAt d X (leafDigests (stagedOf a) (8 * rowWordsOf a.nLanes) (rowHasher a).image (zeroPrefix keccakF1600 (rowHasher a).zeroBlocks) ((groupWords a qs).flatMap K.toBytes) (leaves a qs).length)) :
    LevelAt d (localSt a qs 0) 0 0 (leaves a qs).length X := fun i hi ↦ by
  have hl := rowsB_length (qs := qs) h1 h2
  refine ⟨(rowHasher a).hash keccakF1600 ((rowsB a qs).getD i []), ?_, ?_⟩
  · show ((Builder.hashLeaves keccakF1600 _ 0 (rowsB a qs)).nodes 0 (0 + i)) = _
    rw [ProverAsm.Commit.X64.Absorb.hashLeaves_nodes, ite_eq_left ⟨rfl, Nat.zero_le _, by omega⟩, Nat.zero_add, Nat.sub_zero]
  · have := ProverAsm.Commit.X64.Absorb.bytesAt_flatMap_range (w := 32) (fun i ↦ NativeProver.Transcript.length_digestBytes _) h hi
    rw [show spongeFrom (zeroPrefix keccakF1600 (rowHasher a).zeroBlocks) (leafImage (stagedOf a) (8 * rowWordsOf a.nLanes) (rowHasher a).image (chunk ((groupWords a qs).flatMap K.toBytes) (8 * rowWordsOf a.nLanes) i)) =
      (rowHasher a).hash keccakF1600 ((rowsB a qs).getD i []) from ProverAsm.Commit.X64.Absorb.leafDigest_row (rowHasher a) (groupWords a qs) (by show i < (rowsB a qs).length; omega)] at this
    exact this

/-- **The next level**: what `hash_many_from_state_uninit` writes. -/
theorem next_level {d d' : DataMem} {X Y : BitVec 64} {t : Nat} (h1 : 1 ≤ a.nLanes) (h2 : a.nLanes ≤ 64) (h : LevelAt d (localSt a qs t) t 0 ((leaves a qs).length / 2 ^ t) X) (hm : (leaves a qs).length / 2 ^ t % 2 = 0)
    (hout : BytesAt d' Y (hashMany (bytesOf d X (32 * ((leaves a qs).length / 2 ^ t))) 64 (Vector.replicate 25 0) ((leaves a qs).length / 2 ^ t / 2))) :
    LevelAt d' (localSt a qs (t + 1)) (t + 1) 0 ((leaves a qs).length / 2 ^ (t + 1)) Y := by
  have e : localSt a qs (t + 1) = (localSt a qs t).climbLevel keccakF1600 t 0 ((leaves a qs).length / 2 ^ t) := by
    refine (ProverAsm.Model.Merkle.Builder.climb_succ t _ 0 0 _).trans ?_
    rw [Nat.zero_add, Nat.zero_shiftRight, Nat.shiftRight_eq_div_pow, show (rowsB a qs).length / 2 ^ t = (leaves a qs).length / 2 ^ t by rw [rowsB_length h1 h2]]
    rfl
  have := ProverAsm.Commit.X64.Absorb.level_hashMany (f := 0) h hm rfl hout
  rw [e, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact this

/-- **The levels below the cut**, each where the flat buffer has it. -/
theorem local_at {d : DataMem} {lp : BitVec 64} (h : ∀ l < cutOf (dom a), LevelAt d (localSt a qs l) l 0 ((leaves a qs).length / 2 ^ l) (lp + BitVec.ofNat 64 (32 * flatStart (leaves a qs).length l))) : LocalAt a qs lp d := by
  intro l hl i hi
  obtain ⟨v, h1, h2⟩ := (level_low (Nat.le_of_lt hl)).mpr (h l hl) i hi
  rw [Nat.zero_add] at h1
  refine ⟨v, localOf_eq ▸ h1, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at h2
  exact h2

end

#guard_axioms leaves_level
#guard_axioms next_level

end ProverAsm.Whir.Rec.OpenFirst
