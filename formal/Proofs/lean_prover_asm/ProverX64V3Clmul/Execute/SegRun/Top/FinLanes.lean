module

public import ProverX64V3Clmul.Execute.SegRun.Top.AppRows
public import ProverX64V3Clmul.Pool.FinishCall.Steps
public import ProverX64V3Clmul.Execute.WalkMem.RowsAppend
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverAsm.Model.Segments.SegMachine
import ProverAsm.Heavy

/-!
# `finish` appends the outputs' Keccak states (x86-64)

`newLanes`: the outputs' states, one output after the other. `lanesAppended_of`: the steps loop's end, `steps`'
bytes before and then each output's (`FinishCall.lanesBytes`), is `WalkMem.LanesAppended` with them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Segments (SegOut)
open ProverX64V3Clmul.Pool.FinishCall (lanesLen)
open ProverX64V3Clmul.Execute.WalkMem (LanesAppended)

@[expose] public section

/-- The outputs' Keccak states, in order. -/
def newLanes (gs : List SegOut) : Array KeccakState := (gs.flatMap fun g ↦ g.2.2.toList).toArray

/-- Output `k`'s states, none past the outputs. -/
def laneOf (gs : List SegOut) (k : Nat) : List KeccakState := ((gs[k]?).map fun g ↦ g.2.2.toList).getD []

end

public section

theorem foldl_lanes : ∀ (gs : List SegOut) (ks : Array KeccakState),
    gs.foldl (fun ks g ↦ ks ++ g.2.2) ks = ks ++ newLanes gs
  | [], ks => by simp [newLanes]
  | g :: gs, ks => by
    rw [List.foldl_cons, foldl_lanes gs]
    apply Array.ext'
    simp [newLanes]

theorem newLanes_flat (gs : List SegOut) :
    (newLanes gs).toList = (List.range gs.length).flatMap (laneOf gs) := by
  unfold newLanes
  rw [List.toList_toArray]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl

theorem lanesLen_sum (nl : Nat → Nat) : ∀ k, lanesLen nl k = ((List.range k).map nl).sum
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← lanesLen_sum nl k]
    simp [lanesLen]

/-- Byte `t` of output `k`'s states among the outputs'. -/
theorem lanesBytes_get (d : DataMem) (ln : Nat → BitVec 64) (nl : Nat → Nat) {k t : Nat} (ht : t < 200 * nl k) :
    ∀ {L}, k < L → (Pool.FinishCall.lanesBytes d ln nl L)[200 * lanesLen nl k + t]? =
      some ((d.get? (ln k + BitVec.ofNat 64 t)).getD 0)
  | 0, h => absurd h (Nat.not_lt_zero k)
  | L + 1, h => by
    have hl := Pool.FinishCall.lanesBytes_length d ln nl L
    unfold Pool.FinishCall.lanesBytes
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hk | rfl
    · have ih := lanesBytes_get d ln nl ht hk
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ih).1]
      exact ih
    · rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      unfold NativeRustcX64.bytesOf
      rw [List.getElem?_map, List.getElem?_range ht]
      rfl

/-- **`steps`' end is the outputs' states appended**: `steps` holds its bytes `B0` and the outputs' (from `d1`),
which are the states of `gs` in `d`. -/
theorem lanesAppended_of {d d1 m : DataMem} {la : BitVec 64} {hk hh : VecHdr} {ks : Array KeccakState}
    {gs : List SegOut} {ln : Nat → BitVec 64} {nl : Nat → Nat} {B0 : List UInt8}
    (hv : VecHdrAt d la hk ks.size) (hB : BytesAt d hk.ptr B0) (hB0 : B0.length = 200 * ks.size)
    (hnl : ∀ k g, gs[k]? = some g → nl k = g.2.2.size)
    (hw : ∀ k g, gs[k]? = some g → ∀ j (hj : j < g.2.2.size) i (hi : i < 25),
      WordAt d (ln k + BitVec.ofNat 64 (200 * j + 8 * i)) 8 g.2.2[j][i].toNat)
    (hag : ∀ k < gs.length, ∀ t < 200 * nl k, d1.get? (ln k + BitVec.ofNat 64 t) = d.get? (ln k + BitVec.ofNat 64 t))
    (hv' : VecHdrAt m la hh (ks.size + lanesLen nl gs.length))
    (hB' : BytesAt m hh.ptr (B0 ++ Pool.FinishCall.lanesBytes d1 ln nl gs.length)) :
    LanesAppended d m la hk hh ks (newLanes gs) := by
  have hlk : ∀ k < gs.length, (laneOf gs k).length = nl k := fun k hk' ↦ by
    have hg : gs[k]? = some gs[k] := List.getElem?_eq_getElem hk'
    rw [hnl k _ hg]
    unfold laneOf
    rw [hg]
    simp
  have hsum : ∀ k ≤ gs.length, ((List.range k).map fun p ↦ (laneOf gs p).length).sum = lanesLen nl k := fun k hk' ↦ by
    rw [lanesLen_sum]
    exact congrArg _ (List.map_congr_left fun p hp ↦ hlk p (by have := List.mem_range.1 hp; omega))
  have hsz : (newLanes gs).size = lanesLen nl gs.length := by
    rw [← Array.length_toList, newLanes_flat, flat_length, hsum _ (Nat.le_refl _)]
  have hget : ∀ {i : Nat} {x : UInt8}, (B0 ++ Pool.FinishCall.lanesBytes d1 ln nl gs.length)[i]? = some x →
      m.get? (hh.ptr + BitVec.ofNat 64 i) = some x := fun {i x} hx ↦ by
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hx
    rw [hB' i hi, e]
  refine ⟨hv, by rw [Array.size_append, hsz]; exact hv', fun j hj i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hj' : (newLanes gs).toList[j]? = some (newLanes gs)[j] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hj]
    rw [newLanes_flat] at hj'
    obtain ⟨k, hk', t, h1, h2⟩ := flat_get _ _ _ _ hj'
    rw [hsum k (Nat.le_of_lt hk')] at h2
    have hg : gs[k]? = some gs[k] := List.getElem?_eq_getElem hk'
    unfold laneOf at h1
    rw [hg, Option.map_some, Option.getD_some, Array.getElem?_toList] at h1
    obtain ⟨ht, e⟩ := Array.getElem?_eq_some_iff.1 h1
    have hw0 := hw k _ hg t ht i hi
    rw [e] at hw0
    have hnk := hnl k _ hg
    refine WalkMem.WordAt.of_shift hw0 fun b hb ↦ ?_
    have hs : 200 * t + 8 * i + b < 200 * nl k := by rw [hnk]; omega
    rw [add_ofNat_ofNat _ rfl, add_ofNat_ofNat _ rfl, ← hag k hk' _ hs]
    have hx := lanesBytes_get d1 ln nl hs hk'
    have hm : (d.get? (ln k + BitVec.ofNat 64 (200 * t + 8 * i + b))).isSome := by
      have := hw0.1 b hb
      rwa [add_ofNat_ofNat _ rfl] at this
    rw [← hag k hk' _ hs] at hm
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 hm
    rw [hx']
    refine hget ?_
    rw [List.getElem?_append_right (by unfold WalkMem.lanesBytes; omega), hB0,
      show WalkMem.lanesBytes * (ks.size + j) + 8 * i + b - 200 * ks.size =
        200 * lanesLen nl k + (200 * t + 8 * i + b) by unfold WalkMem.lanesBytes; omega, hx, hx', Option.getD_some]
  · have hi : i < B0.length := by rw [hB0]; exact hi
    rw [hB i hi]
    refine hget ?_
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

end

#guard_axioms lanesAppended_of

end ProverX64V3Clmul.Execute.SegRun.Top
