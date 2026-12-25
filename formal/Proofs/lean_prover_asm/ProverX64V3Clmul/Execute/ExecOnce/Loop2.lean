module

public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.End.ProgramLaws
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainBits
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainIter

/-!
# `execute_once` (x86-64): the hint map's loop, apart from the machine

What the loop's steps (`ExecOnce.Cuts2`) use about `Plan::new`'s model and the map's control
bytes:

- `hmFold nc hs t`: `planNew`'s fold of `listStep` over the first `t` entries (`hmFold_full`: all of
  them, as `planNew` has it); one more entry (`hmFold_succ'`), its lists' length `t`
  (`hmFold_len`), its table's length `nc` (`hmFold_atLen`), list `i` (`hmFold_get`);
- `grpBits d ctrl G`: the full bytes of group `G` (bit `j`: the byte `16 G + j` below `0x80`), the
  low 16 bits of `notGrpS` and `mergeGrpS` (`notGrp_grpBits`, `mergeGrp_grpBits`);
- the iterator: with `t` full bytes below `16 G + j0` (`fullPos`, sorted), the mask's lowest set
  bit `b` from `j0` is the `t`-th full byte and leaves `t + 1` below `16 G + b + 1` (`iter_bkt`);
  an empty rest of the group leaves `t` below the next group (`iter_grp`), which is inside the
  control bytes when items remain (`grp_next_in`).

The iterator's lemmas are `Worker.RetainIter`'s and `Worker.RetainBits`' (the `retain` loops walk
the same `hashbrown` iteration), over `ProgramLaws.fullPos` instead of a `RawTable`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (listStep RHint)
open ProverAsm.Model.End (fullPos)
open ProverX64V3Clmul.Execute.SegRun.Worker (sumBits sumBits_spec grpMaskS notGrpS mergeGrpS
  grpMaskS_getLsbD getLsbD_replaceLow get_filter_lt filter_lt_eq filter_lt_succ testBit_shr_shl)

@[expose] public section

/-- **`Plan::new`'s table after `t` entries**: `listStep` over the first `t` of `hs` from `nc`
zeros (`at`, `lists`, `k`). -/
def hmFold (nc : Nat) (hs : List (Nat × List RHint)) (t : Nat) :
    List Nat × List (List RHint × Nat) × Nat :=
  (hs.take t).foldl listStep (List.replicate nc 0, [], 0)

/-- Control byte `j` from `ctrl`, `0` where there is none. -/
def ctrlB (d : DataMem) (ctrl : BitVec 64) (j : Nat) : Nat :=
  ((d.get? (ctrl + BitVec.ofNat 64 j)).getD 0).toNat

/-- **Group `G`'s full bytes**: bit `j` set when control byte `16 G + j` is below `0x80`. -/
def grpBits (d : DataMem) (ctrl : BitVec 64) (G : Nat) : Nat :=
  sumBits (fun j ↦ ctrlB d ctrl (16 * G + j) < 0x80) 16

end

public section

/-! ## The model's fold -/

section
variable {nc : Nat} {hs : List (Nat × List RHint)}

theorem listStep_eq (a : List Nat) (l : List (List RHint × Nat)) (k : Nat) (e : Nat × List RHint) :
    listStep (a, l, k) e = (a.set e.1 (l.length + 1), l ++ [(e.2, k)], k + e.2.length) := by
  simp [listStep]

theorem hmFold_zero : hmFold nc hs 0 = (List.replicate nc 0, [], 0) := rfl

/-- **All the entries**: `planNew`'s fold. -/
theorem hmFold_full :
    hmFold nc hs hs.length = hs.foldl listStep (List.replicate nc 0, [], 0) := by
  rw [hmFold, List.take_of_length_le (Nat.le_refl _)]

theorem hmFold_succ {t : Nat} (ht : t < hs.length) :
    hmFold nc hs (t + 1) = listStep (hmFold nc hs t) hs[t] := by
  simp only [hmFold, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **One more entry**, by components. -/
theorem hmFold_succ' {t : Nat} (ht : t < hs.length) :
    hmFold nc hs (t + 1) =
      ((hmFold nc hs t).1.set hs[t].1 ((hmFold nc hs t).2.1.length + 1),
        (hmFold nc hs t).2.1 ++ [(hs[t].2, (hmFold nc hs t).2.2)],
        (hmFold nc hs t).2.2 + hs[t].2.length) := by
  rw [hmFold_succ ht]
  generalize hmFold nc hs t = q
  obtain ⟨a, l, k⟩ := q
  exact listStep_eq a l k hs[t]

/-- `t` lists after `t` entries. -/
theorem hmFold_len : ∀ {t : Nat}, t ≤ hs.length → (hmFold nc hs t).2.1.length = t
  | 0, _ => rfl
  | t + 1, h => by
    rw [hmFold_succ' (Nat.lt_of_succ_le h), List.length_append, List.length_singleton,
      hmFold_len (Nat.le_of_succ_le h)]

/-- The table keeps its `nc` entries. -/
theorem hmFold_atLen : ∀ {t : Nat}, t ≤ hs.length → (hmFold nc hs t).1.length = nc
  | 0, _ => List.length_replicate
  | t + 1, h => by
    rw [hmFold_succ' (Nat.lt_of_succ_le h), List.length_set, hmFold_atLen (Nat.le_of_succ_le h)]

/-- `at` after one more entry: the entry's `pc` set to `t + 1`. -/
theorem hmFold_at_succ {t : Nat} (ht : t < hs.length) :
    (hmFold nc hs (t + 1)).1 = (hmFold nc hs t).1.set hs[t].1 (t + 1) := by
  rw [hmFold_succ' ht, hmFold_len (Nat.le_of_lt ht)]

/-- `k` after one more entry. -/
theorem hmFold_k_succ {t : Nat} (ht : t < hs.length) :
    (hmFold nc hs (t + 1)).2.2 = (hmFold nc hs t).2.2 + hs[t].2.length := by
  rw [hmFold_succ' ht]

/-- **List `i`** of the table after `t > i` entries: entry `i`'s hints and `k` after `i`. -/
theorem hmFold_get : ∀ {t i : Nat} (ht : t ≤ hs.length) (hi : i < t),
    (hmFold nc hs t).2.1[i]? = some ((hs[i]'(Nat.lt_of_lt_of_le hi ht)).2, (hmFold nc hs i).2.2)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t + 1, i, h, hi => by
    rw [hmFold_succ' (Nat.lt_of_succ_le h)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getElem?_append_left (by rw [hmFold_len (Nat.le_of_succ_le h)]; exact hi)]
      exact hmFold_get (Nat.le_of_succ_le h) hi
    · rw [List.getElem?_append_right (by rw [hmFold_len (Nat.le_of_succ_le h)]),
        hmFold_len (Nat.le_of_succ_le h), Nat.sub_self]
      rfl

end

/-! ## The control bytes -/

section
variable {d : DataMem} {ctrl : BitVec 64} {N G : Nat}

theorem fullPos_mem {j : Nat} : j ∈ fullPos d ctrl N ↔ j < N ∧ ctrlB d ctrl j < 0x80 := by
  simp [fullPos, ctrlB]

theorem fullPos_sorted : (fullPos d ctrl N).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := N)).filter _

theorem fullPos_nodup : (fullPos d ctrl N).Nodup := List.nodup_range.filter _

theorem grpBits_testBit (b : Nat) :
    (grpBits d ctrl G).testBit b = (decide (b < 16) && decide (ctrlB d ctrl (16 * G + b) < 0x80)) :=
  (sumBits_spec _ 16).2 b

theorem grpBits_lt : grpBits d ctrl G < 2 ^ 16 := (sumBits_spec _ 16).1

/-- **A 64-bit value whose low 16 bits are group `G`'s full bytes** has `grpBits` there. -/
theorem low16_grpBits {x : BitVec 64}
    (hx : ∀ j < 16, x.getLsbD j = decide (ctrlB d ctrl (16 * G + j) < 0x80)) :
    x.toNat % 2 ^ 16 = grpBits d ctrl G := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, grpBits_testBit]
  by_cases hi : i < 16
  · simp only [hi, decide_true, Bool.true_and]
    exact hx i hi
  · simp [hi]

variable [Kraken.Labels] {env : Env} {r : Nat}

/-- **The complemented mask of a group's load** (`grp0` to `item`). -/
theorem notGrp_grpBits
    (hm : ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) =
      d.get? (ctrl + BitVec.ofNat 64 (16 * G + j))) :
    ((notGrpS r).eval env).toNat % 2 ^ 16 = grpBits d ctrl G := by
  refine low16_grpBits fun j hj ↦ ?_
  simp only [notGrpS, Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, grpMaskS_getLsbD, hm j hj, Width.bits, ctrlB]
  simp [hj, show j < 32 by omega, show j < 64 by omega]
  exact decide_eq_decide.mpr Iff.rfl

/-- **The merged mask of a group's load** (`grp` to `bkt`). -/
theorem mergeGrp_grpBits
    (hm : ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) =
      d.get? (ctrl + BitVec.ofNat 64 (16 * G + j))) :
    ((mergeGrpS r).eval env).toNat % 2 ^ 16 = grpBits d ctrl G := by
  refine low16_grpBits fun j hj ↦ ?_
  have hff : (18446744073709551615 : Nat).testBit j = true := by
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [mergeGrpS, Sym.eval, BinOp.apply]
  rw [getLsbD_replaceLow (by decide) _ _ (by omega)]
  simp only [hj, ↓reduceIte, ext, low, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    grpMaskS_getLsbD, hm j hj, Width.bits, BitVec.getLsbD_ofNat, hff, ctrlB]
  simp [show j < 64 by omega]
  exact decide_eq_decide.mpr Iff.rfl

end

/-! ## The iterator -/

section
variable {d : DataMem} {ctrl : BitVec 64} {N G : Nat}

/-- No full byte of group `G` in `[j0, b)`: as many full bytes below `16 G + b` as below
`16 G + j0`. -/
theorem filter_grp_eq {j0 b : Nat} (hjb : j0 ≤ b)
    (hnone : ∀ j', j0 ≤ j' → j' < b → (grpBits d ctrl G).testBit j' = false) (hb : b ≤ 16) :
    ((fullPos d ctrl N).filter (· < 16 * G + b)).length =
      ((fullPos d ctrl N).filter (· < 16 * G + j0)).length := by
  have key : ∀ x ∈ fullPos d ctrl N, ¬(16 * G + j0 ≤ x ∧ x < 16 * G + b) := by
    rintro x hx ⟨h1, h2⟩
    have hn := hnone (x - 16 * G) (by omega) (by omega)
    rw [grpBits_testBit, show 16 * G + (x - 16 * G) = x by omega] at hn
    have := (fullPos_mem.mp hx).2
    simp [this, show x - 16 * G < 16 by omega] at hn
  rw [filter_lt_eq (by omega) key]

/-- **The bucket the mask's lowest bit `b` names** (`bkt`): the `t`-th full byte, `t` the full bytes
below `16 G + j0`; one more below `16 G + b + 1`. -/
theorem iter_bkt {j0 b : Nat} (hGN : 16 * G + 16 ≤ N) (hjb : j0 ≤ b) (hb : b < 16)
    (hfb : (grpBits d ctrl G).testBit b = true)
    (hnone : ∀ j', j0 ≤ j' → j' < b → (grpBits d ctrl G).testBit j' = false) :
    (fullPos d ctrl N)[((fullPos d ctrl N).filter (· < 16 * G + j0)).length]? =
        some (16 * G + b) ∧
      ((fullPos d ctrl N).filter (· < 16 * G + (b + 1))).length =
        ((fullPos d ctrl N).filter (· < 16 * G + j0)).length + 1 := by
  have hmem : 16 * G + b ∈ fullPos d ctrl N := by
    refine fullPos_mem.mpr ⟨by omega, ?_⟩
    rw [grpBits_testBit] at hfb
    simpa [hb] using hfb
  have heq := filter_grp_eq (N := N) hjb hnone (Nat.le_of_lt hb)
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact get_filter_lt fullPos_sorted hmem
  · rw [show 16 * G + (b + 1) = 16 * G + b + 1 by omega, filter_lt_succ hmem fullPos_nodup, heq]

/-- **The rest of group `G` empty** (`grp`): as many full bytes below the next group. -/
theorem iter_grp {j0 : Nat} (hj0 : j0 ≤ 16)
    (hnone : ∀ j', j0 ≤ j' → j' < 16 → (grpBits d ctrl G).testBit j' = false) :
    ((fullPos d ctrl N).filter (· < 16 * (G + 1))).length =
      ((fullPos d ctrl N).filter (· < 16 * G + j0)).length := by
  rw [show 16 * (G + 1) = 16 * G + 16 by omega]
  exact filter_grp_eq hj0 hnone le_rfl

/-- A list with fewer elements below `x` than in all has one from `x` on. -/
theorem exists_ge_of_filter_lt {L : List Nat} {x : Nat} (h : (L.filter (· < x)).length < L.length) :
    ∃ y ∈ L, x ≤ y := by
  by_contra hc
  push Not at hc
  rw [List.filter_eq_self.mpr fun y hy ↦ by simpa using hc y hy] at h
  exact Nat.lt_irrefl _ h

/-- **The next group is inside the control bytes** when a full byte is left past group `G`. -/
theorem grp_next_in (hN : N % 16 = 0)
    (ht : ((fullPos d ctrl N).filter (· < 16 * (G + 1))).length < (fullPos d ctrl N).length) :
    16 * (G + 1) + 16 ≤ N := by
  obtain ⟨y, hy, hle⟩ := exists_ge_of_filter_lt ht
  have := (fullPos_mem.mp hy).1
  omega

/-- The mask's low 16 bits zero: no full byte of the group from `j0`. -/
theorem none_of_zero {F j0 : Nat} (h : F >>> j0 <<< j0 = 0) :
    ∀ j', j0 ≤ j' → j' < 16 → F.testBit j' = false := fun j' hj _ ↦ by
  have := testBit_shr_shl F j0 j'
  rw [h, Nat.zero_testBit] at this
  simpa [hj] using this.symm

end

end

end ProverX64V3Clmul.Execute.ExecOnce
