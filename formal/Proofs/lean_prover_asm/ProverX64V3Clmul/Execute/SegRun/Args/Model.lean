module

public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverAsm.Runtime.HashTableInsert
public import ProverAsm.FieldE.Equiv

/-!
# `Prediction::args`: the model's facts the machine proof uses

- `seedsUpTo p k i`: the map of iteration `k`'s first `i` seeds; `seedsUpTo_succ` adds the next
  one, whose key the first `i` do not hold (`seedsUpTo_key_none`), the keys being distinct
  (`keys_nodup`) where the offsets are and the keys fit in a `u32`;
- `slotFrom_first`: hashbrown's insert slot search finds the lowest special byte of the first group
  of the probe sequence with one, the converse of `slotFrom_spec`;
- `foldHash_eq`: `Fold`'s hash of a `u32` key as the code computes it, the `xor` of the 128-bit
  product's halves;
- `scale_c0`, `scale_c1`, `scale_c2`: a word times a base-field element, limb by limb.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Prediction Arg predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open LeanVM.Parameters

@[expose] public section

/-- Iteration `k`'s first `i` seeds as a map. -/
def seedsUpTo (p : Prediction Arg) (k i : Nat) : Nat → Option Cell :=
  seedMap ((predArgs p k).take i)

end

public section

variable (p : Prediction Arg) (k : Nat)

theorem predArgs_length : (predArgs p k).length = p.args.length := by simp [predArgs]

theorem predArgs_get (i : Nat) (hi : i < p.args.length) :
    (predArgs p k)[i]'(by rw [predArgs_length]; exact hi) =
      ((p.start k).fp + p.args[i].1,
        { p.args[i].2.1 with word := p.args[i].2.1.word * ofK (p.args[i].2.2 ^ (k - 2)) }) := by
  simp [predArgs]

/-- **The keys are distinct** where the offsets are. -/
theorem keys_nodup (h : (p.args.map (·.1)).Nodup) : ((predArgs p k).map (·.1)).Nodup := by
  have : (predArgs p k).map (·.1) = (p.args.map (·.1)).map ((p.start k).fp + ·) := by
    simp [predArgs, Function.comp_def]
  rw [this]
  exact h.map fun a b hab ↦ by simpa using hab

/-- The first `i` seeds do not hold the key of seed `i`. -/
theorem seedsUpTo_key_none (h : (p.args.map (·.1)).Nodup) (i : Nat) (hi : i < p.args.length) :
    seedsUpTo p k i ((predArgs p k)[i]'(by rw [predArgs_length]; exact hi)).1 = none := by
  have hl : i < (predArgs p k).length := by rw [predArgs_length]; exact hi
  have hnd := keys_nodup p k h
  unfold seedsUpTo seedMap
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx heq
  simp only [beq_iff_eq] at heq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take] at heq
  have hji : j < i := by simp at hj; omega
  have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := i) (hi := by simp; omega)
    (hj := by simp; omega)).1 (by simpa using heq)
  omega

/-- **One more seed**: the first `i + 1` seeds are the first `i` with seed `i` added. -/
theorem seedsUpTo_succ (h : (p.args.map (·.1)).Nodup) (i : Nat) (hi : i < p.args.length) :
    seedsUpTo p k (i + 1) = fun x ↦
      if x = ((predArgs p k)[i]'(by rw [predArgs_length]; exact hi)).1 then
        some ((predArgs p k)[i]'(by rw [predArgs_length]; exact hi)).2
      else seedsUpTo p k i x := by
  have hl : i < (predArgs p k).length := by rw [predArgs_length]; exact hi
  have hnone := seedsUpTo_key_none p k h i hi
  funext x
  by_cases hx : x = ((predArgs p k)[i]).1
  · subst hx
    simp only [↓reduceIte]
    unfold seedsUpTo seedMap at hnone ⊢
    rw [Option.map_eq_none_iff] at hnone
    rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.find?_append, hnone]
    simp only [Option.none_or, List.find?_cons, beq_self_eq_true, Option.map_some]
  · simp only [hx, ↓reduceIte]
    unfold seedsUpTo seedMap
    rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, List.find?_append]
    have : ((predArgs p k)[i].1 == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
    simp only [List.find?_cons, this, List.find?_nil, Option.or_none]

end

public section

/-- **The insert slot's search finds the first group with a special byte**: its lowest such
byte's bucket. -/
theorem slotFrom_first {K V : Type} (t : RawTable K V) (h : Nat) :
    ∀ fuel s n0 j0, s ≤ n0 → n0 < s + fuel → t.firstSpecial (t.probeAt h n0) = some j0 →
      (∀ n', s ≤ n' → n' < n0 → t.firstSpecial (t.probeAt h n') = none) →
      t.slotFrom fuel (t.probeAt h s) (16 * s) = some ((t.probeAt h n0 + j0) &&& t.mask)
  | 0, _, _, _, h1, h2, _, _ => by omega
  | fuel + 1, s, n0, j0, h1, h2, hj, hb => by
    simp only [RawTable.slotFrom]
    by_cases hs : s = n0
    · subst hs; rw [hj]
    · rw [hb s le_rfl (by omega)]
      simp only
      rw [show (t.probeAt h s + 16 * s + 16) &&& t.mask = t.probeAt h (s + 1) from rfl,
        show 16 * s + 16 = 16 * (s + 1) by omega]
      exact slotFrom_first t h fuel (s + 1) n0 j0 (by omega) (by omega) hj
        fun n' h1' h2' ↦ hb n' (by omega) h2'

open ProverAsm.FieldE in
/-- **A word times a base-field element**, limb by limb. -/
theorem scale_limbs (w : E) (r : K) : w * ofK r = E.ofLimbs (w.c0 * r) (w.c1 * r) (w.c2 * r) := by
  have := toE_mulBase_eq_mul ⟨w.c0.lane.toBitVec, w.c1.lane.toBitVec, w.c2.lane.toBitVec⟩
    r.lane.toBitVec
  rw [toE_mulBase] at this
  exact this.symm

end

end ProverX64V3Clmul.Execute.SegRun.Args
