module

/-!
# Min/max networks, and the 0-1 principle

A sorting network that the compiler lowered to `cmp`/`cmov` pairs computes, slot by slot, minima and maxima of
earlier slots. `MM` is such a slot's term over the slots of the stage before; a stage (`List MM`) maps the slots to
new slots, a network is a list of stages (`run`).

**The 0-1 principle** (`run_sorted_perm`): a network that sorts every list of `n` `0`s and `1`s, keeping its number of
`1`s, sorts every list of `n` naturals into a permutation of it. A monotone map that keeps `0` commutes with the
network (`run_map`); the threshold `th t` (`1` from `t` on) takes an unsorted pair of the output to an unsorted pair of
a 0-1 output, and the count of the elements from `t` on to the count of `1`s, which the network keeps.

**The check** (`ok01`) runs the network on all `2 ^ n` 0-1 lists at once: slot `i` a mask whose bit `j` is slot `i`
of the run on the list whose bits are `j`'s (`ins`, `Rel`), a minimum the masks' `&&&`, a maximum their `|||`. The
output must be, slot `i`, the mask of the lists with at least `n - i` `1`s (`cnts`): the run on a 0-1 list with `k`
`1`s is then `n - k` `0`s and `k` `1`s (`net01`). The kernel decides it with a few hundred operations on
`2 ^ n`-bit numbers.
-/

@[expose] public section

namespace ProverAsm.Model.Sort.Net

/-- A min/max term over a list's slots. -/
inductive MM
  | at (i : Nat)
  | min (a b : MM)
  | max (a b : MM)
  deriving DecidableEq, Repr

/-- Its value over the slots `v`. -/
def MM.eval (v : List Nat) : MM → Nat
  | .at i => v.getD i 0
  | .min a b => Min.min (a.eval v) (b.eval v)
  | .max a b => Max.max (a.eval v) (b.eval v)

/-- A network: its stages in turn, each the new slots as terms over the old. -/
def run : List (List MM) → List Nat → List Nat
  | [], v => v
  | s :: net, v => run net (s.map (·.eval v))

/-! ## Monotone maps commute -/

section
variable {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b) (hf0 : f 0 = 0)
include hf hf0

theorem MM.eval_map (v : List Nat) : ∀ m : MM, m.eval (v.map f) = f (m.eval v)
  | .at i => by
    simp only [MM.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases v[i]? <;> simp [hf0]
  | .min a b => by
    rw [MM.eval, MM.eval, MM.eval_map v a, MM.eval_map v b]
    rcases Nat.le_total (a.eval v) (b.eval v) with h' | h'
    · rw [Nat.min_eq_left h', Nat.min_eq_left (hf _ _ h')]
    · rw [Nat.min_eq_right h', Nat.min_eq_right (hf _ _ h')]
  | .max a b => by
    rw [MM.eval, MM.eval, MM.eval_map v a, MM.eval_map v b]
    rcases Nat.le_total (a.eval v) (b.eval v) with h' | h'
    · rw [Nat.max_eq_right h', Nat.max_eq_right (hf _ _ h')]
    · rw [Nat.max_eq_left h', Nat.max_eq_left (hf _ _ h')]

theorem run_map : ∀ (net : List (List MM)) (v : List Nat), (run net v).map f = run net (v.map f)
  | [], _ => rfl
  | s :: net, v => by
    have hs : s.map (·.eval (v.map f)) = (s.map (·.eval v)).map f := by
      simp only [List.map_map]
      exact List.map_congr_left fun m _ => MM.eval_map hf hf0 v m
    rw [run, run, hs, run_map net _]

end

/-! ## All 0-1 lists at once -/

/-- A term's mask over the slots' masks. -/
def MM.mask (X : List Nat) : MM → Nat
  | .at i => X.getD i 0
  | .min a b => a.mask X &&& b.mask X
  | .max a b => a.mask X ||| b.mask X

/-- The network over masks. -/
def runM : List (List MM) → List Nat → List Nat
  | [], X => X
  | s :: net, X => runM net (s.map (·.mask X))

/-- Among the `2 ^ n` numbers below `2 ^ n`, those with bit `i` set. -/
def inp : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => if i = n then (2 ^ 2 ^ n - 1) <<< 2 ^ n else inp n i ||| inp n i <<< 2 ^ n

/-- The input slots' masks. -/
def ins (n : Nat) : List Nat := (List.range n).map (inp n)

/-- Entry `c`: the mask of the inputs with at least `c` of the slots `X` set (`all` the inputs; `n + 1` entries). -/
def cnts (all n : Nat) : List Nat → List Nat
  | [] => all :: List.replicate n 0
  | x :: X => all :: List.zipWith (fun a b => a ||| (b &&& x)) (cnts all n X).tail (cnts all n X)

/-- **The 0-1 check**: on every 0-1 list, slot `i` of the output is `1` exactly when the list has `n - i` `1`s. -/
def ok01 (net : List (List MM)) (n : Nat) : Bool :=
  runM net (ins n) == (List.range n).map fun i => (cnts (2 ^ 2 ^ n - 1) n (ins n)).getD (n - i) 0

theorem getD_lt {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_ge {l : List Nat} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- Bit `j` of the masks `X` is the 0-1 list `v`. -/
def Rel (j : Nat) (X v : List Nat) : Prop := ∀ i, v.getD i 0 ≤ 1 ∧ (X.getD i 0).testBit j = (v.getD i 0 == 1)

theorem MM.mask_rel {j : Nat} {X v : List Nat} (h : Rel j X v) :
    ∀ m : MM, m.eval v ≤ 1 ∧ (m.mask X).testBit j = (m.eval v == 1)
  | .at i => h i
  | .min a b => by
    obtain ⟨ha1, ha2⟩ := MM.mask_rel h a
    obtain ⟨hb1, hb2⟩ := MM.mask_rel h b
    simp only [MM.eval, MM.mask, Nat.testBit_and, ha2, hb2]
    generalize a.eval v = x at *
    generalize b.eval v = y at *
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
  | .max a b => by
    obtain ⟨ha1, ha2⟩ := MM.mask_rel h a
    obtain ⟨hb1, hb2⟩ := MM.mask_rel h b
    simp only [MM.eval, MM.mask, Nat.testBit_or, ha2, hb2]
    generalize a.eval v = x at *
    generalize b.eval v = y at *
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

theorem rel_run {j : Nat} : ∀ (net : List (List MM)) {X v : List Nat}, Rel j X v → Rel j (runM net X) (run net v)
  | [], _, _, h => h
  | s :: net, X, v, h => by
    refine rel_run net fun i => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s[i]? with
    | none => simp
    | some m => simpa using MM.mask_rel h m

theorem length_runM : ∀ (net : List (List MM)) {X v : List Nat}, X.length = v.length →
    (runM net X).length = (run net v).length
  | [], _, _, h => h
  | s :: net, _, _, _ => length_runM net (by simp)

theorem testBit_inp : ∀ (n i j : Nat), i < n → (inp n i).testBit j = (decide (j < 2 ^ n) && j.testBit i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, h => by
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [hp]
    by_cases hi : i = n
    · subst hi
      simp only [inp, ↓reduceIte, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 2 ^ i
      · rw [Nat.testBit_lt_two_pow hj]
        simp [show ¬2 ^ i ≤ j by omega]
      · obtain ⟨r, rfl⟩ : ∃ r, j = 2 ^ i + r := ⟨j - 2 ^ i, by omega⟩
        rw [Nat.testBit_two_pow_add_eq, Nat.add_sub_cancel_left]
        by_cases hr : r < 2 ^ i
        · rw [Nat.testBit_lt_two_pow hr]
          simp [hr, show 2 ^ i + r < 2 ^ i + 2 ^ i by omega]
        · simp [hr, show ¬2 ^ i + r < 2 ^ i + 2 ^ i by omega]
    · have hi' : i < n := by omega
      simp only [inp, hi, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_inp n i _ hi']
      by_cases hj : j < 2 ^ n
      · simp [hj, show ¬2 ^ n ≤ j by omega, show j < 2 ^ n + 2 ^ n by omega]
      · obtain ⟨r, rfl⟩ : ∃ r, j = 2 ^ n + r := ⟨j - 2 ^ n, by omega⟩
        rw [Nat.testBit_two_pow_add_gt hi', Nat.add_sub_cancel_left]
        by_cases hr : r < 2 ^ n
        · simp [hr, hj, show 2 ^ n + r < 2 ^ n + 2 ^ n by omega]
        · simp [hr, hj, show ¬2 ^ n + r < 2 ^ n + 2 ^ n by omega]

/-- A 0-1 list as a number, slot `i` its bit `i`. -/
def enc : List Nat → Nat
  | [] => 0
  | b :: w => b + 2 * enc w

theorem enc_lt : ∀ {w : List Nat}, (∀ b ∈ w, b ≤ 1) → enc w < 2 ^ w.length
  | [], _ => by simp [enc]
  | b :: w, h => by
    have := enc_lt (w := w) fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := h b List.mem_cons_self
    rw [enc, List.length_cons, Nat.pow_succ]
    omega

theorem testBit_enc : ∀ {w : List Nat}, (∀ b ∈ w, b ≤ 1) → ∀ i, (enc w).testBit i = (w.getD i 0 == 1)
  | [], _, i => by simp [enc]
  | b :: w, h, i => by
    have hb := h b List.mem_cons_self
    cases i with
    | zero =>
      rw [Nat.testBit_zero, enc]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_succ, enc, show (b + 2 * enc w) / 2 = enc w by omega,
        testBit_enc (fun c hc => h c (List.mem_cons_of_mem _ hc)) i]
      simp

theorem rel_ins {w : List Nat} (h01 : ∀ b ∈ w, b ≤ 1) : Rel (enc w) (ins w.length) w := by
  intro i
  by_cases hi : i < w.length
  · have hm : w.getD i 0 ∈ w := by rw [getD_lt hi]; exact List.getElem_mem hi
    refine ⟨h01 _ hm, ?_⟩
    simp only [ins, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    rw [testBit_inp _ _ _ hi, decide_eq_true (enc_lt h01), Bool.true_and, testBit_enc h01,
      List.getD_eq_getElem?_getD]
  · have h0 : w.getD i 0 = 0 := getD_ge (by omega)
    rw [h0]
    simp [ins, List.getD_eq_getElem?_getD, hi]

theorem length_cnts (all n : Nat) : ∀ X : List Nat, (cnts all n X).length = n + 1
  | [] => by simp [cnts]
  | x :: X => by simp [cnts, length_cnts all n X]

theorem testBit_cnts {all n j : Nat} (hall : all.testBit j = true) (X : List Nat) :
    ∀ (v : List Nat), X.length = v.length → Rel j X v → ∀ c ≤ n,
      ((cnts all n X).getD c 0).testBit j = decide (c ≤ v.count 1) := by
  induction X with
  | nil =>
    intro v hl _ c hc
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero hl.symm
    rcases c with _ | c
    · rw [cnts, List.getD_cons_zero, hall]; simp
    · rw [cnts, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp
  | cons x X ih =>
    intro v hl h c hc
    rcases v with _ | ⟨b, v⟩
    · simp at hl
    have ht : Rel j X v := fun i => by simpa using h (i + 1)
    obtain ⟨hb1, hb2⟩ := h 0
    simp only [List.getD_cons_zero] at hb1 hb2
    have ih' := ih v (by simpa using hl) ht
    have hL := length_cnts all n X
    rcases c with _ | c
    · rw [cnts, List.getD_cons_zero, hall]; simp
    · have e : (cnts all n (x :: X)).getD (c + 1) 0 =
          (cnts all n X).getD (c + 1) 0 ||| ((cnts all n X).getD c 0 &&& x) := by
        rw [cnts, List.getD_cons_succ, getD_lt (by simp [hL]; omega), List.getElem_zipWith, List.getElem_tail,
          getD_lt (by omega), getD_lt (by omega)]
      rw [e, Nat.testBit_or, Nat.testBit_and, ih' (c + 1) hc, ih' c (by omega), hb2, List.count_cons]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp <;> omega

/-- **A network passing `ok01` on a 0-1 list** with `k` `1`s: `n - k` `0`s, then `k` `1`s. -/
theorem net01 {net : List (List MM)} {n : Nat} (h : ok01 net n = true) {w : List Nat} (hl : w.length = n)
    (h01 : ∀ b ∈ w, b ≤ 1) :
    run net w = List.replicate (n - w.count 1) 0 ++ List.replicate (w.count 1) 1 := by
  subst hl
  have hr := rel_run net (rel_ins h01)
  rw [show runM net (ins w.length) = _ from beq_iff_eq.mp h] at hr
  have hlen : (run net w).length = w.length := by
    rw [← length_runM net (X := ins w.length) (by simp [ins]), beq_iff_eq.mp h]; simp
  have hk := List.count_le_length (a := 1) (l := w)
  apply List.ext_getElem (by simp [hlen]; omega)
  intro i hi _
  obtain ⟨h1, h2⟩ := hr i
  rw [getD_lt hi] at h1 h2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < w.length by omega),
    Option.map_some, Option.getD_some] at h2
  rw [← List.getD_eq_getElem?_getD, testBit_cnts
    (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (enc_lt h01)) _ w
    (by simp [ins]) (rel_ins h01) _ (by omega)] at h2
  rw [List.getElem_append]
  split
  · rw [List.getElem_replicate]
    have : ¬w.length - i ≤ w.count 1 := by simp at *; omega
    simp only [this, decide_false] at h2
    have := Bool.eq_false_iff.mp h2.symm
    simp at this; omega
  · rw [List.getElem_replicate]
    have : w.length - i ≤ w.count 1 := by simp at *; omega
    simp only [this, decide_true] at h2
    simpa using h2.symm

/-! ## Thresholds -/

/-- `1` from `t` on, else `0`. -/
def th (t x : Nat) : Nat := if t ≤ x then 1 else 0

theorem th_mono (t : Nat) : ∀ a b, a ≤ b → th t a ≤ th t b := by
  intro a b h; unfold th; split <;> split <;> omega

theorem th_zero {t : Nat} (ht : 1 ≤ t) : th t 0 = 0 := by unfold th; split <;> omega

theorem count_th (t : Nat) (l : List Nat) : (l.map (th t)).count 1 = l.countP (fun x => decide (t ≤ x)) := by
  rw [List.count, List.countP_map]
  exact List.countP_congr fun x _ => by simp only [Function.comp, th]; split <;> simp_all

theorem countP_le_succ (a : Nat) :
    ∀ l : List Nat, l.countP (fun x => decide (a ≤ x)) = l.countP (fun x => decide (a + 1 ≤ x)) + l.count a
  | [] => rfl
  | x :: l => by
    rw [List.countP_cons, List.countP_cons, List.count_cons, countP_le_succ a l]
    by_cases h : a = x
    · subst h; simp [Nat.not_succ_le_self]; omega
    · have : (x == a) = false := by simpa using Ne.symm h
      rw [this]
      by_cases h' : a + 1 ≤ x
      · simp [h', show a ≤ x by omega]; omega
      · simp [h', show ¬a ≤ x by omega]

/-- **The 0-1 principle**: a network passing `ok01` sorts every list of `n` naturals into a permutation of it. -/
theorem run_sorted_perm {net : List (List MM)} {n : Nat} (h : ok01 net n = true) {v : List Nat}
    (hv : v.length = n) : (run net v).Pairwise (· ≤ ·) ∧ (run net v).Perm v := by
  have hth (t : Nat) (ht : 1 ≤ t) : (run net v).map (th t) = run net (v.map (th t)) :=
    run_map (th_mono t) (th_zero ht) net v
  have hrep (t : Nat) : run net (v.map (th t)) = List.replicate (n - (v.map (th t)).count 1) 0 ++
      List.replicate ((v.map (th t)).count 1) 1 :=
    net01 h (by simp [hv]) fun b hb => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      unfold th; split <;> omega
  have hlen : (run net v).length = n := by
    have := congrArg List.length (hth 1 (Nat.le_refl _))
    rw [List.length_map, hrep] at this
    simp only [List.length_append, List.length_replicate] at this
    have := List.count_le_length (a := 1) (l := v.map (th 1))
    simp only [List.length_map] at this
    omega
  have hcnt (t : Nat) : (run net v).countP (fun x => decide (t ≤ x)) = v.countP (fun x => decide (t ≤ x)) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [hlen, hv]
    · rw [← count_th, ← count_th, hth t ht, hrep]
      simp [List.count_replicate]
  refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_, List.perm_iff_count.mpr fun a => ?_⟩
  · rcases Nat.eq_zero_or_pos (run net v)[i] with h0 | hpos
    · omega
    · have hs : ((run net v).map (th (run net v)[i])).Pairwise (· ≤ ·) := by
        rw [hth _ hpos, hrep, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), List.pairwise_replicate.mpr (.inr (Nat.le_refl _)),
          fun a ha b hb => ?_⟩
        rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le _
      have := List.pairwise_iff_getElem.mp hs i j (by simpa using hi) (by simpa using hj) hij
      simp only [List.getElem_map, th, Nat.le_refl, ↓reduceIte] at this
      split at this
      · assumption
      · omega
  · have h1 := countP_le_succ a (run net v)
    have h2 := countP_le_succ a v
    rw [hcnt a, hcnt (a + 1)] at h1
    omega

end ProverAsm.Model.Sort.Net

end
