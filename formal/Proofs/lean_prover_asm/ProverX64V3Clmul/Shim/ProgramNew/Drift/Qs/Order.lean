module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsertMath
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Model
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Elem

/-!
# The small sort, on positions

The small sort moves entries of `cur`; its proof follows their positions in `cur`, which are not repeated
even when entries are. `szs cur` gives position `p` the size `N - key cur[p]`, `N` the keys' sum: then
`stack_offsets`' order `KeyLt (szs cur)` is "the lesser key, or equal keys and the earlier position"
(`keyLt_iff`), which for a later position against an earlier one is the code's comparison of the keys. So
`stack_offsets`' insertion (`holeAt`) and merge (`Merge.front_step`, `Merge.back_step`, `Merge.meet`)
apply.

- `Run cur o m ps`: `ps` is the positions `o` to `o + m - 1`, sorted.
- `Net K q0 q1 q2 q3`: four keys after the four-entry network's comparisons but the last.
- `ins_done`: a position inserted into a run. `Front`, `Back`: the merge from both ends.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open ProverAsm.Bus.X64.LayoutOf.StackOffsets
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

/-! ## The order -/

/-- The entry at position `p`. -/
def ent (cur : List Ent) (p : Nat) : Ent := cur.getD p (0, 0, 0, 0)

/-- The key at position `p`. -/
def kv (cur : List Ent) (p : Nat) : Nat := key (ent cur p)

theorem ent_eq {cur : List Ent} {p : Nat} (h : p < cur.length) : ent cur p = cur[p] := by
  unfold ent
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- The positions' entries are `cur`. -/
theorem map_ent (cur : List Ent) : (List.range' 0 cur.length).map (ent cur) = cur := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, ent_eq h2]

/-- Sizes that order the positions by key, then by position. -/
def szs (cur : List Ent) : List Nat := cur.map fun e => (cur.map key).sum - key e

theorem key_le_sum : ∀ {l : List Ent} {e : Ent}, e ∈ l → key e ≤ (l.map key).sum
  | a :: l, e, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := key_le_sum h
      omega

theorem szs_get {cur : List Ent} {p : Nat} (h : p < cur.length) :
    (szs cur).getD p 0 = (cur.map key).sum - kv cur p := by
  unfold szs kv
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, ent_eq h]
  rfl

theorem kv_le {cur : List Ent} {p : Nat} (h : p < cur.length) : kv cur p ≤ (cur.map key).sum := by
  unfold kv
  rw [ent_eq h]
  exact key_le_sum (List.getElem_mem h)

/-- **The order of positions**: the lesser key, or equal keys and the earlier position. -/
theorem keyLt_iff {cur : List Ent} {p q : Nat} (hp : p < cur.length) (hq : q < cur.length) :
    KeyLt (szs cur) p q ↔ kv cur p < kv cur q ∨ kv cur p = kv cur q ∧ p < q := by
  have h1 := kv_le hp
  have h2 := kv_le hq
  unfold KeyLt
  rw [szs_get hp, szs_get hq]
  omega

theorem keyLe_iff {cur : List Ent} {p q : Nat} (hp : p < cur.length) (hq : q < cur.length) :
    KeyLe (szs cur) p q ↔ kv cur p < kv cur q ∨ kv cur p = kv cur q ∧ p ≤ q := by
  have h1 := kv_le hp
  have h2 := kv_le hq
  unfold KeyLe
  rw [szs_get hp, szs_get hq]
  omega

/-- For a later position against an earlier one the order is the code's comparison. -/
theorem isLess_iff {cur : List Ent} {p q : Nat} (hp : p < cur.length) (hq : q < p) :
    Sort4.isLess (szs cur) p q = decide (kv cur p < kv cur q) := by
  show decide (KeyLt (szs cur) p q) = _
  refine decide_eq_decide.mpr ((keyLt_iff hp (by omega)).trans ?_)
  omega

/-! ## Runs -/

/-- **A sorted run**: `ps` is the positions `o` to `o + m - 1`, sorted. -/
def Run (cur : List Ent) (o m : Nat) (ps : List Nat) : Prop :=
  ps.Perm (List.range' o m) ∧ ps.Pairwise (KeyLe (szs cur))

theorem Run.length {cur : List Ent} {o m : Nat} {ps : List Nat} (h : Run cur o m ps) : ps.length = m :=
  h.1.length_eq.trans List.length_range'

theorem Run.mem {cur : List Ent} {o m p : Nat} {ps : List Nat} (h : Run cur o m ps) (hp : p ∈ ps) :
    o ≤ p ∧ p < o + m := List.mem_range'_1.mp (h.1.mem_iff.mp hp)

theorem getD_mem {ps : List Nat} {i : Nat} (h : i < ps.length) : ps.getD i 0 ∈ ps := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem Run.get {cur : List Ent} {o m i : Nat} {ps : List Nat} (h : Run cur o m ps) (hi : i < m) :
    o ≤ ps.getD i 0 ∧ ps.getD i 0 < o + m := h.mem (getD_mem (by rw [h.length]; exact hi))

/-- One position. -/
theorem run_one (cur : List Ent) (o : Nat) : Run cur o 1 [o] := ⟨List.Perm.refl _, List.pairwise_singleton _ _⟩

/-! ## The four-entry network -/

/-- **The network but its last comparison**, on four keys: `q0` the least, `q3` the greatest, `q1`, `q2` the
two between, in order after that comparison. -/
def Net (K : Nat → Nat) (q0 q1 q2 q3 : Nat) : Prop :=
  (q0 < 4 ∧ q1 < 4 ∧ q2 < 4 ∧ q3 < 4) ∧ (q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) ∧
    [q0, if K q2 < K q1 then q2 else q1, if K q2 < K q1 then q1 else q2, q3].Perm [0, 1, 2, 3] ∧
    [q0, if K q2 < K q1 then q2 else q1, if K q2 < K q1 then q1 else q2, q3].Pairwise
      fun i j => K i < K j ∨ K i = K j ∧ i ≤ j

/-- **The network's comparisons**: `cA`, `cB` order each pair, `cC` the two lesser, `cD` the two greater. -/
theorem net_of {K : Nat → Nat} {cA cB cC cD : Bool} (hA : cA = decide (K 1 < K 0)) (hB : cB = decide (K 3 < K 2))
    (hC : cC = decide (K (if cB then 3 else 2) < K (if cA then 1 else 0)))
    (hD : cD = decide (K (if cB then 2 else 3) < K (if cA then 0 else 1))) :
    Net K (if cC then (if cB then 3 else 2) else (if cA then 1 else 0))
      (if cC then (if cA then 1 else 0) else if cD then (if cB then 3 else 2) else (if cA then 0 else 1))
      (if cD then (if cB then 2 else 3) else if cC then (if cA then 0 else 1) else (if cB then 3 else 2))
      (if cD then (if cA then 0 else 1) else (if cB then 2 else 3)) := by
  unfold Net
  cases cA <;> cases cB <;> cases cC <;> cases cD <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hC hD ⊢ <;>
    replace hA := hA.symm <;> replace hB := hB.symm <;> replace hC := hC.symm <;> replace hD := hD.symm <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hA hB hC hD <;>
    refine ⟨by decide, by decide, ?_, ?_⟩ <;> split_ifs <;>
    first
    | decide
    | (simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
       omega)

/-- **The network's result is a sorted run** of the four positions from `o`. -/
theorem Net.run {cur : List Ent} {o q0 q1 q2 q3 : Nat} (h : Net (fun i => kv cur (o + i)) q0 q1 q2 q3)
    (ho : o + 4 ≤ cur.length) :
    Run cur o 4 [o + q0, o + if kv cur (o + q2) < kv cur (o + q1) then q2 else q1,
      o + if kv cur (o + q2) < kv cur (o + q1) then q1 else q2, o + q3] := by
  obtain ⟨-, -, hp, hs⟩ := h
  have hp' := hp.map (o + ·)
  refine ⟨hp', ?_⟩
  have hs' : ([q0, if kv cur (o + q2) < kv cur (o + q1) then q2 else q1,
      if kv cur (o + q2) < kv cur (o + q1) then q1 else q2, q3].map (o + ·)).Pairwise (KeyLe (szs cur)) := by
    rw [List.pairwise_map]
    refine hs.imp_of_mem fun {i j} hi hj hij => ?_
    have h1 := hp.mem_iff.mp hi
    have h2 := hp.mem_iff.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    have hij' : kv cur (o + i) < kv cur (o + j) ∨ kv cur (o + i) = kv cur (o + j) ∧ i ≤ j := hij
    show KeyLe (szs cur) (o + i) (o + j)
    rw [keyLe_iff (by omega) (by omega)]
    omega
  exact hs'

/-! ## An insertion -/

/-- **A position inserted**: the run's first `i` positions with `o + i` in the hole at `h`, its key not below
the one before the hole and below the ones after it. -/
theorem ins_done {cur : List Ent} {o i h : Nat} {ps : List Nat} (hr : Run cur o i ps) (hi : o + i < cur.length)
    (hh : h ≤ i) (hlo : 0 < h → ¬kv cur (o + i) < kv cur (ps.getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i → kv cur (o + i) < kv cur (ps.getD r 0)) :
    Run cur o (i + 1) (holeAt (ps ++ [o + i]) h i (o + i)) := by
  have hl := hr.length
  have hLi : (ps ++ [o + i]).getD i 0 = o + i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
  have hLr : ∀ r < i, (ps ++ [o + i]).getD r 0 = ps.getD r 0 := fun r hr => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have hlen : (ps ++ [o + i]).length = i + 1 := by simp [hl]
  have hlt : ∀ r < i, (KeyLt (szs cur) (o + i) (ps.getD r 0) ↔ kv cur (o + i) < kv cur (ps.getD r 0)) :=
    fun r h' => (keyLt_iff hi (by have := hr.get h'; omega)).trans (by have := hr.get h'; omega)
  have hp := holeAt_perm (L := ps ++ [o + i]) hh (by omega)
  have hs := holeAt_sorted (L := ps ++ [o + i]) (sizes := szs cur) hh (by omega)
    (by rw [List.take_left' hl]; exact hr.2)
    (fun h0 => by rw [hLi, hLr _ (by omega), hlt _ (by omega)]; exact hlo h0)
    (fun r h1 h2 => by rw [hLi, hLr _ h2, hlt _ h2]; exact hhi r h1 h2)
  rw [hLi] at hp hs
  rw [List.take_of_length_le (by rw [holeAt_length hh (by omega), hlen])] at hs
  refine ⟨hp.trans ?_, hs⟩
  rw [List.range'_1_concat]
  exact hr.1.append_right _

/-- The run `ps` with the position `q` inserted at `h`. -/
def insAt (ps : List Nat) (h q : Nat) : List Nat := ps.take h ++ q :: ps.drop h

theorem insAt_length (ps : List Nat) (h q : Nat) : (insAt ps h q).length = ps.length + 1 := by
  unfold insAt
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem insAt_get {ps : List Nat} {h : Nat} (hh : h ≤ ps.length) (q r : Nat) :
    (insAt ps h q).getD r 0 = if r < h then ps.getD r 0 else if r = h then q else ps.getD (r - 1) 0 := by
  unfold insAt
  have hl : (ps.take h).length = h := by rw [List.length_take]; omega
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1, ← List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_right (by omega), hl, h2, Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by omega), hl, show r - h = (r - h - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_drop, show h + (r - h - 1) = r - 1 by omega, ← List.getD_eq_getElem?_getD]

/-- **A position inserted**, as a list. -/
theorem ins_at {cur : List Ent} {o i h : Nat} {ps : List Nat} (hr : Run cur o i ps) (hi : o + i < cur.length)
    (hh : h ≤ i) (hlo : 0 < h → ¬kv cur (o + i) < kv cur (ps.getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i → kv cur (o + i) < kv cur (ps.getD r 0)) :
    Run cur o (i + 1) (insAt ps h (o + i)) := by
  have hl := hr.length
  have e : holeAt (ps ++ [o + i]) h i (o + i) = insAt ps h (o + i) := by
    unfold holeAt insAt
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.take_left' (by rw [List.length_drop, hl]),
      show (ps ++ [o + i]).drop (i + 1) = [] from List.drop_of_length_le (by simp [hl]), List.append_nil]
  rw [← e]
  exact ins_done hr hi hh hlo hhi

/-- **A position already in place**: its key not below the last one's. -/
theorem ins_last {cur : List Ent} {o i : Nat} {ps : List Nat} (hr : Run cur o i ps) (hi : o + i < cur.length)
    (hlo : 0 < i → ¬kv cur (o + i) < kv cur (ps.getD (i - 1) 0)) : Run cur o (i + 1) (ps ++ [o + i]) := by
  have h := ins_done hr hi (Nat.le_refl i) hlo fun r h1 h2 => by omega
  have hl := hr.length
  have e := holeAt_self (L := ps ++ [o + i]) (i := i) (by simp [hl])
  rw [show (ps ++ [o + i]).getD i 0 = o + i by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl] at e
  rwa [e] at h

/-! ## The merge -/

/-- The merge of two runs. -/
def mrg (cur : List Ent) (l r : List Nat) : List Nat := List.merge l r (keyLeB (szs cur))

section
variable {cur : List Ent} {h m : Nat} {l r : List Nat}

theorem mrg_perm (hl : Run cur 0 h l) (hr : Run cur h m r) : (mrg cur l r).Perm (List.range' 0 (h + m)) := by
  refine (List.merge_perm_append _).trans ((hl.1.append hr.1).trans (List.Perm.of_eq ?_))
  have := List.range'_append_1 (s := 0) (m := h) (n := m)
  rwa [Nat.zero_add] at this

theorem mrg_length (hl : Run cur 0 h l) (hr : Run cur h m r) : (mrg cur l r).length = h + m :=
  (mrg_perm hl hr).length_eq.trans List.length_range'

/-- The merged entries are `cur`'s. -/
theorem mrg_ents (hl : Run cur 0 h l) (hr : Run cur h m r) (hn : h + m = cur.length) :
    ((mrg cur l r).map (ent cur)).Perm cur := by
  have := (mrg_perm hl hr).map (ent cur)
  rwa [hn, map_ent] at this

theorem getD_eq' {ps : List Nat} {i : Nat} (hi : i < ps.length) : ps.getD i 0 = ps[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **The front of the merge** after `i` entries, `a` of them the first half's and `b` the second's. -/
def Front (cur : List Ent) (l r : List Nat) (i a b : Nat) : Prop :=
  a + b = i ∧ a ≤ l.length ∧ b ≤ r.length ∧
    (mrg cur l r).drop i = List.merge (l.drop a) (r.drop b) (keyLeB (szs cur))

/-- **The back of the merge**, `j` entries left, `a` of them the first half's and `b` the second's. -/
def Back (cur : List Ent) (l r : List Nat) (j a b : Nat) : Prop :=
  a + b = j ∧ a ≤ l.length ∧ b ≤ r.length ∧
    (mrg cur l r).take j = List.merge (l.take a) (r.take b) (keyLeB (szs cur))

theorem front_zero (cur : List Ent) (l r : List Nat) : Front cur l r 0 0 0 :=
  ⟨rfl, Nat.zero_le _, Nat.zero_le _, rfl⟩

theorem back_all (hl : Run cur 0 h l) (hr : Run cur h m r) : Back cur l r (h + m) h m := by
  refine ⟨rfl, hl.length.ge, hr.length.ge, ?_⟩
  rw [List.take_of_length_le (mrg_length hl hr).le, List.take_of_length_le hl.length.le,
    List.take_of_length_le hr.length.le]
  rfl

/-- **A step of the front**: the second half's entry when its key is below the first's. -/
theorem front_next' (hl : Run cur 0 h l) (hr : Run cur h m r) (hn : h + m ≤ cur.length) {i a b : Nat}
    (hF : Front cur l r i a b) (ha : a < h) (hb : b < m) :
    (kv cur (r.getD b 0) < kv cur (l.getD a 0) →
        Front cur l r (i + 1) a (b + 1) ∧ (mrg cur l r).getD i 0 = r.getD b 0) ∧
      (¬kv cur (r.getD b 0) < kv cur (l.getD a 0) →
        Front cur l r (i + 1) (a + 1) b ∧ (mrg cur l r).getD i 0 = l.getD a 0) := by
  have h1 := hl.length
  have h2 := hr.length
  obtain ⟨hab, -, -, hM⟩ := hF
  obtain ⟨hi, e1, e2⟩ := Merge.front_step (szs cur) hM (by omega) (by omega)
  have g1 := hl.get ha
  have g2 := hr.get hb
  rw [getD_eq' (by omega)] at g1 g2
  rw [isLess_iff (by omega) (by omega)] at e1 e2
  rw [getD_eq' (ps := r) (by omega), getD_eq' (ps := l) (by omega), getD_eq' (ps := mrg cur l r) hi]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [hc, decide_true, ↓reduceIte] at e1 e2
    exact ⟨⟨by omega, by omega, by omega, e2⟩, e1⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 e2
    exact ⟨⟨by omega, by omega, by omega, e2⟩, e1⟩

/-- **A step of the back**: the first half's entry when the second's key is below its. -/
theorem back_next (hl : Run cur 0 h l) (hr : Run cur h m r) (hn : h + m ≤ cur.length) {j a b : Nat}
    (hB : Back cur l r j a b) (ha : 0 < a) (hb : 0 < b) :
    (kv cur (r.getD (b - 1) 0) < kv cur (l.getD (a - 1) 0) →
        Back cur l r (j - 1) (a - 1) b ∧ (mrg cur l r).getD (j - 1) 0 = l.getD (a - 1) 0) ∧
      (¬kv cur (r.getD (b - 1) 0) < kv cur (l.getD (a - 1) 0) →
        Back cur l r (j - 1) a (b - 1) ∧ (mrg cur l r).getD (j - 1) 0 = r.getD (b - 1) 0) := by
  have h1 := hl.length
  have h2 := hr.length
  have h3 := mrg_length hl hr
  obtain ⟨hab, ha', hb', hM⟩ := hB
  obtain ⟨hj, e1, e2⟩ := Merge.back_step (szs cur) hl.2 hr.2 (by omega) hM ha ha' hb hb'
  have g1 := hl.get (i := a - 1) (by omega)
  have g2 := hr.get (i := b - 1) (by omega)
  rw [getD_eq' (by omega)] at g1 g2
  rw [isLess_iff (by omega) (by omega)] at e1 e2
  rw [getD_eq' (ps := r) (by omega), getD_eq' (ps := l) (by omega), getD_eq' (ps := mrg cur l r) hj]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [hc, decide_true, ↓reduceIte] at e1 e2
    exact ⟨⟨by omega, by omega, by omega, e2⟩, e1⟩
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 e2
    exact ⟨⟨by omega, by omega, by omega, e2⟩, e1⟩

/-- **The ends meet**: the front and the back at one place took the same entries. -/
theorem ends_meet (hl : Run cur 0 h l) (hr : Run cur h m r) {i a b a' b' : Nat} (hF : Front cur l r i a b)
    (hB : Back cur l r i a' b') : a = a' ∧ b = b' := by
  refine Merge.meet (szs cur) (List.merge_perm_append _) ?_ hB.2.2.2 hF.2.2.2 hF.2.1 hB.2.1 hF.2.2.1 hB.2.2.1
  have hp := (List.merge_perm_append (xs := l) (ys := r) (le := keyLeB (szs cur))).symm.trans (mrg_perm hl hr)
  exact hp.nodup_iff.mpr (List.nodup_range' (step := 1))

/-- **The middle entry** of an odd length: the first half's when its front is below its back's end. -/
theorem middle (hl : Run cur 0 h l) (hr : Run cur h m r) {i a b a' b' : Nat} (hF : Front cur l r i a b)
    (hB : Back cur l r (i + 1) a' b') (hi : i < h + m) :
    (a < a' → a + 1 = a' ∧ b = b' ∧ (mrg cur l r).getD i 0 = l.getD a 0) ∧
      (¬a < a' → a = a' ∧ b + 1 = b' ∧ (mrg cur l r).getD i 0 = r.getD b 0) := by
  have h3 := mrg_length hl hr
  obtain ⟨hab, ha, hb, hM⟩ := id hF
  rcases Merge.front_next (szs cur) hM (by rw [← h3] at hi; exact hi) with ⟨h1, e1, e2⟩ | ⟨h1, e1, e2⟩
  · obtain ⟨m1, m2⟩ := ends_meet hl hr (i := i + 1) (a := a + 1) (b := b) ⟨by omega, by omega, hb, e2⟩ hB
    rw [getD_eq' (ps := mrg cur l r) (by omega), getD_eq' (ps := l) h1]
    exact ⟨fun _ => ⟨m1, m2, e1⟩, fun h => absurd (by omega : a < a') h⟩
  · obtain ⟨m1, m2⟩ := ends_meet hl hr (i := i + 1) (a := a) (b := b + 1) ⟨by omega, ha, by omega, e2⟩ hB
    rw [getD_eq' (ps := mrg cur l r) (by omega), getD_eq' (ps := r) h1]
    exact ⟨fun h => by omega, fun _ => ⟨m1, m2, e1⟩⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
