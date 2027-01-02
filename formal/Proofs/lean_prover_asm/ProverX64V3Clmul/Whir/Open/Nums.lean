module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverAsm.Commit.X64.Rows.DedupFacts
public import ProverAsm.Model.Merkle.Complete.Groups

/-!
# The openings' lists of `usize`s: in memory, sorted in place, deduplicated

- `Has n F b d`: `n` `usize`s `F` from `b`; `Has.put`, `Has.same`: after a step of a walk.
- `Srt T a F`: the first `a` numbers of `F` are those of `T`, ascending, and the others are `T`'s. `Hole`: one number is being inserted. These are the states of the inlined insertion sort.
- `Kept.groups`: the numbers that the inlined `dedup` leaves are the model's (`dedupAdjacent` of the merge sort).
-/

namespace ProverX64V3Clmul.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Commit
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_off)
open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverAsm.Model.Ntt (dedupConsec)
open ProverAsm.Model.Merkle (dedupAdjacent)

@[expose] public section

/-- **`n` `usize`s `F` from `b`.** -/
def Has (n : Nat) (F : Nat → Nat) (b : BitVec 64) (d : MachineData) : Prop := ∀ j < n, wordOf d.dmem (b + BitVec.ofNat 64 (8 * j)) 8 = F j

/-- **`a` numbers are sorted**: they are those of `T`, and the others are as in `T`. -/
structure Srt (T : Nat → Nat) (a : Nat) (F : Nat → Nat) : Prop where
  perm : ((List.range a).map F).Perm ((List.range a).map T)
  sort : ∀ i j, i < j → j < a → F i ≤ F j
  rest : ∀ j, a ≤ j → F j = T j

/-- **The number `v` is being inserted** into `s` sorted numbers, and its place is now `h`. -/
structure Hole (T : Nat → Nat) (s h v : Nat) (F : Nat → Nat) : Prop where
  le : h ≤ s
  perm : ((List.range (s + 1)).map (setAt F h v)).Perm ((List.range (s + 1)).map T)
  sort : ∀ i j, i < j → j ≤ s → j ≠ h → setAt F h v i ≤ setAt F h v j
  rest : ∀ j, s < j → F j = T j

end

public section

/-! ## The sort -/

section
variable {T F : Nat → Nat} {a s h v : Nat}

theorem setAt_self (F : Nat → Nat) (w v : Nat) : setAt F w v w = v := by simp [setAt]

theorem setAt_ne (F : Nat → Nat) {w j : Nat} (v : Nat) (h : j ≠ w) : setAt F w v j = F j := by simp [setAt, h]

theorem Srt.one (T : Nat → Nat) : Srt T 1 T := ⟨.refl _, fun i j h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩

/-- The next number is in its place. -/
theorem Srt.stay (hs : Srt T s F) (h0 : 0 < s) (h : F (s - 1) ≤ F s) : Srt T (s + 1) F := by
  refine ⟨?_, fun i j h1 h2 ↦ ?_, fun j hj ↦ hs.rest j (by omega)⟩
  · rw [List.range_succ, List.map_append, List.map_append]
    refine hs.perm.append (.of_eq ?_)
    simp [hs.rest s (Nat.le_refl _)]
  · by_cases hj : j = s
    · subst hj
      rcases Nat.lt_or_ge i (j - 1) with hi | hi
      · exact (hs.sort i (j - 1) hi (by omega)).trans h
      · rwa [show i = j - 1 by omega]
    · exact hs.sort i j h1 (by omega)

/-- The next number is taken out. -/
theorem Srt.take (hs : Srt T s F) : Hole T s s (F s) F := by
  have he : setAt F s (F s) = F := by
    funext j; by_cases hj : j = s
    · rw [hj, setAt_self]
    · rw [setAt_ne _ _ hj]
  refine ⟨Nat.le_refl _, ?_, fun i j h1 h2 h3 ↦ ?_, fun j hj ↦ hs.rest j (by omega)⟩
  · rw [he, List.range_succ, List.map_append, List.map_append]
    refine hs.perm.append (.of_eq ?_)
    simp [hs.rest s (Nat.le_refl _)]
  · rw [he]; exact hs.sort i j h1 (by omega)

/-- Two neighbours exchanged. -/
theorem perm_swap (G : Nat → Nat) {n h : Nat} (h0 : 0 < h) (hn : h < n) :
    ((List.range n).map fun j ↦ if j = h - 1 then G h else if j = h then G (h - 1) else G j).Perm ((List.range n).map G) := by
  have e : (fun j ↦ if j = h - 1 then G h else if j = h then G (h - 1) else G j) = G ∘ fun j ↦ if j = h - 1 then h else if j = h then h - 1 else j := by
    funext j; simp only [Function.comp]; split
    · rfl
    · split <;> rfl
  rw [e, ← List.map_map]
  refine List.Perm.map G ((List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun x ↦ ?_)
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro x _ y _ hxy
    split at hxy <;> split at hxy <;> first | omega | (split at hxy <;> first | omega | (split at hxy <;> omega))
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      split
      · omega
      · split <;> omega
    · intro hx
      refine ⟨if x = h - 1 then h else if x = h then h - 1 else x, ?_, ?_⟩
      · split
        · omega
        · split <;> omega
      · have : h ≠ h - 1 := by omega
        by_cases h1 : x = h - 1
        · subst h1; simp [this]
        · by_cases h2 : x = h
          · subst h2; simp [this]
          · simp [h1, h2]

/-- The number before the hole is larger: it moves into the hole. -/
theorem Hole.step (hh : Hole T s h v F) (h0 : 0 < h) (hv : v < F (h - 1)) : Hole T s (h - 1) v (setAt F h (F (h - 1))) := by
  have hl := hh.le
  have e : setAt (setAt F h (F (h - 1))) (h - 1) v = fun j ↦ if j = h - 1 then setAt F h v h else if j = h then setAt F h v (h - 1) else setAt F h v j := by
    funext j
    by_cases h1 : j = h - 1
    · simp [h1, setAt]
    · by_cases h2 : j = h
      · subst h2
        rw [setAt_ne _ _ h1, setAt_self, ite_eq_right h1, ite_eq_left rfl, setAt_ne _ _ (by omega)]
      · rw [setAt_ne _ _ h1, setAt_ne _ _ h2, ite_eq_right h1, ite_eq_right h2, setAt_ne _ _ h2]
  refine ⟨by omega, ?_, fun i j h1 h2 h3 ↦ ?_, fun j hj ↦ ?_⟩
  · rw [e]
    exact (perm_swap _ h0 (by omega)).trans hh.perm
  · have hs := fun i j h1 h2 h3 ↦ hh.sort i j h1 h2 h3
    rw [e]
    simp only [ite_eq_right h3]
    have hv' : setAt F h v h = v := setAt_self _ _ _
    have hp : setAt F h v (h - 1) = F (h - 1) := setAt_ne _ _ (by omega)
    by_cases hj : j = h
    · subst hj
      rw [ite_eq_left rfl, hp]
      by_cases hi : i = j - 1
      · rw [ite_eq_left hi, hv']; omega
      · rw [ite_eq_right hi, ite_eq_right (by omega), ← hp]
        exact hs i (j - 1) (by omega) (by omega) (by omega)
    · rw [ite_eq_right hj]
      by_cases hi : i = h - 1
      · rw [ite_eq_left hi]; exact hs h j (by omega) h2 hj
      · rw [ite_eq_right hi]
        by_cases hi' : i = h
        · rw [ite_eq_left hi']; exact hs (h - 1) j (by omega) h2 hj
        · rw [ite_eq_right hi']; exact hs i j h1 h2 hj
  · rw [setAt_ne _ _ (by omega)]; exact hh.rest j hj

/-- The number before the hole is not larger, or there is none: the number goes into the hole. -/
theorem Hole.put (hh : Hole T s h v F) (hv : 0 < h → F (h - 1) ≤ v) : Srt T (s + 1) (setAt F h v) := by
  have hl := hh.le
  refine ⟨hh.perm, fun i j h1 h2 ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj : j = h
    · subst hj
      have h3 := hv (by omega)
      rw [setAt_self, setAt_ne _ _ (by omega)]
      by_cases hi : i = j - 1
      · rwa [hi]
      · have := hh.sort i (j - 1) (by omega) (by omega) (by omega)
        rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega)] at this
        omega
    · exact hh.sort i j h1 (by omega) hj
  · rw [setAt_ne _ _ (by omega)]; exact hh.rest j (by omega)

/-- **Sorted**: the numbers are the merge sort's. -/
theorem Srt.eq (hs : Srt T a F) : (List.range a).map F = ((List.range a).map T).mergeSort fun a b ↦ decide (a ≤ b) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) ?_ ?_ (hs.perm.trans (List.mergeSort_perm _ _).symm)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {i j} hi hj h ↦ hs.sort i j h (List.mem_range.mp hj)) List.pairwise_lt_range
  · have := List.pairwise_mergeSort (le := fun a b : Nat ↦ decide (a ≤ b)) (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ((List.range a).map T)
    exact this.imp fun h ↦ of_decide_eq_true h

end

/-! ## `dedup` -/

theorem dedupAdjacent_cons (a : Nat) : ∀ l : List Nat, ∃ t, dedupAdjacent (a :: l) = a :: t
  | [] => ⟨[], rfl⟩
  | b :: l => by
    unfold dedupAdjacent
    split
    · rename_i h; subst h; exact dedupAdjacent_cons a l
    · exact ⟨_, rfl⟩

theorem dedupConsec_eq : ∀ l : List Nat, dedupConsec l = dedupAdjacent l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := dedupConsec_eq (b :: l)
    obtain ⟨t, ht⟩ := dedupAdjacent_cons b l
    rw [dedupConsec, ih, dedupAdjacent, ht]

/-- **The numbers that `dedup` leaves** of the sorted shifted positions are the groups. -/
theorem Kept.groups {T F F' : Nat → Nat} {w n : Nat} (t : ProverAsm.Model.Merkle.CutTree) {qs : List Nat} (hs : Srt T n F) (hk : Kept F w n n F') (hn : n = qs.length)
    (hT : ∀ i (h : i < qs.length), T i = qs[i] >>> t.cut) : (List.range w).map F' = t.groups qs := by
  rw [hk.list, dedupConsec_eq, hs.eq, ProverAsm.Model.Merkle.CutTree.groups]
  congr 2
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hT i (by simpa using h2)

/-! ## The numbers in memory -/

section
variable {n : Nat} {F : Nat → Nat} {b : BitVec 64} {d d' : MachineData}

/-- A word of memory that stays. -/
theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' a 8 = wordOf d a 8 := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- **A walk's load of a number.** -/
theorem load_num [Kraken.Labels] {env : Env} {r off : Nat} {a : BitVec 64} (h : env.base r + BitVec.ofNat 64 off = a) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 a 8) := by
  rw [← h, Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [NativeRustcX64.Sym.addr_add]

theorem word_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := LibcWitness.wordOf_lt d a

theorem usizesAt_has {xs : List Nat} (h : ProverAsm.Statement.Whir.UsizesAt d.dmem b xs) : Has xs.length (fun i ↦ xs.getD i 0) b d := fun j hj ↦ by
  have := (ProverAsm.Bus.X64.wordAt_of_usizeAt (h.2 j hj)).2
  show _ = xs.getD j 0
  rw [List.getD_eq_getElem _ _ hj]
  exact this

theorem Has.usizes (h : Has n F b d) (hm : Mapped d.dmem b (8 * n)) (hw : NoWrap b (8 * n)) : ProverAsm.Statement.Whir.UsizesAt d.dmem b ((List.range n).map F) := by
  refine ⟨by simpa using hw, fun i hi ↦ ?_⟩
  have hi : i < n := by simpa using hi
  simp only [List.getElem_map, List.getElem_range]
  rw [← h i hi]
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨fun j hj ↦ by rw [shift_add]; exact hm _ (by omega), rfl⟩ (word_lt _ _)

theorem Has.congr {F' : Nat → Nat} (h : Has n F b d) (he : ∀ j < n, F' j = F j) : Has n F' b d := fun j hj ↦ (h j hj).trans (he j hj).symm

/-- **A step that writes `k` numbers from number `w` on**, and nothing else of the block: before it the other numbers, after it these. -/
theorem Has.upd {F' : Nat → Nat} (hw : NoWrap b (8 * n)) {w k : Nat} (hwk : w + k ≤ n) {W : BitVec 64 → Prop}
    (hs : ∀ i < 8 * n, ¬ W (b + BitVec.ofNat 64 i) → d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i))
    (hW : ∀ q, W q → ∃ i < 8 * k, q = b + BitVec.ofNat 64 (8 * w + i)) (h : ∀ j < n, ¬(w ≤ j ∧ j < w + k) → wordOf d.dmem (b + BitVec.ofNat 64 (8 * j)) 8 = F' j)
    (hv : ∀ j < k, wordOf d'.dmem (b + BitVec.ofNat 64 (8 * (w + j))) 8 = F' (w + j)) : Has n F' b d' := by
  intro j hj
  by_cases hjw : w ≤ j ∧ j < w + k
  · have := hv (j - w) (by omega)
    rwa [show w + (j - w) = j by omega] at this
  · rw [← h j hj hjw]
    refine wordOf_congr fun i hi ↦ ?_
    rw [HeapWalk.shift_add]
    refine hs _ (by omega) fun hq ↦ ?_
    obtain ⟨i', hi', he⟩ := hW _ hq
    have e := congrArg BitVec.toNat he
    rw [toNat_off hw (by omega), toNat_off hw (by omega)] at e
    omega

/-- **A step that writes none of the block.** -/
theorem Has.same (h : Has n F b d) (hs : ∀ i < 8 * n, d'.dmem.get? (b + BitVec.ofNat 64 i) = d.dmem.get? (b + BitVec.ofNat 64 i)) : Has n F b d' := fun j hj ↦ by
  rw [← h j hj]
  exact wordOf_congr fun i hi ↦ by rw [shift_add]; exact hs _ (by omega)

/-- The bytes of one range of a region. -/
theorem inLim_win {env : Env} {r lo hi : Nat} {q bb : BitVec 64} {sz : Nat} (h : InLim env [(r, lo, hi)] q) (hr : env.regions[r]? = some (bb, sz)) (hw : NoWrap bb sz)
    (hsz : hi ≤ sz) : ∃ i, lo ≤ i ∧ i < hi ∧ q = bb + BitVec.ofNat 64 i := by
  obtain ⟨p, hp, b', s', hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  simp only at h1 h2
  unfold NoWrap at hw
  refine ⟨q.toNat - bb.toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [toNat_off hw (by omega)]
  omega

end

end

end ProverX64V3Clmul.Whir.Open
