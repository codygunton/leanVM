import ProverAsm.Wave0.Cert.Struct
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max

/-!
# The folded read-only tables

- `tiled`: in a folded layout every byte of every table is in some table's section. It holds for every list of tables,
  so the checker's search for it (each byte against each section) needs no evaluation.
- `run_length`: the length of a table's own section, from the tables' addresses and lengths alone (`runK`).
- `agree`: two tables that hold the bytes of one file agree where both cover. So no pair is compared.
-/

namespace Wave0.Cert

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

abbrev Tab := (Label × List UInt8) × Nat

/-! ## The two folds -/

theorem cover_ge (ts : List Tab) (a : Nat) : ∀ b, b ≤ ts.foldl (fun m t => if t.2 ≤ a then max m (t.2 + t.1.2.length) else m) b := by
  induction ts with
  | nil => exact fun b => Nat.le_refl b
  | cons t ts ih =>
    intro b
    rw [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

theorem cover_mem {ts : List Tab} {a : Nat} {t : Tab} (ht : t ∈ ts) (ha : t.2 ≤ a) : ∀ b,
    t.2 + t.1.2.length ≤ ts.foldl (fun m t => if t.2 ≤ a then max m (t.2 + t.1.2.length) else m) b := by
  induction ts with
  | nil => cases ht
  | cons u ts ih =>
    intro b
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · refine Nat.le_trans ?_ (cover_ge ts a _)
      rw [ite_eq_left ha]
      exact Nat.le_max_right _ _
    · exact ih ht _

/-- The cover is the start value or the end of a table that starts at or before `a`. -/
theorem cover_eq (ts : List Tab) (a : Nat) : ∀ b,
    ts.foldl (fun m t => if t.2 ≤ a then max m (t.2 + t.1.2.length) else m) b = b ∨
    ∃ t ∈ ts, t.2 ≤ a ∧ t.2 + t.1.2.length =
      ts.foldl (fun m t => if t.2 ≤ a then max m (t.2 + t.1.2.length) else m) b := by
  induction ts with
  | nil => exact fun b => .inl rfl
  | cons u ts ih =>
    intro b
    rw [List.foldl_cons]
    rcases ih (if u.2 ≤ a then max b (u.2 + u.1.2.length) else b) with h | ⟨t, ht, h1, h2⟩
    · rw [h]
      split
      · rename_i hu
        rcases Nat.le_total (u.2 + u.1.2.length) b with hb | hb
        · exact .inl (Nat.max_eq_left hb)
        · exact .inr ⟨u, List.mem_cons_self, hu, (Nat.max_eq_right hb).symm⟩
      · exact .inl rfl
    · exact .inr ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

theorem next_le (ts : List Tab) (a : Nat) : ∀ e, ts.foldl (fun m t => if a < t.2 then min m t.2 else m) e ≤ e := by
  induction ts with
  | nil => exact fun e => Nat.le_refl e
  | cons t ts ih =>
    intro e
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem next_gt {ts : List Tab} {a x : Nat} (h : ∀ t ∈ ts, a < t.2 → x < t.2) : ∀ e, x < e →
    x < ts.foldl (fun m t => if a < t.2 then min m t.2 else m) e := by
  induction ts with
  | nil => exact fun e he => he
  | cons t ts ih =>
    intro e he
    rw [List.foldl_cons]
    refine ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _ ?_
    split
    · rename_i ha
      exact Nat.lt_min.mpr ⟨he, h t List.mem_cons_self ha⟩
    · exact he

/-- The carrier exists, and its bytes from `a` to `e` are `e - a`. -/
theorem carrier_length {ts : List Tab} {j : Nat} {l : Label} {bs : List UInt8} {a : Nat} (hj : ts[j]? = some ((l, bs), a))
    {e : Nat} (he : e ≤ x64RodataCover ts a bs.length) :
    (match x64RodataCarrier ts a (x64RodataCover ts a bs.length) with
      | some ((_, cb), ca) => (cb.drop (a - ca)).take (e - a)
      | none => []).length = e - a := by
  cases hc : x64RodataCarrier ts a (x64RodataCover ts a bs.length) with
  | none =>
    exfalso
    unfold x64RodataCarrier at hc
    rw [List.find?_eq_none] at hc
    have key : ∃ t ∈ ts, t.2 ≤ a ∧ t.2 + t.1.2.length = x64RodataCover ts a bs.length := by
      unfold x64RodataCover
      rcases cover_eq ts a (a + bs.length) with h | h
      · exact ⟨_, List.mem_of_getElem? hj, Nat.le_refl _, h.symm⟩
      · exact h
    obtain ⟨t, ht, h1, h2⟩ := key
    exact hc t ht (by simp [h1, h2])
  | some c =>
    obtain ⟨⟨cl, cb⟩, ca⟩ := c
    have h := List.find?_some hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [List.length_take, List.length_drop]
    omega

/-- The length of table `j`'s own section, from the tables' addresses and lengths. -/
def runK (ks : List (Nat × Nat)) (j : Nat) : Nat :=
  match ks[j]? with
  | none => 0
  | some (a, n) =>
    if (ks.drop (j + 1)).any (fun k => k.1 == a) then 0 else
      ks.foldl (fun m k => if a < k.1 then min m k.1 else m)
        (ks.foldl (fun m k => if k.1 ≤ a then max m (k.1 + k.2) else m) (a + n)) - a

def tabKey (t : Tab) : Nat × Nat := (t.2, t.1.2.length)

theorem run_length (ts : List Tab) (j : Nat) : (x64RodataRun ts j).length = runK (ts.map tabKey) j := by
  unfold x64RodataRun runK
  rw [List.getElem?_map]
  cases hj : ts[j]? with
  | none => rfl
  | some t =>
    obtain ⟨⟨l, bs⟩, a⟩ := t
    simp only [Option.map_some, tabKey, ← List.map_drop, List.any_map, List.foldl_map]
    by_cases hl : ((ts.drop (j + 1)).any fun t => t.2 == a) = true
    · rw [ite_eq_left hl, ite_eq_left (by simpa [Function.comp_def, tabKey] using hl)]
      rfl
    · rw [ite_eq_right hl, ite_eq_right (by simpa [Function.comp_def, tabKey] using hl)]
      exact carrier_length hj (next_le ts a _)

/-! ## Every byte of a table is in a section -/

theorem exists_last {ts : List Tab} {t : Tab} (ht : t ∈ ts) {x : Nat} (hx : t.2 ≤ x) :
    ∃ (j : Nat) (hj : j < ts.length), ts[j].2 ≤ x ∧ ∀ (k : Nat) (hk : k < ts.length), ts[k].2 ≤ x →
      ts[k].2 < ts[j].2 ∨ ts[k].2 = ts[j].2 ∧ k ≤ j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin ts.length => ts[k].2 ≤ x)
    (fun k => toLex (ts[k].2, k.val)) ⟨⟨i, hi⟩, by simpa using hx⟩
  refine ⟨j.val, j.isLt, by simpa using hj, fun k hk hkx => ?_⟩
  exact Prod.Lex.toLex_le_toLex.mp (hm ⟨k, hk⟩ (by simpa using hkx))

theorem tiled {ts : List Tab} {t : Tab} (ht : t ∈ ts) : x64Tiled (x64RodataFoldSecs ts) t.2 t.1.2.length = true := by
  unfold x64Tiled
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨j, hj, hjx, hm⟩ := exists_last ht (x := t.2 + i) (Nat.le_add_right _ _)
  rw [List.any_eq_true]
  refine ⟨x64RodataFlatSec ts[j].1.1 (x64RodataRun ts j) ts[j].2, ?_, ?_⟩
  · unfold x64RodataFoldSecs
    exact List.mem_mapIdx.mpr ⟨j, hj, rfl⟩
  · have hr : t.2 + i < ts[j].2 + (x64RodataRun ts j).length := by
      unfold x64RodataRun
      rw [List.getElem?_eq_getElem hj]
      dsimp only
      have hno : ((ts.drop (j + 1)).any fun t => t.2 == ts[j].2) = false := by
        rw [List.any_eq_false]
        intro u hu
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [List.length_drop] at hk
        rw [List.getElem_drop]
        intro he
        have he : ts[j + 1 + k].2 = ts[j].2 := by simpa using he
        rcases hm (j + 1 + k) (by omega) (by omega) with h | h <;> omega
      rw [hno, ite_eq_right (by decide)]
      have hc : t.2 + i < x64RodataCover ts ts[j].2 ts[j].1.2.length := by
        obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht
        have hle : t.2 ≤ ts[j].2 := by
          rcases hm k hk (by rw [hkt]; omega) with h | h <;> rw [hkt] at h <;> omega
        have := cover_mem ht hle (ts[j].2 + ts[j].1.2.length)
        exact Nat.lt_of_lt_of_le (by omega) this
      have hn : t.2 + i < x64RodataNext ts ts[j].2 (x64RodataCover ts ts[j].2 ts[j].1.2.length) := by
        unfold x64RodataNext
        refine next_gt (fun u hu hau => ?_) _ hc
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
        by_contra hlt
        rcases hm k hk (by omega) with h | h <;> omega
      have hlen := carrier_length (ts := ts) (j := j) (l := ts[j].1.1) (bs := ts[j].1.2) (a := ts[j].2)
        (List.getElem?_eq_getElem hj) (e := x64RodataNext ts ts[j].2 (x64RodataCover ts ts[j].2 ts[j].1.2.length))
        (next_le ts _ _)
      exact Nat.lt_of_lt_of_eq (by omega) (congrArg (ts[j].2 + ·) hlen.symm)
    exact decide_eq_true ⟨hjx, hr⟩

/-! ## Two tables of one file -/

/-- `bs` are the bytes that `F` gives from `a`. -/
def Holds (F : Nat → UInt8) (a : Nat) (bs : List UInt8) : Prop := ∀ i < bs.length, bs[i]? = some (F (a + i))

theorem agree {F : Nat → UInt8} {a a' : Nat} {bs bs' : List UInt8} (h : Holds F a bs) (h' : Holds F a' bs') :
    x64BytesAgree a bs a' bs' = true := by
  unfold x64BytesAgree
  dsimp only
  rw [beq_iff_eq]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split
  · rename_i hi
    rw [h _ (by omega), h' _ (by omega)]
    congr 2
    omega
  · rfl

end Wave0.Cert
