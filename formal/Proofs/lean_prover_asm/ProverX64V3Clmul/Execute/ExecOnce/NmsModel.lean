module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopName
public import ProverX64V3Clmul.Execute.ExecOnce.LoopOne
public import ProverAsm.Model.Execute.Plan
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a part's names on numbers

- `rename_hit`, `rename_new`: the model's `renameStep` on a name found, or new;
- `NmsI`: after `i` of a part's names: the streams, pops and ids are the model's; two bounds;
- `NmsI.hit`, `NmsI.push`: one more name, found or new;
- `MIds`, `IdsAt.snoc`: the ids' buffer.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (renameStep entriesOf)

@[expose] public section

/-- The state of the model's renaming of a part's names: the streams' names, the streams, their pops, the ids. -/
abbrev RSt : Type := List String × List ProverAsm.Model.Execute.Stream × List Nat × List Nat

/-- **After `i` of the names `nm`**, from the model's state `N0`: `ids` the names' streams. -/
structure NmsI (c : Call) (we : Nat → BitVec 64 × Nat) (wit : List (String × List (List LeanVM.Parameters.E)))
    (nm : List (String × Nat)) (N0 : RSt) (i : Nat) (ss : List StrE) (ps : List Nat) (tm : String → Option Nat)
    (ids : List Nat) : Prop where
  mod : ∃ strs, (ss.map (·.1), strs, ps, ids) = (nm.take i).foldl (renameStep wit) N0
  len : ids.length = i
  gid : ∀ q (hq : q < ids.length), ∃ y, nm[q]? = some y ∧ tm y.1 = some ids[q]
  ent : ∀ en ∈ ss, EntOk c we en.1 en.2.1 en.2.2
  cnt : ss.length + (nm.length - i) < 2 ^ 32
  sum : ps.sum + ((nm.drop i).map (·.2)).sum < 2 ^ 64

/-- **The ids' words** at `x`. -/
def IdsAt (d : DataMem) (x : BitVec 64) (ids : List Nat) : Prop :=
  ∀ q (hq : q < ids.length), WordAt d (x + BitVec.ofNat 64 (4 * q)) 4 ids[q]

/-- The memory fact `Mb` and the ids written. -/
def MIds (Mb : DataMem → Prop) (x : BitVec 64) (ids : List Nat) (d : DataMem) : Prop := Mb d ∧ IdsAt d x ids

end

public section

/-! ## The pops -/

theorem get_le_sum : ∀ (ps : List Nat) (w : Nat) (h : w < ps.length), ps[w] ≤ ps.sum
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: ps, 0, _ => by
    rw [List.sum_cons, List.getElem_cons_zero]
    exact Nat.le_add_right _ _
  | a :: ps, w + 1, h => by
    rw [List.sum_cons, List.getElem_cons_succ]
    exact Nat.le_trans (get_le_sum ps w (Nat.lt_of_succ_lt_succ h)) (Nat.le_add_left _ _)

theorem sum_count (v : Nat) : ∀ (ps : List Nat) (w : Nat) (h : w < ps.length),
    (ps.set w (v + ps[w])).sum = ps.sum + v
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: ps, 0, _ => by
    rw [List.set_cons_zero, List.sum_cons, List.sum_cons, List.getElem_cons_zero]
    omega
  | a :: ps, w + 1, h => by
    rw [List.set_cons_succ, List.sum_cons, List.sum_cons, List.getElem_cons_succ,
      sum_count v ps w (Nat.lt_of_succ_lt_succ h)]
    omega

theorem get_last0 {ps : List Nat} {n : Nat} (hl : ps.length = n) (h : n < (ps ++ [0]).length) :
    (ps ++ [0])[n] = 0 := by
  subst hl
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem_cons_zero]

theorem set_last0 (v : Nat) : ∀ ps : List Nat, (ps ++ [0]).set ps.length v = ps ++ [v]
  | [] => rfl
  | a :: ps => by
    rw [List.length_cons, List.cons_append, List.set_cons_succ, set_last0 v ps, List.cons_append]

/-- A count is a word set. -/
theorem modify_set (v : Nat) (ps : List Nat) (w : Nat) (h : w < ps.length) :
    ps.modify w (· + v) = ps.set w (v + ps[w]) := by
  refine List.ext_getElem (by rw [List.length_modify, List.length_set]) fun j h1 h2 ↦ ?_
  rw [List.getElem_modify, List.getElem_set]
  by_cases hj : w = j
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact Nat.add_comm _ _
  · rw [ite_eq_right hj, ite_eq_right hj]

/-! ## The model's step -/

section
variable {wit : List (String × List (List LeanVM.Parameters.E))} {sn : List String}
  {strs : List ProverAsm.Model.Execute.Stream} {ps ids : List Nat} {s : String} {v w : Nat}

theorem rename_hit (hx : sn.findIdx (· == s) = w) (hw : w < sn.length) :
    renameStep wit (sn, strs, ps, ids) (s, v) = (sn, strs, ps.modify w (· + v), ids ++ [w]) := by
  unfold renameStep
  dsimp only
  rw [hx]
  simp only [hw, ↓reduceIte]

theorem rename_new (hx : sn.findIdx (· == s) = sn.length) : renameStep wit (sn, strs, ps, ids) (s, v) =
    (sn ++ [s], strs ++ [⟨entriesOf wit s, 0⟩], (ps ++ [0]).modify sn.length (· + v), ids ++ [sn.length]) := by
  unfold renameStep
  dsimp only
  rw [hx]
  simp only [Nat.lt_irrefl, ↓reduceIte]

end

/-! ## One more name -/

section
variable {c : Call} {we : Nat → BitVec 64 × Nat} {nm : List (String × Nat)} {N0 : RSt} {i w : Nat}
  {wit : List (String × List (List LeanVM.Parameters.E))}
  {ss : List StrE} {ps ids : List Nat} {tm : String → Option Nat}

theorem take_next (hi : i < nm.length) : nm.take (i + 1) = nm.take i ++ [nm[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

theorem fold_next (hi : i < nm.length) :
    (nm.take (i + 1)).foldl (renameStep wit) N0 = renameStep wit ((nm.take i).foldl (renameStep wit) N0) nm[i] := by
  rw [take_next hi, List.foldl_append]
  rfl

/-- The pops of the names left. -/
theorem left_sum (hi : i < nm.length) :
    ((nm.drop i).map (·.2)).sum = nm[i].2 + ((nm.drop (i + 1)).map (·.2)).sum := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

/-- **A name found** in stream `w`. -/
theorem NmsI.hit (h : NmsI c we wit nm N0 i ss ps tm ids) (hi : i < nm.length)
    (hmap : ∀ s w, tm s = some w ↔ ∃ hi : w < ss.length, ss[w].1 = s) (hw : tm nm[i].1 = some w)
    (hp : w < ps.length) : NmsI c we wit nm N0 (i + 1) ss (ps.set w (nm[i].2 + ps[w])) tm (ids ++ [w]) where
  mod := by
    obtain ⟨strs, hm⟩ := h.mod
    obtain ⟨hwl, hws⟩ := (hmap _ _).mp hw
    have hin : nm[i].1 ∈ ss.map (·.1) := List.mem_map.mpr ⟨ss[w], List.getElem_mem _, hws⟩
    have hlt : (ss.map (·.1)).findIdx (· == nm[i].1) < (ss.map (·.1)).length :=
      List.findIdx_lt_length_of_exists ⟨_, hin, beq_self_eq_true _⟩
    have hx : (ss.map (·.1)).findIdx (· == nm[i].1) = w := by
      have h2 := beq_iff_eq.mp (List.findIdx_getElem (w := hlt))
      rw [List.getElem_map] at h2
      have h3 := (hmap nm[i].1 _).mpr ⟨by rwa [List.length_map] at hlt, h2⟩
      exact Option.some.inj (h3.symm.trans hw)
    refine ⟨strs, ?_⟩
    rw [fold_next hi, ← hm, ← modify_set nm[i].2 ps w hp]
    exact (rename_hit (s := nm[i].1) (v := nm[i].2) hx (hx ▸ hlt)).symm
  len := by rw [List.length_append, List.length_singleton, h.len]
  gid := fun q hq ↦ by
    rw [List.length_append, List.length_singleton] at hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
    · rw [List.getElem_append_left hq']
      exact h.gid q hq'
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨nm[i], by rw [h.len]; exact List.getElem?_eq_getElem hi, hw⟩
  ent := h.ent
  cnt := by have := h.cnt; omega
  sum := by
    have h1 := h.sum
    rw [left_sum hi] at h1
    rw [sum_count]
    omega

/-- **A new name**: its stream `en` the last. -/
theorem NmsI.push (h : NmsI c we wit nm N0 i ss ps tm ids) (hi : i < nm.length)
    (hmap : ∀ s w, tm s = some w ↔ ∃ hi : w < ss.length, ss[w].1 = s) (hs : tm nm[i].1 = none)
    (hl : ps.length = ss.length) {en : StrE} (hen : en.1 = nm[i].1) (hE : EntOk c we nm[i].1 en.2.1 en.2.2) :
    NmsI c we wit nm N0 (i + 1) (ss ++ [en]) (ps ++ [nm[i].2]) (tmIns tm nm[i].1 ss.length) (ids ++ [ss.length]) where
  mod := by
    obtain ⟨strs, hm⟩ := h.mod
    have hnot : nm[i].1 ∉ ss.map (·.1) := fun hin ↦ by
      obtain ⟨y, hy, hys⟩ := List.mem_map.mp hin
      obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hy
      rw [(hmap _ _).mpr ⟨hw, hys⟩] at hs
      cases hs
    have hx : (ss.map (·.1)).findIdx (· == nm[i].1) = (ss.map (·.1)).length :=
      List.findIdx_eq_length.mpr fun y hy ↦ beq_eq_false_iff_ne.mpr fun e ↦ hnot (e ▸ hy)
    refine ⟨strs ++ [⟨entriesOf wit nm[i].1, 0⟩], ?_⟩
    have hp : ps.length < (ps ++ [0]).length := by
      rw [List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _
    have hset : (ps ++ [0]).modify ss.length (· + nm[i].2) = ps ++ [nm[i].2] := by
      rw [← hl, modify_set _ _ _ hp, get_last0 rfl hp, Nat.add_zero, set_last0]
    rw [fold_next hi, ← hm]
    refine Eq.trans ?_ (rename_new (s := nm[i].1) (v := nm[i].2) hx).symm
    rw [List.length_map, hset, List.map_append, List.map_singleton, hen]
  len := by rw [List.length_append, List.length_singleton, h.len]
  gid := fun q hq ↦ by
    unfold tmIns
    rw [List.length_append, List.length_singleton] at hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
    · rw [List.getElem_append_left hq']
      obtain ⟨y, h1, h2⟩ := h.gid q hq'
      refine ⟨y, h1, ?_⟩
      rw [ite_eq_right fun e ↦ by rw [e, hs] at h2; cases h2]
      exact h2
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨nm[i], by rw [h.len]; exact List.getElem?_eq_getElem hi, ite_eq_left rfl⟩
  ent := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact h.ent x hx
    · obtain rfl := List.mem_singleton.mp hx
      rw [hen]
      exact hE
  cnt := by
    have := h.cnt
    rw [List.length_append, List.length_singleton]
    omega
  sum := by
    have h1 := h.sum
    rw [left_sum hi] at h1
    rw [List.sum_append, List.sum_singleton]
    omega

end

/-! ## The ids' buffer -/

section
variable {c : Call} {B : List Region} {Mb : DataMem → Prop} {x : BitVec 64} {ids : List Nat} {n w : Nat}

theorem mids_held (hB : HeldM c B Mb) (hle : ids.length ≤ n) : HeldM c ((x, 4 * n) :: B) (MIds Mb x ids) :=
  fun d d' hs hM ↦ ⟨hB d d' (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_cons_of_mem _ hX)) hM.1, fun q hq ↦
    word_same (hM.2 q hq) fun j hj ↦ hs _ (held_blk (X := (x, 4 * n)) List.mem_cons_self (o := 4 * q) (n := 4)
      (by show _ ≤ 4 * n; omega) j hj)⟩

/-- **One more id written**, the bytes of the others and of `Mb` kept. -/
theorem mids_snoc (hB : HeldM c B Mb) (hlt : ids.length < n) (hnw : NoWrap x (4 * n))
    (hoff : ∀ a, Held c B a → ¬ InRange x (4 * n) a) {d d' : DataMem} (hM : MIds Mb x ids d)
    (hs : ∀ a, Held c ((x, 4 * n) :: B) a → ¬ InRange (x + BitVec.ofNat 64 (4 * ids.length)) 4 a →
      d'.get? a = d.get? a) (hw : WordAt d' (x + BitVec.ofNat 64 (4 * ids.length)) 4 w) :
    MIds Mb x (ids ++ [w]) d' := by
  refine ⟨hB d d' (fun a ha ↦ hs a (ha.mono fun _ hX ↦ List.mem_cons_of_mem _ hX) fun hin ↦
    hoff a ha (slot_sub (by omega) hin)) hM.1, fun q hq ↦ ?_⟩
  rw [List.length_append, List.length_singleton] at hq
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
  · rw [List.getElem_append_left hq']
    refine word_same (hM.2 q hq') fun j hj ↦ hs _ (held_blk (X := (x, 4 * n)) List.mem_cons_self (o := 4 * q) (n := 4)
      (by show _ ≤ 4 * n; omega) j hj) ?_
    rw [addr_add]
    exact slot_off hnw (by omega) (by omega) (.inl (by omega))
  · rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hw

end

theorem WitOk.mono {c : Call} {M M' : DataMem → Prop} {we : Nat → BitVec 64 × Nat} (h : WitOk c M we)
    (hM : ∀ d, M' d → M d) : WitOk c M' we :=
  ⟨fun d hd ↦ h.ref d (hM d hd), fun d hd ↦ h.ents d (hM d hd)⟩

theorem RhOk.mono [Kraken.Labels] {c : Call} {M M' : DataMem → Prop} (h : RhOk c M) (hM : ∀ d, M' d → M d) :
    RhOk c M' :=
  ⟨h.area, h.al, fun d hd ↦ h.bytes d (hM d hd), h.hole⟩

#guard_axioms NmsI.hit
#guard_axioms NmsI.push
#guard_axioms mids_snoc

end

end ProverX64V3Clmul.Execute.ExecOnce
