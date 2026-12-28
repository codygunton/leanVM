module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsLoop
public import ProverX64V3Clmul.Execute.ExecOnce.LoopDrop
public import ProverX64V3Clmul.Execute.ExecOnce.Glue2
public import ProverAsm.Model.Execute.PlanRel
import ProverX64V3Clmul.Execute.ExecOnce.LoopSlot
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the parts' loop's first state

- `LoopRo`: the two constants of the image that the loop reads; `SrcAt`: the entry's bytes it reads, unchanged;
- `PlanParts`: what `Plan::new`'s dispatch leaves for the loop: the parts, their blocks, the other blocks and their fact;
- `planPCx`: the loop's data; `parts_ok`: what the loop asks of them (`PartsH`);
- `start_state`: the state before the first part, whether there is one or not.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (RHint numberStep numberTask listsPerTask chunks flatten_chunks numberTask_inv)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr PartAt PartNamesIn taskHints)

@[expose] public section

/-- `Plan::new`'s tasks: a part for each `1024` program counters with hints. -/
abbrev eoTasks (hs : List (Nat × List RHint)) : Nat := (hs.length + 1023) / 1024

/-- `Plan::new`'s lists: the hints of each program counter that has some, with their first id's index. -/
def eoLists (nc : Nat) (hs : List (Nat × List RHint)) : List (List RHint × Nat) := (hmFold nc hs hs.length).2.1

/-- Part `t`. -/
def eoPart (nc : Nat) (hs : List (Nat × List RHint)) (t : Nat) : PartT := numberTask (taskHints (eoLists nc hs) t)

/-- **The two constants of the image that the loop reads**: the static empty group, off what the function writes for its
caller, and the pool of the names' `reserve_rehash`. -/
structure LoopRo [Kraken.Labels] (c : Call) : Prop where
  grp : c.fr.Area (addrOf anon14) 16 ∧ Apart (addrOf anon14) 16 c.res 296 ∧ Apart (addrOf anon14) 16 c.vec 24
  grpAl : (addrOf anon14).toNat % 16 = 0
  grpB : BytesAt c.m0.dmem (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty)
  pool : c.fr.Area (addrOf ".LCPI273_0") 16
  poolAl : (addrOf ".LCPI273_0").toNat % 16 = 0
  poolB : BytesAt c.m0.dmem (addrOf ".LCPI273_0") (List.replicate 16 HashTable.ctrlDeleted)
  apart : Apart (addrOf anon14) 16 (addrOf ".LCPI273_0") 16
  hole : HoleUnmapped c.m0.dmem

/-- **What the loop reads of the entry, unchanged in `d`.** -/
structure SrcAt [Kraken.Labels] (c : Call) (d : DataMem) : Prop where
  wit : ∀ i < c.n, ∀ j < 48, d.get? (c.entryAt i + BitVec.ofNat 64 j) = c.m0.dmem.get? (c.entryAt i + BitVec.ofNat 64 j)
  names : ∀ i (hi : i < c.n), ∀ p : BitVec 64, WordAt c.m0.dmem (c.entryAt i + 8#64) 8 p.toNat →
    ∀ j < c.names[i].utf8ByteSize, d.get? (p + BitVec.ofNat 64 j) = c.m0.dmem.get? (p + BitVec.ofNat 64 j)
  pool : ∀ j < 16, d.get? (addrOf ".LCPI273_0" + BitVec.ofNat 64 j) =
    c.m0.dmem.get? (addrOf ".LCPI273_0" + BitVec.ofNat 64 j)
  grp : ∀ j < 16, d.get? (addrOf anon14 + BitVec.ofNat 64 j) = c.m0.dmem.get? (addrOf anon14 + BitVec.ofNat 64 j)

/-- Entry `i`'s entries: their pointer and count, as the entry's memory has them. -/
def witWe (c : Call) (i : Nat) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf c.m0.dmem (c.entryAt i + BitVec.ofNat 64 32) 8),
    wordOf c.m0.dmem (c.entryAt i + BitVec.ofNat 64 40) 8)

/-- **The bytes `R` that the hints' names lie in**: data memory of the entry, off what the function writes; the hints'
names shorter than `2 ^ 63` bytes. -/
structure NamesOk (c : Call) (hs : List (Nat × List RHint)) (R : BitVec 64 → Prop) : Prop where
  off : ReadsOff c R
  mapped : ∀ q, R q → (c.m0.dmem.get? q).isSome
  prog : ∀ q, R q → ProgIn c q
  lt : ∀ e ∈ hs, ∀ a ∈ e.2, ∀ s, a.streamName = some s → s.utf8ByteSize < 2 ^ 63

/-- **What `Plan::new`'s dispatch leaves for the loop** in the memory facts `M`, the blocks `bl` and the shared bytes `D`
that it may have changed, `g` the ghosts at its end: part `t` in the slot `t` of the parts' buffer, in the `Vec`s `ph t`,
its names' bytes among `R`; the blocks are the parts' buffer, the parts' and `E`, which hold `F`; no byte of an area of the
entry is in `D`. -/
structure PlanParts [Kraken.Labels] (R : BitVec 64 → Prop) (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (M : DataMem → Prop) (D : BitVec 64 → Prop) (bl : List Region) (g : Nat → BitVec 64) (E : List Region)
    (F : DataMem → Prop) (ph : Nat → PartHdr) : Prop where
  perm : bl.Perm (slotsBlk (eoTasks hs) (g 48) ++ (RemBlk ph (eoTasks hs) 0 ++ E))
  nodup : bl.Nodup
  rest : HeldM c E F
  mem : ∀ d, M d → F d ∧ ∀ t < eoTasks hs, PartAt d (g 48 + BitVec.ofNat 64 (56 * t)) (ph t) (eoPart nc hs t) ∧
    PartNamesIn R d (ph t) (eoPart nc hs t).1
  area : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)

/-- **The loop's data**: `g` the ghosts at 381, `hp` `hint_streams`' buffer, `wit` the witness. -/
def planPCx [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (wit : List (String × List (List LeanVM.Parameters.E))) (g : Nat → BitVec 64) (E : List Region)
    (F : DataMem → Prop) (ph : Nat → PartHdr) (pn : Nat → Nat → BitVec 64) (hp : BitVec 64) : PCx where
  T := eoTasks hs
  K := (hmFold nc hs hs.length).2.2
  sp := g 48
  hp := hp
  E0 := slotsBlk (eoTasks hs) (g 48) ++ E
  G0 := fun d ↦ SrcAt c d ∧ F d
  ph := ph
  part := eoPart nc hs
  pn := pn
  we := witWe c
  wit := wit

/-- The streams' buffers before the first stream: no block, the table over the static empty group. -/
def hdr0 [Kraken.Labels] : StrHdr where
  s := ⟨0, 8⟩
  p := ⟨0, 8⟩
  ctrl := addrOf anon14
  t := { mask := 0, items := 0, growth := 0, ctrl := fun _ ↦ HashTable.ctrlEmpty, key := fun _ ↦ "", val := fun _ ↦ 0 }
  kq := fun _ ↦ 0

end

public section

/-! ## The entry's bytes -/

section
variable [Kraken.Labels] {c : Call} {d : DataMem}

theorem srcAt_held (he : Entry c) (hro : LoopRo c) {bl : List Region} : HeldM c bl (SrcAt c) := fun _ _ hs h ↦
  { wit := fun i hi j hj ↦ (hs _ (held_area (he.wit i hi).1 j hj)).trans (h.wit i hi j hj)
    names := fun i hi p hp j hj ↦
      (hs _ (held_area (((he.names i hi).2 p hp).2 (by omega)) j hj)).trans (h.names i hi p hp j hj)
    pool := fun j hj ↦ (hs _ (held_area hro.pool j hj)).trans (h.pool j hj)
    grp := fun j hj ↦ (hs _ (held_area hro.grp.1 j hj)).trans (h.grp j hj) }

/-- **The witness's entries for the loop.** -/
theorem witOk_src (he : Entry c) {M : DataMem → Prop} (hM : ∀ d, M d → SrcAt c d) : WitOk c M (witWe c) := by
  have wd : ∀ d, M d → ∀ i < c.n, ∀ o v, o + 8 ≤ 48 → WordAt c.m0.dmem (c.entryAt i + BitVec.ofNat 64 o) 8 v →
      WordAt d (c.entryAt i + BitVec.ofNat 64 o) 8 v := fun d hd i hi o v ho hw ↦ word_same hw fun j hj ↦ by
    rw [addr_add]
    exact (hM d hd).wit i hi _ (by omega)
  have at' : ∀ i < c.n, ∀ o, o + 8 ≤ 48 → WordAt c.m0.dmem (c.entryAt i + BitVec.ofNat 64 o) 8
      (wordOf c.m0.dmem (c.entryAt i + BitVec.ofNat 64 o) 8) := fun i hi o ho ↦
    ⟨fun j hj ↦ by
      rw [addr_add]
      exact (he.wit i hi).1.1 _ (by omega), rfl⟩
  refine ⟨fun d hd i hi ↦ ?_, fun d hd i hi ↦ ⟨?_, wd d hd i hi 40 _ (by decide) (at' i hi 40 (by decide))⟩⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := (he.names i hi).1
    rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 16 from by decide] at h2
    refine ⟨p, wd d hd i hi 8 _ (by decide) h1, ?_, fun j hj ↦ ?_, h4⟩
    · rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 16 from by decide]
      exact wd d hd i hi 16 _ (by decide) h2
    · exact ((hM d hd).names i hi p h1 j (by rwa [utf8_len] at hj)).trans (h3 j hj)
  · have hlt : wordOf c.m0.dmem (c.entryAt i + BitVec.ofNat 64 32) 8 < 2 ^ 64 := wordOf_lt_pow _ _ 8
    show WordAt d _ 8 (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact wd d hd i hi 32 _ (by decide) (at' i hi 32 (by decide))

/-- **`reserve_rehash`'s pool for the loop.** -/
theorem rhOk_src (hro : LoopRo c) {M : DataMem → Prop} (hM : ∀ d, M d → SrcAt c d) : RhOk c M :=
  ⟨hro.pool, hro.poolAl, fun d hd j hj ↦
    ((hM d hd).pool j (by rwa [List.length_replicate] at hj)).trans (hro.poolB j hj), hro.hole⟩

end

/-! ## A part's names and pops -/

theorem pops_modify : ∀ (ns : List (String × Nat)) (s : Nat),
    ((ns.modify s fun p ↦ (p.1, p.2 + 1)).map (·.2)).sum ≤ (ns.map (·.2)).sum + 1
  | [], _ => by simp
  | x :: ns, 0 => by
    rw [List.modify_zero_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega
  | x :: ns, s + 1 => by
    have := pops_modify ns s
    rw [List.modify_succ_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

theorem mem_modify {ns : List (String × Nat)} {s : Nat} {x : String × Nat}
    (h : x ∈ ns.modify s fun p ↦ (p.1, p.2 + 1)) : ∃ y ∈ ns, x.1 = y.1 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hj' : j < ns.length := by rwa [List.length_modify] at hj
  refine ⟨ns[j], List.getElem_mem _, ?_⟩
  rw [List.getElem_modify]
  split <;> rfl

/-- What a numbering of the hints `pre` has. -/
private theorem number_step {pre : List RHint} {st : List (String × Nat) × List Nat × Bool}
    (h : (st.1.map (·.2)).sum ≤ pre.length ∧ ∀ x ∈ st.1, ∃ a ∈ pre, a.streamName = some x.1) (a : RHint) :
    ((numberStep st a).1.map (·.2)).sum ≤ (pre ++ [a]).length ∧
      ∀ x ∈ (numberStep st a).1, ∃ b ∈ pre ++ [a], b.streamName = some x.1 := by
  obtain ⟨names, ids, printing⟩ := st
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have old : ∀ x ∈ names, ∃ b ∈ pre ++ [a], b.streamName = some x.1 := fun x hx ↦
    let ⟨b, hb, hs⟩ := h2 x hx
    ⟨b, List.mem_append_left _ hb, hs⟩
  rw [List.length_append, List.length_singleton]
  unfold numberStep
  cases hn : a.streamName with
  | none => exact ⟨Nat.le_succ_of_le h1, old⟩
  | some n =>
    dsimp only
    split
    · refine ⟨Nat.le_trans (pops_modify _ _) (Nat.succ_le_succ h1), fun x hx ↦ ?_⟩
      obtain ⟨y, hy, e⟩ := mem_modify hx
      rw [e]
      exact old y hy
    · refine ⟨Nat.le_trans (pops_modify _ _) (Nat.succ_le_succ ?_), fun x hx ↦ ?_⟩
      · rw [List.map_append, List.sum_append]
        exact h1
      · obtain ⟨y, hy, e⟩ := mem_modify hx
        rw [e]
        rcases List.mem_append.mp hy with hy | hy
        · exact old y hy
        · obtain rfl := List.mem_singleton.mp hy
          exact ⟨a, List.mem_append_right _ (List.mem_singleton_self _), hn⟩

private theorem number_fold : ∀ (l pre : List RHint) (st : List (String × Nat) × List Nat × Bool),
    ((st.1.map (·.2)).sum ≤ pre.length ∧ ∀ x ∈ st.1, ∃ a ∈ pre, a.streamName = some x.1) →
    ((l.foldl numberStep st).1.map (·.2)).sum ≤ (pre ++ l).length ∧
      ∀ x ∈ (l.foldl numberStep st).1, ∃ a ∈ pre ++ l, a.streamName = some x.1
  | [], pre, st, h => by rwa [List.append_nil]
  | a :: l, pre, st, h => by
    rw [List.foldl_cons, List.append_cons]
    exact number_fold l _ _ (number_step h a)

/-- **A pop per hint at most.** -/
theorem number_pops (l : List RHint) : ((numberTask l).1.map (·.2)).sum ≤ l.length :=
  (number_fold l [] ([], [], false) ⟨Nat.le_refl _, fun _ hx ↦ absurd hx List.not_mem_nil⟩).1

/-- **A part's names are its hints'.** -/
theorem number_names (l : List RHint) : ∀ x ∈ (numberTask l).1, ∃ a ∈ l, a.streamName = some x.1 :=
  (number_fold l [] ([], [], false) ⟨Nat.le_refl _, fun _ hx ↦ absurd hx List.not_mem_nil⟩).2

theorem task_hint {ls : List (List RHint × Nat)} {t : Nat} {a : RHint} (h : a ∈ taskHints ls t) :
    ∃ l ∈ ls, a ∈ l.1 := by
  unfold taskHints at h
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp h
  exact ⟨l, List.mem_of_mem_drop (List.mem_of_mem_take hl), ha⟩

/-! ## The lists and the bounds -/

section
variable {nc : Nat} {hs : List (Nat × List RHint)}

/-- The lists' hints are the entries'. -/
theorem eoLists_map : (eoLists nc hs).map (·.1) = hs.map (·.2) := by
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  refine List.ext_getElem (by rw [List.length_map, List.length_map, hlen]) fun i h1 h2 ↦ ?_
  rw [List.length_map] at h1 h2
  rw [List.getElem_map, List.getElem_map]
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp (hmFold_get (nc := nc) (hs := hs) (Nat.le_refl _) h2)
  exact congrArg Prod.fst h

/-- The lists' hints are the map's. -/
theorem lists_count : ((eoLists nc hs).flatMap (·.1)).length = (hs.flatMap (·.2)).length := by
  rw [List.flatMap_def, eoLists_map, ← List.flatMap_def]

/-- A part's name is shorter than `2 ^ 63` bytes. -/
theorem name_lt {c : Call} {R : BitVec 64 → Prop} (hN : NamesOk c hs R) {t : Nat} {x : String × Nat}
    (hx : x ∈ (eoPart nc hs t).1) : x.1.utf8ByteSize < 2 ^ 63 := by
  obtain ⟨a, ha, hs'⟩ := number_names _ x hx
  obtain ⟨l, hl, hal⟩ := task_hint ha
  have h1 : l.1 ∈ hs.map (·.2) := eoLists_map (nc := nc) ▸ List.mem_map_of_mem (f := (·.1)) hl
  obtain ⟨e, he, e1⟩ := List.mem_map.mp h1
  exact hN.lt e he a (e1 ▸ hal) _ hs'

end

theorem flat_len {α β : Type} (f : α → List β) : ∀ L : List (List α),
    (L.flatten.flatMap f).length = (L.map fun l ↦ (l.flatMap f).length).sum
  | [] => rfl
  | l :: L => by
    rw [List.flatten_cons, List.flatMap_append, List.length_append, List.map_cons, List.sum_cons, flat_len f L]

/-- **The parts' hints are the lists'**, once each. -/
theorem tasks_sum (ls : List (List RHint × Nat)) :
    ((List.range ((ls.length + listsPerTask - 1) / listsPerTask)).map fun t ↦ (taskHints ls t).length).sum =
      (ls.flatMap (·.1)).length := by
  conv => rhs; rw [← flatten_chunks ls]
  rw [flat_len]
  unfold chunks
  rw [List.map_map]
  rfl

theorem sum_le {α : Type} {f h : α → Nat} (hle : ∀ a, f a ≤ h a) : ∀ l : List α, (l.map f).sum ≤ (l.map h).sum
  | [] => Nat.le_refl _
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (hle a) (sum_le hle l)

/-! ## The loop's data -/

section
variable [Kraken.Labels] {R : BitVec 64 → Prop} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)}
  {wit : List (String × List (List LeanVM.Parameters.E))} {M : DataMem → Prop} {D : BitVec 64 → Prop} {bl : List Region}
  {g g' : Nat → BitVec 64} {E : List Region} {F : DataMem → Prop} {ph : Nat → PartHdr} {pn : Nat → Nat → BitVec 64}
  {hp : BitVec 64} {d : DataMem} {m : MachineData}

/-- What each part has at most its hints of, all have at most the hints of. -/
theorem left_le {f : PartT → Nat} (hf : ∀ l, f (numberTask l) ≤ l.length) :
    leftSum f (planPCx c nc hs wit g E F ph pn hp) 0 ≤ (hs.flatMap (·.2)).length := by
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  rw [← lists_count (nc := nc), ← tasks_sum, hlen]
  show ((List.range' 0 (eoTasks hs - 0)).map _).sum ≤ _
  rw [Nat.sub_zero, ← List.range_eq_range']
  exact sum_le (fun t ↦ hf _) _

omit [Kraken.Labels] in
/-- **The parts' names' addresses**, fixed. -/
theorem pn_exists (h : ∀ t < eoTasks hs, PartNamesIn R d (ph t) (eoPart nc hs t).1) :
    ∃ pn : Nat → Nat → BitVec 64, ∀ t < eoTasks hs, ∀ i (hi : i < (eoPart nc hs t).1.length),
      WordAt d ((ph t).names.ptr + BitVec.ofNat 64 (24 * i)) 8 (pn t i).toNat ∧
        ReadsIn R (pn t i) (eoPart nc hs t).1[i].1.utf8ByteSize := by
  have h1 : ∀ t i, ∃ p : BitVec 64, t < eoTasks hs → ∀ hi : i < (eoPart nc hs t).1.length,
      WordAt d ((ph t).names.ptr + BitVec.ofNat 64 (24 * i)) 8 p.toNat ∧
        ReadsIn R p (eoPart nc hs t).1[i].1.utf8ByteSize := fun t i ↦ by
    by_cases ht : t < eoTasks hs
    · by_cases hi : i < (eoPart nc hs t).1.length
      · obtain ⟨p, hp⟩ := h t ht i hi
        exact ⟨p, fun _ _ ↦ hp⟩
      · exact ⟨0, fun _ hi' ↦ absurd hi' hi⟩
    · exact ⟨0, fun ht' ↦ absurd ht' ht⟩
  choose pn hpn using h1
  exact ⟨pn, fun t ht i hi ↦ hpn t i ht hi⟩

/-- **What the loop asks of its data.** -/
theorem parts_ok (he : Entry c) (hro : LoopRo c) (hN : NamesOk c hs R) (hF : HeldM c E F)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (h49 : g 49 = BitVec.ofNat 64 (eoTasks hs))
    (hat : ∀ t < eoTasks hs, PartAt d (g 48 + BitVec.ofNat 64 (56 * t)) (ph t) (eoPart nc hs t))
    (hpn : ∀ t < eoTasks hs, ∀ i (hi : i < (eoPart nc hs t).1.length),
      WordAt d ((ph t).names.ptr + BitVec.ofNat 64 (24 * i)) 8 (pn t i).toNat ∧
        ReadsIn R (pn t i) (eoPart nc hs t).1[i].1.utf8ByteSize) :
    PartsH c g (planPCx c nc hs wit g E F ph pn hp) := by
  have nw : ∀ t < eoTasks hs, ∀ i (hi : i < (eoPart nc hs t).1.length),
      NoWrap (pn t i) (eoPart nc hs t).1[i].1.utf8ByteSize := fun t ht i hi ↦
    (PartF.ref (pn := pn t) ⟨hat t ht, fun i hi ↦ (hpn t ht i hi).1⟩ hi).2.1
  have hfit := hmFold_fits (nc := nc) hcnt
  exact
    { held := held_and (srcAt_held he hro) (hF.mono fun _ hX ↦ List.mem_append_right _ hX)
      slots := fun h0 ↦ List.mem_append_left _ (by
        have h : (g 48, 56 * eoTasks hs) ∈ slotsBlk (eoTasks hs) (g 48) := by
          unfold slotsBlk
          rw [ite_eq_right (show eoTasks hs ≠ 0 from h0)]
          exact List.mem_singleton_self _
        exact h)
      sp := rfl
      cnt := h49
      cap := by
        show (hmFold nc hs hs.length).2.2 < 2 ^ 62
        omega
      ids := fun q _ ↦ number_ids _
      ok := fun q hq i hi ↦ ⟨nw q hq i hi, name_lt hN (List.getElem_mem _), fun hpos ↦
        hN.off.area (fun j hj ↦ hN.mapped _ ((hpn q hq i hi).2 j hj)) (nw q hq i hi) hpos (hpn q hq i hi).2,
        fun j hj ↦ hN.prog _ ((hpn q hq i hi).2 j hj)⟩
      off := fun q hq i hi hpos ↦
        ⟨hN.off.apartRes hpos (hpn q hq i hi).2, hN.off.apartVec hpos (hpn q hq i hi).2⟩
      rh := rhOk_src hro fun _ hd ↦ hd.1
      wok := witOk_src he fun _ hd ↦ hd.1 }

/-! ## The first state -/

theorem hdr0_blocks : (hdr0 : StrHdr).blocks = [] := by
  unfold StrHdr.blocks hdr0 VecHdr.block HashTable.block
  simp

/-- **No stream yet.** -/
theorem strOk0 (hro : LoopRo c) : StrOk c hdr0 [] [] fun _ ↦ none where
  len := rfl
  sLe := Nat.zero_le _
  pLe := Nat.zero_le _
  sLt := by
    show 40 * (0#64).toNat < 2 ^ 63
    decide
  pLt := by
    show 8 * (0#64).toNat < 2 ^ 63
    decide
  lt32 := by decide
  rep := HashTable.RawTable.rep_fresh ⟨0, rfl⟩ (.inl rfl) rfl rfl fun _ _ ↦ rfl
  noDel := noDel_iff.mpr fun j _ ↦ by
    show HashTable.ctrlEmpty ≠ HashTable.ctrlDeleted
    decide
  map := fun s w ↦ ⟨fun h ↦ (by cases h), fun ⟨hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _)⟩
  al := hro.grpAl
  stat := fun _ ↦ ⟨hro.grp.1, hro.apart⟩
  key := fun j _ hf ↦ absurd hf (by
    show ¬ (HashTable.ctrlEmpty.toNat < 0x80)
    decide)

/-- The empty group's bytes. -/
theorem strAt0 (hro : LoopRo c) (hs : SrcAt c d) : StrAt c d hdr0 [] [] where
  str := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  pop := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  tab :=
    { bytes := fun j hj ↦ by
        have hj' : j < 16 := by
          have : HashTable.ctrlLen (hdr0 : StrHdr).t.mask = 16 := rfl
          omega
        refine (hs.grp j hj').trans ((hro.grpB j (by rwa [List.length_replicate])).trans ?_)
        rw [List.getElem_replicate]
        rfl
      ent := fun i _ hf ↦ absurd hf (by
        show ¬ (HashTable.ctrlEmpty.toNat < 0x80)
        decide) }

/-- **The state before the first part**, whether there is one or not. -/
theorem start_state (he : Entry c) (hro : LoopRo c) (hN : NamesOk c hs R)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) (h49 : g 49 = BitVec.ofNat 64 (eoTasks hs))
    (hx : PlanParts R c nc hs M D bl g E F ph) (hsrc : SrcAt c m.dmem)
    (hP : PInit c g bl M (hmFold nc hs hs.length).2.2 g' m) :
    ∃ pn, let x := planPCx c nc hs wit g E F ph pn (g' 70)
      PartsH c g x ∧ StrA c (RemBlk x.ph x.T 0 ++ x.E) (x.Mem 0 []) hdr0 [] [] (fun _ ↦ none) ∧
        PSt c x 0 hdr0 [] [] [] ∧ StrG hdr0 0 g' ∧ HsG x 0 0 g' ∧
        PAft c g (hdr0.blocks ++ (RemBlk x.ph x.T 0 ++ x.E)) (StrM c (x.Mem 0 []) hdr0 [] []) g' m := by
  obtain ⟨hFd, hparts⟩ := hx.mem _ hP.mem
  obtain ⟨pn, hpn⟩ := pn_exists fun t ht ↦ (hparts t ht).2
  have hH := parts_ok (wit := wit) (hp := g' 70) he hro hN hx.rest hcnt h49 (fun t ht ↦ (hparts t ht).1) hpn
  refine ⟨pn, hH, ?_⟩
  set x := planPCx c nc hs wit g E F ph pn (g' 70) with hxd
  -- the blocks
  have hperm : (RemBlk x.ph x.T 0 ++ x.E).Perm (hsBlk (hmFold nc hs hs.length).2.2 (g' 70) ++ bl) := by
    refine .trans ?_ (hx.perm.symm.append_left _)
    show (RemBlk ph (eoTasks hs) 0 ++ (hsBlk (hmFold nc hs hs.length).2.2 (g' 70) ++
      (slotsBlk (eoTasks hs) (g 48) ++ E))).Perm _
    exact List.perm_iff_count.mpr fun a ↦ by
      simp only [List.count_append]
      omega
  have hnd : (hsBlk (hmFold nc hs hs.length).2.2 (g' 70) ++ bl).Nodup := by
    by_cases hK : (hmFold nc hs hs.length).2.2 = 0
    · rw [show hsBlk (hmFold nc hs hs.length).2.2 (g' 70) = [] by simp [hsBlk, hK]]
      exact hx.nodup
    · rw [hsBlk_pos hK]
      exact List.nodup_cons.mpr ⟨hP.hsNew hK, hx.nodup⟩
  -- the memory
  have hmem : x.Mem 0 [] m.dmem :=
    ⟨⟨⟨hsrc, hFd⟩, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩, fun q _ hq ↦
      ⟨(hparts q hq).1, fun i hi ↦ (hpn q hq i hi).1⟩⟩
  -- the bounds
  have b1 := left_le (c := c) (nc := nc) (hs := hs) (wit := wit) (g := g) (E := E) (F := F) (ph := ph)
    (pn := pn) (hp := g' 70) (f := (·.1.length)) fun l ↦ (numberTask_inv l).count
  have b2 := left_le (c := c) (nc := nc) (hs := hs) (wit := wit) (g := g) (E := E) (F := F) (ph := ph)
    (pn := pn) (hp := g' 70) (f := fun p ↦ (p.1.map (·.2)).sum) number_pops
  have b3 := left_le (c := c) (nc := nc) (hs := hs) (wit := wit) (g := g) (E := E) (F := F) (ph := ph)
    (pn := pn) (hp := g' 70) (f := (·.2.1.length)) fun l ↦ Nat.le_of_eq (numberTask_inv l).len
  rw [← hxd] at b1 b2 b3
  have hK : (hmFold nc hs hs.length).2.2 = (hs.flatMap (·.2)).length := by
    rw [hmFold_k (Nat.le_refl _), List.take_length]
  refine ⟨⟨strOk0 hro, by rw [hdr0_blocks, List.nil_append]; exact hperm.nodup_iff.mpr hnd,
      hH.mem_held (Nat.zero_le _) fun _ hX ↦ hX⟩,
    { emp := ⟨fun h ↦ absurd rfl h, fun _ ↦ hro.grp.2.1, fun _ ↦ hro.grp.2.2⟩
      ent := fun _ h ↦ absurd h List.not_mem_nil
      cnt := by
        show 0 + _ < _
        omega
      sum := by
        show 0 + _ < _
        omega
      room := by
        show 0 + _ ≤ (hmFold nc hs hs.length).2.2
        omega
      mod := ⟨[], false, rfl⟩ },
    { g56 := hP.strs.1
      g57 := hP.strs.2.1
      g58 := hP.strs.2.2
      g59 := hP.pops.1
      g60 := hP.pops.2.1
      g61 := hP.pops.2.2
      g62 := hP.tab.1
      g63 := hP.tab.2.1
      g64 := hP.tab.2.2.1
      g65 := hP.tab.2.2.2 },
    ⟨hP.hsLen, hP.hsCap, rfl, hP.prnt⟩, ?_⟩
  rw [hdr0_blocks, List.nil_append]
  exact
    { df := hP.df
      ghosts := hP.ghosts
      rt := by
        obtain ⟨σ', hrt⟩ := hP.rt
        exact ⟨σ', rtNow_mem hrt fun b ↦ hperm.mem_iff⟩
      mem := ⟨hmem, strAt0 hro hsrc⟩ }

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The entry's bytes the loop reads are unchanged** at a cut past the dispatch, `D` off the entry's areas. -/
theorem srcAt_of (he : Entry c) (hro : LoopRo c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    (hd : A.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st)
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) : SrcAt c st.data.dmem where
  wit := fun i hi _ hj ↦ area_sameD he hrs hd hA (he.wit i hi).1 hj (hD _ _ (he.wit i hi).1 _ hj)
  names := fun i hi p hp _ hj ↦
    have ha := ((he.names i hi).2 p hp).2 (by omega)
    area_sameD he hrs hd hA ha hj (hD _ _ ha _ hj)
  pool := fun _ hj ↦ area_sameD he hrs hd hA hro.pool hj (hD _ _ hro.pool _ hj)
  grp := fun _ hj ↦ area_sameD he hrs hd hA hro.grp.1 hj (hD _ _ hro.grp.1 _ hj)

#guard_axioms start_state
#guard_axioms srcAt_of

end

end ProverX64V3Clmul.Execute.ExecOnce
