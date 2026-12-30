module

public import ProverAsm.Runtime.SegPath
public import Bridge.ProverAsm.Statement.Runtime.Pool
import ProverAsm.Heavy

/-!
# The positions of a claim that calls a sink on each of its blocks

`transform`'s claim runs its own code, calls the sink on a block, runs its own code again, and so on. `CodeSteps` counts
the segments of the whole claim. `SinkCodeStepsOnce` counts those of one call. `SinkPos` is the link: the segment `k` of
the claim's own code before block `i` (after the last block for `i = c.stop`), or the segment `b` of the call for block
`i`.

- `sinkPoss`: the claim's positions in order. There are `np c i` own segments before block `i`, `ne c` own segments at
  the end, and `len c i` segments in the call.
- `nextPos`, `sinkPoss_next`: the position after each one. `sinkPoss_zero`: the first one. `sinkPoss_mem`: their bounds.
- `posSegs`, `posSegs_flat`: the model's steps of the segments. The own segments have none, so the claim's steps are
  those of its blocks.
-/

namespace ProverAsm.Contract.Commit

open ProverAsm.Runtime

@[expose] public section

/-- Where a claim is: in its own code before block `i`, or in the sink's call for block `i`. -/
inductive SinkPos where
  | own (i k : Nat)
  | call (i b : Nat)

section
variable (np : Claim → Nat → Nat) (ne : Claim → Nat) (len : Claim → Nat → Nat) (c : Claim)

/-- **The next position**: none after the claim's last own segment. -/
def nextPos : SinkPos → Option SinkPos
  | .own i k =>
    if i < c.stop then (if k + 1 < np c i then some (.own i (k + 1)) else some (.call i 0))
    else if k + 1 < ne c then some (.own i (k + 1)) else none
  | .call i b => if b + 1 < len c i then some (.call i (b + 1)) else some (.own (i + 1) 0)

/-- The positions for block `i`. -/
def blockPoss (i : Nat) : List SinkPos :=
  (List.range' 0 (np c i)).map (.own i) ++ (List.range' 0 (len c i)).map (.call i)

/-- **The positions of the claim**, one for each segment. -/
def sinkPoss : List SinkPos :=
  (List.range' c.start (c.stop - c.start)).flatMap (blockPoss np len c) ++ (List.range' 0 (ne c)).map (.own c.stop)

end

section
variable {np : Claim → Nat → Nat} {ne : Claim → Nat} {len : Claim → Nat → Nat} {c : Claim}

/-- The positions for one block lead from its first own segment to the next block's. -/
theorem blockPoss_path (hn : ∀ i, 0 < np c i) (hl : ∀ i, 0 < len c i) {i : Nat} (hi : i < c.stop) :
    (blockPoss np len c i).head? = some (.own i 0) ∧
      Path (nextPos np ne len c) (blockPoss np len c i) (some (.own (i + 1) 0)) := by
  have hO : ((List.range' 0 (np c i)).map (SinkPos.own i)).head? = some (.own i 0) := range_head _ (hn i)
  have hC : ((List.range' 0 (len c i)).map (SinkPos.call i)).head? = some (.call i 0) := range_head _ (hl i)
  unfold blockPoss
  refine ⟨?_, Path.append (Path.range _ _ _ fun k _ hk ↦ ?_) (Path.range _ _ _ fun b _ hb ↦ ?_)⟩
  · rw [List.head?_append, hO]
    rfl
  · rw [hC]
    show (if i < c.stop then (if k + 1 < np c i then some (SinkPos.own i (k + 1)) else some (.call i 0))
      else if k + 1 < ne c then some (.own i (k + 1)) else none) = _
    rw [ite_eq_left hi]
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · show (if b + 1 < len c i then some (SinkPos.call i (b + 1)) else some (.own (i + 1) 0)) = _
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The positions follow `nextPos`, and the claim starts at its own code before its first block. -/
theorem sinkPoss_path (hc : c.start < c.stop) (hn : ∀ i, 0 < np c i) (he : 0 < ne c) (hl : ∀ i, 0 < len c i) :
    Path (nextPos np ne len c) (sinkPoss np ne len c) none ∧ (sinkPoss np ne len c).head? = some (.own c.start 0) := by
  have hT : ((List.range' 0 (ne c)).map (SinkPos.own c.stop)).head? = some (.own c.stop 0) := range_head _ he
  obtain ⟨h1, h2⟩ := Path.blocks (nx := nextPos np ne len c) (blockPoss np len c) (fun i ↦ .own i 0)
    (c.stop - c.start) c.start fun i _ hi ↦ blockPoss_path hn hl (by omega)
  have e : c.start + (c.stop - c.start) = c.stop := by omega
  rw [e] at h1 h2
  unfold sinkPoss
  refine ⟨Path.append (by rw [hT]; exact h1) (Path.range _ _ _ fun k _ hk ↦ ?_), ?_⟩
  · show (if c.stop < c.stop then (if k + 1 < np c c.stop then some (SinkPos.own c.stop (k + 1)) else
      some (.call c.stop 0)) else if k + 1 < ne c then some (.own c.stop (k + 1)) else none) = _
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · rw [List.head?_append, hT]
    exact h2

/-- **The position at the next index is `nextPos`.** -/
theorem sinkPoss_next (hc : c.start < c.stop) (hn : ∀ i, 0 < np c i) (he : 0 < ne c) (hl : ∀ i, 0 < len c i)
    {e : Nat} {p : SinkPos} (hp : (sinkPoss np ne len c)[e]? = some p) :
    (sinkPoss np ne len c)[e + 1]? = nextPos np ne len c p := by
  rw [(sinkPoss_path hc hn he hl).1.get hp, Option.or_none]

/-- **The first position.** -/
theorem sinkPoss_zero (hc : c.start < c.stop) (hn : ∀ i, 0 < np c i) (he : 0 < ne c) (hl : ∀ i, 0 < len c i) :
    (sinkPoss np ne len c)[0]? = some (.own c.start 0) := by
  rw [← List.head?_eq_getElem?]
  exact (sinkPoss_path hc hn he hl).2

/-- What a position of the claim satisfies. -/
def PosIn (np : Claim → Nat → Nat) (ne : Claim → Nat) (len : Claim → Nat → Nat) (c : Claim) : SinkPos → Prop
  | .own i k => c.start ≤ i ∧ (i < c.stop ∧ k < np c i ∨ i = c.stop ∧ k < ne c)
  | .call i b => c.start ≤ i ∧ i < c.stop ∧ b < len c i

/-- **The bounds of a position.** -/
theorem sinkPoss_mem (hc : c.start ≤ c.stop) {e : Nat} {p : SinkPos} (hp : (sinkPoss np ne len c)[e]? = some p) :
    PosIn np ne len c p := by
  rcases List.mem_append.mp (List.mem_of_getElem? hp) with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range'_1.mp hi
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have hk := List.mem_range'_1.mp hk
      exact ⟨hi.1, .inl ⟨by omega, by omega⟩⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      have hb := List.mem_range'_1.mp hb
      exact ⟨hi.1, by omega, by omega⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hk := List.mem_range'_1.mp hk
    exact ⟨hc, .inr ⟨rfl, by omega⟩⟩

end

/-! ## The model's steps -/

section
variable {β : Type} (segs : Claim → Nat → List (List β)) (np : Claim → Nat → Nat) (ne : Claim → Nat) (c : Claim)

/-- The model's steps of the segment at a position: none in the claim's own code. -/
def posSteps : SinkPos → List β
  | .own _ _ => []
  | .call i b => (segs c i).getD b []

/-- **The segments of the claim.** -/
def posSegs : List (List β) := (sinkPoss np ne (fun c i ↦ (segs c i).length) c).map (posSteps segs c)

theorem posSegs_length : (posSegs segs np ne c).length = (sinkPoss np ne (fun c i ↦ (segs c i).length) c).length :=
  List.length_map _

/-- **The steps at an index are those of its position.** -/
theorem posSegs_getD (e : Nat) : (posSegs segs np ne c).getD e [] =
    match (sinkPoss np ne (fun c i ↦ (segs c i).length) c)[e]? with
    | some p => posSteps segs c p
    | none => [] := by
  unfold posSegs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (sinkPoss np ne (fun c i ↦ (segs c i).length) c)[e]? <;> rfl

/-- The own segments have no step. -/
theorem own_flat (i : Nat) (l : List Nat) : ((l.map (SinkPos.own i)).map (posSteps segs c)).flatten = [] := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ih]
    rfl

/-- A list from its elements. -/
theorem range_getD {γ : Type} (L : List (List γ)) : (List.range' 0 L.length).map (fun b ↦ L.getD b []) = L := by
  refine List.ext_getElem (by rw [List.length_map, List.length_range']) fun b h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD, Nat.zero_add, Nat.one_mul,
    List.getElem?_eq_getElem h2]
  rfl

/-- **The segments one after the other are the steps of the claim's blocks.** -/
theorem posSegs_flat : (posSegs segs np ne c).flatten =
    (List.range' c.start (c.stop - c.start)).flatMap fun i ↦ (segs c i).flatten := by
  have key : ∀ l : List Nat, ((l.flatMap (blockPoss np (fun c i ↦ (segs c i).length) c)).map
      (posSteps segs c)).flatten = l.flatMap fun i ↦ (segs c i).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : ((List.range' 0 (segs c i).length).map (SinkPos.call i)).map (posSteps segs c) = segs c i := by
        rw [List.map_map]
        exact range_getD (segs c i)
      have hb : blockPoss np (fun c i ↦ (segs c i).length) c i = (List.range' 0 (np c i)).map (SinkPos.own i) ++
          (List.range' 0 (segs c i).length).map (SinkPos.call i) := rfl
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.flatten_append, ih, hb, List.map_append,
        List.flatten_append, own_flat, h, List.nil_append]
  unfold posSegs sinkPoss
  rw [List.map_append, List.flatten_append, own_flat, List.append_nil, key]

end

end

#guard_axioms sinkPoss_next
#guard_axioms sinkPoss_zero
#guard_axioms sinkPoss_mem
#guard_axioms posSegs_length
#guard_axioms posSegs_getD
#guard_axioms posSegs_flat

end ProverAsm.Contract.Commit
