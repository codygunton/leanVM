module

public import ProverAsm.Layout.X64.Build.Shape
public import ProverAsm.Model.Witness.Columns.Bufs
import ProverAsm.Model.Orch.LayoutFacts
import ProverAsm.Heavy

/-!
# `Witness::columns`: what the model says of its inputs

- `build_counts`: a witness that the model's `build` gives has 36 output and 27 input words;
- `PlacedIn L n`: the layout `L` places its 210 columns, and the 64 slots of `q_keccak`, in a stack of `n` words.
  `placedIn_of_layoutOf`: `layout_of`'s layout does, for the committed words.
-/

namespace ProverAsm.Layout.X64.Columns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Witness.Columns ProverAsm.Layout.X64.Build

@[expose] public section

/-! ## The counts of the virtual columns -/

/-- The buffers have 36 output words and 27 input words. -/
def Cnt (b : Bufs) : Prop := b.words.size = 36 ∧ b.inputs.size = 27

theorem Cnt.write {b : Bufs} (h : Cnt b) (w : Win) (j : Nat) (v : K) : Cnt (b.write w j v) := by
  obtain ⟨h1, h2⟩ := Bufs.sizes_write b w j v
  exact ⟨h1.trans h.1, h2.trans h.2⟩

theorem Cnt.fold {n : Nat} {f : (i : Nat) → i < n → Bufs → Bufs} (hf : ∀ i hi b, Cnt b → Cnt (f i hi b)) {b : Bufs}
    (h : Cnt b) : Cnt (Nat.fold n f b) := fold_inv (fun _ => Cnt) n f b h fun i hi a ha => hf i hi a ha

theorem Cnt.run {b : Bufs} (h : Cnt b) (w : Win) (n : Nat) (val : Nat → K) : Cnt (b.writeRun w n val) :=
  Cnt.fold (fun _ _ _ h => h.write _ _ _) h

theorem Cnt.tail {b : Bufs} (h : Cnt b) (n : Nat) : Cnt (zeroTail b n) :=
  Cnt.fold (fun _ _ _ h => h.run _ _ _) h

theorem Cnt.placed {b b' : Bufs} (h : Cnt b) {w : Win} {bl : Array KeccakState} {n : Nat}
    (hp : place b w bl n = some b') : Cnt b' := by
  unfold place at hp
  dsimp only at hp
  split at hp
  · cases hp
    exact Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h => h.write _ _ _) h) h
  · cases hp

theorem Cnt.tables {b : Bufs} (h : Cnt b) (wins : Array Win) (fill : Nat → Nat → Array K) :
    Cnt (fillTables b wins fill) :=
  Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h => h.run _ _ _) h) h

theorem Cnt.small {b : Bufs} (h : Cnt b) (wins : Array Win) (g : Array K) (mem : Memory) :
    Cnt (fillMemorySmall b wins g mem) :=
  Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h => h.write _ _ _) h) h

theorem Cnt.large {b : Bufs} (h : Cnt b) (chunk : Nat) (wins : Array Win) (g : Array K) (mem : Memory) :
    Cnt (fillMemoryLarge chunk b wins g mem) :=
  Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h => Cnt.fold (fun _ _ _ h =>
    Cnt.fold (fun _ _ _ h => h.write _ _ _) h) h) h) h) h

theorem length_mapM {α β : Type} (f : α → Option β) : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [length_mapM f hys]

theorem size_mapM {α β : Type} {f : α → Option β} {a : Array α} {r : Array β} (h : a.mapM f = some r) :
    r.size = a.size := by
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  simpa using length_mapM f hl

/-- A guard that did not fail. -/
theorem of_guard {α : Type} {c : Prop} [Decidable c] {x y : Option α} {w : α} (hx : x = none)
    (h : (if c then x else y) = some w) : y = some w := by
  split at h
  · rw [hx] at h
    cases h
  · exact h

/-- **A built witness has 36 output and 27 input words.** -/
theorem build_counts {chunk : Nat} {fill : Nat → Nat → Array K} {r : Run} {l : StackLayout} {w : StackWitness}
    (h : build chunk fill r l = some w) : w.words.size = 36 ∧ w.inputs.size = 27 := by
  unfold build at h
  obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b1, wins⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  have c1 : Cnt b1 := by
    unfold splitStack at h1
    split at h1
    · cases h1
      exact Cnt.tail ⟨by simp [keccakOutputWords, windowOffsets], by
        simp [keccakInputWords, iwPartLo, keccakFlagCount, valueWords]⟩ _
    · cases h1
  have h := of_guard rfl h
  obtain ⟨b2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  have c2 := (c1.placed h2).tables
  have h := of_guard rfl h
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨is, his, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  dsimp only
  rw [size_mapM hws, size_mapM his]
  refine Cnt.run ?_ _ _ _
  split
  · exact (c2 _ _).small _ _ _
  · exact (c2 _ _).large _ _ _ _

/-! ## The placements -/

/-- **The layout places its columns in `n` words**: 210 placements, each in the stack; `q_keccak`'s, with the 64 slots
of `2 ^ taus[KECCAK]` words in the stack; and the stack below `2 ^ 61` words. -/
structure PlacedIn (L : ProverAsm.Model.Layout.LayoutRs) (n : Nat) : Prop where
  count : L.placements.length = 210
  fits : ∀ c p, L.placements.getD c none = some p → p.index + 2 ^ p.variableCount ≤ n
  slots : ∃ p, L.placements.getD 5 none = some p ∧ ∀ s < 64,
    p.index + s * 2 ^ L.taus.toList.getD opKeccak 0 + 2 ^ L.taus.toList.getD opKeccak 0 ≤ n
  len : n < 2 ^ 61

/-- A placement of `layout_of` is a block of the stack. -/
theorem layoutOf_getD {logBc logMem : Nat} {rows : Vector Nat 6} {c : Nat} {p : Placement}
    (h : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD c none = some p) :
    c ∈ blockColsOf (layoutKappas logBc logMem rows) ∧
      p = ⟨(layoutKappas logBc logMem rows).getD c 0, offOf (layoutKappas logBc logMem rows) c⟩ := by
  obtain ⟨hpl, -⟩ := layoutOf_placements logBc logMem rows
  set ks := layoutKappas logBc logMem rows with hks
  rw [hpl, placementsOf_eq] at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at h
  rcases hk : ks[c]? with _ | kc
  · simp [hk] at h
  simp only [hk, Option.map_some, Option.getD_some, Nat.zero_add] at h
  have hc : c < ks.length := (List.getElem?_eq_some_iff.mp hk).1
  have hkc : ks.getD c 0 = kc := by rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  split at h
  · cases h
  rename_i hs
  unfold placementOf at h
  rcases hsl : keccakSlot c with _ | slot
  · rw [hsl] at h
    simp only at h
    split at h
    · cases h
    rename_i hv
    cases h
    rw [hkc]
    exact ⟨(mem_blockColsOf ks).mpr ⟨hc, hsl, hv⟩, rfl⟩
  · rw [hsl] at hs
    exact absurd rfl hs

/-- **`layout_of` places its columns in the committed words.** -/
theorem placedIn_of_layoutOf {logBc logMem : Nat} {rows : Vector Nat 6}
    (hmu : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu ≤ Whir.maxLogStack) :
    PlacedIn (ProverAsm.Model.Layout.layoutOf logBc logMem rows)
      ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
        2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6)) := by
  obtain ⟨hpl, hm⟩ := layoutOf_placements logBc logMem rows
  have hn : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes =
      (placementsOf (layoutKappas logBc logMem rows)).2.2 := by
    unfold layoutKappas ProverAsm.Model.Layout.layoutOf
    simp only [ProverAsm.Model.Layout.stackedPlacementsRs_eq]
  have hP := placedTotal_le_stackLog (layoutKappas logBc logMem rows)
  have hlen : (layoutKappas logBc logMem rows).length = 210 := ProverAsm.Model.Orch.columnKappas_length _ _ _
  have h30 : Whir.maxLogStack = 30 := rfl
  have hb : placedTotal (layoutKappas logBc logMem rows) ≤
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
        2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6) ∧
      (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.nLanes *
        2 ^ ((ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu - 6) ≤
      2 ^ (ProverAsm.Model.Layout.layoutOf logBc logMem rows).shape.mu := by
    rw [hn, hm]
    rw [placementsOf_eq] at hP ⊢
    simp only at hP ⊢
    have h16 : Whir.minLogStack ≤ max Whir.minLogStack (log2Ceil (placedTotal (layoutKappas logBc logMem rows))) :=
      Nat.le_max_left _ _
    have hmin : Whir.minLogStack = 16 := rfl
    have := committed_bounds (placedTotal (layoutKappas logBc logMem rows)) _ (by omega) hP
    rwa [Nat.shiftLeft_eq] at this
  have htile := (blocks_tile (layoutKappas logBc logMem rows)).1
  refine ⟨by rw [hpl, List.length_map, List.length_zipIdx, placementsOf_length, hlen], fun c p h => ?_, ?_, ?_⟩
  · obtain ⟨hc, rfl⟩ := layoutOf_getD h
    exact (htile c hc).trans hb.1
  · have h5 : 5 ∈ blockColsOf (layoutKappas logBc logMem rows) :=
      (mem_blockColsOf _).mpr ⟨by omega, by decide, by decide⟩
    have hget : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).placements.getD 5 none =
        some ⟨(layoutKappas logBc logMem rows).getD 5 0, offOf (layoutKappas logBc logMem rows) 5⟩ := by
      have hq := placementsOf_getD (layoutKappas logBc logMem rows) 5
      rw [ite_eq_left (by omega)] at hq
      have hp : placementOf (layoutKappas logBc logMem rows) ((layoutKappas logBc logMem rows).getD 5 0) 5 =
          some ⟨(layoutKappas logBc logMem rows).getD 5 0, offOf (layoutKappas logBc logMem rows) 5⟩ := by
        unfold placementOf
        rw [show keccakSlot 5 = none from by decide]
        exact ite_eq_right (by decide)
      rw [hp] at hq
      rw [hpl]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx] at hq ⊢
      rcases he : (placementsOf (layoutKappas logBc logMem rows)).1[5]? with _ | x
      · rw [he] at hq
        cases hq
      · rw [he, Option.getD_some] at hq
        subst hq
        simp [show keccakSlot 5 = none from by decide]
    refine ⟨_, hget, fun s hs => ?_⟩
    have ht := (htile 5 h5).trans hb.1
    have hk : (layoutKappas logBc logMem rows).getD 5 0 =
        (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0 + 6 := rfl
    rw [hk, Nat.pow_add] at ht
    have := Nat.mul_le_mul_right (2 ^ (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0)
      (show s + 1 ≤ 64 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    dsimp only
    omega
  · exact lt_of_le_of_lt (hb.2.trans (Nat.pow_le_pow_right (by omega) (hmu.trans (le_of_eq h30)))) (by decide)

end

#guard_axioms build_counts
#guard_axioms placedIn_of_layoutOf

end ProverAsm.Layout.X64.Columns
