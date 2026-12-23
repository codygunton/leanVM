module

public import ProverAsm.Contract.Bus.Balance
public import ProverAsm.Contract.Bus.Callees

/-!
# `prove_balance`'s coordinates as `push_terms` takes them

`prove_balance`'s contract reads a side's `Coord`s as the bus model has them (`Model.Bus.Balance.Coord`,
`CoordAt`); `push_terms`' contract as the leaf builder's model has them (`Model.Bus.Leaves.Coord`, `TCoordAt`). The
two have the same constructors and the same layout in memory:

- `toLC`: the one as the other; `coordAt_toLC`: `CoordAt` is `TCoordAt` of it;
- `height_toLC`: every coordinate of a side's block (`sidesOf`) has height at most `1`, so that `push_terms`
  recurses at most once (`PushTermsPre`'s stack: `112` bytes more).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Balance (Coord Block coordOfForm offsetAtom offsetCoord tableBlock frameworkPush frameworkPull
  bytecodeBlock)

@[expose] public section

mutual
/-- A bus model's coordinate as the leaf builder's model's. -/
def toLC : Coord → ProverAsm.Model.Bus.Leaves.Coord
  | .const v => .const v
  | .col i => .col i
  | .scaled i k => .scaled i k
  | .prod i j k => .prod i j k
  | .index => .index
  | .publicCol s => .publicCol s
  | .sum cs => .sum (toLCs cs)

/-- `toLC` on each of `cs`. -/
def toLCs : List Coord → List ProverAsm.Model.Bus.Leaves.Coord
  | [] => []
  | c :: cs => toLC c :: toLCs cs
end

theorem toLCs_length : ∀ cs : List Coord, (toLCs cs).length = cs.length
  | [] => rfl
  | _ :: cs => by rw [toLCs, List.length_cons, List.length_cons, toLCs_length cs]

theorem toLCs_eq_map : ∀ cs : List Coord, toLCs cs = cs.map toLC
  | [] => rfl
  | c :: cs => by rw [toLCs, List.map_cons, toLCs_eq_map cs]

mutual
/-- **`CoordAt` is `TCoordAt` of `toLC`.** -/
theorem coordAt_toLC {d : DataMem} : ∀ {p : BitVec 64} (c : Coord), CoordAt d p c → TCoordAt d p (toLC c)
  | _, .const _, h => h
  | _, .col _, h => h
  | _, .scaled _ _, h => h
  | _, .prod _ _ _, h => h
  | _, .index, h => h
  | _, .publicCol _, h => h
  | _, .sum cs, ⟨h6, q, hv, hnw, hcs⟩ =>
    ⟨h6, q, by rw [toLCs_length]; exact hv, by rw [toLCs_length]; exact hnw, coordsAt_toLC cs hcs⟩

theorem coordsAt_toLC {d : DataMem} : ∀ {p : BitVec 64} (cs : List Coord), CoordsAt d p cs →
    TCoordsAt d p (toLCs cs)
  | _, [], _ => trivial
  | _, c :: cs, ⟨h1, h2⟩ => ⟨coordAt_toLC c h1, coordsAt_toLC cs h2⟩
end

/-- A coordinate that is not a `Sum`. -/
def CAtom : Coord → Prop
  | .sum _ => False
  | _ => True

theorem height_atom : ∀ c : Coord, CAtom c → (toLC c).height = 0
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .publicCol _, _ => by
    simp [toLC, ProverAsm.Model.Bus.Leaves.Coord.height]

theorem heightList_atoms : ∀ cs : List Coord, (∀ c ∈ cs, CAtom c) →
    ProverAsm.Model.Bus.Leaves.Coord.heightList (toLCs cs) = 0
  | [], _ => rfl
  | c :: cs, h => by
    rw [toLCs, ProverAsm.Model.Bus.Leaves.Coord.heightList, height_atom c (h c List.mem_cons_self),
      heightList_atoms cs fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

/-- **An atom or a `Sum` of atoms has height at most `1`.** -/
theorem height_le_one {c : Coord} (h : CAtom c ∨ ∃ cs, c = .sum cs ∧ ∀ c' ∈ cs, CAtom c') : (toLC c).height ≤ 1 := by
  rcases h with h | ⟨cs, rfl, hcs⟩
  · rw [height_atom c h]; omega
  · show ProverAsm.Model.Bus.Leaves.Coord.heightList (toLCs cs) + 1 ≤ 1
    rw [heightList_atoms cs hcs]

theorem atom_offsetAtom (base : Nat) : ∀ c : Coord, CAtom c → CAtom (offsetAtom base c)
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .publicCol _, _ => trivial

/-- A table's coordinate: an atom or a `Sum` of atoms. -/
theorem coordOfForm_shape (f : LeanVM.Protocol.Verifier.Form) :
    CAtom (coordOfForm f) ∨ ∃ cs, coordOfForm f = .sum cs ∧ ∀ c' ∈ cs, CAtom c' := by
  unfold coordOfForm
  dsimp only
  split
  · rename_i t heq
    have ht : t ∈ _ := heq ▸ List.mem_singleton_self t
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
    refine .inl ?_
    split <;> (try split) <;> trivial
  · refine .inr ⟨_, rfl, fun c hc => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hc
    split <;> (try split) <;> trivial

theorem offsetCoord_shape (base : Nat) {c : Coord} (h : CAtom c ∨ ∃ cs, c = .sum cs ∧ ∀ c' ∈ cs, CAtom c') :
    CAtom (offsetCoord base c) ∨ ∃ cs, offsetCoord base c = .sum cs ∧ ∀ c' ∈ cs, CAtom c' := by
  rcases h with h | ⟨cs, rfl, hcs⟩
  · left
    cases c with
    | sum => exact h.elim
    | _ => exact atom_offsetAtom base _ h
  · refine .inr ⟨_, rfl, fun c' hc' => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc'
    exact atom_offsetAtom base c0 (hcs c0 hc0)

/-- **Every coordinate of a side's block has height at most `1`.** -/
theorem height_sides (L : LeanVM.Protocol.Verifier.Layout) {bs : List Block}
    (hbs : bs = (sidesOf L).1 ∨ bs = (sidesOf L).2.1 ∨ bs = (sidesOf L).2.2) :
    ∀ b ∈ bs, ∀ c ∈ b.coords, (toLC c).height ≤ 1 := by
  have htab : ∀ bb c, c ∈ (tableBlock bb).coords → (toLC c).height ≤ 1 := fun bb c hc => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hc
    exact height_le_one (offsetCoord_shape _ (coordOfForm_shape _))
  have hbc : ∀ lb (cnt : Coord), CAtom cnt → ∀ c ∈ (bytecodeBlock lb cnt).coords, (toLC c).height ≤ 1 :=
    fun lb cnt hcnt c hc => by
      refine height_le_one (.inl ?_)
      simp only [bytecodeBlock, ProverAsm.Model.Bus.Balance.Block.full, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | rfl | ⟨_, -, rfl⟩ <;> trivial
  intro b hb c hc
  rcases hbs with rfl | rfl | rfl <;> simp only [sidesOf, List.mem_append, List.mem_map] at hb
  · rcases hb with hb | ⟨bb, -, rfl⟩
    · simp only [frameworkPush, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · refine height_le_one (.inl ?_)
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> trivial
      · refine height_le_one (.inl ?_)
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact hbc _ (.const 1) trivial c hc
    · exact htab bb c hc
  · rcases hb with hb | ⟨bb, -, rfl⟩
    · simp only [frameworkPull, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · refine height_le_one (.inl ?_)
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> trivial
      · refine height_le_one (.inl ?_)
        simp only [ProverAsm.Model.Bus.Balance.Block.full, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact hbc _ (.col _) trivial c hc
    · exact htab bb c hc
  · obtain ⟨bb, -, rfl⟩ := hb
    exact htab bb c hc

end

end ProverAsm.Bus.X64.Balance
