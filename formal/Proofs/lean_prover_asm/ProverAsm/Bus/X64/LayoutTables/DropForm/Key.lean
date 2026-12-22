module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Call

/-!
# `drop_glue::<Form>`: the entry a step hands out, in the entry's memory

The tree is as `NodeAt` has it in the entry's memory. After `k` entries the front's live shape holds
there too, and its live nodes are among the tree's (`front_k`). Entry `k`'s handle is at a live
node of at least 544 bytes, not at `0`, which holds entry `k`'s key at its index (`kv_facts`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutOf.DyingNext (FrontAt count kvAt restBlocks nodeBlocks frontAt_zero
  restBlocks_zero frontAt_succ rest_perm PwApart)

/-- **The front after `k` entries** in memory where the tree is whole: its live shape, its live
nodes among the tree's. -/
theorem front_k {d : DataMem} {n : Node} {h : Nat} (hN : NodeAt d h none n) :
    ∀ k, k ≤ count n → FrontAt d h none n k ∧ (restBlocks n k).Subperm (nodeBlocks n)
  | 0, _ => ⟨(frontAt_zero n h none).mpr (shapeAt_of_nodeAt n h none hN), by
      rw [restBlocks_zero]⟩
  | k + 1, hk => by
    obtain ⟨hF, hs⟩ := front_k hN k (by omega)
    refine ⟨frontAt_succ n h k none hF (by omega), ?_⟩
    exact ((List.sublist_append_right _ _).subperm.trans (rest_perm n h k none hF (by omega)).symm.subperm).trans hs

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Entry `k`'s handle and key**, the tree whole in the entry's memory. -/
theorem kv_facts {n : Node} {h : Nat} (C : Ctx rt S σ0 (formBlocks (some n)) m0)
    (hN : NodeAt m0.dmem h none n) {k : Nat} (hk : k < count n) :
    ∃ x sz, (keyList n)[k]? = some x ∧ ((kvAt n h k).1, sz) ∈ restBlocks n (k + 1) ∧ 544 ≤ sz ∧
      (kvAt n h k).1 ≠ 0 ∧ (kvAt n h k).2.2 < 11 ∧
      UsizesAt m0.dmem (off (kvAt n h k).1 (8 + 24 * (kvAt n h k).2.2)) x.1 x.2.1 := by
  obtain ⟨hF, hs⟩ := front_k hN k hk.le
  have hbs : (nodeBlocks n).Subperm (formBlocks (some n)) :=
    (List.sublist_append_left _ _).subperm.trans (blocks_perm n).symm.subperm
  have hpw : PwApart (restBlocks n k) := LayoutOf.DyingNext.PwApart.subperm (hs.trans hbs) C.pw
  obtain ⟨sz, hin, hsz⟩ := kv_live hF hk hpw
  obtain ⟨h11, x, hx, hu⟩ := kv_key n h k none hN hk
  have hsub : (restBlocks n (k + 1)).Subperm (formBlocks (some n)) :=
    ((front_k hN (k + 1) hk).2).trans hbs
  refine ⟨x, sz, hx, hin, hsz, (C.blk _ (hsub.subset hin)).2.2.2.1, h11, hu⟩

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
