module

public import ProverAsm.Commit.X64.Complete.Spec

/-!
# `complete`'s run cut at its `lock xadd`

A sink call's segments end at `complete`'s `lock xadd` (`Complete.cX`, the arrival's atomic access). `to_xaddN`: from
any of `complete`'s cuts but the `lock xadd`, `complete`'s loop (`Complete.complete_step`, each step lowering its
measure) reaches the `lock xadd`, the return or a stop. From a group's cut the `lock xadd` it reaches is that group's
(`keep_trans`), and from the whole level's climb it reaches none.

It holds under any step relation that takes the steps within `complete`'s accesses, with any set of the nodes' bytes
that holds the climb's. The `lock xadd` itself (`cX_xadd`) is the segment's atomic step, outside them.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Keccak ProverAsm.Keccak.X64
open ProverAsm.Commit.X64.Complete
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

@[expose] public section

/-- The ghosts `Keep` keeps, kept twice. -/
theorem keep_trans {g g' g'' : Nat → BitVec 64} (h : Keep g g') (h' : Keep g' g'') : Keep g g'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

section
variable [Host] {k : Nat} {c : Call}

/-- **To the `lock xadd`**: from a cut `j` of `complete` other than its `lock xadd` (`node 5`), the machine
reaches the return, from the whole level's cuts (`6 ≤ j`) only, a stop, or the `lock xadd`, then from a group's
cut (`j ≤ 4`) with that group's ghosts; under any step relation that takes the steps within `complete`'s
accesses and in which `hash_many_from_state_uninit` meets its contract. The nodes' bytes are any set `Nd` that holds
the nodes of the one climb: the group's (`hN1`) or the whole level's (`hN7`). -/
theorem to_xaddN {Nd : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : LiftN c Nd tr) (hk : Placed code k) (hp : PreC c) (hHM : HashManyN c Nd tr) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st)
    (hN1 : ∀ g' d, c.P10 g' d → Keep g g' → j ≤ 4 →
      ∀ q, c.groupNd (g' 21).toNat (g' 22).toNat (g' 20).toNat
        (ProverAsm.Model.Merkle.Builder.climbHeight 4 (g' 20).toNat) q → Nd q)
    (hN7 : ∀ g' d, c.P5 g' d → Keep g g' → 6 ≤ j →
      ∀ q, c.groupNd (g' 21).toNat 0 (g' 20).toNat (Nat.log2 (g' 20).toNat) q → Nd q) :
    Eventually tr (fun s => (6 ≤ j ∧ c.Done s) ∨ AtStop s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ j ≤ 4 ∧ Keep g g') st := by
  refine Cfg.spec2R node (fun _ => c.Hx)
    (fun i g' d => (if i = 5 then False else fact c i g' d) ∧ (i ≤ 5 → j ≤ 4) ∧ Keep g g' ∧ (j ≤ 4 → i ≤ 4))
    (μ c) (fun i gi sti hA => ?_) (j := j)
    { hA with p := ⟨by rw [ite_eq_right hj]; exact hA.p, fun h => by omega, ⟨rfl, rfl, rfl, rfl⟩, id⟩ }
  obtain ⟨hf, hj5, hKi, hj4⟩ := hA.p
  by_cases h5 : i = 5
  · subst h5; simp at hf
  rw [ite_eq_right h5] at hf
  have h6j : 6 ≤ i → 6 ≤ j := fun hi => by
    rcases Nat.lt_or_ge j 5 with hj' | hj'
    · have := hj4 (by omega); omega
    · omega
  refine (complete_stepN hlift hk hp hHM i h5 gi sti { hA with p := hf }
    (fun h e => hN1 gi sti.data h hKi (hj5 (by omega))) fun h e => hN7 gi sti.data h hKi (h6j (by omega))).monoR
    fun s h => ?_
  rcases h with (⟨hi5, h⟩ | h) | ⟨j', g', h, hlt, hK4, h6⟩
  · exact .inl (.inl ⟨h6j (by omega), h⟩)
  · exact .inl (.inr (.inl h))
  · have hK' : Keep gi g' := by
      rcases Nat.lt_or_ge i 5 with h' | h'
      · exact (hK4 (by omega)).2
      · exact (h6 (by omega)).2
    have hi4 : j' ≤ 5 → i ≤ 4 := fun hj' => by
      rcases Nat.lt_or_ge i 6 with h' | h'
      · omega
      · have := (h6 h').1; omega
    by_cases h5' : j' = 5
    · subst h5'
      exact .inl (.inr (.inr ⟨g', h, hj5 (by have := hi4 le_rfl; omega), keep_trans hKi hK'⟩))
    · refine .inr ⟨j', g', { h with p := ⟨by rw [ite_eq_right h5']; exact h.p,
        fun hj' => hj5 (by have := hi4 hj'; omega), keep_trans hKi hK', fun hj' => ?_⟩ }, hlt⟩
      have := (hK4 (hj4 hj')).1
      omega

end

end

end ProverAsm.Commit.X64.Keep
