module

public import ProverAsm.Witness.SeqHost
import ProverAsm.Heavy

/-!
# All functions together: a check on small numbers

The number of a label comes from its text, and that costs the kernel much more than the comparison. So the owners'
numbers are not used in one check of all functions. A first step gives the rests of the owners' numbers modulo `M` as
literals, for each module alone. The check that all are different, and that no data label has one of them, is then on
small numbers.

- `owners_ok`: different rests mean different owners, and a label with another rest has another owner.
- `owners_lib`: the same, with the owners of one more program's labels.
- `all_of_chunks`: what holds for each chunk of a list holds for the list.
-/

namespace ProverAsm.Witness.PlaceOwners

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Witness.SeqHost

@[expose] public section

/-- The rests of the owners' numbers. -/
def rests (M : Nat) (fs : List Fn) : List Nat := (fs.flatMap (·.own)).map fun o ↦ Nat.mod o M

theorem rests_append (M : Nat) (fs gs : List Fn) : rests M (fs ++ gs) = rests M fs ++ rests M gs := by
  unfold rests
  rw [List.flatMap_append, List.map_append]

theorem owners_ok {M : Nat} {fs : List Fn} {rs ks : List Nat} (hr : rests M fs = rs)
    (hs : Bits.scanOwn M ks rs 0 = true) :
    (fs.flatMap (·.own)).Nodup ∧ ∀ l : Label, Nat.mod (ownOf l) M ∈ ks → ownOf l ∉ fs.flatMap (·.own) := by
  have h := Bits.scanOwn_sound hs
  rw [← hr] at h
  exact ⟨List.Pairwise.of_map (fun o ↦ Nat.mod o M) (fun _ _ hk he => hk (congrArg (fun o ↦ Nat.mod o M) he)) h.1,
    fun l hl hm => (h.2.2 _ hl).1 (List.mem_map.mpr ⟨_, hm, rfl⟩)⟩

/-- `owners_ok` with the rests `ls` of other owners in front: the functions own none of them, and none is in `ks`. -/
theorem owners_lib {M : Nat} {fs : List Fn} {ls rs ks : List Nat} (hr : rests M fs = rs)
    (hs : Bits.scanOwn M ks (ls ++ rs) 0 = true) :
    (fs.flatMap (·.own)).Nodup ∧ (∀ l : Label, Nat.mod (ownOf l) M ∈ ks → ownOf l ∉ fs.flatMap (·.own)) ∧
      (∀ l : Label, Nat.mod (ownOf l) M ∈ ls → ownOf l ∉ fs.flatMap (·.own)) ∧ ∀ r ∈ ks, r ∉ ls := by
  subst hr
  have h := Bits.scanOwn_sound hs
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp h.1
  exact ⟨List.Pairwise.of_map (fun o ↦ Nat.mod o M) (fun _ _ hk he => hk (congrArg (fun o ↦ Nat.mod o M) he)) h2,
    fun l hl hm => (h.2.2 _ hl).1 (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)),
    fun l hl hm => h3 _ hl _ (List.mem_map.mpr ⟨_, hm, rfl⟩) rfl,
    fun r hk hm => (h.2.2 r hk).1 (List.mem_append_left _ hm)⟩

/-- Labels with different rests are different. -/
theorem labels_nodup {M : Nat} {ls : List Label}
    (h : Bits.scanOwn M [] (ls.map fun l ↦ Nat.mod (labelKey l) M) 0 = true) : ls.Nodup :=
  List.Pairwise.of_map (fun l ↦ Nat.mod (labelKey l) M)
    (fun _ _ hk he => hk (congrArg (fun l ↦ Nat.mod (labelKey l) M) he)) (Bits.scanOwn_sound h).1

theorem all_of_chunks {α : Type} {L : List α} {n K : Nat} {p : α → Prop} (hn : 0 < n) (hl : L.length ≤ n * K)
    (h : ∀ i, i < K → ∀ x ∈ (L.drop (n * i)).take n, p x) : ∀ x ∈ L, p x := by
  intro x hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  refine h (j / n) (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hlt hl)) x (List.mem_iff_getElem?.mpr ⟨j % n, ?_⟩)
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ hn), List.getElem?_drop, Nat.div_add_mod, hj]

end

#guard_axioms owners_ok
#guard_axioms owners_lib
#guard_axioms labels_nodup
#guard_axioms all_of_chunks

end ProverAsm.Witness.PlaceOwners
