module

public import ProverAsm.Witness.EntryImg.HostLayout

/-!
# The joint witness: the host's labels, checked by the kernel

`jlay_labels`: the labels of the host's program are pairwise distinct, `structuralOk_of_linear`'s last condition,
checked by residue (`allDistinct_of_buckets`). So no label names two of the premises' tables or statics.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

/-- A list with no repeated element passes `allDistinct`. -/
private theorem allDistinct_of_nodup : ∀ {xs : List Nat}, xs.Nodup → allDistinct xs = true
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
      decide_eq_false_iff_not]
    exact ⟨h.1, allDistinct_of_nodup h.2⟩

/-- **Distinct by buckets**: a list whose elements of each residue modulo `k` are distinct is
distinct; two equal elements share a residue. The kernel then compares only within a bucket. -/
private theorem allDistinct_of_buckets {k : Nat} (hk : 0 < k) {l : List Nat}
    (h : (List.range k).all (fun i ↦ allDistinct (l.filter fun x ↦ x % k == i)) = true) :
    allDistinct l = true := by
  apply allDistinct_of_nodup
  refine List.pairwise_iff_forall_sublist.mpr fun {x y} hxy hne ↦ ?_
  subst hne
  have hb := List.all_eq_true.mp h (x % k) (List.mem_range.mpr (Nat.mod_lt _ hk))
  have hs := hxy.filter (fun y ↦ y % k == x % k)
  simp only [List.filter_cons, beq_self_eq_true, ite_true, List.filter_nil] at hs
  exact List.pairwise_iff_forall_sublist.mp (allDistinct_sound hb) hs rfl

theorem jlay_labels (neg : Bool) : allDistinct ((progLabels ((jlay neg).flatProg jspec)).map labelKey) = true :=
  allDistinct_of_buckets (k := 23) (by decide) (by cases neg <;> decide +kernel)

end ProverAsm.Witness.EntryImg

end
