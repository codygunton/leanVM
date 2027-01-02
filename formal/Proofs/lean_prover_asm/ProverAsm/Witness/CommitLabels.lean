module

public import ProverAsm.Witness.CommitMerkle
public import ProverAsm.Witness.LabelHost
import ProverAsm.Heavy

/-!
# A host with the labels of the commitment's witness

`transform_pre` (`Commit.lean`) and `transform_pre_merkle` (`CommitMerkle.lean`) take a host whose labels are `Commit.labels`. `commitHost` is one (`commitHost_labels`), so these premises can hold.
`transform_pre_host` is the first of them there, with no premise left.
-/

namespace ProverAsm.Witness.Commit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

/-- The labels that have an address in `labels`. -/
@[expose] def labelled : List Label := gotLabels ++ (vtC.map (·.1) ++ (runtimeSyms ++ commitLabelTab.map (·.1)))

/-- **The host with the labels of the commitment's witness.** -/
@[expose, instance_reducible] def commitHost : Host := LabelHost.labelHost labels labelled

theorem commitHost_labels : @instLabelsOfHost commitHost = labels := by
  refine LabelHost.labelHost_labels fun l ↦ ?_
  have ht : (commitLabelTab.lookup l).isSome ↔ l ∈ commitLabelTab.map (·.1) := by
    induction commitLabelTab with
    | nil => simp
    | cons p T ih =>
      obtain ⟨a, b⟩ := p
      rw [List.lookup_cons, List.map_cons, List.mem_cons, ← ih]
      cases h : l == a <;> simp_all
  unfold labelled
  simp only [List.mem_append, ← ht]
  show Option.isSome (if _ then _ else if _ then _ else if _ then _ else _) ↔ _
  split
  · simp [*]
  · split
    · simp [*]
    · split <;> simp [*]

/-- **`transform`'s preconditions hold at a host**: no premise on it is left. -/
theorem transform_pre_host : @TransformPre commitHost ⟨0, []⟩ rt 0 0 σ 1 0x4000 0x5000 0x6000 scr aTr sinkJob jobBytes jobHeap sTr :=
  transform_pre (H := commitHost) commitHost_labels

end

#guard_axioms transform_pre_host

end ProverAsm.Witness.Commit
