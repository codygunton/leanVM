module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSites
public import ProverAsm.Witness.Commit
public import ProverAsm.Witness.LabelHost
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The dispatch kit's premises are satisfiable

`kitD1` and `kitI1` (`DispKitSites`) are the kit's hypotheses on the code; `proveVt_sat` is a memory
with the job's vtable (`ProveVt`); the run's blocks may be none (`∀ b ∈ [], 0 < b.2`). Apart from
`DispKitSites`: `ProverAsm.Witness.Commit` declares a global `Kraken.Labels` instance, which sites
importing `DispKitSites` must not see.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 ProverAsm.Runtime

public section

/-! ## The vtable's premise -/

/-- The labels of `ls` at `0`, and no other label. -/
@[expose, instance_reducible] def zLabels (ls : List Label) : Kraken.Labels where
  label? l := if l ∈ ls then some 0 else none

/-- The vtable at `0`: `48` zero bytes, the `call` slot (`40`) the trampoline's address `0`. -/
def vtMem : DataMem := ProverAsm.Witness.Commit.storeAll {} [(0#64, 48, List.replicate 48 0)]

/-- **`ProveVt` is satisfiable**: on a host with both labels at `0`, `vtMem` holds the vtable. With `l` any label, this is each of
`ProvePre`'s (`vt`, `vtS`, `vtV`). -/
theorem proveVt_sat (l tramp : Label) : ∃ h : Host, @ProveVt h (fun _ ↦ True) vtMem l tramp := by
  let h : Host := ProverAsm.Witness.LabelHost.labelHost (zLabels [l, tramp]) [l, tramp]
  have q (x : Label) : (zLabels [l, tramp]).label? x = if x ∈ [l, tramp] then some 0 else none := rfl
  have e : @instLabelsOfHost h = zLabels [l, tramp] := ProverAsm.Witness.LabelHost.labelHost_labels fun x ↦ by
    rw [q x]
    by_cases hx : x ∈ [l, tramp]
    · rw [ite_eq_left hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · rw [ite_eq_right hx]; exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ absurd h hx⟩
  have z : ∀ x ∈ [l, tramp], Kraken.label! x = 0 := fun x hx ↦ by
    rw [e]
    have q1 := q x
    rw [ite_eq_left hx] at q1
    unfold Kraken.label!
    rw [q1]
  have ha : addrOf l = 0#64 := congrArg Int64.toBitVec (z l (by simp))
  have ht : Kraken.label! tramp = 0 := z tramp (by simp)
  refine ⟨h, ?_⟩
  unfold ProveVt
  rw [ha, ht]
  have hh := ProverAsm.Witness.Commit.holdsAt_storeAll [(0#64, 48, List.replicate 48 0)] {}
    (by decide) (by decide) _ List.mem_cons_self
  have hw : WordAt vtMem (0#64 + BitVec.ofNat 64 40) 8 0 :=
    ⟨ProverAsm.Witness.Commit.mapped_at hh 40 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hh 40 8 (by decide)).trans (by decide)⟩
  exact ⟨⟨hw, ProverAsm.Witness.Commit.noWrap_of (by decide)⟩,
    ProverAsm.Witness.Commit.noWrap_of (by decide), fun _ _ ↦ trivial⟩

#guard_axioms proveVt_sat

end

end ProverX64V3Clmul.KeccakGkr.Prove
