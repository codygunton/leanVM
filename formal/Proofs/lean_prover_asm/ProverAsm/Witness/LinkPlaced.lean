module

public import ProverAsm.Witness.EntryProve
public import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Heavy

/-!
# The linked file's premises on a host

`prove_execution`'s run to 3748 has three premises on the linked file alone: `CommitLink`, `BuildLink`, and that
`CLAIM_ONCE_VTABLE` does not wrap around. Here they hold on each host that puts the image's labels in windows of their
own (`HostFacts`). `Witness/Place/Entry.lean` and `Witness/Place/Stand.lean` have such hosts, with the placed code.
-/

namespace ProverAsm.Witness.EntryProve

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows
open ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (buildVtables)

/-- The objects of the commitment's read-only data and the two vtables of a thread's start, by label. -/
def commitObjs : List (Label × Nat) :=
  commitTables.map (fun t ↦ (t.1, t.2.length)) ++ dispatchVtables (commitVtables ++ transformVtables) ++
    [(Keccak.rcLabel, TranscriptTier.rcSize)] ++ [(startVtableLabel, 32), (handleVtableLabel, 40)]

/-- The build's vtables, the `tls_index` of `IN_TASK` and the round constants, by label. -/
def buildObjs : List (Label × Nat) :=
  buildVtables ++ [(inTaskTlsIndexLabel, 16)] ++ [(Keccak.rcLabel, TranscriptTier.rcSize)]

/-- The build's tables and `g_powers`' constant, by label. -/
def buildTabs : List (Label × Nat) := buildTs.map (fun t ↦ (t.1, t.2.length)) ++ [(gPowersConst, 16)]

theorem commitObjs_in : ∀ l ∈ commitObjs, l.1 ∈ proveLabels ∧ l.2 ≤ 0x4000 := by decide +kernel

theorem commitObjs_nodup : (commitObjs.map (·.1)).Nodup := by decide +kernel

theorem buildObjs_in : ∀ l ∈ buildObjs, l.1 ∈ proveLabels ∧ l.2 ≤ 0x4000 := by decide +kernel

theorem buildObjs_nodup : (buildObjs.map (·.1)).Nodup := by decide +kernel

theorem buildTabs_in : ∀ l ∈ buildTabs, l.1 ∈ proveLabels ∧ l.2 ≤ 0x4000 := by decide +kernel

theorem buildTabs_off : ∀ t ∈ buildTabs, ∀ l ∈ buildObjs, t.1 ≠ l.1 := by decide +kernel

theorem starts_in : ∀ l ∈ [((startVtableLabel, 32) : Label × Nat), (handleVtableLabel, 40)],
    l.1 ∈ proveLabels ∧ l.2 ≤ 0x4000 := by decide +kernel

theorem starts_off : ∀ t ∈ buildVtables ++ [(Keccak.rcLabel, TranscriptTier.rcSize)] ++ buildTabs,
    ∀ l ∈ [((startVtableLabel, 32) : Label × Nat), (handleVtableLabel, 40)], t.1 ≠ l.1 := by decide +kernel

public section

section
variable [Kraken.Labels] {G C : Label → Nat}

/-- Two labels' objects are apart. -/
theorem objs_apart (hF : HostFacts G C) {a b : Label × Nat} (ha : a.1 ∈ proveLabels ∧ a.2 ≤ 0x4000)
    (hb : b.1 ∈ proveLabels ∧ b.2 ≤ 0x4000) (hab : a.1 ≠ b.1) : Apart (addrOf a.1) a.2 (addrOf b.1) b.2 :=
  inside_apart (windows hF) ha.1 hb.1 hab (r := (addrOf a.1, a.2)) (r' := (addrOf b.1, b.2))
    (inside_zero (hF.data _ ha.1) ha.2) (inside_zero (hF.data _ hb.1) hb.2)

/-- Objects of different labels are pairwise apart. -/
theorem objs_pairwise (hF : HostFacts G C) {ls : List (Label × Nat)}
    (h : ∀ l ∈ ls, l.1 ∈ proveLabels ∧ l.2 ≤ 0x4000) (hn : (ls.map (·.1)).Nodup) :
    (ls.map fun l ↦ (addrOf l.1, l.2)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2 :=
  List.pairwise_map.mpr ((List.pairwise_map.mp hn).imp_of_mem fun ha hb hab ↦ objs_apart hF (h _ ha) (h _ hb) hab)

/-- **`CommitLink`** on the host. -/
theorem commit_link (hF : HostFacts G C) : CommitLink := by
  have h := objs_pairwise hF commitObjs_in commitObjs_nodup
  unfold commitObjs at h
  simp only [List.map_append, List.map_map] at h
  exact h

/-- **`BuildLink`** on the host. -/
theorem build_link (hF : HostFacts G C) : BuildLink := by
  have hv : buildVt ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] = buildObjs.map fun l ↦ (addrOf l.1, l.2) := by
    unfold buildObjs
    simp only [List.map_append]
    rfl
  have ht : buildRot = buildTabs.map fun l ↦ (addrOf l.1, l.2) := by
    unfold buildTabs
    simp only [List.map_append, List.map_map]
    rfl
  refine ⟨?_, fun t hm r hr ↦ ?_, fun r hr v hx ↦ ?_⟩
  · rw [hv]
    exact objs_pairwise hF buildObjs_in buildObjs_nodup
  · rw [ht] at hm
    rw [hv] at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact objs_apart hF (buildTabs_in a ha) (buildObjs_in b hb) (buildTabs_off a ha b hb)
  · have e : vtableRegions buildVtables ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ buildRot =
        (buildVtables ++ [(Keccak.rcLabel, TranscriptTier.rcSize)] ++ buildTabs).map fun l ↦ (addrOf l.1, l.2) := by
      rw [ht]
      simp only [List.map_append]
      rfl
    rw [e] at hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have hx' : v ∈ [((startVtableLabel, 32) : Label × Nat), (handleVtableLabel, 40)].map
        fun l ↦ (addrOf l.1, l.2) := hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx'
    refine objs_apart hF ?_ (starts_in b hb) (starts_off a ha b hb)
    rcases List.mem_append.mp ha with ha | ha
    · refine buildObjs_in a ?_
      rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (List.mem_append_left _ ha)
      · exact List.mem_append_right _ ha
    · exact buildTabs_in a ha

/-- `CLAIM_ONCE_VTABLE` does not wrap around on the host. -/
theorem claim_wrap (hF : HostFacts G C) : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8) := by
  have hl : claimOnceVtableLabel ∈ proveLabels := by decide +kernel
  have hd := hF.data _ hl
  have hi : proveLabels.idxOf claimOnceVtableLabel < proveLabels.length := List.idxOf_lt_length_of_mem hl
  have hn := hF.few
  generalize hx : proveLabels.idxOf claimOnceVtableLabel = x at hi
  have h40 : vtableCallMut + 8 = 40 := rfl
  unfold NoWrap
  rw [hd, h40]
  unfold idxAddr
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end

end

#guard_axioms commit_link
#guard_axioms build_link
#guard_axioms claim_wrap

end ProverAsm.Witness.EntryProve
