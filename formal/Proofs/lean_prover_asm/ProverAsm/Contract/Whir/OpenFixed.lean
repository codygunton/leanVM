module

public import ProverAsm.Contract.Whir.PcsEntry
import ProverAsm.Contract.Prove.ImageProjectDef
import ProverAsm.Contract.Prove.LateImage
import ProverAsm.Heavy

/-!
# The opening's constants are in the linked file's list

`open_fixed`: each region of `openReadOnly` is one that the program only reads (`proveImageAll.fixed`), and it has a byte.
-/

public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.EntryImage

private theorem open_tables : ∀ t ∈ (openTables ++ calleeTables) ++ openJobTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by heavy_decide

private theorem open_jumps : ∀ j ∈ openJumps, j ∈ proveImageAll.jumps ∧ 0 < j.2.length := by heavy_decide

private theorem open_tls : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ∈ proveImageAll.tls := by heavy_decide

private theorem open_once : (claimOnceVtableLabel, vtableCallMut, claimOnceClosureLabel) ∈ proveImageAll.slots := by heavy_decide

private theorem open_errno : "__errno_location" ∈ proveImageAll.got := by heavy_decide

private theorem open_vtables : ∀ v ∈ (openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ++ TranscriptTier.grindVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads := by heavy_decide

private theorem open_grind : (TranscriptTier.grindVtableLabel, 48) ∈ proveImageAll.reads := by heavy_decide

/-- What the opening only reads is among what the program only reads. -/
theorem open_fixed [Host] : ∀ r ∈ openReadOnly, r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  have tab : ∀ ts : List (Label × List UInt8), (∀ t ∈ ts, t ∈ (openTables ++ calleeTables) ++ openJobTables) → ∀ r ∈ tableRegions ts, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun ts hs r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨table_fixed (open_tables t (hs t ht)).1, (open_tables t (hs t ht)).2⟩
  have vts : ∀ vs : List (Label × Label), (∀ v ∈ vs, v ∈ (openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ++ TranscriptTier.grindVtables) →
      ∀ r ∈ vtableRegions (dispatchVtables vs), r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun vs hs r hr ↦ by
    obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact ⟨read_fixed (open_vtables v (hs v hv)), Nat.succ_pos _⟩
  have grind : ∀ r ∈ grindVtableRegions, r ∈ proveImageAll.fixed ∧ 0 < r.2 := vts _ fun v hv ↦ List.mem_append_right _ hv
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact grind r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact tab _ (fun t ht ↦ List.mem_append_left _ ht) r hr
  unfold openRo at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨read_fixed (l := (TranscriptTier.grindVtableLabel, 48)) open_grind, show 0 < 48 by decide⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact vts _ (fun v hv ↦ List.mem_append_left _ hv) r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact tab _ (fun t ht ↦ List.mem_append_right _ ht) r hr
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact ⟨jump_fixed (open_jumps j hj).1, Nat.mul_pos (by decide) (open_jumps j hj).2⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
      exact ⟨tls_fixed (open_tls l hl), show 0 < 16 by decide⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · have h := slot_fixed (I := proveImageAll) open_once
      exact ⟨h, Nat.succ_pos 7⟩
    · obtain rfl := List.mem_singleton.mp hr
      have h := got_fixed (I := proveImageAll) (l := "__errno_location") open_errno
      exact ⟨h, Nat.succ_pos 7⟩

end ProverAsm.Contract.Whir

end

#guard_axioms ProverAsm.Contract.Whir.open_fixed
