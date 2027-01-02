import ProverX64V3Clmul.Shim.ProveJoin.Example.CallZone
import ProverAsm.Witness.CallInput
import ProverAsm.Model.Execute.GInj
import ProverAsm.Heavy

/-!
# C11.01 · A concrete input with each kind of record (x86-64)

`AdmitInput` speaks of values: of records that spell an input, and of a memory that holds them. `vInput` has an instruction, three hints, among them one with a list of sizes and one that names a stream, and a stream with one entry. So no area is empty.

- **`admit_first`**: the premises of the first part of `AdmitInput` hold together.
- **`admit_second`**: those of the second part, in the memory that a caller writes into any memory `d` (`callM`). The states with two threads are of this form (`ProverEnd/EntryTwo`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Example

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement ProverAsm.Model
open ProverAsm.Witness.EntryLoaded (wProg wInput wAreas)
open Deployment.C11.Target (RawAt)

/-- **The input**: the program of one instruction, a frame of four cells, three hints at the instruction, and one stream with one entry of one word. -/
def vInput : Input where
  prog := wProg
  adv := ⟨4, [(0, [.alloc 2 4, .allocArm 3 0 [5, 6], .witnessStack "a" 0 1])], [("a", [[1]])]⟩
  input := ⟨fun _ ↦ 1⟩
  rho := 2

/-- Its records. -/
def vAreas : Areas where
  instructions := [zeros 12]
  hints := [[0, 2, 2, 4] ++ zeros 7, [0, 4, 3, 0, 2] ++ zeros 6, [0, 6, 0, 0, 1] ++ zeros 6]
  armSizes := [5, 6]
  names := ["a"]
  streams := [(0, 1)]
  entries := [1]
  values := [1]

theorem encodes_v : Encodes vInput vAreas := by
  obtain ⟨⟨h1, h2⟩, -⟩ := ProverAsm.Witness.EntryLoaded.encodes
  refine ⟨⟨h1, h2⟩, ⟨_, List.Perm.refl _, by simp [vInput], ⟨rfl, fun i hi hi' ↦ ?_⟩, rfl⟩, by decide, ⟨rfl, fun i hi hi' ↦ ?_⟩, rfl, rfl⟩
  · have hi3 : i < 3 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨[2, 4], rfl, by decide, fun j hj ↦ .inr (by revert j; decide), rfl⟩
    · exact ⟨[3, 0, 2], rfl, by decide, fun j hj ↦ .inr (by revert j; decide), rfl⟩
    · exact ⟨[0, 0, 1], ⟨0, rfl, rfl⟩, by decide, fun j hj ↦ .inr (by revert j; decide), rfl⟩
  · have hi1 : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl, rfl⟩

theorem small_v : Small vInput vAreas where
  encodes := encodes_v
  frame := by decide
  rate := by decide
  counts := by decide +kernel
  size := by decide +kernel
  words := by decide +kernel
  widths := by decide +kernel

/-- **The premises of the first part of `AdmitInput` hold together**, with no empty area. -/
theorem admit_first : Encodes vInput vAreas ∧ vAreas.instructions.length < 2 ^ 30 ∧ (∀ rec ∈ vAreas.instructions, ∃ op, ProverAsm.Model.Shim.decodeOp rec = .ok op ∧ op.Fits) ∧
    (∀ e ∈ vInput.adv.hints, e.2 ≠ [] ∧ ∀ h ∈ e.2, ProverAsm.Statement.Hint.Shaped h) ∧ (∀ rec ∈ vAreas.hints, rec.getD 0 0 < vAreas.instructions.length) ∧ vAreas.names.Nodup ∧ (vAreas.streams.map (·.1)).Nodup ∧
      vInput.adv.hints ≠ [] ∧ vInput.adv.streams ≠ [] := by
  refine ⟨encodes_v, by decide, fun rec h ↦ ?_, fun e he ↦ ?_, by decide, by decide, by decide, List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨_, rfl, by unfold Execute.Op.Fits; decide +kernel⟩
  · obtain rfl := List.mem_singleton.1 he
    refine ⟨List.cons_ne_nil _ _, fun h hh ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> exact trivial

/-- **The premises of the second part of `AdmitInput` hold together**, in the memory of a caller that has written the records, whatever the memory `d` was. -/
theorem admit_second (d : DataMem) (cap : Nat) (ra : BitVec 64) : ∃ (R : BitVec 64 → Prop) (m : MachineData) (p : BitVec 64) (i h a nb nl s e v : Nat),
    Encodes vInput vAreas ∧ vInput.adv.mainFrame < 2 ^ 32 ∧ (vAreas.instructions.length < 2 ^ 32 ∧ vAreas.hints.length < 2 ^ 32 ∧ vAreas.armSizes.length < 2 ^ 32 ∧ (nameBytes vAreas.names).length < 2 ^ 32 ∧ vAreas.names.length < 2 ^ 32 ∧
      vAreas.streams.length < 2 ^ 32 ∧ vAreas.entries.length < 2 ^ 32 ∧ vAreas.values.length < 2 ^ 32) ∧
      RawAt R m p (ProverAsm.Model.Shim.Header.ofInput vInput vAreas i h a nb nl s e v) (ProverAsm.Model.Shim.Contents.ofAreas vAreas) ∧ m = callM vInput vAreas 4096 cap ra d :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, encodes_v, small_v.frame, small_v.counts, callM_raw (Nat.le_refl _) small_v, rfl⟩

end ProverX64V3Clmul.Shim.ProveJoin.Example

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.admit_first
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Example.admit_second
