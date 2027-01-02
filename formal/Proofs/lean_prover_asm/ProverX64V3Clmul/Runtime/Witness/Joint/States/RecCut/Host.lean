import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecHost
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecCut.Groups
import ProverAsm.Heavy

/-!
# The premises of level 0's openings of a cut tree, on the host with two threads

`c10_08_local`: the premises of the row C10.08 (`RowPremises`), `RecImage`, what the opening reads of the state at directive 3244 (`OpenCx`) and the cut at directive 3557 (`GroupsAt`), where the code starts to build the local tree, hold
together on `ColdLib.host2` with the model library `States.holeLib`, for a pool of two threads. `RecHost.lean` says what this host is, `Groups.lean` what the state is.
-/

namespace ProverAsm.Witness.RecCut

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Runtime.LibcWitness.Two (pE wE)
open ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.States
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Whir.Rec.OpenFirst
open ProverAsm.Witness.RecTwo (In RowPremises cuts_two mR)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of the stretch from directive 3557 hold together**, with two threads, for all values of `In`. -/
theorem c10_08_local (x : In) : ∃ (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 mQ m : MachineData) (lines : Nat → BitVec 64 × Nat),
    RowPremises holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc S σ 2 pool wp (ra x) x.weight m0 ∧
    RecImage S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 ∧ OpenCx (ra x) m0 mQ ownQ hQ 24 qs3 ∧
    GroupsAt holeLib S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 mQ ownQ hQ qs3 0 σ' lines hPos hRows hVals hGroups 32 256 4 m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  obtain ⟨σ, d, H, hi, hd⟩ := HeapState.grown hF sizes_ok.1 sizes_ok.2 (es := esR x) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦
    lay_place (e.1, e.2.1) (lay_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨σ', d', H', hi', L, hd'⟩ := mid_state groupsK_ok (groupsB_len (x := x)) hF H hi
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have hinv' : holeLib.Inv (σ'.addOwn InHole) d' := ⟨σ', rfl, ⟨_, hi'⟩, fun q hq ↦ H'.none (hU q hq)⟩
  have hE := rec_entry_cut (S := 0xF0000) (H.addOwn hU) hd hF hT hinv (Nat.le_refl _)
  have hI := rec_image_cut (S := 0xF0000) (x := x) (H.addOwn hU) hF hT (Nat.le_refl _)
  have hR := groups_at_cut (S := 0xF0000) hF hT (H.addOwn hU) (H'.addOwn hU) (L.addOwn InHole) hd hd' hinv' (Nat.le_refl _) (by decide)
  have ht : ProverAsm.Runtime.LibcWitness.Two.tbE 0 = tbP := tb_eq.symm
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at hE hI hR
  refine ⟨0xF0000, σ.addOwn InHole, σ'.addOwn InHole, pE, wE, scW (startOf cellsAt), mR d, mG d', mG d', (scW (startOf cellsAt)).lines, ⟨cuts_two, by decide +kernel, rfl, ht, ?_, backing_cut hd, shape_of⟩, ?_, ?_⟩
  · rw [tb_eq]
    exact hE
  · rw [tb_eq]
    exact hI
  · rw [tb_eq]
    exact hR

#guard_axioms c10_08_local

end ProverAsm.Witness.RecCut
