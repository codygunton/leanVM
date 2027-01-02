import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecHost
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecLigero
import ProverAsm.Heavy

/-!
# The premises of `LigeroWitness::open`, on the host with two threads

`ligero_open_premises`: the placed code of `open`, the library and the runtime's contracts (`OpeningCuts`) and the entry's precondition `OpenPre` hold together on `ColdLib.host2` with the model library `States.holeLib`, for
a pool of two threads and any polynomial. `RecHost.lean` says what this host is, `RecLigero.lean` what the state is.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Runtime.LibcWitness.Two (pE wE)
open ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.States
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Whir.Rec.OpenFirst

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of `open` hold together**, with two threads, for all values of `In` and each polynomial. -/
theorem ligero_open_premises (x : In) (poly : Array E) : ∃ (Sr : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 m : MachineData),
    Nonempty (OpeningCuts holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc.off) ∧ holeLib.budget + 6000 ≤ Sr ∧ sc.tbs 0 = tbP ∧
    ProverX64V3Clmul.Whir.Open.OpenPre holeLib Sr σ 2 pool wp (tbP + addrOf workerIdDtpoffLabel) sc (ProverAsm.Whir.Rec.OpenLater.openArgs m0 ⟨lEv, lTb, lNodes⟩ poly 6 lev1 hQ qs3) m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  obtain ⟨σ, d, H, hi, hd⟩ := HeapState.grown hF sizes_ok.1 sizes_ok.2 (es := esR x) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦
    lay_place (e.1, e.2.1) (lay_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨σ', d', H', hi', L, hd'⟩ := mid_state ligeroK_ok (ligeroB_len (poly := poly)) hF H hi
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have hinv' : holeLib.Inv (σ'.addOwn InHole) d' := ⟨σ', rfl, ⟨_, hi'⟩, fun q hq ↦ H'.none (hU q hq)⟩
  have hE := rec_entry_at (S := 0xF0000) (H.addOwn hU) hd hF hT hinv (Nat.le_refl _)
  have hI := rec_image_at (S := 0xF0000) (x := x) (H.addOwn hU) hF hT (Nat.le_refl _)
  have hO := ligero_open_two (Sr := 0xE0000) hF hT (H.addOwn hU) (H'.addOwn hU) (L.addOwn InHole) hE hI hd' hinv' (Nat.le_refl _) (by decide)
  have ht : ProverAsm.Runtime.LibcWitness.Two.tbE 0 = tbP := tb_eq.symm
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at hO
  exact ⟨0xE0000, σ'.addOwn InHole, pE, wE, scW (startOf cellsAt), mR d, mL d', cuts_two, by decide +kernel, ht, by rw [tb_eq]; exact hO⟩

#guard_axioms ligero_open_premises

end ProverAsm.Witness.RecTwo
