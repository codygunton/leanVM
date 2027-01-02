import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecHost
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecRead
import ProverAsm.Whir.Rec.OpenFirst.Written
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The premises of the stretch after `rows`, on the host with two threads

`c10_08_read`: the premises of the row C10.08 (`RowPremises`), `RecImage`, and the cut at directive 3293 with what the code after it reads (`ReadAt`) hold together on `ColdLib.host2` with the model library `States.holeLib`,
for a pool of two threads. `c10_08_written`: so `rows_written` applies to this state, with the model library's allocation. `RecHost.lean` says what this host is, `RecRead.lean` what the state is and what is not shown of it.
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

/-- **All premises of the stretch from directive 3293 hold together**, with two threads, for all values of `In`. -/
theorem c10_08_read (x : In) : ∃ (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 mQ m : MachineData) (lines : Nat → BitVec 64 × Nat),
    RowPremises holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc S σ 2 pool wp (ra x) x.weight m0 ∧
    RecImage S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 ∧
    ReadAt holeLib S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 mQ ownQ hQ 24 qs3 0 σ' lines hPos hRows 2 16 m := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  obtain ⟨σ, d, H, hi, hd⟩ := HeapState.grown hF sizes_ok.1 sizes_ok.2 (es := esR x) es_len (by rw [lay_eq]; exact lay_ok) fun e he ↦
    lay_place (e.1, e.2.1) (lay_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨σ', d', H', hi', L, hd'⟩ := state_read (x := x) hF H hi
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have hinv' : holeLib.Inv (σ'.addOwn InHole) d' := ⟨σ', rfl, ⟨_, hi'⟩, fun q hq ↦ H'.none (hU q hq)⟩
  have hE := rec_entry_at (S := 0xF0000) (H.addOwn hU) hd hF hT hinv (Nat.le_refl _)
  have hI := rec_image_at (S := 0xF0000) (x := x) (H.addOwn hU) hF hT (Nat.le_refl _)
  have hR := read_at_two (S := 0xF0000) hF hT (H.addOwn hU) (H'.addOwn hU) (L.addOwn InHole) hd hd' hinv' (Nat.le_refl _) (by decide)
  have ht : ProverAsm.Runtime.LibcWitness.Two.tbE 0 = tbP := tb_eq.symm
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at hE hI hR
  refine ⟨0xF0000, σ.addOwn InHole, σ'.addOwn InHole, pE, wE, scW (startOf cellsAt), mR d, mS d', mS d', (scW (startOf cellsAt)).lines, ⟨cuts_two, by decide +kernel, rfl, ht, ?_, backing_two hd, shape_of⟩, ?_, ?_⟩
  · rw [tb_eq]
    exact hE
  · rw [tb_eq]
    exact hI
  · rw [tb_eq]
    exact hR

/-- **`rows_written` applies there**: from the state at directive 3293 the run on this host writes the opened rows, or it ends at the refused allocation. -/
theorem c10_08_written (x : In) : ∃ (k S : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 mQ : MachineData) (lines : Nat → BitVec 64 × Nat) (st : MachineState),
    st.pc = Host.addrOf (k + 3293) ∧ Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3524) ∧ Reaches st st' ∧
      ∃ σ' vp, RowsWritten holeLib S σ 2 pool wp tbP (tbP + addrOf workerIdDtpoffLabel) sc (ra x) m0 mQ ownQ hQ qs3 0 σ' lines hPos hRows vp 2 16 st'.data) ∨ StageStop (ProverAsm.Whir.Rec.Kit.recStage k) st st') st := by
  obtain ⟨S, σ, σ', pool, wp, sc, m0, mQ, m, lines, hP, hI, hR⟩ := c10_08_read x
  obtain ⟨k, hk⟩ := placed2 (f := Place.Whir4.fWhirRecursiveProverWithPreparedBasis) (Place.Lists.in_Whir4 (by simp [Place.Whir4.fns]))
  obtain ⟨ka, hka⟩ := placed2 (f := Place.Isa1.fRustcRustAlloc) (Place.Lists.in_Isa1 (List.mem_of_getElem? (i := 42) rfl))
  have hc := (library_hole offR).1
  obtain ⟨⟨-, -, -, -, -, -, hm, -, -, hpm, -⟩, -⟩ := hc
  have halloc : RustAllocSpec holeLib (holeLib.budget + 16) := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hka (hm.up (Nat.le_add_right _ _)) hpm (Nat.le_refl _)
  have hS : holeLib.budget + 16 + (recFrame + 16) ≤ S := by
    have h1 := hP.stack
    have h2 : holeLib.budget + 16 + (recFrame + 16) ≤ recStack holeLib.budget := by decide +kernel
    exact Nat.le_trans h2 h1
  exact ⟨k, S, σ, pool, wp, sc, m0, mQ, lines, ⟨m, Host.addrOf (k + 3293)⟩, rfl, rows_written hk halloc hS hP.entry hI hP.thread hR rfl (.refl _)⟩

#guard_axioms c10_08_read
#guard_axioms c10_08_written

end ProverAsm.Witness.RecTwo
