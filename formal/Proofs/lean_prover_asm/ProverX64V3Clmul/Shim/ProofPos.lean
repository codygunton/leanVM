module

public import ProverAsm.Model.End.Bytes
public import ProverAsm.Model.Transcript.Prover

/-!
# A proof has a byte

The verifier reads the memory's log-size first (`readAnnouncedSizes`), so the bytes of any transcript run
against it start with that scalar's 24 bytes (`transcriptBytes_ne_nil`), and `cpu::prove` returns no empty
proof (`proveBytes_ne_nil`). `leanvm_prover_prove` therefore calls `memcpy` only for a buffer that has a
byte: at capacity `0` it returns the status `3`, wherever the caller's buffer points (`Shim/Copy.lean`).
-/

namespace ProverX64V3Clmul.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile ProverAsm.Model.Orch ProverAsm.Model.End

public section

/-- The verifier's first step reads a scalar. -/
theorem verifyExecution_read (value : List K → List E → E → VerifierProgram Unit) (bytecode : List K)
    (publicInput : Digest256) :
    ∃ k, verifyExecution value bytecode publicInput = VerifierProgram.read k := by
  unfold verifyExecution readAnnouncedSizes
  rw [show 2 + tables.length = 7 + 1 from rfl]
  exact ⟨_, rfl⟩

/-- A scalar is 24 bytes. -/
theorem scalarBytes_length (x : E) : x.toBytes.length = 24 := by
  rw [E.toBytes]
  simp only [K.toBytes, KeccakHash.wordBytes, List.length_append, List.length_map, List.length_range]

/-- **A transcript's bytes are not empty**, whatever its script sends. -/
theorem transcriptBytes_ne_nil {β : Type} {prog : LeanIsaProgram} {input : PublicInput} {S : Script β}
    {bytes : Proof} (h : transcriptBytes prog input S = some bytes) : bytes ≠ [] := by
  obtain ⟨k, hk⟩ := verifyExecution_read computedBytecodeValue (bytecodeWords prog)
    (publicInputDigest input)
  rw [transcriptBytes, Id.run_bind] at h
  dsimp only [runScript] at h
  rw [hk, ProverAsm.Model.Transcript.runFrom_read] at h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  show (Script.msgOf (some S)).toBytes ++ r ≠ []
  refine List.append_ne_nil_of_left_ne_nil (fun e ↦ ?_) r
  have hl := scalarBytes_length (Script.msgOf (some S))
  rw [e] at hl
  exact absurd hl (by decide)

/-- **`cpu::prove`'s proof is not empty.** -/
theorem proveBytes_ne_nil {T : Types} {C : Callees T} {prog : LeanIsaProgram} {input : PublicInput}
    {program : T.Program} {hints : T.Hints} {ρ : Nat} {bytes : Proof}
    (h : proveBytes C prog input program hints ρ = .ok bytes) : bytes ≠ [] := by
  unfold proveBytes at h
  split at h
  · cases h
  · split at h
    · cases h
      exact transcriptBytes_ne_nil (by assumption)
    · cases h

end

end ProverX64V3Clmul.Shim
