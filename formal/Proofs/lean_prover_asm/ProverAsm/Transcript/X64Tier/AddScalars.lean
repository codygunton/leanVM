module

public import ProverAsm.Transcript.X64Tier.ObserveSite.PolySpec
public import ProverAsm.Model.Transcript.Prover
import ProverAsm.Heavy

/-!
# `ProverState::add_scalars` against the model's transcript (x86-64)

`add_scalars(xs)` is `for &x in xs { self.add_scalar(x) }` (`crates/prover/fiat_shamir_prover/src/transcript.rs:67`). The
pinned compiler inlines it at every caller, so the machine code has no function of its own: each caller runs a loop
(or an unrolled sequence) of calls of `ProverState::add_scalar`, whose contract is `AddScalarSpec`
(`add_scalar_spec`). In the model it is `ProverState.addScalars`, a fold of `addScalar`
(`ProverAsm/Model/Transcript/Prover.lean`).

- `addScalars_holds`: the model's `addScalars` from a state whose Fiat-Shamir state holds the sponge `sponge`
  (`Holds`) leaves one that holds `xs.foldl observed sponge` (each scalar observed in order, the verifier's
  `absorb` with the observe tag), its proof the old bytes followed by the scalars' bytes (`scalarsBytes`, three
  little-endian words each), its openings unchanged. The machine contracts state exactly these two sponge and byte
  forms, so this is the step from them to the model.
- `poly_spec_model`: the inlined `add_scalars` of the last WHIR polynomial (7687 to 7695, then `grind` to 7698), the one
  inlined loop with a proved machine walk (`Whir.poly_spec`): the run reaches `PolyPost`, whose state at `grind`'s call
  holds the transcript of the model's `addScalars` from any model state of the loop's head, or stops in the allocator.

**Open premise**: `PolyPre`, the state at the loop's head (7687), is the WHIR body's to supply; the walk of
`recursive_prover_with_prepared_basis` from its entry to 7687 is C10's. The unrolled sites (`Contract/Prove/ScalarsSite.lean`)
have their contract and witnesses of their precondition, not yet a machine walk.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalars

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Whir.AddScalarSite ProverAsm.Contract.Whir.GrindPoly
open ProverAsm.Contract.GrindSite
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Transcript ProverAsm.Model.Transcript.ProverState
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

public section

/-- **The model's `add_scalars` is the machine contracts' transcript**: from a state that holds `sponge`, the scalars
observed in order, their bytes appended to the proof, the openings kept. -/
theorem addScalars_holds (ps : ProverState) {sponge : Sponge} (h : Holds ps.fs sponge) (xs : List E) :
    Holds (ps.addScalars keccakF1600 xs).fs (xs.foldl observed sponge) ∧
      (ps.addScalars keccakF1600 xs).proof = ps.proof ++ scalarsBytes xs ∧
      (ps.addScalars keccakF1600 xs).openings = ps.openings := by
  induction xs generalizing ps sponge with
  | nil => exact ⟨h, (List.append_nil _).symm, rfl⟩
  | cons x xs ih =>
    have h' : Holds (ps.addScalar keccakF1600 x).fs (observed sponge x) := by
      rw [addScalar_fs]
      exact holds_observe keccakF1600 h x
    obtain ⟨a, b, c⟩ := ih (ps.addScalar keccakF1600 x) h'
    have e : ps.addScalars keccakF1600 (x :: xs) = (ps.addScalar keccakF1600 x).addScalars keccakF1600 xs := by
      simp only [ProverState.addScalars, List.foldl_cons]
    rw [e]
    refine ⟨a, ?_, ?_⟩
    · rw [b, addScalar_proof]
      exact List.append_assoc ps.proof x.toBytes (scalarsBytes xs)
    · rw [c, addScalar_openings]

section
variable [Host] {k Sa : Nat} {off : Nat} {rt : Runtime} {S S' : Nat} {tb cell : BitVec 64} {σ : RtState} {T : Nat}
  {p wp : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {openings : List (List UInt8)}
  {h : PsHeap} {xs : List E} {ps : BitVec 64} {m : MachineData}

/-- **The last WHIR polynomial's `add_scalars`, in the model's terms**: given the contracts of `add_scalar` and `grind`
and the state `PolyPre` at the loop's head (7687), the run reaches `grind`'s return (7698) with `PolyPost`, whose state at
`grind`'s call holds the sponge `xs.foldl observed sponge` and the proof `proof ++ scalarsBytes xs`; for every model state
`ps0` of the loop's head (its Fiat-Shamir state holding `sponge`, its proof `proof`, its openings `openings`), these are
the Fiat-Shamir state, the proof and the openings of `ps0.addScalars xs`. Else the run stops in the allocator. -/
theorem poly_spec_model (hp : Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k)
    (hA : AddScalarSpec rt Sa) (hG : GrindSpec rt S' tb cell off) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hSa : addScalarStack Sa + 8 ≤ S) (hSS : S ≤ grindStack S' + 8)
    (h1 : PolyPre rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m)
    (ps0 : ProverState) (hfs : Holds ps0.fs sponge) (hpr : ps0.proof = proof) (hop : ps0.openings = openings) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 7698) ∧
      PolyPost rt S S' tb cell σ T p wp sc sponge proof openings h xs ps m st.data ∧
      Holds (ps0.addScalars keccakF1600 xs).fs (xs.foldl observed sponge) ∧
      (ps0.addScalars keccakF1600 xs).proof = proof ++ scalarsBytes xs ∧
      (ps0.addScalars keccakF1600 xs).openings = openings) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 7687)⟩ := by
  obtain ⟨a, b, c⟩ := addScalars_holds ps0 hfs xs
  rw [hpr] at b
  rw [hop] at c
  exact (ProverAsm.Transcript.X64Tier.ObserveSite.Whir.poly_spec hp hA hG htb hoff hSa hSS h1).mono fun _ hs =>
    hs.imp_left fun ⟨h2, h3⟩ => ⟨h2, h3, a, b, c⟩

end

#guard_axioms addScalars_holds
#guard_axioms poly_spec_model

end

end ProverAsm.Transcript.X64Tier.AddScalars
