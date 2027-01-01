import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Runtime.ZeroedSiteEntry
import ProverAsm.Commit.X64.Keep.CalleesNamed
import ProverX64V3Clmul.Field.Inv

/-!
# The retained constructor's cut on the joint host

`ZeroedSite.whir_retained_standard_cut` (`Runtime/ZeroedSiteEntry.lean`) takes, of the host, `standard`'s contract with its stops and the
placed code of `recursive_prover_with_prepared_basis`. Both hold together on `hostS`, for the runtime `wrt 64` and
`6648 + max 64 invStack` bytes of `standard`'s stack, and the theorem then holds there for every execution.

Its premises on the call are open: the function's entry (`WhirEntry`), the function's own run up to directive `2496`
(`WhirRun`) and the dimension at `2496` between `1` and `63`. Their producer is the function's caller and the function's
proof, which are not proved yet.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The retained constructor's host premises on the joint host**: `standard` meets its contract for `wrt 64` on
`6648 + max 64 invStack` bytes, and the WHIR prover is placed. -/
example : ∃ k, Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k ∧
    ∀ σ dim, SpecOrAllocIf True (Kraken.label! ProverAsm.Statement.Commit.X64.standardLabel)
      (ProverAsm.Statement.Commit.X64.StandardPre (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) σ dim)
      (ProverAsm.Statement.Commit.X64.StandardPost (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) σ dim) := by
  obtain ⟨k, hk⟩ := placed_whir
  obtain ⟨ks, hs⟩ := placedS_Ntt_AdditiveNttF64Standard
  obtain ⟨ki, hi⟩ := placedS_Field_F64Inv
  obtain ⟨kg, hg⟩ := placedS_Field_Gf264Frobenius
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := max 64 ProverX64V3Clmul.Field.Inv.invStack) (Nat.le_max_left _ _) 0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := 6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) (by omega) 0
  exact ⟨k, hk, ProverAsm.Commit.X64.Keep.standard_alloc hs (Nat.le_refl _) (Nat.le_max_right _ _) hmal hmc hms
    (ProverX64V3Clmul.Field.Inv.inv_spec hi hg) hfree _⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
