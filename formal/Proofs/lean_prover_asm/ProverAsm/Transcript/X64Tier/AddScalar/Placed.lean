module

public import ProverAsm.Transcript.X64Tier.AddScalar
public import ProverAsm.Transcript.X64Tier.Duplex
public import ProverAsm.Runtime.X64.ReserveFs

/-!
# `ProverState::add_scalar`'s contract, its callees from their placements

`add_scalar_spec` takes the contracts of `duplex` and of `fiat_shamir_prover`'s `do_reserve_and_handle` as premises.
`add_scalar_spec_placed` proves both from their pinned code and `finish_grow`'s, placed in the program, and the
allocator's `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.AddScalar

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- **`add_scalar` meets its contract**, with `duplex` (placed at `kd`), `do_reserve_and_handle` (`kr`) and
`finish_grow` (`kf`) by their proofs. The bound `hS` is the call of `do_reserve_and_handle`: its 48 bytes and
`finish_grow`'s 32, then the allocator's `Sr`. -/
theorem add_scalar_spec_placed [NativeRustcX64.Host] {k kd kr kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddScalar.code k)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : AddScalarSpec rt S :=
  add_scalar_spec hp rt S (Duplex.duplex_spec hpd) (ProverAsm.Runtime.X64.ReserveFs.reserve_fs_spec hpr hpf hmal hre hS)

end

#guard_axioms add_scalar_spec_placed

end ProverAsm.Transcript.X64Tier.AddScalar
