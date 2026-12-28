module

public import ProverAsm.Transcript.X64Tier.AddRoot
public import ProverAsm.Transcript.X64Tier.Duplex
public import ProverAsm.Runtime.X64.ReserveFs

/-!
# `ProverState::add_root`'s contract, its callees from their placements

`add_root_spec` takes the contracts of `duplex` and of `fiat_shamir_prover`'s `do_reserve_and_handle` as premises.
`add_root_spec_placed` proves both from their pinned code and `finish_grow`'s, placed in the program, and the
allocator's `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- **`add_root` meets its contract**, with `duplex` (placed at `kd`), `do_reserve_and_handle` (`kr`) and
`finish_grow` (`kf`) by their proofs. The bound `hS` is the call of `do_reserve_and_handle`: its 48 bytes and
`finish_grow`'s 32, then the allocator's `Sr`. -/
theorem add_root_spec_placed [Host] {k kd kr kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : AddRootSpec rt S :=
  add_root_spec hp rt S (Duplex.duplex_spec hpd) (ProverAsm.Runtime.X64.ReserveFs.reserve_fs_spec hpr hpf hmal hre hS)

/-- `add_root_spec_placed` with the stops: for a proof shorter than `2^61` bytes, only a failed allocation. -/
theorem add_root_stop_placed [Host] {k kd kr kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) : ∀ σ sponge proof openings h root,
    SpecOrAllocIf (proof.length < 2 ^ 61) (Kraken.label! addRootSym) (AddRootPre rt S σ sponge proof openings h root)
      (AddRootPost rt S σ sponge proof openings h root) :=
  fun σ sponge proof openings h root => add_root_stop hp (Duplex.duplex_spec hpd)
    (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hpr hpf hmal hre hS _)
    σ sponge proof openings h root id

end

#guard_axioms add_root_spec_placed
#guard_axioms add_root_stop_placed

end ProverAsm.Transcript.X64Tier.AddRoot
