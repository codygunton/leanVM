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

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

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

/-- **`add_root` from the runtime `rt` to `rt'`**, its callees by their proofs: it stops only if the allocation of the
proof's new block fails, which only `Full` allows, or if that block is of `2^63` bytes or more. -/
theorem add_root_in_placed [Host] {k kd kr kf : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt rt' : Runtime}
    {Full : Prop} {S Sr : Nat} (hw : ProverAsm.Contract.Commit.Room.Weaker rt rt') {σ : RtState} {proof : List UInt8}
    {h : PsHeap} (hmal : ∀ n, 0 < n → n ≤ ProverAsm.Runtime.X64.Reserve.newCap proof.length 32 h.proof.cap.toNat 1 →
      ProverAsm.Contract.Commit.Room.MallocTo rt rt' Full Sr n)
    (hre : ∀ n, 0 < n → n ≤ ProverAsm.Runtime.X64.Reserve.newCap proof.length 32 h.proof.cap.toNat 1 →
      ProverAsm.Contract.Commit.Room.ReallocTo rt rt' Full Sr n) (hS : Sr + 80 ≤ S) (sponge : Sponge)
    (openings : List (List UInt8)) (root : LeanVM.Protocol.Digest256) (m0 : MachineData)
    (hpre : AddRootPre rt S σ sponge proof openings h root m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      AddRootPost rt' S σ sponge proof openings h root m0 st.data ∧
      ∃ n, WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 proofOff) 8 n ∧
        n ≤ ProverAsm.Runtime.X64.Reserve.newCap proof.length 32 h.proof.cap.toNat 1) ∨
      ProverAsm.Runtime.X64.ReserveFs.GrowStop Full
        (ProverAsm.Runtime.X64.Reserve.newCap proof.length 32 h.proof.cap.toNat 1) st) ⟨m0, Kraken.label! addRootSym⟩ :=
  add_root_in hp hw (Duplex.duplex_spec hpd) (by unfold ProverAsm.Runtime.X64.Reserve.newCap; omega)
    (fun _ => ProverAsm.Runtime.X64.ReserveFs.reserve_fs_in hpr hpf hw hmal hre hS) sponge openings root m0 hpre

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

#guard_axioms add_root_in_placed
#guard_axioms add_root_spec_placed
#guard_axioms add_root_stop_placed

end ProverAsm.Transcript.X64Tier.AddRoot
