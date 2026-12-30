module

public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.EntryLoaded
public import ProverX64V3Clmul.Execute.ExecOnce.ExecOnlyAt
public import ProverAsm.Runtime.LibcWitness.Pinned.WithPool
public import ProverAsm.Runtime.X64.Hrk.Contract
import ProverAsm.Heavy

/-!
# What a state must give for the join

`StateSide b R M t C`: the premises of `prove_published_refused` (`Execute/ExecOnce/PublishedRefusal.lean`) that speak
of the state at a warm call, on a host with the addresses of `HostFacts`, for the runtime of a process that has its pool.
The code, the linked file, the library and the input are the host's side (`Witness/Place/`).

`HrkLibc`, the contract of the five functions for the random keys, is a premise of that theorem on the library, not on
the state.
-/

namespace ProverAsm.Witness.CallJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.EntryLoaded ProverX64V3Clmul.Execute.ExecOnce

public section

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

/-- **The state's side of the join.** -/
structure StateSide [Host] (b : ProverX64V3Clmul.Shim.Ctx) (R M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (C : Label → Nat) : Prop where
  code : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  rt : b.rt = pooled (wrt 1088)
  stack : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S
  legal : LegalCall b wInput R tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) M t
  exec : ExecOnlyAt b.σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0
  off : ∀ q, M q → ¬ InRegions execOnly.readOnly q
  mask : Hrk.PathMaskAt b.m0.dmem

/-- The runtime of the state is that of a process that has its pool: worker `1` exists. -/
theorem StateSide.pool [Host] {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} {C : Label → Nat} (h : StateSide b R M t C) : b.σ₀.tls 1 ≠ 0 := by
  have hi := h.legal.hyp.rt.2.1
  rw [h.rt] at hi
  exact hi.2

end

end ProverAsm.Witness.CallJoin
