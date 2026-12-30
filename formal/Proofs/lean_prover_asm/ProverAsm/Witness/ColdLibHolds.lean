module

public import ProverAsm.Runtime.LibcWitness.Threads.Cold
public import ProverAsm.Witness.ColdLib
import ProverAsm.Runtime.LibcWitness.Pinned.OpenStops
import ProverAsm.Heavy

/-!
# One host meets the premises of a cold setup (x86-64)

`cold_holds`, with no premise: on `ColdLib.host2`, the host of all pinned functions of the package with a library that makes no thread,
`ColdPlaced` holds, and with it all that `cold_contracts` gives: `SpawnExternal`, the two premises about the code after a refusal,
`RuntimeContracts` with the contract of the pinned `POOL` setup, and the setup with its named ends.

**It is a check that the premises do not contradict each other.** What it does not show is listed at `Threads.cold_contracts`: no
thread is ever made, so no cold start with two threads or more succeeds here, and three functions are stand-ins.
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads

public section

/-- **The code of a cold setup is on the host.** -/
theorem cold_placed : ∃ k, @ColdPlaced host2 k := by
  obtain ⟨k, hk⟩ := poolSetup_in
  obtain ⟨_, ho⟩ := open_in
  exact ⟨k, @ColdPlaced.mk host2 k
    (@SetupPlaced.mk host2 k poolEntry_in onceCall_in (@LoopPlaced.mk host2 k hk
      (@SpawnPlaced.mk host2 threadNew_in cStringFromVec_in growVec_in register_in spawnHooksDrop_in)
      (@Fmt.FmtPlaced.mk host2 formatInner_in fmtWrite_in stringWriteStr_in reserveAlloc_in growVec_in fmtPad_in fmtPadIntegral_in
        fmtWritePrefix_in fmtStrVerifier_in fmtStrCore_in fmtString_in fmtUsize_in fmtU32_in) getenv0_in))
    drain_in ⟨topoEntry_in, topoSetup_in, perfCores_in, fileOpenC_in⟩
    (let ⟨i, h⟩ := libc_in; ⟨_, i, h, Place.All.lib_flags⟩) memcpy_in memset_in getenv_in
    (fun m b h1 h2 ↦ @open64_stops host2 _ ho m b h1 h2) affinity_in threads2
    startStop_in idsStop_in dropStop_in⟩

/-- **The premises of a cold setup hold together on one host.** -/
theorem cold_holds {Sl lib : Nat} (hl : Sl + lib + 53664 ≤ 2097152) (off : Nat) : ∃ k Sc B Sw, @ColdPlaced host2 k ∧ B = Sl + 1312 ∧ B + 51888 ≤ Sw ∧
    @SpawnExternal host2 (wrt B) Sc Sl off refAttrs noKeys Sw lib (@AtStop (@instLabelsOfHost host2)) ∧
    @RuntimeContracts host2 (wrt B) (wrt B).budget Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + @addrOf (@instLabelsOfHost host2) workerIdDtpoffLabel) off ∧
    @ProverX64V3Clmul.DispKit.PoolInitIn host2 (@PoolEnd host2 k (@AtStop (@instLabelsOfHost host2))) (wrt B) (wrt B).budget
      (BitVec.ofNat 64 tlsBase) off := by
  obtain ⟨k, hp⟩ := cold_placed
  obtain ⟨Sc, B, Sw, h0, h1, h2, -, h4, h5⟩ := @cold_contracts host2 k hp current2 topology_wrap2 pool_ne2 Sl lib hl off
  exact ⟨k, Sc, B, Sw, hp, h0, h1, h2, h4, h5⟩

end

#guard_axioms cold_placed
#guard_axioms cold_holds

end ProverAsm.Witness.ColdLib
