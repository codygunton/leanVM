module

public import ProverAsm.Witness.ColdFill
public import ProverAsm.Witness.PoolLibrary
public import ProverX64V3Clmul.Runtime.ColdSetups
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Heavy

/-!
# The premises of `coldPool_ends` at one entry of `POOL`'s setup, but three (x86-64)

`PoolEntry` lists the premises of `coldPool_ends` but `ProcessorsFew`, `IdsLeft` and `AttrsTaken`. **`cold_pool_entry`**: they hold together, with no premise, on `ColdLib.host2`: two threads are detected, no pool is set up.

**Open**: the other three. Each speaks of every state that a run of the setup can come to: `TOPOLOGY`'s threads, std's counter of the thread ids, and the results of the three `pthread_attr` functions. The contracts say what holds at the returns, not between.
They are not shown here, nor refuted.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.ColdLib
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverX64V3Clmul.DispKit

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises of `coldPool_ends` but the three on the runs.** -/
structure PoolEntry [Host] (rt : Runtime) (σ : RtState) (T : Nat) (tb cell : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) (m : MachineData) (Sp S0 k0 k1 kl St lib : Nat) (At : Attrs) (Ks : PthreadKeys) (W : MachineState → Prop) : Prop where
  pre : PoolInitPre rt rt.budget σ T tb off m
  cold : ColdPool rt.budget σ T tb cell off line m
  current : rt.current = addrOf currentDtpoffLabel
  library : PoolLibrary rt Sp S0 k0 k1 kl St lib tb off At Ks W

/-- They are the premises of `coldPool_ends`, with those three. -/
example [Host] {rt : Runtime} {σ : RtState} {T : Nat} {tb cell : BitVec 64} {off : Nat} {line : BitVec 64 × Nat} {m : MachineData} {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {Ks : PthreadKeys} {W : MachineState → Prop} (h : PoolEntry rt σ T tb cell off line m Sp S0 k0 k1 kl St lib At Ks W)
    (hfew : ProcessorsFew ⟨m, Kraken.label! poolInitLabel⟩) (hids : IdsLeft ⟨m, Kraken.label! poolInitLabel⟩) (hattr : AttrsTaken ⟨m, Kraken.label! poolInitLabel⟩) :=
  coldPool_ends h.pre h.cold h.current hfew hids hattr h.library.budget h.library.entry h.library.once h.library.loop h.library.pool h.library.spawn h.library.stack h.library.stack' h.library.malloc h.library.realloc h.library.memalign h.library.memcpy h.library.cxa h.library.tls
    h.library.plt

section
variable [Kraken.Labels] {G C : Label → Nat} {S : Nat}

/-- The stack of the call is off the image. -/
theorem setupStackC (hF : HostFacts G C) (hS : S ≤ 0x1000000) : SetupStack proveImage S σC tbP scratchEmpty (mC G C) := by
  obtain ⟨h1, -, -, -, -, h6⟩ := rtPreC (B := 0) hF hS
  refine ⟨h1, fun q hq ↦ ?_, h6, rfl, show (0x40000008#64).toNat % 16 = 8 by decide⟩
  have hb := stackC hS hq
  refine ⟨fun ho ↦ ?_, fun hx ↦ ?_, no_line⟩
  · have := own_iff.1 ho
    omega
  · have := imageC hF (sub_regions hx)
    omega

end

attribute [local instance high] host2

/-- **The premises of `coldPool_ends` but the three on the runs hold together.** -/
theorem cold_pool_entry : ∃ rt σ off m Sp S0 k0 k1 kl St, PoolEntry rt σ 2 tbP (tbP + addrOf workerIdDtpoffLabel) off scratchEmpty m Sp S0 k0 k1 kl St 0 refAttrs noKeys AtStop := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := hostFacts2
  obtain ⟨Sp, k0, k1, kl, St, q⟩ := pool_library (Sl := 0) (by decide) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  have hl := (linkC hF).of_sub prove_sub_all
  have hs := setupStackC hF (S := 1312) (by decide)
  exact ⟨wrt 1312, σC, _, mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), Sp, 0, k0, k1, kl, St, poolPre_of_cold (coldC (B := 1312) hF) hl hs setup_sub_prove (topology_at hF) (by decide), coldPool_of (coldC (B := 1312) hF) hl hs setup_sub_prove (topology_at hF), current2 _, q⟩

end

#guard_axioms cold_pool_entry

end ProverAsm.Witness.ColdCall
