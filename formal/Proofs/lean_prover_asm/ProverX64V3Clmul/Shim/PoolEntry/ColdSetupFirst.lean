module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverX64V3Clmul.Runtime.FirstArrival
public import ProverAsm.Contract.Prove.ColdEnv
import ProverX64V3Clmul.Runtime.OwnEndMask
import ProverX64V3Clmul.Runtime.Way
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Heavy

/-!
# P.05: the first return of the pool's setup (x86-64)

**`BuildColdSetupFirst`**: the clause of P.05 on a call of `POOL`'s setup, for one execution. **`p05_buildColdSetup_first`** proves it.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage Wave0.Runtime
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The setup of `POOL` does not pass the address `a`**: its contract holds also at the host with data at `a`. No dispatch of the pool is in the setup.

Beside the placed code of the setup it rests on two things at that host: the contract of a new thread's start (`WorkerStartSpec`), which is an open obligation, and the contracts of the library's functions that the setup calls: `pthread_create`, `pthread_attr_init`, `pthread_attr_setstacksize`, `pthread_attr_destroy`, `sysconf`, `dlsym`, `getenv` (`ThreadLibrary`). -/
def SetupOff [H : Host] (a : Int64) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop := @PoolInitEnds (H.mask (AtBad (· = a))) rt rt.budget tb off

/-- **A setup of the pool** in one execution `r` that is at its entry at the place `i`, in a state `m` of a process with no pool (`ColdAt`), where two threads or more are detected: `r` comes to the return address, with RSP 8 above, with the pool set up (`SetUp`) and the direction flag clear, or it is at one of the seven named ends of the setup, for a call of it
that `r` itself makes (`PoolOwn`). `r` is at the return address at no place before, from `i` on.

**Premises**: the setup's contract at the host itself (in `LibDf`), and that the setup does not pass the return address (`SetupOff`), which is no entry of the C library. -/
def BuildColdSetupFirst [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  rt.budget ≤ Si → LibDf rt rt.budget tb off → ImageLink proveImage tb →
  ∀ σ line T m, 2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m → SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    ¬ Host.library.entry (retOf m) → SetupOff (retOf m) rt tb off →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, r i = ⟨m, Kraken.label! poolInitLabel⟩ →
      ∃ j, i ≤ j ∧ (((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ (r j).data.df = false ∧ ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m (r j).data) ∨ PoolOwn r rt tb off (r j)) ∧
        ∀ l, i ≤ l → l < j → (r l).pc ≠ retOf m

end

public section

/-- **The clause holds.** -/
theorem p05_buildColdSetup_first [H : Host] {rt : Runtime} {Si : Nat} {tb : BitVec 64} {off : Nat} : BuildColdSetupFirst rt Si tb off := by
  intro hS hdf hl σ line T m h2 hT hc hs ht hL ho r hr hb i hi
  have hpre := poolPre_of_cold hc hl hs setup_sub_prove ht hT
  have h := poolInit_own_mask (N := AtBad (· = retOf m)) hr hb hdf hS (fun _ hS ↦ @PoolInitEnds.up (H.mask (AtBad (· = retOf m))) _ _ _ _ _ ho hS) σ T
  unfold CallOrStop at h
  rw [mask_inst] at h
  have hbase : m.fsBase = Host.tp := by
    have := (hr.base i).trans hb
    rwa [hi] at this
  obtain ⟨j, h1, h3, h4⟩ := along_on ((firstAt_iff (fun _ e ↦ e ▸ hL) hbase).2 (h m hpre)) hr hi
  exact ⟨j, h1, h3.imp (fun ⟨g1, g2, ⟨σ', p, wp, hq⟩, g3⟩ ↦ ⟨g1, g2, g3, σ', p, wp, .of_post hc hl hs setup_sub_prove h2 ht hq⟩) OrOff.on, h4⟩

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_buildColdSetup_first
