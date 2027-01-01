module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Heavy

/-!
# The build's first setup of the pool: a stop with no return by the contract before it on its witness path (x86-64)

`P05BuildColdSetup` says of a stop that a run from the setup's entry reaches it. The checked proof does not show that the stop precedes a return of the setup. `P05BuildColdSetup` stays as it is; the statement here is a second one beside it, with one more fact.

- `PoolSetupEnd E`: an end in `E` with a witness path: a run from this entry of the setup to it, on which no earlier state is a return of this call that satisfies `PoolInitPost` with the direction flag clear;
- **`buildColdSetup_tight`**: the setup in the build returns with `SetUp`, or it is at a stop with such a path. The premises are those of `P05BuildColdSetup` but the placed code, which it does not need;
- `BuildColdSetupTight.loose`: `P05BuildColdSetup` follows. `PoolSetupEnd.inRun`: the stop is a `PoolStopInOf`, the form of the stops of the whole build.

**Not excluded.** An earlier return by the ABI alone, at the return address with RSP restored, where `PoolInitPost` fails or the direction flag is set. A stop after a return in the actual given run: the witness path is some run of the machine from the entry to this state, and the given run may be another one.
**Not said.** Which stop entry it is, and what caused the stop.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage Wave0.Runtime
open ProverX64V3Clmul.DispKit (Returned RunsBy eventually_runsBy)

@[expose] public section

/-- **An end in `E` of the call of `POOL`'s setup from `m`**: some run from its entry reaches `last` (the witness path), and no state of this run before `last` is a return of the call that satisfies `PoolInitPost` with the direction flag clear. Other returns, and other runs to `last`, are not excluded. -/
def PoolSetupEnd [Host] (E : MachineState → Prop) (rt : Runtime) (Si : Nat) (σ : RtState) (T off : Nat) (m : MachineData) (last : MachineState) : Prop :=
  E last ∧ RunsBy Host.exe (Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt Si off σ T m m' σ' p wp) ∧ m'.df = false) m) ⟨m, Kraken.label! poolInitLabel⟩ last

/-- **The first setup of the pool in the build**, at each call of it with two threads or more: it returns with the pool set up, or it is at a stop with a witness path on which no earlier state is a return that satisfies `PoolInitPost` with the direction flag clear. -/
def BuildColdSetupTight [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  PoolInitSpec rt Si tb off → ImageLink proveImage tb →
  ∀ σ line T m, 2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m → SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last ↦
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧ ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      PoolSetupEnd (PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩) rt Si σ T off m last) ⟨m, Kraken.label! poolInitLabel⟩

end

public section

variable [Host] {rt : Runtime} {Si T off : Nat} {tb : BitVec 64} {σ : RtState} {m : MachineData} {last : MachineState}

/-- **`BuildColdSetupTight` holds.** -/
theorem buildColdSetup_tight : BuildColdSetupTight rt Si tb off := by
  intro hspec hl σ line T m h2 hT hc hs ht
  have hpre := poolPre_of_cold hc hl hs setup_sub_prove ht hT
  refine (eventually_runsBy (R := Returned (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt Si off σ T m m' σ' p wp) ∧ m'.df = false) m)
    (Q := fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' p wp, PoolInitPost rt Si off σ T m st.data σ' p wp) ∨ PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st)
    (fun _ h ↦ .inl ⟨h.1, h.2.1, h.2.2.1⟩) (poolInitSpec_iff.mp hspec σ T m hpre)).mono fun st ⟨h, hr⟩ ↦ ?_
  exact h.imp (fun ⟨h1, h3, σ', p, wp, hq⟩ ↦ ⟨h1, h3, σ', p, wp, .of_post hc hl hs setup_sub_prove h2 ht hq⟩) fun h ↦ ⟨h, hr⟩

/-- **`P05BuildColdSetup` follows**: it forgets what the witness path excludes. -/
theorem BuildColdSetupTight.loose (h : BuildColdSetupTight rt Si tb off) : P05BuildColdSetup rt Si tb off := by
  intro _ hspec hl σ line T m h2 hT hc hs ht
  exact (h hspec hl σ line T m h2 hT hc hs ht).mono fun st hst ↦ hst.imp_right fun ⟨h1, h3⟩ ↦
    ⟨.inr ⟨m, h3.runTo, h1⟩, h3.runTo⟩

/-- **Such an end is an end inside the setup that a run from its entry calls.** -/
theorem PoolSetupEnd.inRun {E : MachineState → Prop} (h : PoolSetupEnd E rt Si σ T off m last) (hpre : PoolInitPre rt Si σ T tb off m) : PoolStopInOf E rt Si tb off ⟨m, Kraken.label! poolInitLabel⟩ last :=
  ⟨σ, T, h.1, m, hpre, .refl _, h.2⟩

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.buildColdSetup_tight
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.BuildColdSetupTight.loose
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.PoolSetupEnd.inRun
