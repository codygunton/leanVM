import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# The old `RunTo` and `SetupStop` hold of an unrelated stop: a counterexample

Not a supplier: this host is no prover. It shows that the two old relations are too weak, and that the new ones refuse the same case.

The program: the entries of the two setups at one address, there a byte of data, and after it the entry of `core::panicking::panic`. At the byte of data no step is
possible. So `StepTo` holds from there to each state (`runTo_of_stuck`), and each state at a stop entry is a `SetupStop` (`stop_setupStop`), also the state at the
panic's entry, which no run of a setup reaches. `Runs` goes from the stuck state to itself only (`runsBy_of_stuck`), and `SetupStopIn` holds of no state at the
panic's entry, whatever the start of the run (`panic_not_setupStopIn`).
-/

namespace ProverX64V3Clmul.DispKit.Stuck

open NativeRustcX64 ProverAsm.Runtime

section
variable {exe : Executable} {R : MachineState → Prop} {a b : MachineState}

/-- **From a state that can not step, the old `RunTo` goes to every state.** -/
theorem runTo_of_stuck (h : ∀ Q, ¬ step1 exe a Q) (b : MachineState) : RunTo exe a b := .step (fun Q hQ ↦ (h Q hQ).elim) (.refl b)

/-- **From a state that can not step, the new run goes nowhere.** -/
theorem runsBy_of_stuck (h : ∀ Q, ¬ step1 exe a Q) (hr : RunsBy exe R a b) : b = a := by
  cases hr with
  | refl => rfl
  | step _ hs => exact (hs.elim h).elim

end

/-- `core::panicking::panic`, a stop entry that is no allocation failure. -/
def panicLabel : Label := "_RNvNtCskADBYZwJmSU_4core9panicking5panic"

/-- The two setups' entries, a byte of data, the panic's entry. -/
def prog : Program := [.label topologyInitLabel, .label poolInitLabel, .byteArray ⟨#[0]⟩, .label panicLabel]

instance wf : Kraken.WellFormedLayout prog where
  start := 0x1000
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos
  alignSize _ := 0
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- **The host.** -/
instance host : Host where
  prog := prog
  layout := wf.toLayout
  addr_determines_offset _ _ h := Kraken.Program.sizeBefore_eq_of_addrOf_eq prog h

theorem label_at {l : Label} {k : Nat} (h : prog.findIdx? (·.isLabel l) = some k) : Kraken.label! l = Host.addrOf k :=
  Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := prog) h)

theorem topology_at : Kraken.label! topologyInitLabel = Host.addrOf 2 := (label_at (by decide +kernel : _ = some 0)).trans (by decide +kernel)
theorem pool_at : Kraken.label! poolInitLabel = Host.addrOf 2 := (label_at (by decide +kernel : _ = some 1)).trans (by decide +kernel)
theorem panic_at : Kraken.label! panicLabel = Host.addrOf 3 := label_at (by decide +kernel)
theorem apart : (Host.addrOf 3 : Int64) ≠ Host.addrOf 2 := by decide +kernel

/-- At the byte of data no step is possible. -/
theorem stuck (m : MachineData) (Q : MachineState → Prop) : ¬ step1 Host.exe ⟨m, Host.addrOf 2⟩ Q := by
  unfold step1 Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl, Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
    (Host.directivesAtAddress_addrOf (k := 2) (d := .byteArray ⟨#[0]⟩) rfl (by decide +kernel))]
  exact id

/-- **Each state at a stop entry is a `SetupStop`** in this host. -/
theorem stop_setupStop {st : MachineState} (h : AtStop st) : SetupStop st :=
  ⟨h, topologyInitLabel, by simp, {}, runTo_of_stuck (by rw [topology_at]; exact stuck _) st⟩

/-- **The panic's entry is a `SetupStop` and a `ColdStop`**, with any memory. -/
theorem panic_setupStop (m : MachineData) : SetupStop ⟨m, Kraken.label! panicLabel⟩ ∧ ColdStop ⟨m, Kraken.label! panicLabel⟩ :=
  have h := stop_setupStop (st := ⟨m, Kraken.label! panicLabel⟩) ⟨panicLabel, by decide +kernel, rfl⟩
  ⟨h, .inr h⟩

/-- **The new relation refuses it**: no run goes from a setup's entry to the panic's. -/
theorem panic_not_runs (m m' : MachineData) : ¬ Runs Host.exe ⟨m, Kraken.label! topologyInitLabel⟩ ⟨m', Kraken.label! panicLabel⟩ := fun h ↦ by
  rw [topology_at, panic_at] at h
  exact apart (congrArg Kraken.MachineState.pc (runsBy_of_stuck (stuck _) h))

/-- **The new stop refuses it**, for each runtime and each start of the run. -/
theorem panic_not_setupStopIn (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 : MachineState) (m : MachineData) :
    ¬ SetupStopIn rt tb off s0 ⟨m, Kraken.label! panicLabel⟩ := by
  rintro (⟨_, -, _, -, m', -, -, h⟩ | ⟨_, -, _, _, -, m', -, -, h⟩)
  · rw [topology_at, panic_at] at h
    exact apart (congrArg Kraken.MachineState.pc (runsBy_of_stuck (stuck _) h))
  · rw [pool_at, panic_at] at h
    exact apart (congrArg Kraken.MachineState.pc (runsBy_of_stuck (stuck _) h))

end ProverX64V3Clmul.DispKit.Stuck

#print axioms ProverX64V3Clmul.DispKit.Stuck.runTo_of_stuck
#print axioms ProverX64V3Clmul.DispKit.Stuck.runsBy_of_stuck
#print axioms ProverX64V3Clmul.DispKit.Stuck.panic_setupStop
#print axioms ProverX64V3Clmul.DispKit.Stuck.panic_not_runs
#print axioms ProverX64V3Clmul.DispKit.Stuck.panic_not_setupStopIn
