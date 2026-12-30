module

public import ProverAsm.Contract.Prove.TablesImage
public import ProverAsm.Contract.Prove.LayoutFormat
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# Where a call of `layout_of` stops

- `LayoutOfFormatTo Stp`: `LayoutOfFormatSpec` for any stop set `Stp`;
- `LayoutOfAllocSpec`: `layout_of`'s contract with one kind of stop, the entry of a failed allocation (`AllocAbort`). The set
  has no other label, so none of a panic of `layout_of`, of `verifier::layout::tables` or of another callee. It gives
  the weaker `LayoutOfRun`
  (`LayoutOfAllocSpec.run`);
- `LayoutCause`: a failed allocation (`AllocAbort`: `handle_alloc_error`, or `handle_error` with RDI not `0`), or a stop
  inside a call of `verifier::layout::tables` that the run makes (`TablesStopIn`). `tables` has no argument;
- `LayoutOfRun`: `layout_of`'s contract for the calls that a run makes, with these stops only;
- `callOrStop_cause`: a contract with such stops, tied to its call in the run;
- `LayoutOfRun.format`: it gives `LayoutOfFormatSpec`.

`AllocAbort` speaks of addresses of labels. That no overflow's or panic's entry has the address of a failed allocation's
entry is not proved and not a premise here.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutTables (tablesLabel)
open ProverX64V3Clmul.DispKit (CallOrStop StopsIn Runs Returned eventually_runsBy eventually_tied)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- `LayoutOfFormatSpec` with the stops `Stp`. -/
def LayoutOfFormatTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logBc logMem rows, CallOrStop Stp (Kraken.label! layoutOfLabel) (LayoutOfFormatPre rt S σ logBc logMem rows)
    (LayoutOfPost rt S σ logBc logMem rows)

/-- **`layout_of`'s contract with one kind of stop**: a call returns with its postcondition, or is at the entry of a
failed allocation. -/
def LayoutOfAllocSpec (rt : Runtime) (S : Nat) : Prop := LayoutOfFormatTo AllocAbort rt S

/-- **A stop inside a call of `tables`** that the run from `s0` makes, for `S` bytes of stack of `layout_of`, whose
frame takes 912 of them. The call has not returned with its postcondition. -/
def TablesStopIn (rt : Runtime) (S : Nat) (s0 st : MachineState) : Prop :=
  ∃ σ, StopsIn (Kraken.label! tablesLabel) (TablesImagePre rt (S - 912) σ) (TablesImagePost rt (S - 912) σ) s0 st

/-- **Why a call of `layout_of` stops** in the run from `s0`: an allocation failed, or the stop is inside a call of
`tables`. No other panic of `layout_of` or of its callees is among the stops. -/
def LayoutCause (rt : Runtime) (S : Nat) (s0 st : MachineState) : Prop := AllocAbort st ∨ TablesStopIn rt S s0 st

/-- **The causes that a stop in `layout_of` may have**: for a runtime, the callee's stack, the state where the
run starts, and the stop. -/
abbrev LayoutEnds := Runtime → Nat → MachineState → MachineState → Prop

/-- The one cause of the narrow contract: the stop is at the entry of a failed allocation. -/
def AllocCause : LayoutEnds := fun _ _ _ st ↦ AllocAbort st

/-- **The entry of a failed allocation is one of the causes `Lc`.** -/
abbrev HasAlloc (Lc : LayoutEnds) : Prop := ∀ rt S s0 st, AllocAbort st → Lc rt S s0 st

/-- **`layout_of`'s contract in a run**: from each state `s0`, a call returns with its postcondition or stops for a
`LayoutCause`; or it reaches a state that the run from `s0` does not reach. -/
def LayoutOfRun (rt : Runtime) (S : Nat) : Prop :=
  ∀ s0, LayoutOfFormatTo (fun st ↦ LayoutCause rt S s0 st ∨ ¬ Runs Host.exe s0 st) rt S

end

public section

variable [Host] {rt : Runtime} {S : Nat} {s0 st : MachineState}

/-- Each `LayoutCause` is at a stop entry. -/
theorem LayoutCause.atStop (h : LayoutCause rt S s0 st) : AtStop st :=
  h.elim (fun h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) fun ⟨_, h⟩ ↦ h.1

/-- **`LayoutOfFormatSpec` from the contract in a run**: the run from the call's own entry. -/
theorem LayoutOfRun.format (h : LayoutOfRun rt S) : LayoutOfFormatSpec rt S := fun σ logBc logMem rows m hm ↦
  (eventually_tied (h ⟨m, Kraken.label! layoutOfLabel⟩ σ logBc logMem rows m hm)).mono fun _ h ↦ h.imp_right LayoutCause.atStop

theorem hasAlloc_cause : HasAlloc LayoutCause := fun _ _ _ _ h ↦ .inl h

theorem hasAlloc_alloc : HasAlloc AllocCause := fun _ _ _ _ h ↦ h

/-- **The contract in a run from the contract with one kind of stop**: a failed allocation's entry is a `LayoutCause`. -/
theorem LayoutOfAllocSpec.run (h : LayoutOfAllocSpec rt S) : LayoutOfRun rt S :=
  fun _ σ logBc logMem rows m hm ↦ (h σ logBc logMem rows m hm).mono fun _ h ↦ h.imp_right fun h ↦ .inl (.inl h)

/-- **A contract whose stops in the run from `s0` have the cause `C`**: the stop is inside the call that this run makes,
and it has the cause `C`. -/
theorem callOrStop_cause {C G : MachineState → Prop} {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hC : ∀ st, C st → AtStop st)
    (h : CallOrStop (fun st ↦ C st ∨ ¬ Runs Host.exe s0 st) e P Q) (hG : ∀ st, StopsIn e P Q s0 st → C st → G st) :
    CallOrStop (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) e P Q := fun m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, e⟩
  · refine (eventually_runsBy (R := Returned Q m) (fun _ h' ↦ .inl h') (h m hm)).mono fun st h1 ↦
      h1.1.imp_right fun hs ↦ ?_
    have hc := hs.resolve_right fun hn ↦ hn (hr.trans (h1.2.mono fun _ h ↦ h.elim))
    exact .inl (hG st ⟨hC st hc, m, hm, hr, h1.2⟩ hc)
  · exact .done _ (.inr (.inr hr))

end

#guard_axioms LayoutCause.atStop
#guard_axioms LayoutOfRun.format
#guard_axioms LayoutOfAllocSpec.run
#guard_axioms callOrStop_cause

end ProverAsm.Contract.Prove.EntryImage
