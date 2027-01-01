module

public import ProverAsm.Witness.CallCode
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.CallInput
public import ProverAsm.Witness.Place.Entry
import ProverAsm.Heavy

/-!
# The premises of the end theorem on the code, the library and the input, on one host

`CodeSide` lists the premises of `prove_published_of_execute` that do not speak of the state at the call, and the facts
of the host that a state needs (`HostFacts`, `ThreadFacts`, `CallWindows`). `code_side` is conditional: IF the contract
of `TOPOLOGY`'s setup holds at 64 bytes of stack, they hold on the host of `Place/All.lean`. No witness of that condition
at 64 bytes is supplied: `topologyInit_witness` (`Runtime/LibcWitness/Pinned/TopoStop.lean`) needs 1088. So it is open
whether these premises can hold together at this budget.

`CodeSideAt B` lists the same premises with `B` bytes for the runtime. `code_side_at`: from `B = 1088` on they hold on that
host, with no contract as a premise.

**What this does not show.** It is one modeled host: the library is not glibc, `drain` is run by one thread, and the
contract of `POOL`'s setup is empty for this runtime. So it speaks of warm calls only, and not of a cold run: with
`TOPOLOGY` fresh this host always stops. It gives no state at the call, it does not have the contract of the random keys
that the end theorem also asks for, and it says nothing of a run that returns.
-/

namespace ProverAsm.Witness.CallPremises

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.CallHost ProverAsm.Witness.CallCode

public section

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

/-- **The premises of the end theorem that do not speak of the state at the call**, for the runtime of a process that has
its pool, at the thread's block `tbP`, and the facts of the host that a state needs. -/
structure CodeSide [Host] (G C : Label → Nat) : Prop where
  list : ListPlaced
  more : MorePlaced
  prove : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k
  execution : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ProverX64V3Clmul.Execute.ExecOnce.ExecLink
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  runtime : ∀ Sw off, RuntimeContracts (pooled (wrt 64)) 64 Sw tbP (tbP + addrOf workerIdDtpoffLabel) off
  df : ∀ off, ProverX64V3Clmul.DispKit.LibDf (pooled (wrt 64)) 64 tbP off
  getenv : GetenvDbgProfSpec (pooled (wrt 64)) 64
  host : HostFacts G C
  threads : ThreadFacts C
  windows : CallWindows

/-- The part that does not speak of the runtime's budget, on the model host. `df` is a fact of that host, whose library has no `std`: no end theorem takes it. -/
structure HostSide [Host] (G C : Label → Nat) : Prop where
  list : ListPlaced
  more : MorePlaced
  prove : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k
  execution : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ProverX64V3Clmul.Execute.ExecOnce.ExecLink
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  df : DfKept
  host : HostFacts G C
  threads : ThreadFacts C
  windows : CallWindows

/-- **The premises of `CodeSide`, with `B` bytes of stack for the runtime** (`CodeSide` has 64). -/
structure CodeSideAt [Host] (B : Nat) (G C : Label → Nat) : Prop extends HostSide G C where
  runtime : ∀ Sw off, RuntimeContracts (pooled (wrt B)) B Sw tbP (tbP + addrOf workerIdDtpoffLabel) off
  libDf : ∀ off, ProverX64V3Clmul.DispKit.LibDf (pooled (wrt B)) B tbP off
  getenv : GetenvDbgProfSpec (pooled (wrt B)) B

attribute [local instance] Place.All.host

/-- The host of all pinned functions has the part without the budget. -/
theorem host_side : HostSide Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) where
  list := Place.Lists.list_placed
  more := Place.Lists.more_placed
  prove := Place.Lists.proveFns_placed
    (ProverX64V3Clmul.Prove.LeanvmProverProve.entryLabel, ProverX64V3Clmul.Prove.LeanvmProverProve.code)
    (List.mem_of_getElem? (i := 10) rfl)
  execution := Place.Lists.proveFns_placed
    (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, ProverX64V3Clmul.Prove.CpuProveExecution.code)
    (List.mem_of_getElem? (i := 1) rfl)
  link := build_run_link Place.Entry.host_facts Place.All.host_windows
  secs := layout_secs Place.Entry.host_facts
  exec := exec_link Place.All.host_windows
  tables := tables_pos Place.All.host_windows
  df := Place.All.host_dfKept
  host := Place.Entry.host_facts
  threads := Place.Entry.thread_facts
  windows := Place.All.host_windows

/-- **From 1088 bytes on these premises hold on the host of all pinned functions**, with no contract as a premise. -/
theorem code_side_at {B : Nat} (hB : 1088 ≤ B) :
    CodeSideAt B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) :=
  { host_side with
    runtime := host_runtime_at (Nat.le_refl B) hB
    libDf := fun off ↦ .of_contracts host_side.df (host_runtime_at (Nat.le_refl B) hB 0 off)
    getenv := Place.All.host_getenv _ _ }

/-- **Conditional**: if the contract of `TOPOLOGY`'s setup holds at 64 bytes of stack (`hT`), these premises hold on the
host of all pinned functions. No witness of `hT` is supplied. -/
theorem code_side (hT : TopologyInitSpec (wrt 64) 64 tbP) :
    CodeSide Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) :=
  { host_side with
    runtime := host_runtime (Nat.le_refl 64) hT
    df := fun off ↦ .of_contracts host_side.df (host_runtime (Nat.le_refl 64) hT 0 off)
    getenv := Place.All.host_getenv _ _ }

/-- **The premises on the input hold**: it is valid, the rate is one of the four, and the statement's executor halts. -/
theorem input_side : ProverAsm.Statement.ValidInput EntryLoaded.wInput ∧
    (1 ≤ EntryLoaded.wInput.rho ∧ EntryLoaded.wInput.rho ≤ 4) ∧
    ∃ ex, LeanVM.Prover.Exec.execute EntryLoaded.wInput.prog EntryLoaded.wInput.input EntryLoaded.wInput.adv = .ok ex :=
  ⟨CallInput.valid_input, CallInput.rate_ok, CallInput.executes⟩

end

#guard_axioms code_side
#guard_axioms code_side_at
#guard_axioms input_side

end ProverAsm.Witness.CallPremises
