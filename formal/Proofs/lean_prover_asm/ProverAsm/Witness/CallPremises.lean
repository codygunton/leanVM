module

public import ProverAsm.Witness.CallCode
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.CallInput
public import ProverAsm.Witness.Place.Entry
import ProverAsm.Heavy

/-!
# The premises of the end theorem on the code, the library and the input, on one host, under one condition

`CodeSide` lists the premises of `prove_published_of_execute` that do not speak of the state at the call, and the facts
of the host that a state needs (`HostFacts`, `ThreadFacts`, `CallWindows`). `code_side` is conditional: IF the contract
of `TOPOLOGY`'s setup holds at 64 bytes of stack, they hold on the host of `Place/All.lean`.

**What this does not show.** No witness of that condition at 64 bytes is supplied: `topologyInit_witness`
(`Runtime/LibcWitness/Pinned/TopoStop.lean`) needs 1088. So it is open whether these premises can hold together at this
budget. It is one modeled host: the
library is not glibc, `drain` is run by one thread, and the contract of `POOL`'s setup is empty for this runtime. So it
speaks of warm calls only, and not of a cold run. It gives no state at the call, it does not have the contract of the
random keys that the end theorem also asks for, and it says nothing of a run that returns.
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
  df : DfKept
  getenv : GetenvDbgProfSpec (pooled (wrt 64)) 64
  host : HostFacts G C
  threads : ThreadFacts C
  windows : CallWindows

attribute [local instance] Place.All.host

/-- **Conditional**: if the contract of `TOPOLOGY`'s setup holds at 64 bytes of stack (`hT`), these premises hold on the
host of all pinned functions. No witness of `hT` is supplied. -/
theorem code_side (hT : TopologyInitSpec (wrt 64) 64 tbP) :
    CodeSide Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) where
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
  runtime Sw off := host_runtime (Nat.le_refl 64) hT Sw off
  df := Place.All.host_dfKept
  getenv := Place.All.host_getenv _ _
  host := Place.Entry.host_facts
  threads := Place.Entry.thread_facts
  windows := Place.All.host_windows

/-- **The premises on the input hold**: it is valid, the rate is one of the four, and the statement's executor halts. -/
theorem input_side : ProverAsm.Statement.ValidInput EntryLoaded.wInput ∧
    (1 ≤ EntryLoaded.wInput.rho ∧ EntryLoaded.wInput.rho ≤ 4) ∧
    ∃ ex, LeanVM.Prover.Exec.execute EntryLoaded.wInput.prog EntryLoaded.wInput.input EntryLoaded.wInput.adv = .ok ex :=
  ⟨CallInput.valid_input, CallInput.rate_ok, CallInput.executes⟩

end

#guard_axioms code_side
#guard_axioms input_side

end ProverAsm.Witness.CallPremises
