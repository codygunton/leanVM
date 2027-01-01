module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.CallInput
public import ProverAsm.Witness.ColdLibFacts
public import ProverAsm.Witness.ColdLibHolds
public import ProverAsm.Witness.FirstEntry
import ProverAsm.Heavy

/-!
# The premises of the end theorem at a first call, on one host, but the contract of the random keys (x86-64)

`ColdPremises` lists the premises of `prove_published_of_execute` (package `prover_end`) in its order, without `hrk : RandomStateMasked`. `cold_premises`: they hold together,
with no premise, on `ColdLib.host2` at the first call of a process: no pool, `TOPOLOGY` not detected, `TABLES` not built.

**It is a consistency example on a model library**, and shows less than its list may suggest:

- **`hrk` is not in it.** Nothing here says that it can be met beside these premises.
- **It is no cold start that succeeds.** On this host `TOPOLOGY`'s setup stops when it is fresh, and `pthread_attr_init` refuses, so no thread is asked for. Both are allowed ends of the contracts.
- Two pinned functions with no ingested code are stand-ins that jump to `abort`; `drain` is run by one thread; the library is not glibc.
- It is one state and an input of one instruction. It says nothing of a real process.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.Execute.ExecOnce

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises of `prove_published_of_execute`, in its order, but `hrk`**, the contract of the random keys. -/
structure ColdPremises [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop) (tb cell : BitVec 64) (off Sw cd : Nat)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) : Prop where
  list : ListPlaced
  more : MorePlaced
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ExecLink
  objects : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  runtime : RuntimeContracts b.rt b.rt.budget Sw tb cell off
  df : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off
  getenv : GetenvDbgProfSpec b.rt b.rt.budget
  stack : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S
  worker : b.rt.budget + 51888 ≤ Sw
  legal : LegalCall b x R tb cell off M t
  kept : ∀ q, M q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q
  valid : ProverAsm.Statement.ValidInput x
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4
  halts : ∃ ex, LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex

attribute [local instance high] host2

/-- **All premises of the end theorem but `hrk` hold together at a first call**, with no premise. `Sl`: the stack that the C library's functions need, at most 400 bytes.
What this does not show is in the module's text. -/
theorem cold_premises {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw cd, ColdPremises b wInput R M tbP (tbP + addrOf workerIdDtpoffLabel)
    (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw cd none ∧ PoolUninit b.m0.dmem ∧ b.rt.budget = Sl + 1312 := by
  obtain ⟨_, Sc, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := Sl) (lib := 0) (by omega) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := prove2
  obtain ⟨cd, hcd⟩ := execution2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI, hO, hM⟩ := premisesF (B := B) hostFacts2 hX hk
  refine ⟨bF k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), _, _, Sw, cd, ⟨list2, more2, hk, hcd, build_run_link hostFacts2 windows2, layout_secs hostFacts2,
    exec_link windows2, hO, tables_pos windows2, hR, .of_contracts dfKept2 hR, getenv2 _ _, ?_, hSw, hI, hM, CallInput.valid_input, CallInput.rate_ok, CallInput.executes⟩, ?_, hB⟩
  · show max (B + 128448) (2 * B + 9936) ≤ 130160
    omega
  · exact (firstF hostFacts2 hX).once (poolLabel, 8) (by decide +kernel)

end

#guard_axioms cold_premises

end ProverAsm.Witness.ColdCall
