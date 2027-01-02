module

public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.CallInput
public import ProverAsm.Witness.ColdLibFacts
public import ProverAsm.Witness.ColdLibHolds
public import ProverAsm.Witness.FirstEntry
public import ProverX64V3Clmul.Execute.ExecOnce.EndsAtCall
public import ProverX64V3Clmul.Execute.ExecOnce.ExecutionPath
public import ProverX64V3Clmul.Execute.ExecOnce.PoolOnCall
public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
import ProverAsm.Contract.Prove.RunCode
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverX64V3Clmul.Runtime.TraceBack
import ProverX64V3Clmul.Trace.Append.Seg
import ProverAsm.Heavy

/-!
# The premises at Prove's entry on one execution, with the calls that ask for random bytes, on one host (x86-64)

`EntryPremises` lists the premises that the end theorems on one given execution of Prove share, all but the replay of the statement's execution (`replayParts_of_execute` of the package `prover_end` gives it for each input):
`p05_call`, `pool_at_prove_run`, `prove_execution_path`, `publication_ends_run`, and `publication_ends` with the premises on `start` and on the setups that these give. The examples below derive each of them from it.

- **`cold_entry`**: they hold together, with no premise, on `ColdLib.host2` at the first call of a process, for an input on which the executor halts;
- `hrkCalls_of_lib`: on each host with the model library, its five functions for the random bytes return as `HrkCalls` asks.

**It is a consistency example on a model library**, as `Witness/ColdCall.lean`: no real process, one input of one instruction, no thread is made. The execution is some one that exists (`trace_exists`). That it returns, or which end it has, is not said.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Runtime.Hrk (HrkCalls HrkCallsOn PathMaskAt pathMask)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (PoolOwn TopoOwn Trace trace_exists)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises at Prove's entry on one execution `T`.** -/
structure EntryPremises [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop) (tb : BitVec 64) (off Sw S Sc ke kp k ks kw : Nat) (t : Option ProverX64V3Clmul.Hints.GPowHdr)
    (T : Nat → MachineState) (eno : BitVec 64) (V : Hrk.Seen) : Prop where
  fits : ProverAsm.Model.Segments.eventsFit x.adv = true
  list : ListPlaced
  more : MorePlaced
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke
  cpuProve : Placed ProverX64V3Clmul.Prove.CpuProve.code kp
  once : Placed ExecuteExecuteOnce.code k
  segments : Placed SegmentsRun.code ks
  walk : Placed ExecuteMem.code kw
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ExecLink
  objects : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0
  library : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off
  getenv : GetenvDbgProfSpec b.rt b.rt.budget
  claimStack : b.rt.budget + 6128 ≤ Sc
  workerStack : Sc + SegRun.workerFrame ≤ Sw
  callerStack : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame
  legal : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t
  kept : ∀ q, M q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q
  valid : ProverAsm.Statement.ValidInput x
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4
  trace : Trace T
  base : (T 0).data.fsBase = Host.tp
  entry : T 0 = ⟨b.m0, Host.addrOf b.k⟩
  random : HrkCallsOn T b.rt b.rt.budget eno V
  mask : PathMaskAt b.m0.dmem
  tables : addrOf gPowTablesLabel ≠ 0

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc ke kp k ks kw : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {T : Nat → MachineState} {eno : BitVec 64} {V : Hrk.Seen}

/-! ## They are the premises of the end theorems -/

example (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) := fun {Block C₀ szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  p05_call (Block := Block) (C₀ := C₀) h.list h.more h.prove h.execution h.link E h.exec h.objects h.library h.getenv h.claimStack h.workerStack h.callerStack ⟨h.legal.hyp.align, h.legal.hyp.df⟩ h.legal h.kept h.valid h.rate h.trace h.base h.entry h.random h.mask h.tables

example (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  pool_at_prove_run (Block := Block) h.fits h.list h.more h.prove h.execution h.cpuProve h.link E h.exec h.objects h.library h.getenv h.claimStack h.workerStack h.callerStack ⟨h.legal.hyp.align, h.legal.hyp.df⟩ h.legal h.kept h.valid (Nat.lt_of_le_of_lt h.rate.2 (by decide))
    h.trace h.base h.entry h.random h.mask h.tables

example (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  prove_execution_path (Block := Block) h.fits h.list h.more h.prove h.execution h.cpuProve h.once h.segments h.walk h.link E h.exec h.objects h.library h.getenv h.claimStack h.workerStack h.callerStack ⟨h.legal.hyp.align, h.legal.hyp.df⟩ h.legal h.kept h.valid
    (Nat.lt_of_le_of_lt h.rate.2 (by decide)) h.trace h.base h.entry h.random h.mask h.tables

example (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) := fun {Block szs secs p q v} (E : LayoutSecs szs secs p q v) ↦
  publication_ends (Block := Block) (Et := TopoOwn T b.rt tb) (Ep := PoolOwn T b.rt tb off) h.fits h.list h.more h.prove h.execution h.cpuProve h.link E h.exec h.objects h.library h.getenv h.claimStack h.workerStack h.callerStack ⟨h.legal.hyp.align, h.legal.hyp.df⟩ h.legal h.kept h.valid
    (Nat.lt_of_le_of_lt h.rate.2 (by decide)) h.trace h.base h.entry (startOnTrace_calls h.list h.library h.tables h.trace h.base h.random h.legal.image h.mask) fun _ ↦ setupsEnd_run h.trace h.base h.library

/-- The walk's code is one of the ingested functions. -/
theorem walk_of_list (hl : ListPlaced) : ∃ i, Placed ExecuteMem.code i :=
  hl (ExecuteMem.entryLabel, ExecuteMem.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 16) rfl⟩)

/-! ## The random bytes -/

omit [Host] in
/-- The model runtime owns the bump word. -/
theorem ownsBump (B : Nat) : OwnsBump (wrt B) := fun _ _ ⟨_, h⟩ ↦ ⟨fun i hi ↦ h.bump.1 i (by omega), fun i hi ↦ h.ownBump i (by omega)⟩

/-- **The model library answers each request for random bytes.** -/
theorem hrkCalls_of_lib {N : Names} (hdf : DfKept) (he : ∃ i, Placed entropyCode i) (hl : ∃ i, Placed (libcOf N) i) (B S : Nat) : HrkCalls (wrt B) S bumpW seenE := by
  obtain ⟨_, he⟩ := he
  obtain ⟨_, hl⟩ := hl
  have hs : Placed syscallCode _ := ProverX64V3Clmul.Trace.Append.Placed.infix hl (in_libc (i := 16) (b := sysc) rfl) (by simp [syscallCode])
  exact (hrkLibc_of hdf he (ownsBump B) S (syscall_spec hdf hs S bumpW)).calls

/-- The image's bytes of the path's constant are at the entry of a legal call. -/
theorem pathMask_of_legal {cell : BitVec 64} (h : LegalCall b x R tb cell off M t) : PathMaskAt b.m0.dmem := (h.image.file.table (".LCPI1124_0", pathMask) (by decide +kernel)).1

end

attribute [local instance high] host2

theorem entropy2 : ∃ i, Placed entropyCode i := more_in (LibHost.infix_right (LibHost.infix_left (LibHost.self_infix _)))

/-- **The premises at Prove's entry hold together at a first call**, with no premise. `Sl`: the stack that the C library's functions need, at most 400 bytes. -/
theorem cold_entry {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw S Sc ke kp k ks kw T,
    EntryPremises b wInput R M tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw S Sc ke kp k ks kw none T bumpW seenE ∧ (∃ ex, wInput.execution = .ok ex) ∧ b.rt = wrt (Sl + 1312) ∧
      ∃ k0, b = bF k0 (Sl + 1312) Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := by
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := Sl) (lib := 0) (by omega) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := prove2
  obtain ⟨ke, hke⟩ := execution2
  obtain ⟨_, hkp⟩ := (runCode list2 more2 hke).cpuProve
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, -⟩ := execFns_of_listPlaced list2 more2
  obtain ⟨_, h3⟩ := walk_of_list list2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI, hO, hM⟩ := premisesF (B := B) hostFacts2 hX hk
  obtain ⟨Sc, hL, c1, c2, c3⟩ := proveLibraryDf_of_stacks (T := 130160) hR (.of_contracts dfKept2 hR) (show max (B + 128448) (2 * B + 9936) ≤ 130160 by omega) hSw
  obtain ⟨T, hT, hT0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨(bF k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).m0, Host.addrOf k⟩
  exact ⟨bF k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), _, _, Sw, _, Sc, ke, _, _, _, _, T, {
    fits := by decide +kernel
    list := list2
    more := more2
    prove := hk
    execution := hke
    cpuProve := hkp
    once := h1
    segments := h2
    walk := h3
    link := build_run_link hostFacts2 windows2
    secs := layout_secs hostFacts2
    exec := exec_link windows2
    objects := hO
    library := hL
    getenv := getenv2 _ _
    claimStack := c1
    workerStack := c2
    callerStack := c3
    legal := hI
    kept := hM
    valid := CallInput.valid_input
    rate := CallInput.rate_ok
    trace := hT
    base := by rw [hT0]; rfl
    entry := hT0
    random := (hrkCalls_of_lib dfKept2 entropy2 libc_in B B).on hT (by rw [hT0]; rfl)
    mask := pathMask_of_legal hI
    tables := tables_pos windows2 }, CallInput.executes, congrArg wrt hB, k, hB ▸ rfl⟩

end

#guard_axioms hrkCalls_of_lib
#guard_axioms cold_entry

end ProverAsm.Witness.ColdCall
