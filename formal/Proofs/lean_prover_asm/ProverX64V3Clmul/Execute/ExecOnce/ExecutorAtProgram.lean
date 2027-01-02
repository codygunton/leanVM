module

public import ProverX64V3Clmul.Execute.ExecOnce.CallChain
public import ProverX64V3Clmul.Execute.ExecOnce.OnceStages
public import ProverX64V3Clmul.Execute.ExecOnce.OnceVec
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# The executor in one given execution of a Rust caller's call of `cpu::prove` (x86-64)

The premise on the caller is `ProgramCall`: a `Program` is in memory, and `cpu::prove` is called. `r` is one execution from its entry (`Trace`). The input is valid with a rate of 1 to 4, the statement's executor halts, and no instruction's hints look at more than `2 ^ 30 - 8` cells (`eventsFit`). **`executor_at_program`** says of `r` (`ExecutorAtProgram`):

- `arrival`: `r` comes to the first call of `execute_once`, with its precondition (`OwnOnce`) and a new `Vec` for the lanes: capacity 0, pointer 8, length 0. It is the first arrival there (`FirstOnce`), and no stop can come before it. From this call on `r` comes to the call of `segments::run` with the model's plan and first state, to the first walk, to the first dispatch and its join, and to each pass of the model's run (`OnceStages`);
- `run`: `r` has a place up to which its own states have the whole call in order (`CallsOnOf`): the first call of `execute_once`, all passes of `segments::run` with each walk, launch and join, the second call if the first has no result, and the steps of `prove_execution` to 2658; or a stop in the place of one of them. `stops`: which stops there are.

The C entry and its `start` do not run, and there is no return with an error before the executor. The layout of the program is a parameter (`CallShape`).

**The stops.** A failed allocation, or, only if the pool is not set up at the entry, an end inside a call of the setup of `TOPOLOGY` (in `Et`) or of `POOL` (in `Ep`), before this call returns. **`executor_at_program_warm`**: if the pool is set up, a failed allocation is the only stop. A failed allocation may be later than the states that a part names.

**Random bytes.** `start` does not run, so its request for random bytes is not in this call. By reading, the setup of `TOPOLOGY` (`perf_cores`) makes one itself, if it runs and the thread's `KEYS` are not drawn. Its contract (`TopologyInitSpec`), a premise, has a named end for a request that does not return (`TopologyInitEnd`).

**What is asked of the caller**: `ProgramCall`; and that the blocks `Lw` that the witness's vectors own are live and off what the call writes (`owned Lw`). That a real caller has it is not proved.

**Not said**: an input on which the statement's executor fails; a stack that is too large, which `run` has as the return of `prove_execution` with its error; anything after 2658; that a named state other than the first call of `execute_once` is the first at its address.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CanEach Met OrOff Runs SetupsEnd Steps Trace namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (CpuProvePreGot StartProgram cpuProveLabel)
open scoped List

@[expose] public section

/-- **The executor in the execution `r` of a call of `cpu::prove` from the context `b`**, with the program `program` in the blocks `bl`. `Et`, `Ep`: the ends inside the setups of `TOPOLOGY` and `POOL`. In `run` they are taken with a state that `r` does not have (`OrOff`); `stops` says that this does not occur on the list. -/
structure ExecutorAtProgram [CallShape] [Host] (Et Ep : MachineState → Prop) (Block : Type) (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off cd S kp kw k ks ke : Nat) (H : BitVec 64 → Prop)
    (x : ProverAsm.Statement.Input) {ex : Execution x.prog} (Rp : ReplayFacts x.prog x.input ex) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop where
  arrival : ∃ w n, FirstOnce r kp kw 0 w n ∧ (r n).pc = Kraken.label! executeOnceLabel ∧ OwnOnce b tb off (S + segRunFrame + frameSize) (fun _ ↦ H) x program bl b.σ₀ b.m0 bl true (r n).data ∧
    ProverAsm.Statement.TranscriptTier.VecHdrAt (r n).data.dmem (reg (r n).data .r9) ⟨0, 8⟩ 0 ∧ OnceStages Et Ep b tb off S k ks ke (fun _ ↦ H) x program b.σ₀ b.m0 (r n).data r n
  run : ∃ (m1 : ProverAsm.Model.Execute.Mem GPow) (y : WalkState GPow) (es : List Emit), SerialRun x program m1 y es ∧ ∃ n, Met r (fun L ↦
    CallsOnOf namedLeg true .alloc (fun q ↦ AtStop q ∨ OrOff (ColdEnd b Et) r q ∨ OrOff (ColdEnd b Ep) r q) (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) AllocCause Block PagesOf b tb off cd S k ks ke (fun _ ↦ H) x Rp program y es bl b.σ₀ b.m0 L [⟨b.m0, Kraken.label! cpuProveLabel⟩] ∧
    -- `stops`
    ∀ q ∈ L, RunStop .alloc (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) AllocCause (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q → ColdOrAbort Et Ep b tb off q ∨ PoolUninit b.m0.dmem ∧ BuildSetupStop Ep b tb off cd q) n

end

public section

variable [Host] {rt : Runtime} {T kp : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List HeapBlock} {tb : BitVec 64} {off Sw S Sc cd kw k ks ke : Nat}
  {H : BitVec 64 → Prop} {m : MachineData} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {r : Nat → MachineState}

/-- With the pool set up at the entry, a stop is a failed allocation. -/
theorem ColdOrAbort.warm {Et Ep : MachineState → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {q : MachineState} (h : ColdOrAbort Et Ep b tb off q) (hu : ¬ PoolUninit b.m0.dmem) : AllocAbort q := h.resolve_right fun h ↦ hu h.1

/-- **The executor in one given execution of a Rust caller's call of `cpu::prove`**, for any ends `Et`, `Ep` of the two setups. `T`: the stack below the call. -/
theorem executor_at_program [shape : CallShape] {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkw : Placed ExecuteExecuteWith.code kw) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hpre : CpuProvePreGot (owned Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (owned Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- Only where the pool is not set up at the call: the ends of the two setups that are allowed, or a state that is at no place of `r`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorAtProgram Et Ep Block r (progCtx kp rt T σ m) tb off cd S kp kw k ks ke H x Rp program bl := by
  have b2 := B.once
  have hpc : Kraken.label! cpuProveLabel = Host.addrOf kp := hkp.label (j := 0) rfl
  let b := progCtx kp rt T σ m
  have hc : r 0 = ⟨m, Kraken.label! cpuProveLabel⟩ := h0.trans (by rw [hpc])
  have hN' : PoolUninit b.m0.dmem → SetupsEnd (OrOff (ColdEnd b Et) r) (OrOff (ColdEnd b Ep) r) b.rt tb off := fun hu ↦ by
    have e : ∀ E : MachineState → Prop, ColdEnd b E = E := fun E ↦ funext fun _ ↦ propext (and_iff_right hu)
    rw [e, e]
    exact hN hu
  have A0 : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (fun _ ↦ H) x σ program bl m := I.atProve hM kp
  have hs := publish_start I.pre I.shared I.apart hρ L.path
  refine ⟨?_, ?_⟩
  · -- the first arrival at `execute_once`
    obtain ⟨w, n, hF, -, hO, hp⟩ := first_once_of (V := publishVocab tb off σ m m.dmem) (Z := callMine T m) (Sc := T - 1024) (So := S + segRunFrame + frameSize) hkp hkw hpl hρ hpre ⟨tabled_start hs.shared.1, hs.shared.2⟩ hin
      I.shared.hole (fun q hq ↦ I.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (by omega) (by omega) hr hc
    obtain ⟨p1, p2⟩ := hp.own hLw
    have hn : r n = ⟨(r n).data, Kraken.label! executeOnceLabel⟩ := by rw [← hO.pc]
    have A : OwnOnce b tb off (S + segRunFrame + frameSize) (fun _ ↦ H) x program bl σ m bl true (r n).data := ⟨hM, I.shared, hpc ▸ .refl _, hs, I.loaded, I.tables, p1, p2, hc ▸ hn ▸ hr.runs (Nat.zero_le n)⟩
    exact ⟨w, n, hF, hO.pc, A, first_once_vec (V := publishVocab tb off σ m m.dmem) (Z := callMine T m) (Sc := T - 1024) (So := S + segRunFrame + frameSize) hkp hkw hpl hρ hpre ⟨tabled_start hs.shared.1, hs.shared.2⟩ hin
      I.shared.hole (fun q hq ↦ I.shared.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (by omega) (by omega) hr hc hF hO.pc, stages_of_own (b := b) hfit hN' hl hm hpl hks hke L B hge h1 h2 h3 hv hex A hr hbase h0 hn⟩
  · -- the whole call
    obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv hM hex
    have calls := calls_of_call_in (μ := .each) (ws := true) (md := .alloc) (Block := Block) (b := b) (W := fun q ↦ AtStop q ∨ OrOff (ColdEnd b Et) r q ∨ OrOff (ColdEnd b Ep) r q) (N := PagesOf) hasAlloc_alloc (fun _ _ h ↦ h) hfit
      (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hN' hl hm hcd hpl hks hke L E B hge h1 h2 h3 hv hρ hex Rp hparts A0 hs I.loaded I.tables hpre hin hLw hser (D := [])
    obtain ⟨n, a1, L', a2, h⟩ : ∃ n, Met r _ n := CanEach.met (t := r) (i := 0) (by rw [h0]; exact fun hb T M st g1 g2 g3 ↦ calls hb T M st g1 g2 ((List.sublist_append_right _ _).trans (hpc ▸ g3))) hr hbase
    refine ⟨m1, y, es, hser, n, a1, L', a2, h, fun q hq hs ↦ ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, r i = q := by
      rcases List.mem_cons.1 (names_mem a2 hq) with rfl | h
      · exact ⟨0, rfl⟩
      · obtain ⟨i, -, h⟩ := List.mem_map.1 h
        exact ⟨i, h⟩
    rcases hs.allocOnly with h | h | ⟨m, Si, h1, σ, T, h, h2⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (setupStop_on h))
    · exact .inr ⟨h.on.1, m, Si, h1, σ, T, h.on.2, h2⟩

/-- **The same where the pool is set up at the call**: no end inside a setup is allowed, so each stop is a failed allocation (`ColdOrAbort.warm`). -/
theorem executor_at_program_warm [shape : CallShape]
    -- The pool was set up before this call.
    (hpool : ¬ PoolUninit m.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hkw : Placed ExecuteExecuteWith.code kw) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, and the program is the input's. `Lw`: the blocks that the witness's vectors own.
    (I : ProgramCall shape rt T σ x program bl tb off H m) (hM : StartProgram x program) (hpre : CpuProvePreGot (owned Lw) rt T σ x program bl x.rho m)
    (hin : InputsOff (owned Lw) H (fun _ ↦ False) T σ program bl m) (hLw : ∀ c ∈ Lw, c ∈ σ.live) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ExecutorAtProgram (fun _ ↦ False) (fun _ ↦ False) Block r (progCtx kp rt T σ m) tb off cd S kp kw k ks ke H x Rp program bl :=
  executor_at_program hfit hl hm hkp hcd hkw hpl hks hke L E B hge h1 h2 h3 I hM hpre hin hLw hv hρ hr hbase h0 (fun hu ↦ absurd hu hpool) hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_at_program
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.executor_at_program_warm
