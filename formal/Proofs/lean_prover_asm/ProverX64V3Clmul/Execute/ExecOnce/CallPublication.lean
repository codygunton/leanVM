module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishedAt
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverAsm.Heavy

/-!
# From a call of `cpu::prove` in one given execution to the published run, and the way to it (x86-64)

**`call_publication`**: the execution `r` (`Trace`) is at `cpu::prove`'s entry at its place `c`, with what a caller owes there; the input is valid, its hints fit, the rate is 1 to 4 and the statement's executor halts. From `c` on `r` comes to the published run and on (`CallPublication`), or to a listed stop with no published run before it. The caller is any: Prove, or a Rust caller with the
program in memory.

The places `c ≤ p ≤ d ≤ z` of `r` are the call, 23 with the published run, 69 of `prove_execution` with it, and 118 with the build's arguments or 112 with the range error; and three clauses say how `r` went from one to the next (`Own`):

- from `cpu::prove`'s entry to 23, each state is at an instruction of `cpu::prove` before 23, or between the entry of `execute_with` and a return of it to 23;
- from 23 to 69, each state is at an instruction of `cpu::prove` before 67 or of `prove_execution` before 69, or between the entry of `memcpy` and a return of it to 31;
- from 69 to 118 or 112, each state is at an instruction of `prove_execution` before 112, or between the entry of `layout_of` and a return of it to 104. If the run stops inside `layout_of`, this clause is for the way to its entry, and `r` has not returned from it (`LayoutStop`).

So outside these three intervals no state before `p`, `d` or `z` is at the target's address (`not_inBody`), and none is at a return of `cpu::prove` or of `prove_execution`, which are later in their code.

**The number of pages** is a parameter of `CallPublication` (`N`). The theorem is for `PagesOf`: the serial run's number, or one more if its cells fill their last page. `PagesExact` is the other form: the serial run's number alone. No theorem here has it.

**Not said**: anything of the addresses inside one of the three intervals. A callee's contract says that the call comes to a return where its postcondition holds. It does not say which addresses the callee runs through, nor that this return is its first one. For 23 an earlier return is the target itself.
So this is not the first arrival among all states of `r`. `FirstArrivals` is the text of that, a definition that no theorem here has. What follows 118 and 112. Anything of an input on which the executor does not halt.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt LayoutOwn)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CallOrStop first_unless OrOff Runs SetupStopOf SetupsEnd Trace)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)


@[expose] public section

/-- **A listed stop on the way to the published run**: a failed allocation, or an end inside a setup of `TOPOLOGY` (`Et`) or `POOL` (`Ep`) of the call of Prove from `b`. -/
def ListedStop [Host] (Et Ep : MachineState → Prop) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (q : MachineState) : Prop := AllocAbort q ∨ SetupStopOf Et Ep b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ q

/-- The other form for the number of pages: exactly the serial run's. `program_words_exact` has it for a program that meets a condition. By reading, it does not hold for each program whose cells fill their last page. -/
def PagesExact {Block : Type} (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)) (P : Nat) : Prop := P = e.mem.pages

/-- **What the execution `r` came to from its place `c` on, where it calls `cpu::prove` with the state `m`**, on the program `program` in the blocks `bl` with the runtime at `σ`. All states are named by their places in `r`.

- `published`: the published run at the places `p`, `d` and `z` (`PublishedAt`); `z` is 118, the range error at 112, or a failed allocation inside `layout_of`. `clean`: no state from `c` to `z` is a failed allocation or an end of a setup;
- `stopped`: the first state from `c` on that is a failed allocation or an end inside a setup, at the place `n`. For a setup that never returns this is the setup's entry; its stop comes later (`own` of `OwnEnd`). `before`: `r` has not come to the end `z` of a published run up to `n`. So a stop after 118 or 112 is not one. Nothing is said of 23 before it. -/
inductive CallPublication [CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Et Ep : MachineState → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c : Nat) : Prop
  | published {p d z : Nat} (run : PublishedAt r Block N Ly kp ke b tb off x σ program bl m c p d z) (clean : ∀ j, c ≤ j → j < z → ¬ ListedStop Et Ep b tb off (r j))
  | stopped {n : Nat} (order : c ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : ∀ j, c ≤ j → j < n → ¬ ListedStop Et Ep b tb off (r j)) (before : ∀ p d z, PublishedAt r Block N Ly kp ke b tb off x σ program bl m c p d z → n < z)

/-- **The first arrival of `r` at `z` from `c`**: no state between is at an address of `exits` or at a stop entry, a call's own states among them. **This is a text, not a theorem**: for a place after a call it needs the addresses that the call runs through. -/
def FirstArrival [Host] (r : Nat → MachineState) (exits : List Int64) (c z : Nat) : Prop := ∀ j, c ≤ j → j < z → (r j).pc ∉ exits ∧ ¬ AtStop (r j) ∧ ¬ ProverAsm.Statement.AtAllocFailure (r j)

/-- **The three first arrivals that the text of the publication asks for**: 23 at `p` from `cpu::prove`'s entry `c`, 69 at `d` from there, and 118 or 112 at `z` from there. `m`: the state at `c`, whose return address is Prove's. No theorem here has it. -/
def FirstArrivals [Host] (r : Nat → MachineState) (kp ke : Nat) (m : MachineData) (c p d z : Nat) : Prop :=
  FirstArrival r [retOf m, Host.addrOf (kp + 23)] c p ∧ FirstArrival r [Host.addrOf (ke + 69), retOf m, Host.addrOf (kp + 67)] p d ∧
    FirstArrival r [Host.addrOf (ke + 118), Host.addrOf (ke + 112), retOf m, Host.addrOf (kp + 67)] d z

end

public section

section
variable {x : Input} {tb : BitVec 64} {off Sw S Sc : Nat} {Block : Type} {Et Ep : MachineState → Prop}

/-- **The contract of `execute_with` with the serial run, on any host**: from the placed code, the state at `cpu::prove`'s entry, the library's contracts and the ends `Et`, `Ep` of the two setups. A stop is a failed allocation or an end inside a setup of a run from `s0`, or it is a state that no run from `s0` reaches. -/
theorem executor_any [CallShape] [H : Host] {rt : Runtime} {S0 T ko kx kg kh : Nat} (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hkx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx) (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code ko)
    (hps : Placed SegmentsRun.code kg) (hkm : Placed ExecuteMemMem.code kh) (hvar : ∃ k, Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k) (hget : ∃ k, Placed ProverX64V3Clmul.Runtime.Getenv0.code k) (c1 : OnceCode) (c2 : ProverX64V3Clmul.Execute.SegRun.Top.SegRunPlaced) (c3 : ExtraPlaced)
    {σ : RtState} {H0 : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (hs1 : PublishStart rt tb off S0 x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m tb off)
    (hst : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hRC : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) (h4 : S + segRunFrame + frameSize + 672 ≤ T)
    (s0 : MachineState) (hN : PoolUninit m.dmem → SetupsEnd Et Ep rt tb off) {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es)
    {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) :
    ExecuteWithShared (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) C (pagedReprOf Block PagesOf) rt T x (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m := by
  have once : ExecuteOnceSharedIn (fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) (publishVocab tb off σ m m.dmem)
      (callRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) (pagedReprExact Block) rt (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m :=
    fun σ' H' program' bl' seg m' hm' ↦ (once_limit_exact (Block := Block) (W := fun st ↦ AtStop st ∨ Et st ∨ Ep st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) hpl hps hkm c1 c2 c3 hs1 hld hst hv hser hRC hdk
      (envLookup_once hvar hget hge hs1 hRC h1 h3) h1 h2 h3 s0 hN σ' H' program' bl' seg m' hm').mono fun _ h ↦ h.imp_right (·.imp_left fun h ↦ by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr h
        · exact Bool.noConfusion (h.1.symm.trans hf))
  exact ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hkx hC once h4

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : LeanVM.Semantics.Execution x.prog} {Et Ep : MachineState → Prop}

/-- A named stop at a place of `r` is a listed one. -/
theorem listed_on {r : Nat → MachineState} {n : Nat} (h : AllocAbort (r n) ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r n)) : ListedStop Et Ep b tb off (r n) :=
  h.imp_right (·.imp (fun ⟨S, h1, h2, σ, h⟩ ↦ ⟨S, h1, h2, σ, h.1.on, h.2⟩) fun ⟨S, h1, h2, σ, T, h⟩ ↦ ⟨S, h1, h2, σ, T, h.1.on, h.2⟩)

/-- **The callees' contracts by the machine's steps**, on the execution `r`: a stop of `execute_with` is a failed allocation or an end inside a setup, or it is a state that no run from `s0` reaches. -/
theorem callees_exe [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) {r : Nat → MachineState} (s0 : MachineState)
    -- The call of `cpu::prove`.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) :
    CalleeRuns (step1 Host.exe) Block (fun st ↦ (AllocAbort st ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st) ke b x tb off Hm σ program m y es := by
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hS : execStack b = b.S - 3968 := rfl
  have K := runCode hl hm hke
  have D := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  have hown : ∀ d r, CallOrStop AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d r) (LayoutBack b.rt (execStack b) d r) := fun _ r m hm ↦ (layoutOf_placed_alloc D) r _ _ _ m hm.1
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hs1 := publish_start A.pre A.shared hap hρ L.path
  obtain ⟨_, hkx⟩ := K.executeWith
  exact ⟨fun _ hC ↦ executor_any hf hkx hpl hps hkm hvar hget c1 c2 c3 hs1 hld A.made hv B.contracts B.df hge h1 h2 h3 (by omega) s0 hN hser hC, hlib.1, hown⟩

/-- **From a call of `cpu::prove` in one given execution to the published run and on, outside the calls.** -/
theorem call_publication [CallShape]
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution.
    {r : Nat → MachineState} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove` at the place `c`, on the way from the entry `b`.
    {c : Nat} (hs : ∀ n, c ≤ n → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r n))
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off) (htab : TablesBuilt m.dmem) (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩)
    -- Only where the pool is not set up at the call: the ends of the two setups that are allowed, `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. `setupsEnd_run` gives them with no premise, `setupsEnd_known` with named ends for `POOL`.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off) :
    CallPublication r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := by
  -- the first listed stop from the call on, if no published run ends up to it
  have stop : ∀ {n}, c ≤ n → ListedStop Et Ep b tb off (r n) → CallPublication r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c := fun {n} hcn h ↦ by
    rcases first_unless (S := fun j ↦ ListedStop Et Ep b tb off (r j)) (A := fun z ↦ ∃ p d, PublishedAt r Block PagesOf (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c p d z) hcn h with ⟨z, ⟨p, d, h1⟩, h2⟩ | ⟨n, h1, h2, h3, h4⟩
    · exact .published h1 h2
    · exact .stopped h1 h2 h3 fun p d z h ↦ h4 z ⟨p, d, h⟩
  rcases publish_places (Block := Block) (Y := fun _ ↦ True) hke hkp (runCode hl hm hke).layout.code L (Nat.le_trans (by omega) B.build) hv hρ hr (tc := step1 Host.exe) (fun i _ P h ↦ have h := h ((hr.base i).trans hbase); ⟨((hr i).resolve_right fun h' ↦ h'.1 ⟨_, h⟩).2 P h, trivial⟩) hex A hap htab hc
      fun _ _ _ ↦ callees_exe hf hl hm hke L E B hge h1 h2 h3 hv hρ ⟨b.m0, Host.addrOf b.k⟩ A hap hld hN with ⟨p, d, z, h, -⟩ | ⟨n, hcn, h⟩
  · by_cases hcl : ∃ j, c ≤ j ∧ j < z ∧ ListedStop Et Ep b tb off (r j)
    · obtain ⟨j, h1, -, h⟩ := hcl
      exact stop h1 h
    · exact .published h fun j h1 h2 h ↦ hcl ⟨j, h1, h2, h⟩
  · exact stop hcn (listed_on ((h.resolve_right fun h ↦ h (hs n hcn))))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.call_publication
