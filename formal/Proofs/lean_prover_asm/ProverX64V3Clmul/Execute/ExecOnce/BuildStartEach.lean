module

public import ProverAsm.Contract.Prove.PacketsAt118
public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
public import ProverX64V3Clmul.Execute.ExecOnce.OnceStages
public import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverAsm.Heavy

/-!
# The build's start in one given execution of Prove (x86-64)

`r` is one execution from Prove's entry (`Trace`). **`build_start_each`**: `r` has a place such that `CallToStart` holds of its own states up to there, or an end of its request for random bytes (`RandomEnd`).

- `start`: `r` was at `start`'s return, at `cpu::prove`'s call, at `prove_execution`'s entry with the published run, and is at the build's start (118), in this order. There `BuildStartAt` holds: the build's precondition `Entry` for the arguments of the statement's execution, `TABLES`
is built, and the facts `BuildRest` that the build's proof needs beside `Entry`;
- `before`: Prove returned with an error of the input, an allocation failed, or a call of the setup of `TOPOLOGY` or `POOL` stopped before it returned, which is only possible if the pool is not set up at Prove's entry;
- `input`: an error of the input that `prove_execution` finds before the build: a read that was never written, or a stack that is too large;
- `layout`: a failed allocation inside `prove_execution`'s call of `layout_of`.

`build_start_ends` is the same for any sets of ends of the two setups.

**Not said**: anything after the build's start. That its state is the first one at that address. Which of the ends a run takes.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CanIn ChainKind Met OrOff SetupStopOf SetupsEnd TopoOwn SetupEndOn Trace)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List

@[expose] public section

/-- **The build's start in the state `m` at 118**: the arguments `a` are those of the statement's execution, with its memory `img` and its steps `steps`; the layout is the model's; the frame, the
image, the pool and the runtime are as the build needs them (`Entry`); `TABLES` is built; and the rest of what the build's proof needs (`BuildRest`). -/
def BuildStartAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) : Prop :=
  Handoff.Entry rt S σ tb off x pi img steps hold a m ∧ ProgramPowersAt σ m.dmem ∧ BuildRest S σ tb off a m

/-- **The published run**: at `c` is this run's call of `cpu::prove`, on the program that `start` made from the input (`AtProve`); `y` and `es` are the end and the steps of the program's serial run; and
`prove_execution`'s entry `mx` has that run, in memory with at least its pages, with its lanes, the program and the runtime (`AtExecution`). -/
def CallPublished [CallShape] [Host] (Block : Type) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (C : Callees (EntryTypes RunTrace Block))
    (c mx : MachineData) : Prop :=
  ∃ (program : ProverAsm.Model.Shim.Program) (y : WalkState GPow) (es : List Emit) (m1 : ProverAsm.Model.Execute.Mem GPow) (P : Nat) (σ : RtState) (bl : List HeapBlock),
    AtProve b tb cell off Hm x σ program bl c ∧ SerialRun x program m1 y es ∧ y.1.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages (serialExec program y es) P), ⟨y.2.2.toList⟩)) ∧
    AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm c.dmem) σ c b.S (b.S - 1024) x program bl x.rho ⟨mx, Host.addrOf cd⟩

/-- **What a call of Prove from `b` came to**, on the list `L` of states from its entry: the build's start `m` at 118 with `BuildStartAt`, or an end before it. `Et`, `Ep`: the ends inside the setups of `TOPOLOGY` and `POOL`. The cases are explained at the top. -/
inductive CallToStart [CallShape] [Host] {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input)
    (Et Ep : MachineState → Prop) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (L : List MachineState) : Prop
  | start {C : Callees (EntryTypes RunTrace Block)} {s : MachineState} {c mx m : MachineData} {σ : RtState} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [s] ++ [⟨c, Kraken.label! cpuProveLabel⟩] ++ [⟨mx, Host.addrOf cd⟩] ++ [⟨m, Host.addrOf (cd + 118)⟩] <+ L) (started : StartReturned callRepr b tb x s)
      (run : CallPublished Block b tb cell off cd Hm x C c mx) (at_ : BuildStartAt b.rt (execStack b + 8) σ tb off x (reg mx .r8) img steps hold a m)
  | before {q : MachineState} (mem : q ∈ L) (end_ : ReturnK C₀ b tb x q ∨ ColdOrAbort Et Ep b tb off q)
  | input {C : Callees (EntryTypes RunTrace Block)} {s : MachineState} {c mx : MachineData} {q : MachineState}
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [s] ++ [⟨c, Kraken.label! cpuProveLabel⟩] ++ [⟨mx, Host.addrOf cd⟩] ++ [q] <+ L) (run : CallPublished Block b tb cell off cd Hm x C c mx)
      (err : ∃ H σ program e ks ebl kbl, FrontErrFrom H C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx q)
  | layout {C : Callees (EntryTypes RunTrace Block)} {s : MachineState} {c mx : MachineData} {q : MachineState}
      (path : [⟨b.m0, Host.addrOf b.k⟩] ++ [s] ++ [⟨c, Kraken.label! cpuProveLabel⟩] ++ [⟨mx, Host.addrOf cd⟩] ++ [q] <+ L) (run : CallPublished Block b tb cell off cd Hm x C c mx)
      (stop : ∃ d, LayoutStopOf AllocCause b.rt (execStack b) cd d q)

/-- `CallToStart` without the states that are not in the list. -/
theorem CallToStart.on [CallShape] [Host] {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off cd : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {Et Ep Et' Ep' : MachineState → Prop} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {L : List MachineState} (h : CallToStart C₀ b tb cell off cd Hm x Et Ep img steps L) (hE : ∀ q ∈ L, ColdOrAbort Et Ep b tb off q → ColdOrAbort Et' Ep' b tb off q) :
    CallToStart C₀ b tb cell off cd Hm x Et' Ep' img steps L := by
  cases h with
  | start path started run at_ => exact .start path started run at_
  | before mem end_ => exact .before mem (end_.imp_right (hE _ mem))
  | input path run err => exact .input path run err
  | layout path run stop => exact .layout path run stop

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog} {V : Hrk.Seen} {eno : BitVec 64}

/-- **From `start`'s return to the build's start**, on a chain of either kind. -/
theorem to_start_of_started {C₀ : Callees (EntryTypes RunTrace Block)} {μ : ChainKind} {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The ends of the two setups, if the pool is not set up at the entry.
    (hN : PoolUninit b.m0.dmem → SetupsEnd Et Ep b.rt tb off)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- the state at `start`'s return
    {s : MachineState} (hs : StartReturned shimRepr b tb x s) :
    CanIn μ ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] s (CallToStart C₀ b tb cell off cd (callMem tb M t) x Et Ep ex.memory Rp.steps) := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  obtain rfl := I.cellEq
  -- to `cpu::prove`'s call
  refine .next (cpu_prove_of_started (C₀ := C₀) hl hp L hlk hxo B I hMx hρ hs) fun s1 h hr0 hr1 ↦ ?_
  replace hr1 := hr0.trans hr1
  rcases h with ⟨hpc, σ, program, bl, A, hs1, hld, hb⟩ | h
  swap
  · exact .pure fun _ hL ↦ .before (last_mem hL) (.inl h)
  obtain ⟨c, pc⟩ := s1
  obtain rfl : pc = _ := hpc
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hcold : PoolUninit c.dmem → PoolUninit b.m0.dmem := fun hu ↦ Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, h, -⟩ := vocab_iff.1 A.shared.shared.1
    exact (h.thr.2 hn).2 hu
  -- to `prove_execution`'s entry
  have once := once_mode (md := .alloc) (W := fun st ↦ AtStop st ∨ ColdEnd b Et st ∨ ColdEnd b Ep st) (fun _ ↦ .inl) (fun _ h ↦ .inr (.inl h)) (fun _ h ↦ .inr (.inr h)) (Et := ColdEnd b Et) (Ep := ColdEnd b Ep) (Block := Block) hpl hps hkm c1 c2 c3 hs1 hld A.made hv hser B.contracts B.df
    (envLookup_once hvar hget hge hs1 B.contracts h1 h3) h1 h2 h3 ⟨b.m0, Host.addrOf b.k⟩ hfit fun hu ↦ by
    have e : ∀ E : MachineState → Prop, ColdEnd b E = E := fun E ↦ funext fun _ ↦ propext (and_iff_right (hcold hu))
    rw [e, e]
    exact hN (hcold hu)
  refine .next (publish_to_execution hcp hcw hs1 A.shared hb once hlib.1 (by omega) (by omega)) fun s2 h _ hr2 ↦ ?_
  rcases h with ⟨C, P, hP, hC, e1, e2⟩ | h
  swap
  · have h := h.resolve_right fun h ↦ h (hr1.trans hr2)
    refine .pure fun _ hL ↦ .before (last_mem hL) (.inr ?_)
    rcases h with h | (⟨S, k1, k2, σ, h, k3⟩ | ⟨S, k1, k2, σ, T, h, k3⟩) | h
    · exact .inl h
    · exact .inr ⟨h.1, .inl ⟨S, k1, k2, σ, h.2, k3⟩⟩
    · exact .inr ⟨h.1, .inr ⟨S, k1, k2, σ, T, h.2, k3⟩⟩
    · exact .inl h
  obtain ⟨mx, pc⟩ := s2
  obtain rfl : pc = Host.addrOf cd := e1.1.trans (hcd.label (j := 0) rfl)
  have run : CallPublished Block b tb (tb + addrOf workerIdDtpoffLabel) off cd (callMem tb M t) x C c mx := ⟨program, y, es, m1, P, σ, bl, A, hser, hP, hC, e1⟩
  -- to the build's start
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h118⟩ := packets_at_execution_causes hasAlloc_alloc K L E B hv (runsProg_of_serial hv A.made hser hex Rp hparts hP (hC _ _ _)) A e1 e2
  refine .next h118 fun s3 h _ _ ↦ .pure fun _ hL ↦ ?_
  cases h with
  | front h => exact .input hL run ⟨_, _, _, _, _, _, _, h⟩
  | layout d _ _ h => exact .layout hL run ⟨d, h⟩
  | build d m1 σ' a _ _ _ q =>
    obtain rfl := q.state
    exact .start hL hs run ⟨q.entry, q.powers, q.rest⟩

/-- **The build's start in one given execution of Prove**, for any ends `Et`, `Ep` of the two setups. -/
theorem build_start_ends {Et Ep : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The ends of the two setups that are allowed, if the pool is not set up at the entry: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∃ n, Met r (CallToStart (noRun (Block := Block)) b tb cell off cd (callMem tb M t) x Et Ep ex.memory Rp.steps) n) ∨ ∃ i, RandomEnd b V eno r i := by
  refine (met_or_random (P := CallToStart (noRun (Block := Block)) b tb cell off cd (callMem tb M t) x (OrOff Et r) (OrOff Ep r) ex.memory Rp.steps) hl hp L B I hL hmask hT0 hr h0 (fun _ _ h hL ↦ .before (last_mem (D := [_]) hL) (.inr (.inl h)))
    fun s hs ↦ to_start_of_started hfit hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hN hex Rp hparts hs).imp_left fun ⟨n, h1, L', h2, h⟩ ↦ ⟨n, h1, L', h2, h.on fun q hq ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, r i = q := (List.mem_cons.1 (mem_of_names h2 hq)).elim (fun h ↦ ⟨0, h.symm⟩) fun h ↦ let ⟨i, _, h⟩ := List.mem_map.1 h; ⟨i, h⟩
  exact Or.imp_right (And.imp_right (Or.imp (fun ⟨S, k1, k2, σ, h, k3⟩ ↦ ⟨S, k1, k2, σ, h.on, k3⟩) fun ⟨S, k1, k2, σ, T, h, k3⟩ ↦ ⟨S, k1, k2, σ, T, h.on, k3⟩))

/-- **The build's start in one given execution of Prove.** `TOPOLOGY`'s setup may stop at any stop entry, in the call that `r` makes (`TopoOwn`); `POOL`'s only at the named ends of `SetupEndOn`; both only if the pool is not set up at the entry. -/
theorem build_start_each {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {K : PthreadKeys} {W : MachineState → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off At K St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∃ n, Met r (CallToStart (noRun (Block := Block)) b tb cell off cd (callMem tb M t) x (TopoOwn r b.rt tb) (SetupEndOn kl W b.rt tb off r) ex.memory Rp.steps) n) ∨ ∃ i, RandomEnd b V eno r i :=
  build_start_ends hfit hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun _ ↦ setupsEnd_known hr B hfew hb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt) hL hmask hT0 hex Rp hparts

/-- **The build's start in a later call of Prove, whose pool is set up at the entry**: before it a failed allocation is the only stop, and no premise is on `POOL`'s setup. -/
theorem build_start_later
    -- The pool is set up at the entry.
    (hpool : ¬ PoolUninit b.m0.dmem)
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hfit : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution from Prove's entry.
    {r : Nat → MachineState} (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The random bytes: what the single calls of the five functions that ask for them may do on `r`: they refuse, they ask for the same call again for ever, or they have no return.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∃ n, Met r (CallToStart (noRun (Block := Block)) b tb cell off cd (callMem tb M t) x (fun _ ↦ False) (fun _ ↦ False) ex.memory Rp.steps) n) ∨ ∃ i, RandomEnd b V eno r i :=
  build_start_ends hfit hl hm hp hcd L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hr h0 (fun hu ↦ absurd hu hpool) hL hmask hT0 hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_start_ends
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_start_each
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.build_start_later
