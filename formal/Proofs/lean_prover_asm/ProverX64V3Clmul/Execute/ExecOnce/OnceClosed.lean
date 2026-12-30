module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run, from the runtime's contracts and the placed code (x86-64)

- `seed_sizes`, `walkIn_of_spec`, `walkIn_budget`: `walk::<Mem>`'s contract as `once_in` takes it (`WalkMemIn`), from `WalkMemSpecIn`;
- `once_closed_seg`: `once_in` with `walk::<Mem>` proved (`walkMem_placed`); `once_closed_in`: with `segments::run` too (`segRun_once`), for each stop set (`OnceStops`). The runtime is the one whose budget is
  the contracts' own stack `S0`, because `execute_once`'s other callees take the C library at the runtime's budget. No contract reads the budget but `drain`'s;
- `once_closed`: its stops in a set that has `ColdStop`; `OnceStops.tied`: in the run from a given state, so that a stop inside a setup is one of this run
  (`SetupStopIn`); `OnceStops.call`: in the run of the call itself.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit (Runs SetupStops SetupStopIn setupStops_cold setupStops_abort eventually_tied)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

/-- **`execute_once`'s contract for each stop set** `Stp` that takes the stops of the plan's claims (`Cs`), a failed allocation among them, and of the pool's setup. -/
@[expose] public def OnceStops [Host] {Trace Block : Type} (V : ExecVocab) (PR : ProverAsm.Model.End.ProgramRepr) (R : OnceRel Trace Block)
    (XR : ExecRepr Trace Block) (rt : Runtime) (tb : BitVec 64) (off S : Nat) (x : Input) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ Stp Cs : MachineState → Prop, (∀ st, Cs st → Stp st) → (∀ st, AllocAbort st → Cs st) → StopsOk Cs → SetupStops Stp rt tb off →
    ExecuteOnceSharedIn Stp V PR R XR rt S x Z σ0 m0

public section

/-- The run's first state is within the walk's bounds. -/
theorem seed_sizes {c : ProverAsm.Model.Execute.Compiled} {w : List (String × List (List LeanVM.Parameters.E))} {f : Nat} {a b : LeanVM.Parameters.E} :
    ProverAsm.Model.Segments.SizesBy (seedState c w f a b) := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

variable [Host] {Stp : MachineState → Prop} {K : WalkMem.MemWalkKit} {rt : Runtime} {S b : Nat} {plan : ProverAsm.Model.Execute.Plan} {s : WalkState GPow}

/-- **A walk without a stop that ends well**, as `once_in` takes it, from `walk::<Mem>`'s contract: its only stops are failed allocations. `hw`: the model's walk gives no error. -/
theorem walkIn_of_spec (W : WalkMem.WalkMemSpecIn K rt S) (hStp : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) (hs : ProverAsm.Model.Segments.SizesBy s)
    (hw : ¬ ∃ e, ProverAsm.Model.Execute.walk plan .never s.2.2 s.1 s.2.1 = .error e) : WalkMemIn Stp K rt S plan s :=
  fun σ prog es bl tb m hm ↦ (W σ plan prog s es .never bl tb ⟨nofun, hs⟩ m hm).mono fun _ h ↦ h.imp_right fun h ↦ hStp _ (h.abort hw)

omit [Host] in
/-- **The model's walk of a serial run gives no error.** -/
theorem seed_walk_ok {x : Input} {program : ProverAsm.Model.Shim.Program} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    (hser : SerialRun x program m1 y es) {s0 : WalkState GPow}
    (h0 : s0 = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) :
    ¬ ∃ e, ProverAsm.Model.Execute.walk (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 .never s0.2.2 s0.1 s0.2.1 =
      .error e := by
  rintro ⟨e, he⟩
  rw [h0, seedState_start hser.start] at he
  have he : ProverAsm.Model.Execute.walk (onePlan program) .never #[] m1 (ProverAsm.Model.Segments.run0 (onePlan program)) = .error e := he
  have hwn := ProverAsm.Model.Segments.walk_never (onePlan program) #[] m1 (ProverAsm.Model.Segments.run0 (onePlan program))
  rw [he] at hwn
  exact walk_no_error hser hwn

/-- The walk's contract does not read the budget. -/
theorem walkIn_budget (h : WalkMemIn Stp K rt S plan s) : WalkMemIn Stp K (rt.withBudget b) S plan s := fun σ prog es bl tb m hm ↦ h σ prog es bl tb m { hm with }

/-- **`once_closed_seg`'s premise on `segments::run`**, proved for each stop set with the stops of a failed allocation and of the pool's setup. -/
theorem segRun_closed {Stp : MachineState → Prop} {tb : BitVec 64} {off S0 Sl Sw Sc ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} (hps : Placed SegmentsRun.code ks)
    (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow}
    {es : List ProverAsm.Model.Trace.Emit} (hser : SerialRun x program m1 y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hset : SetupStops Stp (rt.withBudget Sl) tb off) : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0 := by
  have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  exact SegRun.Top.segRun_once hRC.withBudget hps h hx hdk pools hal' loaded.tableAt h1 h2 h3 hv hsp (SegRun.Top.runFits_start hv hsp hser hf) hset

/-- **`execute_once` meets its contract in the published run's call of `cpu::prove`** from `m0`, both calls, whatever the state of the process's pool: `once_in` with
`walk::<Mem>` proved. `hseg`: the contract of `segments::run`; no other part of the call needs more stops than failed allocations (`hca`) and those of the setups (`hset`). Its premises:

- `hs`, `loaded`: the start of the call, and the executor's image in memory there (it gives the constants, the alignments and the key of the profile's lookup);
- `hsp`, `hv`, `hser`: the program, the input, the serial observation of the run;
- `hRC`: the runtime's contracts at the C library's stack `Sl` and the workers' `Sw`; `hdk`; `henv`: the lookup of the profile's variable;
- the placed code; `h1` to `h3`: the stack, with `Sc` a claim's; `h1` is S3. -/
theorem once_closed_seg {Stp Cs : MachineState → Prop} {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hcs : ∀ st, Cs st → Stp st) (hca : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Cs st) (hst : StopsOk Cs) (hset : SetupStops Stp (rt.withBudget Sl) tb off)
    (hseg : SegRunAtOnce Stp (rt.withBudget Sl) tb off S0 S x program σ0 H0 m0) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 := by
  have hR := hRC.withBudget
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have e5 : (rt.withBudget Sl).budget = Sl := rfl
  have e6 : onceCallRoom = 1584 := rfl
  obtain ⟨-, -, -, -, -, hbc, -, -, -, -, -, -, -, -, -, -, topo, pool, -⟩ := id hR.1
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  obtain ⟨_, hkr⟩ := h.merge.rowSetDrop
  exact once_in hpl hs loaded.image hsp hv hser hset hcs hca hst (by omega) (by omega) topo pool (by omega) (by omega) (hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2)
    (ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk) hbc hcode (by omega) henv loaded.key hdk hkr hkm
    hseg fun R ↦ walkIn_of_spec (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact h.walk b hb) hdk (by omega)) (fun st h ↦ hcs st (hca st h)) seed_sizes (seed_walk_ok hser rfl)

/-- **`once_closed_seg` with `segments::run` proved** (`segRun_closed`), for each stop set (`OnceStops`). -/
theorem once_closed_in {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) :
    OnceStops (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) tb off (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  fun _ _ hcs hca hst hset ↦ once_closed_seg hpl hkm hcode h hs loaded hsp hv hser hRC hdk henv h1 h2 h3 hcs hca hst hset
    (segRun_closed hps h hx loaded hsp hv hser hf hRC hdk h1 h2 h3 hset)

/-- **`once_closed_in` with the stops in one set** `Stp`: `j2`, `hst`: the stops of an allocation and of the pool's setup are the caller's. -/
theorem once_closed {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j2 : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp) :
    ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (ProverAsm.Model.End.Repr.shimRepr.only (· = program)) (oneRun (serialExec program y es) ⟨y.2.2.toList⟩)
      (pagedRepr Block) (rt.withBudget Sl) (S + segRunFrame + frameSize) x (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 :=
  once_closed_in hpl hps hkm hcode h hx hs loaded hsp hv hser hf hRC hdk henv h1 h2 h3 Stp Stp (fun _ h ↦ h) (fun st h ↦ j2 st (.inl h.1)) hst (setupStops_cold j2)

section
variable {Trace Block : Type} {V : ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block}
  {tb : BitVec 64} {off : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}

/-- **The stops in the run from `s0`** (any state, as `cpu::prove`'s entry): in `G`, or at a state that this run does not reach. `G` takes this run's failed allocations
and its tied stops of the pool's setup. At the end of the run from `s0`, `eventually_tied` leaves `G` only. -/
theorem OnceStops.tied (h : OnceStops V PR R XR rt tb off S x Z σ0 m0) (s0 : MachineState) {G : MachineState → Prop}
    (j1 : ∀ st, AllocAbort st → Runs Host.exe s0 st → G st) (j2 : ∀ st, SetupStopIn rt tb off s0 st → G st) :
    ExecuteOnceSharedIn (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0 :=
  have j := setupStops_abort j1 j2
  h _ AllocAbort j.alloc (fun _ h ↦ h) allocAbort_ok j

/-- **The stops in the run of the call itself**: it returns with the postcondition, or this run reaches a failed allocation, or a stop inside a setup that it calls. -/
theorem OnceStops.call (h : OnceStops V PR R XR rt tb off S x Z σ0 m0) {σ : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program}
    {bl : List ProverAsm.Model.End.HeapBlock} {seg : Bool} {m : MachineData} (hm : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecuteOncePost V R XR rt S σ H program seg m st.data) ∨
      AllocAbort st ∧ Runs Host.exe ⟨m, Kraken.label! executeOnceLabel⟩ st ∨ SetupStopIn rt tb off ⟨m, Kraken.label! executeOnceLabel⟩ st)
      ⟨m, Kraken.label! executeOnceLabel⟩ :=
  eventually_tied (h.tied ⟨m, Kraken.label! executeOnceLabel⟩ (fun _ h1 h2 ↦ .inl ⟨h1, h2⟩) (fun _ h ↦ .inr h) σ H program bl seg m hm)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed_seg
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed_in
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.OnceStops.tied
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.OnceStops.call
