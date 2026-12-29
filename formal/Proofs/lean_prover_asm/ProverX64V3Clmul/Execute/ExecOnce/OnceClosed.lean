module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
import ProverAsm.Heavy

/-!
# `execute_once` in `cpu::prove`'s run, from the runtime's contracts and the placed code (x86-64)

- `seed_sizes`, `walkIn_of_spec`, `walkIn_budget`: `walk::<Mem>`'s contract as `once_in` takes it (`WalkMemIn`), from `WalkMemSpec`;
- `once_closed`: `once_in` with the two interpreters proved (`segRun_once`, `walkMem_placed`). The runtime is the one whose budget is the contracts' own stack `S0`,
  because `execute_once`'s other callees take the C library at the runtime's budget. No contract reads the budget but `drain`'s.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)

public section

/-- The run's first state is within the walk's bounds. -/
theorem seed_sizes {c : ProverAsm.Model.Execute.Compiled} {w : List (String × List (List LeanVM.Parameters.E))} {f : Nat} {a b : LeanVM.Parameters.E} :
    ProverAsm.Model.Segments.SizesBy (seedState c w f a b) := .of_seed (fun _ ↦ rfl) rfl rfl (Nat.zero_le _)

variable [Host] {Stp : MachineState → Prop} {K : WalkMem.MemWalkKit} {rt : Runtime} {S b : Nat} {s : WalkState GPow}

/-- **A walk without a stop**, as `once_in` takes it, from `walk::<Mem>`'s contract. -/
theorem walkIn_of_spec (W : WalkMem.WalkMemSpec K rt S) (hStp : ∀ st, DispKit.ColdStop st → Stp st) (hs : ProverAsm.Model.Segments.SizesBy s) : WalkMemIn Stp K rt S s :=
  fun σ plan prog es bl tb m hm ↦ (W σ plan prog s es .never bl tb ⟨nofun, hs⟩ m hm).mono fun _ h ↦ h.imp_right fun h ↦ hStp _ (.inl h.atAlloc)

/-- The walk's contract does not read the budget. -/
theorem walkIn_budget (h : WalkMemIn Stp K rt S s) : WalkMemIn Stp K (rt.withBudget b) S s := fun σ plan prog es bl tb m hm ↦ h σ plan prog es bl tb m { hm with }

/-- **`execute_once` meets its contract in the published run's call of `cpu::prove`** from `m0`, both calls, whatever the state of the process's pool: `once_in` with
`segments::run` and `walk::<Mem>` proved. Its premises:

- `hs`, `loaded`: the start of the call, and the executor's image in memory there (it gives the constants, the alignments and the key of the profile's lookup);
- `hsp`, `hv`, `hser`: the program, the input, the serial observation of the run;
- `hRC`: the runtime's contracts at the C library's stack `Sl` and the workers' `Sw`; `hdk`; `henv`: the lookup of the profile's variable;
- the placed code; `h1` to `h3`: the stack, with `Sc` a claim's; `h1` is S3;
- `j1`, `j2`, `hst`: the stops of a dispatch and of the pool's setup are the caller's. -/
theorem once_closed {Block : Type} {tb : BitVec 64} {off S0 Sl Sw Sc k ks km : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl0 : List ProverAsm.Model.End.HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hpl : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code k) (hps : Placed SegmentsRun.code ks)
    (hkm : Placed ExecuteMemMem.code km) (hcode : OnceCode) (h : SegRun.Top.SegRunPlaced) (hx : ExtraPlaced)
    (hs : PublishStart (rt.withBudget Sl) tb off S0 x program bl0 ρ σ0 H0 m0) (loaded : ExecLoaded (fun q ↦ callMine S0 m0 q ∨ HeldMem σ0 H0 q) σ0 m0 tb off)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hser : SerialRun x program m1 y es)
    (hRC : RuntimeContracts rt Sl Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (henv : EnvLookupSite (rt.withBudget Sl) (S + segRunFrame) off)
    (h1 : Sl + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (j1 : ∀ st, SegRun.Top.Prep.JoinStop st → Stp st) (j2 : ∀ st, DispKit.ColdStop st → Stp st) (hst : StopsOk Stp) :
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
  have pools : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
    intro q hq
    simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact loaded.align (by decide +kernel)
  have hal' : (addrOf ".LCPI195_0").toNat % 32 = 0 := loaded.align (by decide +kernel)
  obtain ⟨_, hkr⟩ := h.merge.rowSetDrop
  exact once_in hpl hs loaded.image hsp hv hser j2 hst (by omega) (by omega) topo pool (by omega) (by omega) (hR.2.1 (Sc + SegRun.workerFrame) (by omega) h2)
    (ProverX64V3Clmul.Execute.loneLib_of_contracts hRC hdk) hbc hcode (by omega) henv loaded.key hdk hkr hkm
    (SegRun.Top.segRun_once hR hps h hx hdk pools hal' loaded.tableAt h1 h2 h3 hv hsp j1 j2)
    fun R ↦ walkIn_of_spec (WalkMem.walkMem_placed (fns := WalkMem.walkMemCode.map fun b ↦ ("", b)) hR hal' (by
      rw [List.map_map]
      exact fun b hb ↦ List.mem_map.2 ⟨b, hb, rfl⟩) (fun f hf ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
      exact h.walk b hb) hdk (by omega)) j2 seed_sizes

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_closed
