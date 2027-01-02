module

public import ProverAsm.Witness.ColdRandom
public import ProverAsm.Witness.FaultInput
public import ProverX64V3Clmul.Execute.ExecOnce.FaultNoBuild
import all ProverX64V3Clmul.Execute.ExecOnce.FaultNoBuild
import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Runtime.LibcWitness.Pinned.OpenStops
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# The premises of `fail_no_build` hold together on one host (x86-64)

`fail_no_build` has two premises on the library's own steps: `LibraryNoBuildDf`, its contracts at the host where the code of the build is data, and `RandomNoBuild`, the same for the requests for random bytes.

- `closed_placed`: the code of a cold setup is placed at that host for `ColdLib.host2`: no function of it has a label in common with the build;
- **`library_no_build`**: so the model library has its contracts there, and `LibraryNoBuildDf` holds, with the stacks of the library's contracts at the first host;
- **`cold_no_build`**: all premises of `fail_no_build` hold together, with no premise, at a first call on an input on which the executor fails (`FaultInput.fInput`).

**It is a consistency example on a model library**, with the limits of `Witness/ColdCall.lean`. No real library is shown to have `LibraryNoBuildDf`.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Runtime.Hrk (HrkCalls)
open ProverAsm.Runtime.X64.PoolInit (LoopPlaced SetupPlaced budgets_fit)
open ProverAsm.Runtime.Spawn (SpawnPlaced)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.FaultInput
open ProverX64V3Clmul.DispKit (trace_exists)
open ProverX64V3Clmul.Execute.ExecOnce

public section

attribute [local instance high] instLabelsOfHost

/-- The functions of the build are placed where the ingested functions are. -/
theorem buildPlaced_of_list [Host] (hl : ListPlaced) : ∃ ke k1 k2 k3 k4 k5, BuildPlaced ke k1 k2 k3 k4 k5 := by
  have at_ : ∀ (a i : Nat) {dir : List (String × Program)} {e : String × Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[i]? = some e → ∃ k, Placed e.2 k := fun a i _ _ h1 h2 ↦
    hl _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩)
  obtain ⟨ke, h⟩ := at_ 9 1 (e := (ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel, ProverX64V3Clmul.Prove.CpuProveExecution.code)) rfl rfl
  obtain ⟨k1, h1⟩ := at_ 15 30 (e := (ProverX64V3Clmul.Witness.TableFill.entryLabel, ProverX64V3Clmul.Witness.TableFill.code)) rfl rfl
  obtain ⟨k2, h2⟩ := at_ 15 31 (e := (ProverX64V3Clmul.Witness.TableFill2.entryLabel, ProverX64V3Clmul.Witness.TableFill2.code)) rfl rfl
  obtain ⟨k3, h3⟩ := at_ 15 32 (e := (ProverX64V3Clmul.Witness.TableFill3.entryLabel, ProverX64V3Clmul.Witness.TableFill3.code)) rfl rfl
  obtain ⟨k4, h4⟩ := at_ 15 33 (e := (ProverX64V3Clmul.Witness.TableFill4.entryLabel, ProverX64V3Clmul.Witness.TableFill4.code)) rfl rfl
  obtain ⟨k5, h5⟩ := at_ 15 34 (e := (ProverX64V3Clmul.Witness.TableFill5.entryLabel, ProverX64V3Clmul.Witness.TableFill5.code)) rfl rfl
  exact ⟨ke, k1, k2, k3, k4, k5, h, h1, h2, h3, h4, h5⟩

attribute [local instance high] host2

section
variable {ke k1 k2 k3 k4 k5 : Nat}

/-- A pinned function beside the build is placed at the closed host. `h1`, `h2`: the kernel's check of the function. -/
private theorem fn_shut (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} (h : ∃ i, Placed F i) (h1 : sole F = true) (h2 : offBuild F = true) : ∃ i, @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  h.imp fun _ ↦ placed_beside hb fun _ ↦ beside_of_sole h1 h2

/-- So is a part of the library. -/
private theorem lib_shut (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} (h : ∃ i, Placed F i) (h1 : offLabels F = true) : ∃ i, @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  h.imp fun _ ↦ placed_beside hb fun _ ↦ beside_of_labels h1

/-- **The code of a cold setup is placed at the closed host.** -/
theorem closed_placed (hb : BuildPlaced ke k1 k2 k3 k4 k5) : ∃ k, @ColdPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) k := by
  obtain ⟨k, hk⟩ := fn_shut hb poolSetup_in (by decide +kernel) (by decide +kernel)
  have grow := fn_shut hb growVec_in (by decide +kernel) (by decide +kernel)
  obtain ⟨_, ho⟩ := lib_shut hb open_in (by decide +kernel)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := threads2
  exact ⟨k, @ColdPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) k
    (@SetupPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) k (fn_shut hb poolEntry_in (by decide +kernel) (by decide +kernel)) (fn_shut hb onceCall_in (by decide +kernel) (by decide +kernel)) (@LoopPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) k hk
      (@SpawnPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (fn_shut hb threadNew_in (by decide +kernel) (by decide +kernel)) (fn_shut hb cStringFromVec_in (by decide +kernel) (by decide +kernel)) grow
        (fn_shut hb register_in (by decide +kernel) (by decide +kernel)) (fn_shut hb spawnHooksDrop_in (by decide +kernel) (by decide +kernel)))
      (@ProverAsm.Runtime.X64.Fmt.FmtPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (fn_shut hb formatInner_in (by decide +kernel) (by decide +kernel)) (fn_shut hb fmtWrite_in (by decide +kernel) (by decide +kernel))
        (fn_shut hb stringWriteStr_in (by decide +kernel) (by decide +kernel)) (fn_shut hb reserveAlloc_in (by decide +kernel) (by decide +kernel)) grow (fn_shut hb fmtPad_in (by decide +kernel) (by decide +kernel))
        (fn_shut hb fmtPadIntegral_in (by decide +kernel) (by decide +kernel)) (fn_shut hb fmtWritePrefix_in (by decide +kernel) (by decide +kernel)) (fn_shut hb fmtStrVerifier_in (by decide +kernel) (by decide +kernel))
        (fn_shut hb fmtStrCore_in (by decide +kernel) (by decide +kernel)) (fn_shut hb fmtString_in (by decide +kernel) (by decide +kernel)) (fn_shut hb fmtUsize_in (by decide +kernel) (by decide +kernel))
        (fn_shut hb fmtU32_in (by decide +kernel) (by decide +kernel)))
      (fn_shut hb getenv0_in (by decide +kernel) (by decide +kernel))))
    (fn_shut hb drain_in (by decide +kernel) (by decide +kernel))
    ⟨fn_shut hb topoEntry_in (by decide +kernel) (by decide +kernel), fn_shut hb topoSetup_in (by decide +kernel) (by decide +kernel), fn_shut hb perfCores_in (by decide +kernel) (by decide +kernel), fn_shut hb fileOpenC_in (by decide +kernel) (by decide +kernel)⟩
    (let ⟨i, h⟩ := lib_shut hb libc_in (by decide +kernel); ⟨_, i, h, Place.All.lib_flags⟩) (lib_shut hb memcpy_in (by decide +kernel)) (lib_shut hb memset_in (by decide +kernel)) (lib_shut hb getenv_in (by decide +kernel))
    (fun m b h1 h2 ↦ @open64_stops (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ ho m b h1 h2) (lib_shut hb affinity_in (by decide +kernel))
    ⟨lib_shut hb t1 (by decide +kernel), lib_shut hb t2 (by decide +kernel), lib_shut hb t3 (by decide +kernel), lib_shut hb t4 (by decide +kernel), lib_shut hb t5 (by decide +kernel), lib_shut hb t6 (by decide +kernel),
      lib_shut hb t7 (by decide +kernel), lib_shut hb t8 (by decide +kernel)⟩
    (lib_shut hb startStop_in (by decide +kernel))⟩

/-- **The model library makes no build**: it has its contracts at the first host, and at the host where the code of the build is data, with the same stacks. -/
theorem library_no_build (hb : BuildPlaced ke k1 k2 k3 k4 k5) {Sl : Nat} (hs : Sl ≤ 400) (off : Nat) : ∃ B Sw, B = Sl + 1312 ∧ B + 51888 ≤ Sw ∧
    RuntimeContracts (wrt B) B Sw tbP (tbP + addrOf workerIdDtpoffLabel) off ∧ LibraryNoBuildDf ke k1 k2 k3 k4 k5 (wrt B) Sw tbP off := by
  obtain ⟨Sc, B, Sw, h1, h2, h3, h4, h5, h6, h7⟩ := budgets_fit (Sl := Sl) (lib := 0) (by omega)
  obtain ⟨_, hp⟩ := cold_placed
  obtain ⟨_, hq⟩ := closed_placed hb
  have e := closed_inst (H := host2) (fs := buildFns ke k1 k2 k3 k4 k5)
  have r1 := (cold_contracts_at hp current2 topology_wrap2 pool_ne2 h1 h2 h3 h5 h6 h7 off).2.1
  have r2 := (@cold_contracts_at (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ hq (by rw [e]; exact current2) (by rw [e]; exact topology_wrap2) (by rw [e]; exact pool_ne2) _ _ _ _ _ h1 h2 h3 h5 h6 h7 off trivial).2.1
  obtain ⟨_, hg⟩ := lib_shut hb getenv_in (by decide +kernel)
  rw [congrFun (congrArg (@addrOf) e) workerIdDtpoffLabel] at r2
  exact ⟨B, Sw, h6, h5, r1, ⟨r2, @getenv_anyHost (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ hg _ _⟩,
    @ProverX64V3Clmul.DispKit.LibDf.of_contracts (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ dfKept2.mask r2⟩

/-- The model library answers each request for random bytes at the closed host. -/
theorem hrkCalls_shut (hb : BuildPlaced ke k1 k2 k3 k4 k5) (B S : Nat) : @HrkCalls (closedHost (buildFns ke k1 k2 k3 k4 k5)) (wrt B) S bumpW seenE :=
  @hrkCalls_of_lib (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ dfKept2.mask (lib_shut hb entropy2 (by decide +kernel)) (lib_shut hb libc_in (by decide +kernel)) B S

end

/-- **The premises of `fail_no_build` hold together**, with no premise: those at Prove's entry (`EntryPremises`), on an input on which the executor fails, and the two on the library's own steps. -/
theorem cold_no_build {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw S Sc ke kp k ks kw T k1 k2 k3 k4 k5,
    EntryPremises b fInput R M tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw S Sc ke kp k ks kw none T bumpW seenE ∧ fInput.execution = .error (0, .outOfMemory) ∧ BuildPlaced ke k1 k2 k3 k4 k5 ∧
      LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) ∧ RandomNoBuild ke k1 k2 k3 k4 k5 T b.rt bumpW seenE := by
  obtain ⟨ke, k1, k2, k3, k4, k5, hb⟩ := buildPlaced_of_list list2
  obtain ⟨B, Sw, hB, hSw, hR, lib⟩ := library_no_build hb hs (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := prove2
  obtain ⟨_, hkp⟩ := (PlacedCode.runCode list2 more2 hb.exec).cpuProve
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, -⟩ := execFns_of_listPlaced list2 more2
  obtain ⟨_, h3⟩ := walk_of_list list2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI, hO, hM⟩ := premisesFault (B := B) hostFacts2 hX hk
  obtain ⟨Sc, hL, c1, c2, c3⟩ := proveLibraryDf_of_stacks (T := 130160) hR (.of_contracts dfKept2 hR) (show max (B + 128448) (2 * B + 9936) ≤ 130160 by omega) hSw
  obtain ⟨T, hT, hT0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨(bFault k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).m0, Host.addrOf k⟩
  have hr := randomNoBuild_of_calls hb hT (by rw [hT0]; rfl) (hrkCalls_shut hb B B)
  exact ⟨bFault k B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), _, _, Sw, _, Sc, ke, _, _, _, _, T, k1, k2, k3, k4, k5, {
    fits := by decide +kernel
    list := list2
    more := more2
    prove := hk
    execution := hb.exec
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
    valid := valid_fault
    rate := rate_fault
    trace := hT
    base := by rw [hT0]; rfl
    entry := hT0
    random := hr.on
    mask := pathMask_of_legal hI
    tables := tables_pos windows2 }, fails, hb, lib, hr⟩

/-- They are the premises of `fail_no_build`. -/
example {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb eno : BitVec 64} {off Sw S Sc ke kp k ks kw k1 k2 k3 k4 k5 pc : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {T : Nat → MachineState} {V : Hrk.Seen}
    {f : LeanVM.Prover.Exec.Fault} (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) (hx : x.execution = .error (pc, f)) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (hL : RandomNoBuild ke k1 k2 k3 k4 k5 T b.rt eno V) :=
  fail_no_build h.list h.more h.prove hb h.link h.exec h.objects h.library lib hlv h.claimStack h.workerStack h.callerStack h.legal h.kept h.valid h.rate hx h.trace h.base h.entry hL h.mask h.tables

end

#guard_axioms library_no_build
#guard_axioms cold_no_build

end ProverAsm.Witness.ColdCall
