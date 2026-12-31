import ProverX64V3Clmul.Shim.P08.ExitExecutor
import ProverAsm.Witness.SetupConditions
import ProverAsm.Heavy

/-!
# The two setups at the host with data at the exits (x86-64)

`exitHost A` is the host with the code at the addresses `A` replaced by data, so no step starts at `A` there. This file gives the runtime's contracts at that host, `RuntimeContracts`, from less than itself:

- **`TOPOLOGY`'s setup and `POOL`'s setup are proved there** from the placed code of the ingested functions (`setupBodies`), which has no instruction at an exit (`setup_apart`);
- **`LibraryPassesNoExit`** is a premise: what the C library does, and that it passes none of the exits;
- **`EnvironmentUnset`** is a premise: `DBG_PROF` and `RUST_MIN_STACK` are not set;
- **`ThreadsPassNoExit`** is a premise with three open obligations: the same for `drain`, for the start of a new thread, and for std's code after a refused thread. This code is in the prover's file and is to be proved.

`runtime_exitHost`: the contracts. `libDf_exitHost`: `bcmp` and the two setups return there with the direction flag clear (`LibDf`); for `bcmp` this is a field of the premise on the library, for the setups it is proved. `setups_exitHost`: the conditions of the two setups, `SetupConditions`, for their named ends.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.DispKit (InBody stopLabels noStops SetupConditions SetupSystem SetupParts)

/-! ## The premises -/

/-- **The C library where the pool is set up**: its contracts with `Sl` bytes of stack, and those of the functions that make a thread. `Sc`: the stack of a call in the setup, `Sw`: a job's, `lib`: what the library keeps of a new thread's stack. -/
structure ThreadLibrary [Host] (rt : Runtime) (Sl Sc Sw lib : Nat) (At : Attrs) (Ks : PthreadKeys) (tb : BitVec 64) (off : Nat) : Prop where
  library : LibraryAt rt Sl tb
  /-- `bcmp` returns with the direction flag clear, as the ABI asks. -/
  flag : BcmpSpecDf Sl
  /-- `pthread_attr_init` and the other functions that a turn of the setup calls. -/
  calls : SpawnLibc rt At Sc
  /-- `pthread_create`, for each set `E` of ends of the new thread's start. -/
  create : ∀ E : MachineState → Prop, PthreadCreateSpec E rt Ks At Sc Sw lib off (Kraken.label! threadStartLabel)
  stack : StackLeft rt Sc Sw lib
  above : Sl + 400 ≤ Sc
  least : 416 ≤ Sc
  budget : Sc + 896 ≤ rt.budget

/-- **While the C library runs, it passes none of the prover's exits** `A`. In Lean: the C library and the loader have their contracts also at `exitHost A`, the host with data at the exits, where no step can start at one of them.

**This is an assumption on the C library.** The contracts at the first host do not give it: they say what a call returns, and not through which addresses it runs. No real library is shown to meet it. The part for the return address and the five places of the text holds for the model library.

- `fits`: the runtime's budget and its law on the threads' records speak of the pinned code;
- `topology`: the functions of the C library that `TOPOLOGY`'s setup calls, with the kernel's files;
- `pool`: the functions that the prover calls, and those with which `POOL`'s setup makes the threads. `Sb`: the library's stack in that setup.

That two variables of the environment are not set is a premise of its own, `EnvironmentUnset`. -/
structure LibraryPassesNoExit [Host] (A : List Int64) (rt : Runtime) (Sb Sc Sw : Nat) (At : Attrs) (Ks : PthreadKeys) (tb : BitVec 64) (off : Nat) : Prop where
  fits : @RuntimeFits (@instLabelsOfHost (exitHost A)) rt rt.budget
  topology : ∃ (R : Hrk.Retries rt) (M : MountInfo rt) (St : Nat) (e : BitVec 64), @SetupLibc (exitHost A) rt R M St tb e ∧ 2400 + St ≤ rt.budget
  pool : ∃ lib, @ThreadLibrary (exitHost A) rt Sb Sc Sw lib At Ks tb off

/-- **The environment variables `DBG_PROF` and `RUST_MIN_STACK` are not set.** In Lean: `getenv` returns null for the two names, also at `exitHost A`, so it passes none of the exits `A` while it looks them up.

**This is an assumption on the environment of the process.**

- `dbgProf`: `DBG_PROF`, which makes the prover print times. This limit was approved on 25 December 2026;
- `minStack`: `RUST_MIN_STACK`, from which std takes the stack of a new thread. It changes only the stack size of the workers, and is read only where the pool is set up. **This limit is not approved yet.** `Sb`: the library's stack in that setup. -/
structure EnvironmentUnset [Host] (A : List Int64) (rt : Runtime) (Sb : Nat) : Prop where
  dbgProf : @GetenvDbgProfSpec (exitHost A) rt rt.budget
  minStack : @ProverAsm.Runtime.X64.EnvLookup.Closure.GetenvUnsetSpec (exitHost A) minStackKey rt Sb

/-- **While the pool's dispatch and std's code for threads run, they pass none of the prover's exits** `A`: their contracts hold also at `exitHost A`.

**These are three open obligations on code of the prover's own file, ours and std's. They are no assumptions that stay**: each is to be proved. `kl`: the place of the closure that makes the threads. -/
structure ThreadsPassNoExit [Host] (A : List Int64) (rt : Runtime) (Sc Sw kl : Nat) (At : Attrs) (Ks : PthreadKeys) (tb : BitVec 64) (off : Nat) (W : MachineState → Prop) : Prop where
  /-- **Obligation 1: `drain`**, the pool's dispatch, with each stack from the runtime's budget to a worker's. It needs the run relation of the threads. -/
  drain : ∀ S', rt.budget ≤ S' → S' ≤ Sw → @DrainSpec (exitHost A) rt S' (tb + addrOf workerIdDtpoffLabel) off
  /-- **Obligation 2: the start of a new thread** gives the hand back, or ends in `W`; and the same with a stop entry as the end. It needs the run relation of the threads. -/
  start : @WorkerStartSpec (exitHost A) W rt Ks Sc Sw off ∧ @WorkerStartSpec (exitHost A) (@AtStop (@instLabelsOfHost (exitHost A))) rt Ks Sc Sw off
  /-- **Obligation 3: std's code after a refused thread, or with all thread ids used, comes to a stop entry.** This code runs on one thread. `DispKit.poolAbort_ends` follows it, but under more premises: the contracts of three drop functions, the text of the error, and that `stderr` is free. This field has none of them.
  **It is suspected false as it stands** for a state in which another thread holds `stderr`: there the message would wait for ever. The contract `PoolInitSpec`, for which it is asked, has no such condition either. -/
  refused : @IdExhaustedStops (exitHost A) (@AtStop (@instLabelsOfHost (exitHost A))) ∧ ∀ σ c P T m p wp, @ClosurePre (@instLabelsOfHost (exitHost A)) rt Sc σ c P T m → @SpawnReady (@instLabelsOfHost (exitHost A)) Sc σ c P tb m →
    @RefusedTwice (exitHost A) kl rt Sc σ c P tb off T m p wp At (@AtStop (@instLabelsOfHost (exitHost A))) ∧ @CreateFails (exitHost A) kl rt Sc σ c P tb off T m p wp At (@AtStop (@instLabelsOfHost (exitHost A)))

/-! ## The setups' code -/

/-- The functions of the two setups and what they call. -/
def setupBodies : List (List Directive) :=
  [Pool.ParallelPoolClosure0.code, Pool.ParallelPoolClosure02.code, Runtime.Getenv0.code, Pool.TopologyTopologyClosure0.code, Pool.TopologyTopologyClosure02.code, Pool.TopologyPerfCores.code,
    Isa.RustcRustAlloc.code, Isa.OnceCall.code, Isa.LinuxHashmapRandomKeys.code, Isa.ErrorError.code, Runtime.DeviceInit.code, Runtime.CStringFromVec.code,
    Runtime.CStringNew.code, Runtime.CStrOpen.code, Runtime.CStrStat.code, Runtime.TryStatx.code, Runtime.FsMetadata.code, Runtime.DecodeErrorKind.code,
    Runtime.FsExists.code, Runtime.BufferCapacity.code, Runtime.SmallProbeRef.code, Runtime.SmallProbeFile.code, Runtime.ReadToEnd.code, Runtime.FileReadToString.code,
    Runtime.ReadToStringInner.code, Runtime.CgroupQuotaV1.code, Runtime.CgroupMount0.code, Runtime.CgroupMount1.code, Runtime.PathNextBack.code, Runtime.OsStrBoundary.code,
    Runtime.PathBufPop.code, Std.TrimMatchesIsWhitespace.code, Std.StringString2.code, Std.HasherWrite.code, Std.MakeHasherClosure0.code, Std.AllocGlobal3.code,
    Std.RawVecInnerFinishGrow3.code, Runtime.FindMountpoint.code, Runtime.FileOpenC.code, Runtime.IsInterrupted.code, Runtime.ReserveStd.code, Runtime.FinishGrowStd.code,
    Isa.ConvertsFromUtf8.code, Runtime.TrimStd.code, Runtime.MemchrAligned.code, Runtime.SplitNextBack.code, Runtime.PathStripPrefix.code, Runtime.PathStartsWith.code,
    Runtime.PathNext.code, Runtime.PathComponentEq.code, Runtime.PathAsPath.code, Runtime.PathParseBack.code, Runtime.ToVecU8.code, Runtime.FormatInner.code,
    Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code, Isa.RawVecInnerFinishGrow.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code,
    Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code,
    Runtime.ThreadNew.code, Runtime.Register.code, Runtime.SpawnHooksDrop.code]

private theorem setup_apart : (setupBodies.all fun F ↦ noStops F && apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code) = true := by heavy_decide

/-- **The setups' functions are clear of the exits.** -/
theorem setup_clear [Host] {kp ke : Nat} {r : Int64} (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : Clear setupBodies [r]) : Clear setupBodies (exitAddrs kp ke r) :=
  .of_exits hs hp he hr setup_apart

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) : B ∈ proverFunctions.map Prod.snd :=
  List.mem_map.2 ⟨(l, B), List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩, rfl⟩

private theorem setup_sub : setupBodies ⊆ proverFunctions.map Prod.snd := by
  simp only [setupBodies, List.cons_subset]
  exact ⟨body_at 8 11 rfl rfl, body_at 8 12 rfl rfl, body_at 10 29 rfl rfl, body_at 8 17 rfl rfl, body_at 8 18 rfl rfl, body_at 8 16 rfl rfl,
    body_at 4 42 rfl rfl, body_at 4 27 rfl rfl, body_at 4 25 rfl rfl, body_at 4 3 rfl rfl, body_at 10 9 rfl rfl, body_at 10 3 rfl rfl,
    body_at 10 4 rfl rfl, body_at 10 1 rfl rfl, body_at 10 2 rfl rfl, body_at 10 61 rfl rfl, body_at 10 28 rfl rfl, body_at 10 8 rfl rfl,
    body_at 10 27 rfl rfl, body_at 10 0 rfl rfl, body_at 10 53 rfl rfl, body_at 10 52 rfl rfl, body_at 10 43 rfl rfl, body_at 10 11 rfl rfl,
    body_at 10 44 rfl rfl, body_at 10 7 rfl rfl, body_at 10 5 rfl rfl, body_at 10 6 rfl rfl, body_at 10 39 rfl rfl, body_at 10 34 rfl rfl,
    body_at 10 36 rfl rfl, body_at 11 43 rfl rfl, body_at 11 42 rfl rfl, body_at 11 14 rfl rfl, body_at 11 17 rfl rfl, body_at 11 2 rfl rfl,
    body_at 11 33 rfl rfl, body_at 10 12 rfl rfl, body_at 10 10 rfl rfl, body_at 10 32 rfl rfl, body_at 10 50 rfl rfl, body_at 10 16 rfl rfl,
    body_at 4 2 rfl rfl, body_at 10 60 rfl rfl, body_at 10 33 rfl rfl, body_at 10 55 rfl rfl, body_at 10 42 rfl rfl, body_at 10 41 rfl rfl,
    body_at 10 38 rfl rfl, body_at 10 37 rfl rfl, body_at 10 35 rfl rfl, body_at 10 40 rfl rfl, body_at 10 59 rfl rfl, body_at 10 26 rfl rfl,
    body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 4 37 rfl rfl, body_at 10 17 rfl rfl, body_at 10 18 rfl rfl,
    body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    body_at 10 58 rfl rfl, body_at 10 45 rfl rfl, body_at 10 54 rfl rfl, List.nil_subset _⟩

section
variable [Host] {A : List Int64} {kl : Nat}

private theorem setup_op (hA : Clear setupBodies A) (hl : ListPlaced) (i : Nat) {F : List Directive} (hi : setupBodies[i]? = some F) : ∃ k, @Placed (exitHost A) F k := by
  have hF := List.mem_of_getElem? hi
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (setup_sub hF)
  exact (hl g hg).imp fun _ ↦ hA.placed hF

private theorem fmt_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) : @ProverAsm.Runtime.X64.Fmt.FmtPlaced (exitHost A) := by
  have op := @setup_op _ A hA hl
  exact @ProverAsm.Runtime.X64.Fmt.FmtPlaced.mk (exitHost A) (op 53 rfl) (op 54 rfl) (op 55 rfl) (op 56 rfl) (op 57 rfl) (op 58 rfl) (op 59 rfl) (op 60 rfl) (op 61 rfl) (op 62 rfl) (op 63 rfl) (op 64 rfl) (op 65 rfl)

/-- **`TOPOLOGY`'s setup is placed at the host with data at the exits.** -/
theorem setupCode_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) : @SetupCode (exitHost A) := by
  have op := @setup_op _ A hA hl
  have mount := @Mount.MountCode.mk (exitHost A) (op 37 rfl) (op 38 rfl) (op 39 rfl) (op 40 rfl) (op 41 rfl) (op 42 rfl) (op 43 rfl) (op 44 rfl) (op 45 rfl) (op 46 rfl) (op 47 rfl) (op 48 rfl) (op 49 rfl) (op 50 rfl) (op 51 rfl) (op 52 rfl)
  exact @SetupCode.mk (exitHost A) (op 3 rfl) (op 4 rfl) (op 5 rfl) mount (fmt_exitHost hA hl) (op 6 rfl) (op 7 rfl) (op 8 rfl) (op 9 rfl) (op 10 rfl) (op 11 rfl) (op 12 rfl) (op 13 rfl) (op 14 rfl) (op 15 rfl) (op 16 rfl) (op 17 rfl) (op 18 rfl) (op 19 rfl) (op 20 rfl) (op 21 rfl) (op 22 rfl) (op 23 rfl) (op 24 rfl) (op 25 rfl) (op 26 rfl) (op 27 rfl) (op 28 rfl) (op 29 rfl) (op 30 rfl) (op 31 rfl) (op 32 rfl) (op 33 rfl) (op 34 rfl) (op 35 rfl) (op 36 rfl)

/-- **So is `POOL`'s**, with the closure that makes the threads at `kl`. -/
theorem setupPlaced_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) (hk : Placed Pool.ParallelPoolClosure02.code kl) : @SetupPlaced (exitHost A) kl := by
  have op := @setup_op _ A hA hl
  exact @SetupPlaced.mk (exitHost A) kl (op 0 rfl) (op 7 rfl) (@LoopPlaced.mk (exitHost A) kl (hA.placed (List.mem_of_getElem? (i := 1) rfl) hk)
    (@SpawnPlaced.mk (exitHost A) (op 66 rfl) (op 11 rfl) (op 57 rfl) (op 67 rfl) (op 68 rfl)) (fmt_exitHost hA hl) (op 2 rfl))

variable {rt : Runtime} {Sb Sc Sw : Nat} {At : Attrs} {Ks : PthreadKeys} {tb : BitVec 64} {off : Nat} {W : MachineState → Prop}

private theorem spawn_of {Sl lib : Nat} {E : MachineState → Prop} (L : ThreadLibrary rt Sl Sc Sw lib At Ks tb off) (g : ProverAsm.Runtime.X64.EnvLookup.Closure.GetenvUnsetSpec minStackKey rt Sl) (h : WorkerStartSpec E rt Ks Sc Sw off) : SpawnExternal rt Sc Sl off At Ks Sw lib E :=
  ⟨L.calls, L.create E, g, L.stack, h⟩

/-- **The runtime's contracts at the host with data at the exits.** -/
theorem runtime_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) (hk : Placed Pool.ParallelPoolClosure02.code kl) (ht : addrOf topologyLabel ≠ 0) (hw : rt.budget ≤ Sw) (L : LibraryPassesNoExit A rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset A rt Sb)
    (T : ThreadsPassNoExit A rt Sc Sw kl At Ks tb off W) : @RuntimeContracts (exitHost A) rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost _ := mask_inst
  obtain ⟨R, M, St, a, h1, h2⟩ := L.topology
  obtain ⟨lib, P⟩ := L.pool
  have P' := P
  obtain ⟨hL, -, -, -, -, b1, b2, b3⟩ := P'
  exact @runtimeContracts_of_library (exitHost A) rt Sb Sc rt.budget Sw lib kl off tb _ At Ks (setupPlaced_exitHost hA hl hk) hL b1 b2 b3 L.fits (by rw [e])
    (@topology_init_all (exitHost A) rt R M rt.budget St tb a (setupCode_exitHost hA hl) h1 h2 (by rw [e]; exact ht)) T.drain hw (@spawn_of (exitHost A) _ _ _ _ _ _ _ _ _ _ P V.minStack T.start.2) T.refused

/-- The setup of `TOPOLOGY` at the stops `AtStop`, with the direction flag clear at the return. -/
private theorem topologyDf_wide {S : Nat} (h : TopologyInitDfIn TopoStop rt S tb) : TopologyInitDfIn AtStop rt S tb := fun σ m hm ↦
  (h σ m hm).mono fun _ ↦ Or.imp_right fun h ↦ ⟨h.1, h.1⟩

/-- **`PoolInitSpec`'s contract with the direction flag clear at the return**, from placed code, the library's contracts and the premises on the threads. The proof is that of `poolInitSpec_of_external`, which forgets the flag. -/
private theorem poolInitDf_of {Sl lib : Nat} (hp : SetupPlaced kl) (L : LibraryAt rt Sl tb) (hl : Sl + 400 ≤ Sc) (hc : 416 ≤ Sc) (H : SpawnExternal rt Sc Sl off At Ks Sw lib AtStop)
    (hR : IdExhaustedStops AtStop ∧ ∀ σ c P T m p wp, ClosurePre rt Sc σ c P T m → SpawnReady Sc σ c P tb m → RefusedTwice kl rt Sc σ c P tb off T m p wp At AtStop ∧ CreateFails kl rt Sc σ c P tb off T m p wp At AtStop) :
    ProverX64V3Clmul.DispKit.PoolInitIn AtStop rt (initStack Sc) tb off := by
  intro σ T m h
  obtain ⟨_, hp0⟩ := hp.entry
  obtain ⟨_, hp1⟩ := hp.once
  obtain rfl : σ.tls 0 = tb := h.2.1
  have hmal' := L.malloc.up (S' := Sc) (by omega)
  have hpos := L.memalign.up (S' := Sc) (by omega)
  have honce := OnceWalk.onceCall_spec (rt := rt) (S := Sc + 736) hp1
  have hT : 1 ≤ T := (Entry.of_pre h).topo.elim fun _ h ↦ h.elim fun _ h ↦ h.2.2.2.2
  rcases Nat.lt_or_ge T 2 with hT2 | hT2
  · obtain rfl : T = 1 := by omega
    exact poolInit_one hp0 hp.loop.closure honce hmal' hpos σ m h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := id h
    exact poolInit_many hp0 hp.loop.closure honce hmal' hpos (L.tls.up (by omega)) L.plt
      (spawnTurn_or hp.loop H (fun _ ↦ AllocStop.atStop) (fun _ h ↦ h) ⟨hR.1, sites_stop hp.loop.closure, hR.2⟩ hl hc L.malloc L.realloc L.memcpy L.cxa (h15 hT2).1) hT2 σ m h

/-- **`bcmp` and the two setups return there with the direction flag clear.** -/
theorem libDf_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) (hk : Placed Pool.ParallelPoolClosure02.code kl) (ht : addrOf topologyLabel ≠ 0) (L : LibraryPassesNoExit A rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset A rt Sb)
    (T : ThreadsPassNoExit A rt Sc Sw kl At Ks tb off W) : @ProverX64V3Clmul.DispKit.LibDf (exitHost A) rt rt.budget tb off := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost _ := mask_inst
  obtain ⟨R, M, St, a, h1, h2⟩ := L.topology
  obtain ⟨lib, P⟩ := L.pool
  have P' := P
  obtain ⟨hL, hf, -, -, -, b1, b2, b3⟩ := P'
  exact @ProverX64V3Clmul.DispKit.LibDf.mk (exitHost A) _ _ _ _ (@BcmpSpecDf.up (exitHost A) _ _ hf (by omega))
    (@topologyDf_wide (exitHost A) _ _ _ (@topology_init_ends (exitHost A) _ _ _ _ _ _ _ (setupCode_exitHost hA hl) h1 h2 (by rw [e]; exact ht)))
    (@poolInitIn_up (exitHost A) _ _ _ _ _ _ (@poolInitDf_of (exitHost A) _ _ _ _ _ _ _ _ _ _ (setupPlaced_exitHost hA hl hk) hL b1 b2 (@spawn_of (exitHost A) _ _ _ _ _ _ _ _ _ _ P V.minStack T.start.2) T.refused) b3)

/-- **The conditions of the two setups there**, for the runs from `s0`, from the conditions on the system. -/
theorem setups_exitHost (hA : Clear setupBodies A) (hl : ListPlaced) (hk : Placed Pool.ParallelPoolClosure02.code kl) (ht : addrOf topologyLabel ≠ 0) (hP : addrOf poolLabel ≠ 0) (L : LibraryPassesNoExit A rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset A rt Sb)
    (T : ThreadsPassNoExit A rt Sc Sw kl At Ks tb off W) {s0 : MachineState} (h : @SetupSystem (exitHost A) s0) : @SetupConditions (exitHost A) rt tb off kl W s0 := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost _ := mask_inst
  obtain ⟨lib, P⟩ := L.pool
  have P' := P
  obtain ⟨hL, -, -, -, -, b1, b2, b3⟩ := P'
  obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, hloop⟩ := setupPlaced_exitHost hA hl hk
  obtain ⟨-, -, -, -, -, -, -, uma, -, -, utl, -⟩ := @LibraryAt.up (exitHost A) _ _ _ _ hL (Nat.le_trans (Nat.le_add_right Sb 400) b1)
  obtain ⟨hmc, -, -, -, hml, -, hre, -, -, -, -, hpl, -, hcx⟩ := hL
  exact @SetupConditions.mk (exitHost A) _ _ _ _ _ _ h (@SetupParts.mk (exitHost A) _ _ _ _ _ (setupCode_exitHost hA hl) (by rw [e]; exact ht) L.topology
    ⟨Sc, Sb, k0, k1, Sw, lib, At, Ks, @ProverAsm.Witness.ColdCall.PoolLibrary.mk (exitHost A) _ _ _ _ _ _ _ _ _ _ _ _ _ b3 hk0 hk1 hloop (by rw [e]; exact hP) (@spawn_of (exitHost A) _ _ _ _ _ _ _ _ _ _ P V.minStack T.start.1) b1 b2 hml hre uma hmc hcx utl hpl⟩)

end

end Frozen.P08

#guard_axioms Frozen.P08.runtime_exitHost
#guard_axioms Frozen.P08.libDf_exitHost
#guard_axioms Frozen.P08.setups_exitHost
