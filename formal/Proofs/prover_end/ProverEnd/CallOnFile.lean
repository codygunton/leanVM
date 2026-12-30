module

public import ProverEnd.PublishedOnLoaded
public import ProverX64V3Clmul.Execute.ExecOnce.ProveFirst
import ProverAsm.Contract.Prove.InMem

/-!
# What a checked and loaded file gives for a call of Prove

- `RunPlaces`: the places of the five functions that a run of Prove names. `runPlaces`: a program with the ingested functions has them.
- `CallOnFile`: the premises of a theorem on a call of Prove that are not on the library, the stacks, the random keys or the input's values: the code, the linked file, and the state at the call.
- `callOnFile_of_loaded`: they hold for each call in a process that loaded a checked file, from `ProcessAt`, `CallRest` and `hMx`.
- `callOnFile_first`: at the first call of a process, `FirstState`, `ProcessStart` and `ProveInput` stand in the place of `CallRest` and `hMx`. The memory of earlier calls is then the thread's own
  thread-locals (`OwnThread`), and the input's areas are those with memory (`InMem`).
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

@[expose] public section

/-- **The places of the functions that a run of Prove names**: `leanvm_prover_prove` at `kp`, `prove_execution` at `cd`, `execute_once` at `k`, `segments::run` at `ks`, `walk::<Mem>` at `ke`. Each
state of a run is named by a place. -/
structure RunPlaces [Host] (kp cd k ks ke : Nat) : Prop where
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code kp
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd
  once : Placed ExecuteExecuteOnce.code k
  segments : Placed SegmentsRun.code ks
  walk : Placed ExecuteMem.code ke

/-- **The code, the linked file and the state at a call** of Prove at `b`, for the memory `M` and the table `t` that earlier calls left. -/
structure CallOnFile [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) : Prop where
  list : ListPlaced
  more : MorePlaced
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ExecLink
  objects : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  legal : LegalCall b x R tb cell off M t
  apart : ∀ q, M q → ¬ InRegions execOnly.readOnly q

end

public section

/-- The function at place `j` of the directory at place `i`. -/
private theorem placed_at [Host] (h : ListPlaced) (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : ProverAsm.Statement.X64.proverDirs[i]? = some F)
    (hB : F[j]? = some (l, B)) : ∃ k, Placed B k :=
  h (l, B) (List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩)

/-- **The five functions are in the program** where the ingested functions are. -/
theorem runPlaces [Host] (h : ListPlaced) : ∃ kp cd k ks ke, RunPlaces kp cd k ks ke := by
  obtain ⟨kp, h1⟩ := placed_at h 9 10 rfl rfl
  obtain ⟨cd, h2⟩ := placed_at h 9 1 rfl rfl
  obtain ⟨k, h3⟩ := placed_at h 2 8 rfl rfl
  obtain ⟨ks, h4⟩ := placed_at h 2 67 rfl rfl
  obtain ⟨ke, h5⟩ := placed_at h 2 16 rfl rfl
  exact ⟨kp, cd, k, ks, ke, h1, h2, h3, h4, h5⟩

section
variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- **A checked layout has the code.** -/
theorem listPlaced_of_file (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ListPlaced :=
  (proverLayout_facts hX (proverFile_layout hok)).1

/-- **Each call in a process that loaded a checked file.** -/
theorem callOnFile_of_loaded (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      (_hld : BytesLoaded bs b.m0.dmem) (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
      (_C : CallRest b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q), CallOnFile b x R tb cell off M t := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb cell off M t hld P C hMx
  obtain ⟨f1, m1, f2, m2⟩ := proverFile_facts hX hok hld
  obtain ⟨h1, h2⟩ := objects_of_process m2 P
  obtain ⟨hl, hm, F, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := proverLayout_facts hX (proverFile_layout hok)
  exact ⟨hl, hm, buildRunLink_of_facts F, ⟨_, _, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, execLink_of_facts F, execOnlyAt_of_facts F f2 h1 fun r hr c hc ↦ h2 r hr c (prove_sub_all.cells tb hc), F.tables,
    C.legal (callImage_of_process F.link f1 m1 P), hMx⟩

/-- **The first call in a process that loaded a checked file.** -/
theorem callOnFile_first (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} (_hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
      (_hld : BytesLoaded bs b.m0.dmem) (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
      (_hF : FirstState proveImageAll tb b.m0.dmem) (_hS : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R),
      CallOnFile b x (InMem R b.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none := by
  let : Host := mkX64HostExt spec lay X hX
  intro b x R tb off hp hld P hF hS I
  obtain ⟨f1, m1, f2, m2⟩ := proverFile_facts hX hok hld
  obtain ⟨h1, h2⟩ := objects_of_process m2 P
  obtain ⟨hl, hm, F, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := proverLayout_facts hX (proverFile_layout hok)
  have hI := callImage_of_process F.link f1 m1 P
  have hO := execOnlyAt_of_facts F f2 h1 fun r hr c hc ↦ h2 r hr c (prove_sub_all.cells tb hc)
  exact ⟨hl, hm, buildRunLink_of_facts F, ⟨_, _, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, execLink_of_facts F, hO.areas fun _ hq ↦ hq.area, F.tables,
    legalCall_first hp F.gPow ⟨hI.link, hI.file, hI.loader, hI.held, hF⟩ hS I, hO.first_off proveImage_statics hI.loader.scratch⟩

end

end

#guard_axioms runPlaces
#guard_axioms callOnFile_of_loaded
#guard_axioms callOnFile_first
#guard_axioms listPlaced_of_file

end ProverEnd
