module

public import ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverX64V3Clmul.Execute.ExecOnce.StartBeside
public import ProverX64V3Clmul.Execute.ExecOnce.StartTrace
public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Runtime.TraceOff
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.Handoff.FaultPublish
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Contract.Prove.StartedEnds
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn
import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverX64V3Clmul.Runtime.BodyOff
import ProverX64V3Clmul.Shim.Spec
import ProverX64V3Clmul.Shim.DecodeOp.Leaf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp
import all ProverAsm.Contract.Prove.HoldEntry
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverAsm.Heavy

/-!
# An input on which the executor fails makes no build (x86-64)

Prove in a legal call, on a valid input on which the statement's executor fails, one execution of it:

- **`fail_no_build`**: from Prove's entry to its return, to a stop entry or to a named end of one of the two setups (`NoBuildEnd`), the calling thread is at no instruction of the build: not at 118 of `cpu::prove_execution`, where the build starts, nor
  anywhere in that function from its directive 69 on, nor in a fill of a table (`buildFns`). Or a request for random bytes in `start` is asked again for ever, or does not return: then no place of the execution is at such an instruction;
- **`fail_no_build_call`**: the same from Prove's call of `cpu::prove` on, with no premise on `start` and none on the random bytes.

**Why a premise on the library is needed** (`LibraryNoBuild`). The contracts say where a call of the library ends, not which addresses it passes. A `memcpy` that meets its contract can pass the code of
another function (`memcpySpec_passes`). So the theorem can not follow from the contracts as they are. The premise is the same contracts at the host where the code of the build is data (`closedHost`),
where no step can start in it. In words: a library call, while it runs, executes no instruction of the build. `drain`, `Once::call` and the two setups are among these contracts. No real library is shown to meet it. The `_libDf` forms take `LibraryNoBuildDf`, with `LibDf` at that host in the place of `DfKept`;
`LibraryNoBuild` gives it on a host where every step keeps the direction flag (`LibraryNoBuild.toDf`).

**The random bytes** (`RandomNoBuild`). `fail_no_build` has no premise on `start` or on `RandomState::new`: it takes the calls that ask for random bytes one by one, as `p05_call` does (`HrkCallsOn`), and of each that while it runs it executes no instruction of the
build. The system may refuse: the execution then comes to a stop entry. `randomNoBuild_of_calls`: contracts by which each request returns, at that host, give it.

**A request of `TOPOLOGY`'s setup** (`RequestIn`) is one more end. The contracts of the files and of the count of processors say what holds if such a request returns, and not through which code it runs until then. So the host with the build as data does
not say that the request makes no build: the end says where the request is, and that an execution from there may come to the build before the request returns. Until that end the calling thread is at no instruction of the build.

**No walk is made again.** The theorems on the prover's code hold for each host. They are taken at `closedHost`: each function on the way is placed there, as it has no label in common with the build
(`build_beside`, `start_beside`), and of `prove_execution` only its first 69 directives are used. The given execution, up to its first place in the build, is one of that host (`Trace.shut`, `Trace.frozen`).

**Not said**: a rate that is not taken (status 16); status 18, where the executor halts and the call passes 69; what a worker's thread does; that a stop entry is a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.Handoff (isa_placed fault_bytes CpuFaultReturn CpuLateReturn publish_fault)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.DispKit
open ProverAsm.Runtime.Hrk (AsksAt BlockedAt CallSpec EntropyAt HrkCalls HrkCallsOn HrkCallsWith LeafSite PathMaskAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok joinStop_ok)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel EntryBase EntryHyp JumpTableAt RunOk callProve)
open ProverX64V3Clmul.Shim.StartK (CallBack LeafLater RandomPlaced StartBlockedAt StartEndlessAt StartPlaced leafLater_back leafLater_on randomPlaced_of_list startPlaced_of_list start_of_leaf_placed)

@[expose] public section

/-- **The code of the build**: `prove_execution`, placed at `ke`, from its directive 69 on, and the five fills, placed at `k1` to `k5`. -/
def buildFns (ke k1 k2 k3 k4 k5 : Nat) : List (Nat × List Directive) := [(ke + 69, ProverX64V3Clmul.Prove.CpuProveExecution.code.drop 69), (k1, ProverX64V3Clmul.Witness.TableFill.code), (k2, ProverX64V3Clmul.Witness.TableFill2.code), (k3, ProverX64V3Clmul.Witness.TableFill3.code),
  (k4, ProverX64V3Clmul.Witness.TableFill4.code), (k5, ProverX64V3Clmul.Witness.TableFill5.code)]

/-- The six functions are placed. -/
structure BuildPlaced [Host] (ke k1 k2 k3 k4 k5 : Nat) : Prop where
  exec : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke
  fill1 : Placed ProverX64V3Clmul.Witness.TableFill.code k1
  fill2 : Placed ProverX64V3Clmul.Witness.TableFill2.code k2
  fill3 : Placed ProverX64V3Clmul.Witness.TableFill3.code k3
  fill4 : Placed ProverX64V3Clmul.Witness.TableFill4.code k4
  fill5 : Placed ProverX64V3Clmul.Witness.TableFill5.code k5

/-- **The host with the code of the functions `fs` replaced by data.** No step starts there. -/
@[reducible] noncomputable def closedHost [H : Host] (fs : List (Nat × List Directive)) : Host := H.mask (AtBad (InFns fs))

/-- **The library makes no build**: it has its contracts, and `DBG_PROF` is not set, also at the host where the code of the build is data. So a library call, while it runs, executes no instruction of it. -/
structure LibraryNoBuild [Host] (ke k1 k2 k3 k4 k5 : Nat) (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  contracts : @RuntimeContracts (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off
  profile : @GetenvDbgProfSpec (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget

/-- **The library makes no build, with the direction flag** (`LibDf`) at that host: `LibraryNoBuild`, and `bcmp` and the two setups, called with the flag clear, return with it
clear there. An assumption on the process. -/
structure LibraryNoBuildDf [Host] (ke k1 k2 k3 k4 k5 : Nat) (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop extends LibraryNoBuild ke k1 k2 k3 k4 k5 rt Sw tb off where
  df : @LibDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget tb off

/-- **The requests for random bytes on the execution `t` make no build**: the contracts of the single calls that `p05_call` takes (`HrkCallsOn`), and while a request runs `t` is at no instruction of the build (`CallOff`). A request may have no return. `__errno_location` has its
contract at the host where the code of the build is data. -/
def RandomNoBuild [Host] (ke k1 k2 k3 k4 k5 : Nat) (t : Nat → MachineState) (rt : Runtime) (e : BitVec 64) (V : Hrk.Seen) : Prop :=
  @HrkCallsWith (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt (CallOff (InFns (buildFns ke k1 k2 k3 k4 k5)) t) (fun _ _ _ _ ↦ True) rt.budget e V

/-- **A request in `TOPOLOGY`'s setup that may come to the code `Bad`**: the machine is at a request to the system, or at the search of the mounts, and there is an execution from here that comes to an address in `Bad`, and before it there is no return of this call; or
this address is the call's return address, or `read`. -/
def RequestIn [Host] (Bad : Int64 → Prop) (st : MachineState) : Prop :=
  (st.pc = Kraken.label! Topo.findMountLabel ∨ ∃ l ∈ topoRequests, st.pc = Kraken.label! l) ∧ ∃ t : Nat → MachineState, Trace t ∧ t 0 = st ∧
    ∃ n, Bad (t n).pc ∧ ((∀ j, 0 < j → j < n → ¬ BackFrom st.data (t j)) ∨ (t n).pc = retOf st.data ∨ (t n).pc = Kraken.label! "read")

/-- **The ends of an execution that makes no build**: a stop entry or a named end of a setup, or a request of `TOPOLOGY`'s setup that may come to the build. -/
def NoBuildEnd [Host] (ke k1 k2 k3 k4 k5 : Nat) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  StopOrPoolEnd tb off s0 st ∨ RequestIn (InFns (buildFns ke k1 k2 k3 k4 k5)) st

/-- **The code on the way of an input on which the executor fails**, with Prove at `k` and `prove_execution` at `ke`, of which only the 69 directives before the layout are asked. -/
structure WayPlaced [Host] (k ke : Nat) : Prop where
  way : ∀ F ∈ wayBodies, ∃ i, Placed F i
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k
  head : Placed (ProverX64V3Clmul.Prove.CpuProveExecution.code.take 69) ke

end

public section

theorem closed_inst [H : Host] {fs : List (Nat × List Directive)} : @instLabelsOfHost (closedHost fs) = @instLabelsOfHost H := mask_inst

/-- **`LibraryNoBuild` gives `LibraryNoBuildDf`**, on a host where every step keeps the direction flag. -/
theorem LibraryNoBuild.toDf [Host] {ke k1 k2 k3 k4 k5 Sw off : Nat} {rt : Runtime} {tb : BitVec 64} (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 rt Sw tb off) (hk : DfKept) :
    LibraryNoBuildDf ke k1 k2 k3 k4 k5 rt Sw tb off :=
  ⟨lib, @LibDf.of_contracts (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ hk.mask lib.contracts⟩

section
variable [Host] {k ke : Nat}

theorem WayPlaced.at_ (W : WayPlaced k ke) (n : Nat) {F : List Directive} (h : wayBodies[n]? = some F) : ∃ i, Placed F i := W.way F (List.mem_of_getElem? h)

theorem WayPlaced.back (W : WayPlaced k ke) (n : Nat) {F : List Directive} (h : backBodies[n]? = some F) : ∃ i, Placed F i :=
  W.way F (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_of_getElem? h))))

theorem WayPlaced.exec (W : WayPlaced k ke) : OnceCode ∧ SegRun.Top.SegRunPlaced ∧ ExtraPlaced :=
  execCode_of_inventory (fns := (onceCode ++ SegRun.Top.segRunCode ++ extraCode).map fun F ↦ (("" : Kraken.Label), F)) (by rw [List.map_map]; exact fun F hF ↦ List.mem_map.2 ⟨F, hF, rfl⟩) fun f hf ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hf
    exact W.way F (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hF))))

/-- It is placed, where the ingested functions are in the program. -/
theorem wayPlaced_of_list (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) : WayPlaced k ke where
  way F hF := by
    have K := runCode hl hm hke
    obtain ⟨h1, h2, h3, h4, h5⟩ := execFns_of_listPlaced hl hm
    rcases List.mem_cons.1 hF with rfl | hF
    · exact K.cpuProve
    rcases List.mem_cons.1 hF with rfl | hF
    · exact K.dropTrace
    rcases List.mem_append.1 hF with hF | hF
    · rcases List.mem_append.1 hF with hF | hF
      · simp only [execBodies, List.mem_cons, List.not_mem_nil, or_false] at hF
        rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [K.executeWith, h1, h2, h3, h4, h5]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (execCode_sub hF)
        exact hl g hg
    · simp only [backBodies, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      exacts [⟨_, hp⟩, isa_placed hl 31 rfl, isa_placed hl 19 rfl]
  prove := hp
  head := hke.take 69

end

end

/-! ## The host with the build closed -/

section
variable [H : Host] {tb : BitVec 64} {off : Nat} {ke k1 k2 k3 k4 k5 : Nat}

private theorem mem_build (h : BuildPlaced ke k1 k2 k3 k4 k5) {G : Nat × List Directive} (hG : G ∈ buildFns ke k1 k2 k3 k4 k5) : G = (ke + 69, ProverX64V3Clmul.Prove.CpuProveExecution.code.drop 69) ∨ G.2 ∈ fillBodies ∧ Placed G.2 G.1 := by
  rcases List.mem_cons.1 hG with rfl | hG
  · exact .inl rfl
  refine .inr ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [fillBodies], h.fill1⟩
  · exact ⟨by simp [fillBodies], h.fill2⟩
  · exact ⟨by simp [fillBodies], h.fill3⟩
  · exact ⟨by simp [fillBodies], h.fill4⟩
  · exact ⟨by simp [fillBodies], h.fill5⟩

/-- **A function beside the build is placed at the host with the code of the build masked.** -/
theorem placed_beside (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} {i : Nat} (hF : ∀ G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies, apart F G = true) (h : Placed F i) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  h.mask fun j hj hz hc ↦ by
    obtain ⟨G, hG, n, hn, hz', e⟩ := hc
    rcases mem_build hb hG with rfl | ⟨h1, h2⟩
    · dsimp only at hn hz' e
      rw [List.length_drop] at hn
      rw [Nat.add_assoc] at hz' e
      exact off_of_apart h hb.exec (hF _ List.mem_cons_self) (by omega) j hj (addr_unique hz hz' e)
    · exact off_of_apart h h2 (hF _ (List.mem_cons_of_mem _ h1)) hn j hj (addr_unique hz hz' e)

/-- A function on the way is placed there. -/
private theorem placed_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} {i : Nat} (hF : F ∈ wayBodies) (h : Placed F i) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  placed_beside hb (fun _ hG ↦ build_beside hF hG) h

/-- The first 69 directives of `prove_execution` stay there. -/
private theorem head_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) (ProverX64V3Clmul.Prove.CpuProveExecution.code.take 69) ke :=
  (hb.exec.take 69).mask fun j hj hz hc ↦ by
    rw [List.length_take] at hj
    obtain ⟨G, hG, n, hn, hz', e⟩ := hc
    rcases mem_build hb hG with rfl | ⟨h1, h2⟩
    · have := addr_unique hz hz' e
      dsimp only at this
      omega
    · exact off_of_apart hb.exec h2 (exec_beside h1) hn j (by omega) (addr_unique hz hz' e)

omit H in
private theorem extra_mem {F : List Directive} (i : Nat) (h : extraCode[i]? = some F) : F ∈ wayBodies :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? h)))))

/-- The executor's image is loaded at that host. -/
private theorem loaded_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} (h : ExecLoaded Z σ0 m0 tb off) : @ExecLoaded (closedHost (buildFns ke k1 k2 k3 k4 k5)) Z σ0 m0 tb off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5⟩ := h
  refine @ExecLoaded.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) Z σ0 m0 tb off ?_ ?_ ?_ ?_ ?_ h6 ?_ ?_ (@WorkerPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (c1.imp fun _ ↦ placed_open hb (extra_mem 0 rfl))
    (c2.imp fun _ ↦ placed_open hb (extra_mem 1 rfl)) (c3.imp fun _ ↦ placed_open hb (extra_mem 2 rfl)) (c4.imp fun _ ↦ placed_open hb (extra_mem 3 rfl)) (c5.imp fun _ ↦ placed_open hb (extra_mem 4 rfl)))
  all_goals rwa [closed_inst]

/-- `start`'s callees are placed there. -/
private theorem startPlaced_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) (h : StartPlaced) : @StartPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) :=
  have K : ∀ (n : Nat) {F : List Directive}, startBodies[n]? = some F → (∃ i, Placed F i) → ∃ i, @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i := fun _ _ e h ↦
    h.imp fun _ ↦ placed_beside hb fun _ hG ↦ start_beside (List.mem_of_getElem? e) hG
  @StartPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (K 1 rfl h.finishGrow) (K 2 rfl h.finishGrowB7) (K 3 rfl h.vecOp) (K 4 rfl h.vecRHint) (K 5 rfl h.vecF192) (K 6 rfl h.vecU32) (K 7 rfl h.decodeOp) (K 8 rfl h.fromUtf8)
    (K 9 rfl h.rehash) (K 10 rfl h.insert) (K 11 rfl h.decodeHint) (K 12 rfl h.stringOf) (K 13 rfl h.extend) (K 14 rfl h.pushRHint) (K 15 rfl h.pushCol) (K 16 rfl h.pushElem) (K 17 rfl h.rhintDrop) (K 18 rfl h.optRHintVecDrop)
    (K 19 rfl h.rhintVecDrop) (K 20 rfl h.f192VecVecDrop) (K 21 rfl h.witnessVecDrop) (K 22 rfl h.hintsDrop) (K 23 rfl h.programNew) (K 24 rfl h.gPow) (K 25 rfl h.clmul) (K 26 rfl h.growOne2) (K 27 rfl h.finishGrow2) (K 28 rfl h.driftsort)
    (K 29 rfl h.median3) (K 30 rfl h.driftSort) (K 31 rfl h.quicksort) (K 32 rfl h.rustAlloc) (K 33 rfl h.onceShim) (K 34 rfl h.onceClosure) (K 35 rfl h.fromIter) (K 36 rfl h.reserveIsa) (K 37 rfl h.finishGrowIsa) (K 38 rfl h.compiledDrop)
    (K 39 rfl h.keccakHash) (K 40 rfl h.keccakF)

/-- The functions of the random keys, and `start`, are placed there. -/
private theorem randomPlaced_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) (h : RandomPlaced) (hs : ∃ i, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code i) :
    @RandomPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) ∧ ∃ i, @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) ProverX64V3Clmul.Prove.LeanvmProverPinStart.code i :=
  have K : ∀ (n : Nat) {F : List Directive}, startBodies[n]? = some F → (∃ i, Placed F i) → ∃ i, @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i := fun _ _ e h ↦
    h.imp fun _ ↦ placed_beside hb fun _ hG ↦ start_beside (List.mem_of_getElem? e) hG
  ⟨@RandomPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (K 41 rfl h.new) (K 42 rfl h.leaf) (K 43 rfl h.error) (K 44 rfl h.device) (K 45 rfl h.openC) (K 46 rfl h.interrupted) (K 47 rfl h.once), K 0 rfl hs⟩

/-- The code on the way is placed there. -/
private theorem way_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {k : Nat} (W : WayPlaced k ke) : @WayPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) k ke :=
  @WayPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ (fun F hF ↦ (W.way F hF).imp fun _ ↦ placed_open hb hF)
    (placed_open hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) W.prove) (head_open hb)

end

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr}

private theorem jumpTable_mask : @JumpTableAt (H.mask N) = @JumpTableAt H := by
  funext d k
  unfold JumpTableAt
  rw [mask_inst]
  simp only [mask_addrOf]

private theorem decodeTable_mask : @ProverX64V3Clmul.Shim.DecodeOp.TableAt (H.mask N) = @ProverX64V3Clmul.Shim.DecodeOp.TableAt H := by
  funext d k
  unfold ProverX64V3Clmul.Shim.DecodeOp.TableAt ProverX64V3Clmul.Shim.DecodeOp.tab
  rw [mask_inst]
  simp only [mask_addrOf]

private theorem envAt_mask (c : Cut) : @Cut.envAt (H.mask N) c = @Cut.envAt H c := by
  funext k g d
  unfold Cut.envAt
  simp only [mask_addrOf]

/-- No directive is data. -/
private def noData (F : List Directive) : Bool := F.all fun
  | .byteArray _ => false
  | _ => true

/-- **Code with no data in it that is placed at a masked host is placed at the first one.** -/
private theorem placed_unmask {F : List Directive} {k : Nat} (hF : noData F = true) (h : @Placed (H.mask N) F k) : Placed F k := by
  refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 : (H.mask N).prog[k + i]? = some F[i] := List.isInfixAt_iff_getElem?.1 h.1 i hi
    rw [show (H.mask N).prog[k + i]? = _ from maskProg_getElem? (k + i)] at h1
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h1
    unfold maskAt at e
    split at e
    · have hn := List.all_eq_true.1 hF F[i] (List.getElem_mem hi)
      rw [← e] at hn
      exact Bool.noConfusion (show false = true from hn)
    · rw [hd, e]
  · have h2 := h.2 j hj
    revert h2
    cases F[j] with
    | label l =>
      intro h2
      show Host.prog.findIdx? _ = _
      have h2 : (H.mask N).prog.findIdx? (· = .label l) = some (k + j) := h2
      rw [List.findIdx?_eq_some_iff_getElem] at h2 ⊢
      obtain ⟨hl, h3, h4⟩ := h2
      have hlen : (H.mask N).prog.length = Host.prog.length := maskProg_length
      have e : ∀ i (hi : i < Host.prog.length) (hi' : i < (H.mask N).prog.length), decide ((H.mask N).prog[i] = .label l) = decide (Host.prog[i] = .label l) := fun i hi hi' ↦ by
        have h5 : (H.mask N).prog[i] = maskAt N (Host.layout.size i) i Host.prog[i] := by
          have h6 : (H.mask N).prog[i]? = _ := maskProg_getElem? i
          rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some] at h6
          exact Option.some.inj h6
        have h7 := mask_label (M := N) i _ l (List.getElem?_eq_getElem hi)
        rw [h5]
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff, ← Kraken.Directive.isLabel_iff, ← Kraken.Directive.isLabel_iff, h7])
      refine ⟨hlen ▸ hl, (e _ (hlen ▸ hl) hl).symm.trans h3, fun i hi ↦ ?_⟩
      exact fun h8 ↦ h4 i hi ((e i (Nat.lt_trans hi (hlen ▸ hl)) (Nat.lt_trans hi hl)).trans h8)
    | _ => exact fun _ ↦ trivial

omit H in
private theorem closure_noData : noData ProverX64V3Clmul.Pool.ParallelPoolClosure02.code = true := by decide +kernel

/-- **A possible run of the masked host is one of the first host.** -/
private theorem runsBy_unmask {R : MachineState → Prop} {s s' : MachineState} (h : RunsBy (@Host.exe (H.mask N)) R s s') : RunsBy Host.exe R s s' := by
  induction h with
  | refl a => exact .refl a
  | step h1 h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    rcases step_mask hQ with ⟨-, -, hs⟩ | hs
    · exact h3 (fun s ↦ RunsBy Host.exe R s _ → RunsBy Host.exe R _ _) (hs _ id) ih
    · exact .step h1 ⟨Q, hs.2⟩ (fun Q' h' ↦ h3 Q' (stepOff.mask ⟨hs.1, h'⟩)) ih

private theorem reaches_unmask {s s' : MachineState} (h : @Reaches (H.mask N) s s') : Reaches s s' := by
  induction h with
  | refl a => exact .refl a
  | step h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    rcases step_mask hQ with ⟨-, -, hs⟩ | hs
    · exact h3 (fun s ↦ Reaches s _ → Reaches _ _) (hs _ id) ih
    · exact .step ⟨Q, hs.2⟩ (fun Q' h' ↦ h3 Q' (stepOff.mask ⟨hs.1, h'⟩)) ih

private theorem callsAt_unmask {s c : MachineState} {l : Label} {e : Int64} (h : @CallsAt (H.mask N) s l e c) : CallsAt s l e c := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [mask_inst] at h2
  exact ⟨reaches_unmask h1, h2, h3⟩

private theorem answered_unmask {s s' : MachineState} {l : Label} {e : Int64} {C : BitVec 32 → Prop} (h : @Answered (H.mask N) s l e C s') : Answered s l e C s' := by
  obtain ⟨c, r, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨c, r, callsAt_unmask h1, reaches_unmask h2, h3, h4, h5, reaches_unmask h6⟩

/-- **The named ends of `POOL`'s setup at the masked host are named ends at the first one.** -/
private theorem poolInitEnd_unmask {s s' : MachineState} (h : @PoolInitEnd (H.mask N) s s') : PoolInitEnd s s' := by
  cases h with
  | alloc h => rw [mask_inst] at h; exact .alloc h
  | thread code h =>
    simp only [mask_addrOf] at h
    exact .thread (placed_unmask closure_noData code) (h.imp (.imp_right answered_unmask) (.imp_right answered_unmask))
  | attr code h =>
    simp only [mask_addrOf] at h
    exact .attr (placed_unmask closure_noData code) (h.imp (.imp_right answered_unmask) (.imp (.imp_right answered_unmask) (.imp_right answered_unmask)))
  | ids code h1 h2 h3 =>
    rw [mask_inst] at h1 h3
    rw [mask_addrOf] at h2
    exact .ids (placed_unmask closure_noData code) h1 h2 h3
  | start code h1 h2 =>
    rw [mask_addrOf] at h1
    rw [mask_inst] at h2
    exact .start (placed_unmask closure_noData code) (callsAt_unmask h1) h2
  | capacity h1 h2 h3 =>
    rw [mask_inst] at h1 h3
    exact .capacity h1 h2 h3

/-- A run by steps that are not at masked code is a run. -/
theorem eventually_of_off {M : Nat → Prop} {P : MachineState → Prop} {s : MachineState} (h : Eventually (stepOff M) P s) : Eventually (step1 Host.exe) P s := by
  induction h with
  | done s h => exact .done s h
  | step s mid hs _ ih => exact .step s mid hs.2 ih

/-- No step starts in the code that is data. -/
private theorem closed_stuck {fs : List (Nat × List Directive)} {st : MachineState} (hn : InFns fs st.pc) : ∀ Q, ¬ step1 (@Host.exe (closedHost fs)) st Q := fun Q hs ↦ by
  obtain ⟨F, hF, j, hj, hz, e⟩ := id hn
  have hlt : F.1 + j < Host.prog.length := Nat.lt_of_not_ge fun hge ↦ by
    rw [Kraken.Layout.size, List.getElem?_eq_none hge] at hz
    exact Nat.lt_irrefl 0 hz
  exact mask_stuck (M := AtBad (InFns fs)) hlt hz (show InFns _ (Host.addrOf (F.1 + j)) from e ▸ hn) (m := st.data) (Q := Q) (by rw [← e]; exact hs)

private theorem errnoFrom_unmask {fs : List (Nat × List Directive)} {m : MachineData} {e : BitVec 64} (h : @ErrnoFrom (closedHost fs) m e) : ErrnoFrom m e := by
  unfold ErrnoFrom at h
  rw [closed_inst] at h
  exact eventually_of_off (eventually_unmask h)

/-- A label of the masked program is one of the program. -/
private theorem label_unmask {N : Nat → Prop} [DecidablePred N] {k : Nat} {l : Label} (h : (Host.mask (H := H) N).prog[k]? = some (.label l)) : Host.prog[k]? = some (.label l) := by
  rw [show (H.mask N).prog[k]? = _ from maskProg_getElem? k] at h
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h
  have h1 := mask_label (M := N) k d l hd
  rw [e, show (Kraken.Directive.label l).isLabel l = true from Kraken.Directive.isLabel_iff.2 rfl] at h1
  rw [hd, Kraken.Directive.isLabel_iff.1 h1.symm]

/-- **A named end of `TOPOLOGY`'s setup at the host with closed code** is one at the first host, or an execution from there may come to this code. -/
private theorem topologyEnd_unmask {fs : List (Nat × List Directive)} {st : MachineState} (h : @TopologyInitEnd (closedHost fs) (@AtStop (@instLabelsOfHost (closedHost fs))) st) :
    TopologyInitEnd AtStop st ∨ RequestIn (InFns fs) st := by
  classical
  -- an execution of the closed host is one of the first host, or it starts one that comes to the closed code
  have cut : ∀ {t : Nat → MachineState}, @Trace (closedHost fs) t → t 0 = st → Trace t ∨ ∃ n u, Trace u ∧ u 0 = st ∧ InFns fs (u n).pc ∧ (∀ j ≤ n, u j = t j) ∧ ∀ j, n ≤ j → t j = u n := fun {t} ht h0 ↦ by
    by_cases hB : ∃ n, InFns fs (t n).pc
    · have hn := Nat.find_spec hB
      have hmin : ∀ j < Nat.find hB, ¬ InFns fs (t j).pc := fun j ↦ Nat.find_min hB
      generalize Nat.find hB = n at hn hmin
      obtain ⟨u, hu, e⟩ := Trace.thaw ht hmin
      exact .inr ⟨n, u, hu, (e 0 (Nat.zero_le _)).trans h0, by rw [e n (Nat.le_refl _)]; exact hn, e, fun j hj ↦ (Trace.stays (H := closedHost fs) ht (closed_stuck hn) j hj).trans (e n (Nat.le_refl _)).symm⟩
    · exact .inl (Trace.unshut ht fun n h ↦ hB ⟨n, h⟩)
  cases h with
  | stop h =>
    unfold AtStop at h
    rw [closed_inst] at h
    exact .inl (.stop h)
  | request h =>
    obtain ⟨l, hl, hpc, t, ht, h0, h⟩ := h
    rw [closed_inst] at hpc
    rcases cut ht h0 with ht' | ⟨n, u, hu, u0, hn, e, hs⟩
    · exact .inl (.request ⟨l, hl, hpc, t, ht', h0, h.imp_right fun ⟨e, he, h⟩ ↦ ⟨e, errnoFrom_unmask he, h⟩⟩)
    · refine .inr ⟨.inr ⟨l, hl, hpc⟩, u, hu, u0, n, hn, ?_⟩
      rcases h with h | ⟨_, _, h⟩
      · exact .inl fun j h1 h2 hb ↦ h j h1 (e j (Nat.le_of_lt h2) ▸ hb)
      · obtain ⟨j, hj, hb, _⟩ := h n
        rw [hs j hj] at hb
        exact .inr (.inl hb.1)
  | @mounts h k code t ht h0 hr =>
    rw [closed_inst] at h hr
    have code : Host.prog[k]? = some (.label Topo.findMountLabel) := label_unmask code
    simp only [show ∀ n, @Host.addrOf (closedHost fs) n = Host.addrOf n from fun n ↦ mask_addrOf n] at hr
    rcases cut ht h0 with ht' | ⟨n, u, hu, u0, hn, e, hs⟩
    · exact .inl (.mounts h code t ht' h0 hr)
    · obtain ⟨j, hj, hb, -⟩ := hr n
      rw [hs j hj] at hb
      exact .inr ⟨.inl h, u, hu, u0, n, hn, .inr (.inr hb)⟩
  | mount h hn =>
    rw [closed_inst] at h
    exact .inl (.mount h hn)

private theorem stopOrPoolEnd_unmask {ke k1 k2 k3 k4 k5 : Nat} {tb : BitVec 64} {off : Nat} {s s' : MachineState} (h : @StopOrPoolEnd (closedHost (buildFns ke k1 k2 k3 k4 k5)) tb off s s') : NoBuildEnd ke k1 k2 k3 k4 k5 tb off s s' := by
  rcases h with h | ⟨rt, S, σ, T, m, h1, h2, h3, h4⟩
  · exact (topologyEnd_unmask h).imp_left .inl
  · rw [closed_inst] at h1 h2 h3 h4
    exact .inl (.inr ⟨rt, S, σ, T, m, h1, runsBy_unmask h2, runsBy_unmask h3, poolInitEnd_unmask h4⟩)

omit H in
private theorem decode_noData : noData ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code = true := by decide +kernel

omit H in
private theorem random_noData : noData ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code = true ∧ noData ProverX64V3Clmul.Runtime.FileOpenC.code = true := by decide +kernel

/-- **An instruction of a function that is placed at the masked host** is not masked. `i`: a place at the function's code or at a label before it. -/
private theorem off_of_open {Bad : Int64 → Prop} {F : List Directive} {k i : Nat} (hF : noData F = true) (hs : siteOk F i = true) (h : @Placed (H.mask (AtBad Bad)) F k) : ¬ Bad (Host.addrOf (k + i)) := fun hb ↦ by
  obtain ⟨p, -, -, hp, hz, e⟩ := site_in hs (placed_unmask hF h)
  have h1 : (H.mask (AtBad Bad)).prog[k + p]? = some F[p] := List.isInfixAt_iff_getElem?.1 h.1 p hp
  rw [show (H.mask (AtBad Bad)).prog[k + p]? = _ from maskProg_getElem? (k + p)] at h1
  obtain ⟨d, -, h2⟩ := Option.map_eq_some_iff.1 h1
  unfold maskAt at h2
  rw [ite_eq_left ⟨show Bad (Host.addrOf (k + p)) from e ▸ hb, hz⟩] at h2
  have hn := List.all_eq_true.1 hF F[p] (List.getElem_mem hp)
  rw [← h2] at hn
  exact Bool.noConfusion (show false = true from hn)

private theorem leafSite_mask : @LeafSite (H.mask N) = @LeafSite H := by
  funext k ko l a
  unfold LeafSite
  simp only [mask_addrOf]

private theorem asksAt_mask : @AsksAt (H.mask N) = @AsksAt H := by
  funext t A Z e i
  unfold AsksAt
  rw [mask_inst]

private theorem blockedAt_mask : @BlockedAt (H.mask N) = @BlockedAt H := by
  funext t A Z i
  unfold BlockedAt
  rw [mask_inst]

/-- The places at which the requests are asked again for ever are those of the first host. -/
private theorem endless_unmask {t : Nat → MachineState} {e : BitVec 64} {k : Nat} (h : @StartEndlessAt (H.mask N) b e t k) : StartEndlessAt b e t k := by
  obtain ⟨a, m, mh, h1, h2, h3, kh, ko, p1, p2, h4, h5⟩ := h
  rw [mask_inst] at h2 h4
  rw [asksAt_mask, leafSite_mask] at h5
  exact ⟨a, m, mh, h1, h2, h3, kh, ko, placed_unmask random_noData.1 p1, placed_unmask random_noData.2 p2, h4, h5⟩

/-- So is a request with no return. -/
private theorem blocked_unmask {t : Nat → MachineState} {k : Nat} (h : @StartBlockedAt (H.mask N) b t k) : StartBlockedAt b t k := by
  obtain ⟨a, i, m, mh, h1, h2, h3, h4, kh, ko, p1, p2, h5, h6, h7⟩ := h
  rw [mask_inst] at h3 h5
  rw [blockedAt_mask, leafSite_mask] at h7
  exact ⟨a, i, m, mh, h1, h2, h3, h4, kh, ko, placed_unmask random_noData.1 p1, placed_unmask random_noData.2 p2, h5, h6, h7⟩

omit H in
private theorem leaf_sites : siteOk ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code 33 = true ∧ siteOk ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code 68 = true ∧
    siteOk ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code 142 = true ∧ siteOk ProverX64V3Clmul.Runtime.FileOpenC.code 95 = true := by decide +kernel

/-- **Requests that are asked again for ever are on no execution that stays at a masked instruction.** -/
private theorem endless_frozen {Bad : Int64 → Prop} {t : Nat → MachineState} {e : BitVec 64} {k n : Nat} (hn : Bad (t n).pc) : ¬ @StartEndlessAt (H.mask (AtBad Bad)) b e (fun j ↦ t (min j n)) k := fun h ↦ by
  obtain ⟨_, _, _, _, _, _, kh, ko, p1, p2, _, h5⟩ := h
  obtain ⟨i, h1, -, l, c, r, j, h2, h3, -, -, h4, -⟩ := h5 n
  dsimp only at h4
  rw [Nat.min_eq_right (show n ≤ j by omega)] at h4
  rw [h4] at hn
  have hn : Bad (retOf c) := hn
  rw [leafSite_mask] at h3
  obtain ⟨s1, s2, s3, s4⟩ := leaf_sites
  rcases h3 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hn
  · exact off_of_open random_noData.1 s1 p1 hn
  · exact off_of_open random_noData.1 s2 p1 hn
  · exact off_of_open random_noData.1 s3 p1 hn
  · exact off_of_open random_noData.2 s4 p2 hn

private theorem statics_mask {σ : RtState} {d : DataMem} (h : ProverX64V3Clmul.Shim.StaticsContent σ d) : @ProverX64V3Clmul.Shim.StaticsContent (H.mask N) σ d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩
  case refine_8 =>
    rw [decodeTable_mask]
    exact a8 k (placed_unmask decode_noData hk)
  · rewrite [mask_inst]; exact a1
  · rewrite [mask_inst]; exact a2
  · rewrite [mask_inst]; exact a3
  · rewrite [mask_inst]; exact a4
  · rewrite [mask_inst]; exact a5
  · rewrite [mask_inst]; exact a6
  · rewrite [mask_inst]; exact a7
  · rewrite [mask_inst]; exact a9
  · rewrite [mask_inst]; exact a10
  · rewrite [mask_inst]; exact a11
  · rewrite [mask_inst]; exact a12

private theorem at2_mask {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {Hp : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (h : At2 k m0 fsz Out Hp c P g st rel) : @At2 (H.mask N) k m0 fsz Out Hp c P g st rel := by
  refine @At2.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ ?_ h.fixed ?_ ?_ h.kept ?_ h.outer h.born h.p
  · rw [mask_addrOf]; exact h.pc
  · rw [envAt_mask]; exact h.wf
  · rw [envAt_mask, mask_inst]; exact h.m
  · rw [envAt_mask]; exact h.frame

private theorem base_mask (h : EntryBase b x R) : @EntryBase (H.mask N) b x R := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := h
  refine @EntryBase.mk (H.mask N) _ _ _ a1 a2 a3 a4 a5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a15 ?_ ?_
  · rw [jumpTable_mask]; exact a6
  all_goals rwa [mask_inst]

private theorem hyp_mask (h : EntryHyp b x R) : @EntryHyp (H.mask N) b x R := by
  refine @EntryHyp.mk (H.mask N) _ _ _ (base_mask h.toEntryBase) (by rw [mask_inst]; exact h.rt) ?_
  obtain ⟨h1, gb, h2, h3, h4⟩ := h.statics
  refine ⟨statics_mask h1, gb, fun d' hd ↦ statics_mask (h2 d' (by rwa [mask_inst] at hd)), ?_, ?_⟩
  all_goals rwa [mask_inst]

/-- **A legal call is legal at each masked host.** -/
private theorem legalCall_mask (I : LegalCall b x R tb cell off M t) : @LegalCall (H.mask N) b x R tb cell off M t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := I
  refine @LegalCall.mk (H.mask N) _ _ _ _ _ _ _ _ (hyp_mask a1) ?_ a3 ?_ ?_ a6 ?_ a8 ?_ ?_ a11 a12
  all_goals rwa [mask_inst]

private theorem frame_mask {PR : ProverAsm.Model.End.ProgramRepr} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (h : CallFrame PR b x σ program bl st) :
    @CallFrame (H.mask N) PR b x σ program bl st := by
  obtain ⟨r, g, s, e1, e2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨r, g, s, e1, e2, ?_, at2_mask h2, h3, h4, h5, h6, ?_, ?_, ?_, h10⟩
  · rwa [mask_inst]
  · rw [envAt_mask, mask_inst]; exact h7
  · obtain ⟨c1, c2⟩ := h8
    refine ⟨?_, ?_⟩
    · rwa [mask_inst]
    · rwa [mask_addrOf]
  · rwa [mask_inst]

private theorem restart_mask {σ' : RtState} {L : List HeapBlock} {m1 m : MachineData} {d : DataMem} (h : Restart b tb σ' L m1 m d) : @Restart (H.mask N) b tb σ' L m1 m d := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h
  refine @Restart.mk (H.mask N) _ _ _ _ _ _ _ c1 c2 ?_ ?_ c5 ?_ c7 c8 c9
  all_goals rwa [mask_inst]

private theorem restarted_mask {PR : ProverAsm.Model.End.ProgramRepr} {σ' : RtState} {m1 m : MachineData} {L : List HeapBlock} {d : DataMem} (Z : Restarted PR b tb cell off x R M t σ' m1 m L d) :
    @Restarted (H.mask N) PR b tb cell off x R M t σ' m1 m L d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := Z
  refine @Restarted.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (restart_mask a1) a2 ?_ ?_ (base_mask a5) ?_ ?_ ?_ ?_ ?_ a11 ?_
  all_goals rwa [mask_inst]

/-- **What is known at the call of `cpu::prove` is known at each masked host.** -/
private theorem known_mask {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (K : CallKnown b tb off x R M t σ program bl st)
    (hld : @ExecLoaded (H.mask N) (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (callMem tb M t st.data.dmem) p) σ st.data tb off) : @CallKnown (H.mask N) ProverAsm.Model.End.Repr.shimShape b tb off x R M t σ program bl st := by
  obtain ⟨⟨a1, a2, a3, a4⟩, h2, -, h4, σ', m1, m, L, d, Z, z1, z2, z3, z4⟩ := K
  refine ⟨@AtProve.mk ProverAsm.Model.End.Repr.shimShape (H.mask N) _ _ _ _ _ _ _ _ _ _ a1 ?_ ?_ ?_, ?_, ?_, ?_, σ', m1, m, L, d, (by rw [mask_inst]; exact restarted_mask Z), ?_, ?_, z3, frame_mask z4⟩
  all_goals rwa [mask_inst]

end

section
variable [H : Host] {rt : Runtime} {Cm Cm' : Hrk.CallRel} {U : Hrk.AskRel} {S : Nat} {e : BitVec 64} {V : Hrk.Seen}

/-- The contracts of the single calls for a weaker word on a call. -/
private theorem calls_cm (h : HrkCallsWith rt Cm U S e V) (hc : ∀ st P, Cm st P → Cm' st P) : HrkCallsWith rt Cm' U S e V :=
  ⟨h.errno, fun σ m hm ↦ hc _ _ (h.getrandom σ m hm), fun σ m hm ↦ hc _ _ (h.syscall σ m hm), fun σ m hm ↦ hc _ _ (h.read σ m hm), fun σ m hm ↦ hc _ _ (h.open64 σ m hm)⟩

end

section
variable [Host] {t : Nat → MachineState} {M : Nat → Prop} {P : MachineState → Prop} {s : MachineState}

/-- **An execution comes to what each run comes to, and before that it is at no masked address**, if no run steps from one. -/
theorem off_along_trace (ht : Trace t) (h : Eventually (stepOff M) P s) : ∀ {i : Nat}, t i = s → ∃ n, i ≤ n ∧ P (t n) ∧ ∀ j, i ≤ j → j < n → ¬ ExitAt M (t j).pc := by
  induction h with
  | done s h => exact fun {i} hi ↦ ⟨i, Nat.le_refl _, hi ▸ h, fun j h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
  | step s mid hs _ ih =>
    intro i hi
    subst hi
    obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs.2⟩
    obtain ⟨n, h1, h2, h3⟩ := ih _ (h mid hs.2) rfl
    refine ⟨n, Nat.le_of_succ_le h1, h2, fun j h4 h5 ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le h4 with rfl | h4
    · exact hs.1
    · exact h3 j h4 h5

end

public section

section
variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc : Nat} {t : Option GPowHdr}

/-- **From the call of `cpu::prove` on an input on which the executor fails to Prove's return, to a stop entry, or to a named end of a setup**, on any host.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem back_any_libDf {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨m, Kraken.label! cpuProveLabel⟩ st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨c1, c2, c3⟩ := W.exec
  obtain ⟨_, hkp⟩ := W.at_ 0 rfl
  obtain ⟨_, hkx⟩ := W.at_ 2 rfl
  obtain ⟨_, hpl⟩ := W.at_ 3 rfl
  obtain ⟨_, hps⟩ := W.at_ 4 rfl
  obtain ⟨_, hkm⟩ := W.at_ 5 rfl
  have hvar := W.at_ 6 rfl
  have hget := W.at_ 7 rfl
  obtain ⟨_, hkd⟩ := W.back 1 rfl
  obtain ⟨_, hkq⟩ := W.back 2 rfl
  have hp := W.prove
  have hs := publish_start K.1.pre K.1.shared K.2.1 hρ hpath
  obtain ⟨A, -, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩ := K
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hdrop : ∀ rt, FreeSpec rt b.rt.budget → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S := fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkq hf (by omega)
  have henv := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- a run that fails
  have fails {e : ExecError} (hf : RunFails x program e) : Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨m, Kraken.label! cpuProveLabel⟩ st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
    have once := once_tied_fault_closed (Block := Unit) hpl hps hkm c1 c2 c3 hs hld A.made hv hf B.contracts B.df henv h1 h2 h3 ⟨m, Kraken.label! cpuProveLabel⟩
    have hcpu := publish_fault hkp hkx A hs once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    have hret := fault_from_call I hxo hpath hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hdrop hlib'.1 hρ Z hM hup hnew hfr A hld a9 hcpu
    exact (eventually_tied hret).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1.1, h.1.2.1⟩) fun h ↦ h.elim (.inl <| .stop <| ProverX64V3Clmul.Shim.atStop_of_atAllocFailure ·) fun h ↦ h.elim .of_setup fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1))
  rcases faultRun_of_fails hv A.made hx with ⟨m1, y, es, hser, hne, -⟩ | hl | ⟨m1, err, hf, -, -⟩
  · -- the run halts, with a noted read
    have hu : (serialExec (Block := Unit) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have once := once_tied (Block := Unit) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 ⟨m, Kraken.label! cpuProveLabel⟩
    have hcpu := Handoff.publish_unwritten ⟨W.head, W.at_ 1 rfl⟩ B hkp hkx A hs once hlib.1 (by omega) hu
    have hret := late_from_call I hxo hpath hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hdrop hlib'.1 hρ Z hM hup hnew hfr A hs hld a9 hcpu
    exact (eventually_tied hret).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.2.1.1, h.2.1.2.1⟩) fun h ↦ h.elim (.inl <| .stop <| allocAbort_ok.1 _ ·) fun h ↦ h.elim .of_setup fun h ↦ .inl (.stop (joinStop_ok.1 _ h.1))
  · exact fails (.inr ⟨hl, rfl⟩)
  · exact fails (.inl ⟨m1, hf⟩)

/-- `back_any_libDf`, on a host where every step keeps the direction flag. -/
theorem back_any {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨m, Kraken.label! cpuProveLabel⟩ st) ⟨m, Kraken.label! cpuProveLabel⟩ :=
  back_any_libDf W hpath hxo B.toDf hge h1 h2 h3 I hv hρ hx K

/-- **From `start`'s return to `cpu::prove`'s call, or to Prove's return with an error**, of the placed code only what `prove_to_call_of` asks. -/
private theorem call_of_started_placed {So ke : Nat} (W : WayPlaced b.k ke) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) {r : MachineState} (hr : StartReturned shimRepr b tb x r) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ st.pc = Kraken.label! cpuProveLabel ∧ ∃ σ program bl, CallKnown b tb off x R M t σ program bl st) r := by
  obtain ⟨_, hkd⟩ := W.back 1 rfl
  obtain ⟨_, hkh⟩ := W.back 2 rfl
  have b1 := B.build
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  refine (started_to_ends (C := faultCallees (Block := Unit) ⟨0, .outOfMemory⟩) (G := fun PR' _ ↦ PR' = shimRepr) I.hyp (ObjectsAt.extra hxo) I.image I.hole I.ready I.safe I.mapped rfl I.inputHole I.apart W.prove I.keys I.inputMapped
    (fun _ _ _ _ _ _ ↦ ⟨shimRepr, fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) _ hkd hkh hf (by omega), rfl, fun _ _ h ↦ h⟩) I.live hlib'.2.2.2.2.2.2.2.2.1
    hlib0.2.2.2.2.2.2.2.2.1 hr).mono fun st h ↦ ?_
  rcases h with ⟨hpc, PR', σ, program, bl, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ | ⟨h1, -⟩
  · exact .inr ⟨hpc, σ, program, bl, ⟨a1, a2, a3, callerPlaces_of I.hyp.toEntryBase a6 a5⟩, a7, ExecLoaded.at_call_of hxo I.ready.table hMx a8 a3 hlk W.exec.2.2, a9, a10⟩
  · exact .inl ⟨h1.1, h1.2.1⟩

/-- **One execution from Prove's entry on an input on which the executor fails comes to its return, to a stop entry or a named end of a setup, or to a place in `E`**, on any host. `hleaf`: what `hashmap_random_keys` does on this execution.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem entry_any_libDf {ke pc : Nat} {f : Exec.Fault} {r : Nat → MachineState} {E : Nat → Prop} (W : WayPlaced b.k ke) (hs0 : ∃ i, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code i) (hsp : StartPlaced) (hrp : RandomPlaced) (L : BuildRunLink) (hlk : ExecLink)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    (hmask : PathMaskAt b.m0.dmem) (ht : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hleaf : ∀ G : Nat → Prop, (∀ k, AtStop (r k) → G k) → (∀ k, E k → G k) → ∀ a m, AtStart b m → r a = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.startLabel⟩ → LeafLater r a G b.rt b.rt.budget) :
    ∃ k, (((r k).pc = retOf b.m0 ∧ rspOf (r k).data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨b.m0, Host.addrOf b.k⟩ (r k)) ∨ E k := by
  refine entry_on_start (Refused := fun k ↦ (((r k).pc = retOf b.m0 ∧ rspOf (r k).data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨b.m0, Host.addrOf b.k⟩ (r k)) ∨ E k) W.prove L I ht h0 (fun G hR hA m hat hpre K ↦ ?_) (fun _ ↦ id) (fun _ h ↦ .inl (.inr (.inl (.stop (allocAbort_ok.1 _ h))))) fun s hs hrun ↦ ?_
  · exact .done _ (start_of_leaf_placed hs0 hsp hrp B hT0 I.image hmask ht (fun k _ h ↦ hA k h) hat (fun a _ hs ↦ hleaf G (fun k h ↦ hR k (.inl (.inr (.inl (.stop h))))) (fun k h ↦ hR k (.inr h)) a m hat hs) hpre K)
  · refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (call_of_started_placed W hlk hxo B I hMx hs)).bind fun st ⟨h, hrun'⟩ ↦ ?_
    rcases h with h | ⟨hpc, σ, program, bl, C⟩
    · exact .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inl (.inl (hi ▸ h))⟩
    · obtain ⟨m, pc'⟩ := st
      obtain rfl : pc' = _ := hpc
      exact (back_any_libDf W L.path hxo B hge h1 h2 h3 I hv hρ hx C).mono fun _ h i _ hi ↦ ⟨i, Nat.le_refl _, .inl (hi ▸ h.imp_right (.from (hrun.trans hrun')))⟩

/-- `entry_any_libDf`, on a host where every step keeps the direction flag. -/
theorem entry_any {ke pc : Nat} {f : Exec.Fault} {r : Nat → MachineState} {E : Nat → Prop} (W : WayPlaced b.k ke) (hs0 : ∃ i, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code i) (hsp : StartPlaced) (hrp : RandomPlaced) (L : BuildRunLink) (hlk : ExecLink)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    (hmask : PathMaskAt b.m0.dmem) (ht : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hleaf : ∀ G : Nat → Prop, (∀ k, AtStop (r k) → G k) → (∀ k, E k → G k) → ∀ a m, AtStart b m → r a = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.startLabel⟩ → LeafLater r a G b.rt b.rt.budget) :
    ∃ k, (((r k).pc = retOf b.m0 ∧ rspOf (r k).data = rspOf b.m0 + 8#64) ∨ StopOrPoolEnd tb off ⟨b.m0, Host.addrOf b.k⟩ (r k)) ∨ E k :=
  entry_any_libDf W hs0 hsp hrp L hlk hT0 hxo B.toDf hge h1 h2 h3 I hMx hv hρ hx hmask ht h0 hleaf

variable {ke k1 k2 k3 k4 k5 : Nat}

/-- The library, with the direction flag and the stacks, at the host with the build closed. -/
private theorem library_open (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off) :
    @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off :=
  @ProveLibraryDf.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ _ lib.contracts lib.df B.build B.layout B.once B.worker


/-- **From Prove's call of `cpu::prove`, by steps that do not start in the build.**
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_off_call_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨m, Kraken.label! cpuProveLabel⟩ st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have I' : @LegalCall (closedHost (buildFns ke k1 k2 k3 k4 k5)) b x R tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off M t := by
    rw [closed_inst]; exact legalCall_mask I
  have C' : @CallKnown (closedHost (buildFns ke k1 k2 k3 k4 k5)) ProverAsm.Model.End.Repr.shimShape b tb off x R M t σ program bl ⟨m, @Kraken.Labels.label! (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) cpuProveLabel⟩ := by
    rw [closed_inst]; exact known_mask C (loaded_open hb C.2.2.1)
  have hpath' : @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) ProverAsm.Runtime.hrkPathError ≠ 0 := by rw [closed_inst]; exact L.path
  have hxo' : @ExecOnlyAt (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 := by rw [closed_inst]; exact hxo
  have B' : @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off := by
    rw [closed_inst]; exact library_open B lib
  have h := back_any_libDf (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) (way_open hb (wayPlaced_of_list hl hm hp hb.exec)) hpath' hxo' B' lib.profile h1 h2 h3 I' hv hρ hx C'
  rw [closed_inst] at h
  exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_right stopOrPoolEnd_unmask) (eventually_unmask h)

/-- `fail_off_call_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_off_call
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨m, Kraken.label! cpuProveLabel⟩ st) ⟨m, Kraken.label! cpuProveLabel⟩ :=
  fail_off_call_libDf hl hm hp hb L hxo B.toDf (lib.toDf B.df) h1 h2 h3 I hv hρ hx C

/-- **One execution of the host with the build closed, from Prove's entry**, comes to its return, to a stop entry or a named end of a setup, or to a place in `E`. `hleaf`: what `hashmap_random_keys` does on it. -/
private theorem fail_entry_closed {r : Nat → MachineState} {E : Nat → Prop}
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f)) (hmask : PathMaskAt b.m0.dmem)
    (ht : @Trace (closedHost (buildFns ke k1 k2 k3 k4 k5)) r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    (hleaf : @RandomPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) → ∀ G : Nat → Prop, (∀ k, AtStop (r k) → G k) → (∀ k, E k → G k) → ∀ a m, AtStart b m → r a = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.startLabel⟩ →
      @LeafLater (closedHost (buildFns ke k1 k2 k3 k4 k5)) r a G b.rt b.rt.budget) :
    ∃ k, (((r k).pc = retOf b.m0 ∧ rspOf (r k).data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨b.m0, Host.addrOf b.k⟩ (r k)) ∨ E k := by
  have I' : @LegalCall (closedHost (buildFns ke k1 k2 k3 k4 k5)) b x R tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off M t := by
    rw [closed_inst]; exact legalCall_mask I
  have L' : @BuildRunLink (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) := by rw [closed_inst]; exact L
  have hT0' : @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0 := by rw [closed_inst]; exact hT0
  have hmask' : @PathMaskAt (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) b.m0.dmem := by rw [closed_inst]; exact hmask
  have hxo' : @ExecOnlyAt (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 := by rw [closed_inst]; exact hxo
  have hlk' : @ExecLink (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) := by rw [closed_inst]; exact hlk
  have B' : @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off := by
    rw [closed_inst]; exact library_open B lib
  have hMx' : ∀ q, M q → ¬ InRegions (@Image.readOnly (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) execOnly) q := by rw [closed_inst]; exact hMx
  obtain ⟨R1, R2⟩ := randomPlaced_open hb (randomPlaced_of_list hl) (hl (ProverX64V3Clmul.Prove.LeanvmProverPinStart.entryLabel, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 8) rfl⟩))
  have h := entry_any_libDf (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) (r := r) (E := E) (way_open hb (wayPlaced_of_list hl hm hp hb.exec)) R2 (startPlaced_open hb (startPlaced_of_list hl)) R1 L' hlk' hT0' hxo' B' lib.profile h1 h2 h3 I' hMx' hv hρ hx hmask' ht
    (by rw [mask_addrOf]; exact h0) (by rw [closed_inst]; exact hleaf R1)
  exact h.imp fun _ ↦ Or.imp_left (.imp_right fun h ↦ stopOrPoolEnd_unmask (by rw [mask_addrOf] at h; exact h))

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc : Nat} {t : Option GPowHdr} {ke k1 k2 k3 k4 k5 : Nat} {T : Nat → MachineState}

/-- **The build's start at 118 is an instruction of the build.** -/
theorem build_start (hb : BuildPlaced ke k1 k2 k3 k4 k5) : InFns (buildFns ke k1 k2 k3 k4 k5) (Host.addrOf (ke + 118)) := by
  obtain ⟨p, h1, _, h3, h4, h5⟩ := site_in (i := 118) (G := ProverX64V3Clmul.Prove.CpuProveExecution.code) (by decide +kernel) hb.exec
  have e : ke + 69 + (p - 69) = ke + p := by omega
  refine ⟨_, List.mem_cons_self, p - 69, ?_, ?_, ?_⟩
  · dsimp only
    rw [List.length_drop]
    omega
  · dsimp only
    rwa [e]
  · dsimp only
    rw [e, h5]

/-- Steps that do not start in the build, on one execution. -/
private theorem along {P : MachineState → Prop} {s : MachineState} {c : Nat} (hb : BuildPlaced ke k1 k2 k3 k4 k5) (ht : Trace T) (h : Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) P s) (hc : T c = s) :
    ∃ n, c ≤ n ∧ P (T n) ∧ ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) := by
  obtain ⟨n, g1, g2, g3⟩ := off_along_trace ht h hc
  have key : ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc := fun j h4 h5 h ↦ g3 j h4 h5 fun k _ e _ ↦ by
    show InFns (buildFns ke k1 k2 k3 k4 k5) (Host.addrOf k)
    rwa [e]
  exact ⟨n, g1, g2, fun j h4 h5 ↦ ⟨key j h4 h5, fun e ↦ key j h4 h5 (e ▸ build_start hb)⟩⟩

/-- **From Prove's call of `cpu::prove` on, one execution on an input on which the executor fails makes no build**: Prove is at that call at the place `c` of the execution `T`. The execution comes to
Prove's return, to a stop entry or to a named end of a setup (`NoBuildEnd`), and before that the calling thread is at no instruction of the build, so not at 118.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_no_build_call_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `T` is one execution.
    (ht : Trace T) {c : Nat} (hc : T c = ⟨m, Kraken.label! cpuProveLabel⟩) :
    ∃ n, c ≤ n ∧ (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨m, Kraken.label! cpuProveLabel⟩ (T n)) ∧
      ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  along hb ht (fail_off_call_libDf hl hm hp hb L hxo B lib h1 h2 h3 I hv hρ hx C) hc

/-- `fail_no_build_call_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_no_build_call
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `T` is one execution.
    (ht : Trace T) {c : Nat} (hc : T c = ⟨m, Kraken.label! cpuProveLabel⟩) :
    ∃ n, c ≤ n ∧ (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨m, Kraken.label! cpuProveLabel⟩ (T n)) ∧
      ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  fail_no_build_call_libDf hl hm hp hb L hxo B.toDf (lib.toDf B.df) h1 h2 h3 I hv hρ hx C ht hc

/-- **Requests for random bytes that make no build have the contracts that `p05_call` takes.** -/
theorem RandomNoBuild.on {rt : Runtime} {e : BitVec 64} {V : Hrk.Seen} (h : RandomNoBuild ke k1 k2 k3 k4 k5 T rt e V) : HrkCallsOn T rt rt.budget e V := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold ProverAsm.Runtime.Hrk.CallSpec at h2 h3 h4 h5
  unfold ProverAsm.Runtime.Hrk.ErrnoLocationSpec Spec at h1
  rw [closed_inst] at h1 h2 h3 h4 h5
  exact ⟨fun σ m hm ↦ eventually_of_off (eventually_unmask (h1 σ m hm)), fun σ m hm ↦ (h2 σ m hm).callThen, fun σ m hm ↦ (h3 σ m hm).callThen, fun σ m hm ↦ (h4 σ m hm).callThen, fun σ m hm ↦ (h5 σ m hm).callThen⟩

/-- **Contracts by which each request returns, at the host where the code of the build is data, give `RandomNoBuild`** for each execution. -/
theorem randomNoBuild_of_calls {rt : Runtime} {e : BitVec 64} {V : Hrk.Seen} (ht : Trace T) (h : @HrkCalls (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget e V) : RandomNoBuild ke k1 k2 k3 k4 k5 T rt e V :=
  @HrkCallsWith.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ (@HrkCallsWith.errno (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ h) (fun σ m hm ↦ (@HrkCallsWith.getrandom (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ h σ m hm).callOff ht fun _ h ↦ ⟨h.1, h.2.1⟩) (fun σ m hm ↦ (@HrkCallsWith.syscall (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ h σ m hm).callOff ht fun _ h ↦ ⟨h.1, h.2.1⟩) (fun σ m hm ↦ (@HrkCallsWith.read (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ h σ m hm).callOff ht fun _ h ↦ ⟨h.1, h.2.1⟩) (fun σ m hm ↦ (@HrkCallsWith.open64 (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ h σ m hm).callOff ht fun _ h ↦ ⟨h.1, h.2.1⟩)

/-- **One execution of Prove on an input on which the executor fails makes no build**: from Prove's entry it comes to Prove's return, to a stop entry (a refusal of random bytes is one) or to a named end of a setup (`NoBuildEnd`), and before that the calling thread is at no
instruction of the build, so not at 118. Or it is at no such instruction for ever, and in its call of `start` the requests for random bytes are asked again for ever, or one has no return.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_no_build_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    -- `T` is one execution from Prove's entry.
    (ht : Trace T) (h0 : T 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `T` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    {V : Hrk.Seen} {eno : BitVec 64} (hL : RandomNoBuild ke k1 k2 k3 k4 k5 T b.rt eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) :
    (∃ n, (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨b.m0, Host.addrOf b.k⟩ (T n)) ∧
        ∀ j < n, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118)) ∨
      (∃ n, StartEndlessAt b eno T n ∨ StartBlockedAt b T n) ∧ ∀ j, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) := by
  classical
  have off : ∀ {j}, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) := fun h ↦ ⟨h, fun e ↦ h (e ▸ build_start hb)⟩
  -- each refusal of random bytes is at a stop entry
  have refused : ∀ {r : Nat → MachineState} {a k : Nat} {m : MachineData}, @EntropyAt (closedHost (buildFns ke k1 k2 k3 k4 k5)) r a V eno m k → AtStop (r k) := fun h ↦ by
    cases h with
    | fatal _ _ _ pc =>
      rw [closed_inst] at pc
      exact ⟨_, by decide +kernel, pc⟩
    | device _ _ _ pc =>
      rw [closed_inst] at pc
      exact ⟨_, by decide +kernel, pc⟩
  by_cases hB : ∃ n, InFns (buildFns ke k1 k2 k3 k4 k5) (T n).pc
  · -- `T` comes to the build, first at `n`: the execution that stays there is one of the closed host
    have hn := Nat.find_spec hB
    have hmin : ∀ j < Nat.find hB, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc := fun j ↦ Nat.find_min hB
    generalize Nat.find hB = n at hn hmin
    have ht' := ht.frozen (closed_stuck hn) hmin
    obtain ⟨k, h⟩ := fail_entry_closed (r := fun j ↦ T (min j n)) (E := @StartEndlessAt (closedHost (buildFns ke k1 k2 k3 k4 k5)) b eno fun j ↦ T (min j n)) hl hm hp hb L hlk hT0 hxo B lib h1 h2 h3 I hMx hv hρ hx hmask ht'
      (by simpa only [Nat.zero_min] using h0) fun hr G hG hE a m hat hs ↦ @leafLater_back (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ _ hr (calls_cm (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) hL fun _ _ h ↦ h.frozen hn) ht' (fun _ k _ _ _ h ↦ hG k (refused (r := fun j ↦ T (min j n)) h)) fun i mh h1 h2 ↦ hE i ⟨a, m, mh, h1, by rw [closed_inst]; exact hs, hat, h2⟩
    rcases h with h | h
    · exact .inl ⟨min k n, h, fun j hj ↦ off (hmin j (Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)))⟩
    · exact absurd h (endless_frozen hn)
  · -- `T` never comes to the build: it is an execution of the closed host
    have hoff : ∀ n, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T n).pc := fun n h ↦ hB ⟨n, h⟩
    have ht' : @Trace (closedHost (buildFns ke k1 k2 k3 k4 k5)) T := ht.shut hoff
    obtain ⟨k, h⟩ := fail_entry_closed (r := T) (E := fun k ↦ @StartEndlessAt (closedHost (buildFns ke k1 k2 k3 k4 k5)) b eno T k ∨ @StartBlockedAt (closedHost (buildFns ke k1 k2 k3 k4 k5)) b T k) hl hm hp hb L hlk hT0 hxo B lib h1 h2 h3 I hMx hv hρ hx hmask ht'
      h0 fun hr G hG hE a m hat hs ↦ @leafLater_on (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ _ hr (calls_cm (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) hL fun _ _ h ↦ h.callThen) ht' (fun _ k _ _ _ h ↦ hG k (refused h)) (fun i mh h1 h2 ↦ hE i (.inl ⟨a, m, mh, h1, by rw [closed_inst]; exact hs, hat, h2⟩))
        fun i k mh h1 h2 ↦ hE k (.inr ⟨a, i, m, mh, h1, let ⟨_, _, _, _, _, h, _⟩ := h2; h, by rw [closed_inst]; exact hs, hat, h2⟩)
    rcases h with h | h
    · exact .inl ⟨k, h, fun j _ ↦ off (hoff j)⟩
    · exact .inr ⟨⟨k, h.imp endless_unmask blocked_unmask⟩, fun j ↦ off (hoff j)⟩

/-- `fail_no_build_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_no_build
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    -- `T` is one execution from Prove's entry.
    (ht : Trace T) (h0 : T 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `T` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    {V : Hrk.Seen} {eno : BitVec 64} (hL : RandomNoBuild ke k1 k2 k3 k4 k5 T b.rt eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) :
    (∃ n, (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ NoBuildEnd ke k1 k2 k3 k4 k5 tb off ⟨b.m0, Host.addrOf b.k⟩ (T n)) ∧
        ∀ j < n, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118)) ∨
      (∃ n, StartEndlessAt b eno T n ∨ StartBlockedAt b T n) ∧ ∀ j, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  fail_no_build_libDf hl hm hp hb L hlk hxo B.toDf (lib.toDf B.df) h1 h2 h3 I hMx hv hρ hx ht h0 hL hmask hT0

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_libDf
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_call_libDf
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RandomNoBuild.on
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.randomNoBuild_of_calls
