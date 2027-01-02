import ProverX64V3Clmul.Shim.P08.ExitSetups
import ProverX64V3Clmul.Shim.P08.FrozenPublicationRun
import ProverX64V3Clmul.Execute.ExecOnce.ProgramWordsAt
import ProverX64V3Clmul.Execute.ExecOnce.PublicationNested
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverAsm.Heavy

/-!
# The publication, each place reached for the first time (x86-64)

**`publication_first`**: from the call of `cpu::prove` to 23, to 69 of `prove_execution` and to 118 or 112, nested, with the words of the text at each. Each place is the **first arrival** at the exits of its stretch: no state before it is at one of them, at a stop entry or at the entry of a
failed allocation (`Before`). The states inside the calls count too. For our own code but `drain` this is proved. For the C library, `drain` and std's code for threads it is a premise.

The premises are in four parts. Three are assumptions or open obligations, each with a name and a place of its own (`ExitSetups.lean`):

- **`LibraryPassesNoExit`**: while the C library runs, it passes none of the exits;
- **`EnvironmentUnset`**: `DBG_PROF` and `RUST_MIN_STACK` are not set;
- **`ThreadsPassNoExit`**: the same for the pool's dispatch `drain` and for the start of a new thread, two obligations that are still open.

The code of `TOPOLOGY`'s and `POOL`'s setups is proved to pass none of them. The fourth part is `FirstPremises`, the facts of the call:

- `file` (`FileFacts`): the linked file. The code of the functions, three sections, the places of some labels;
- `room` (`StackBounds`): the bounds of the stacks;
- `system` (`SetupSystem`): asked only where the pool is not set up at the call. The conditions on the system in the two setups;
- `call` (`ProgramCall`) and `back` (`ReturnOff`): the state at the call. Prove's own call has the first by `Execute.ExecOnce.programCall_of_prove`, and the second by `returnOff_prove`, whose premise is the return address of `CallKnown.ret`;
- `rate` to `completed`: the input is valid, the program is the input's, its serial run halts, and no hint looks at more cells than `eventsFit` allows.

**The page count.** A run in segments can have one page more than the serial run. `OneMorePage` says when: the cells of the serial run fill its last page. It also says that no cell of the new page is written: the words of the text have it in memory as zeros. This holds for each valid program (`oneMorePage_each`). `FirstPublication` has the allowed counts as
its parameter `N`, and `publication_first` takes `EachPages N`: with `PagesExact` the count is the serial run's, which another package proves for the pinned guest.

**Not proved here**: that the page more does not change the bytes of the proof. By reading it does not: the announced size is `mem.len`, which is a function of the covered cells and not of the pages, and the build reads the page as zeros, as it reads a page that is not there.

**The words** are those of the text (`Wave0.PublishedWords`, `LayoutWords`, `BuildWords`), in this tree's meaning of the run in memory: the buffer of the instructions' counts is at a multiple of 4, and not of 8 as in `Frozen.P08.runRepr`.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustcX64.Sym.Cfg NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr shimShape)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove (RunTrace SerialRun withPages)
open ProverAsm.Contract.Prove.EntryImage hiding ImageHere readyVocab
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced layoutCode)
open ProverAsm.Contract.Layout (LayoutOfFragErr proveLayoutOfLoc)
open ProverX64V3Clmul.Execute.ExecOnce (EachPages ProgramCall progCtx callBodies)
open ProverX64V3Clmul.DispKit (InBody siteOk noStops off_stops stopLabels apart_comm offOk offOk_mk off_site OnTo23 SetupConditions SetupSystem NamedSetupStop SetupsEnd OrUnmet eventually_tied namedSetupStop_of)

/-! ## The premises -/

/-- Our functions that the three stretches run: `cpu::prove`, `prove_execution`, `layout_of`, `execute_with` and the two setups with their callees. -/
def ownBodies : List (List Directive) := Prove.CpuProve.code :: Prove.CpuProveExecution.code :: (layoutBodies ++ (callBodies ++ setupBodies))

/-- **The return address of the call is in none of these functions**, and it is no entry of the C library. -/
def ReturnOff [Host] (m : MachineData) : Prop := Clear ownBodies [retOf m] ∧ ¬ Host.library.entry (retOf m)

/-- **The linked file**, with `cpu::prove` at `kp` and `prove_execution` at `ke`:

- `listed`, `more`: the ingested functions are in it;
- `link`, `sections`: what the proofs read of its layout;
- `stops`: no other label is at the address of a stop entry;
- `quiet`: a stop entry that is the C library's, as `abort`, does not come back;
- `closure`, `topology`, `pool`: the closure that makes the pool's threads is at `kl`, and `TOPOLOGY` and `POOL` are not at the address 0. -/
structure FileFacts [Host] (kp ke kl : Nat) : Prop where
  prove : Placed Prove.CpuProve.code kp
  execution : Placed Prove.CpuProveExecution.code ke
  listed : ListPlaced
  more : MorePlaced
  link : BuildRunLink
  sections : ∃ szs secs p q v, LayoutSecs szs secs p q v
  stops : LabelsAlone stopLabels
  quiet : QuietAt (stopLabels.map fun l ↦ Kraken.label! l)
  closure : Placed Pool.ParallelPoolClosure02.code kl
  topology : addrOf topologyLabel ≠ 0
  pool : addrOf poolLabel ≠ 0

/-- **The stacks**: `S` below the call of `cpu::prove`, `Sl` for `layout_of`, `Sw` for a worker, `rt.budget` for the library and the setups. -/
structure StackBounds (rt : Runtime) (S Sl Sw : Nat) : Prop where
  call : Sl + 3968 ≤ S
  layout : 24320 ≤ Sl
  library : rt.budget + 23216 ≤ Sl
  tables : 2 * rt.budget + 5968 ≤ Sl
  worker : rt.budget + 8224 ≤ Sw

/-- **What is asked of a call of `cpu::prove`** at `m`, on the program `program` in the blocks `bl`, with the runtime at `σ` and the shared memory `H`; `y`, `es`: the end and the instructions of the serial run. `kl`: the place of the closure that makes the threads.

What the C library and the threads' code are assumed to do is not here: `LibraryPassesNoExit`, `EnvironmentUnset` and `ThreadsPassNoExit` are premises of their own. -/
structure FirstPremises [Host] (kp ke kl S Sl Sw : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (x : Input) (program : Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData) : Prop where
  /-- The linked file. The program is the file **with the C library** at the loader's addresses: `abort` and `_Unwind_Resume`, which the file imports, are the library's, and the program must have them (Kraken leaves the address of a label open that the program lacks, so `stops` can not be shown without them). Shown for the pinned test file by `Cert.p08_file_lib`, given the loader's addresses of the imports (`LibAddrs`). -/
  file : FileFacts kp ke kl
  /-- Bounds on numbers. They can be met with a larger stack. -/
  room : StackBounds rt S Sl Sw
  /-- The system, asked only where the pool is not set up at the call: few processors, thread ids left, a thread's attributes taken, no huge range of memory or of CPUs. Not shown for a process. -/
  system : PoolUninit m.dmem → @SetupSystem (exitHost (exitAddrs kp ke (retOf m))) ⟨m, Host.addrOf kp⟩
  /-- Shown at Prove's own call by `prove_call`. -/
  call : ProgramCall shimShape rt S σ x program bl tb off H m
  /-- Shown at Prove's own call by `prove_call`. -/
  back : ReturnOff m
  /-- The call is made in the thread whose FS base is `Host.tp`. -/
  thread : m.fsBase = Host.tp
  /-- A premise of Prove too. -/
  rate : x.RateOk
  /-- A premise of Prove too. -/
  valid : ValidInput x
  /-- Shown at Prove's own call by `prove_call`. -/
  made : Shim.StartProgram x program
  /-- A premise on the input: the serial run of the program halts. -/
  completed : Wave0.Completed x program y es
  /-- A premise on the input: no instruction's hints look at more than `2 ^ 30 - 8` cells. -/
  hints : ProverAsm.Model.Segments.eventsFit x.adv = true

/-! ## The text -/

/-- **The page counts of a run in segments** for the serial run `e`: `e`'s, or one more. One more only if the cells that `e` covers fill its last page, and then no cell from there on is written: each is the empty cell, with the word 0 and the count 0. -/
def OneMorePage (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (P : Nat) : Prop :=
  P = e.mem.pages ∨ P = e.mem.pages + 1 ∧ e.memUsed = e.mem.pages * ProverAsm.Model.Execute.page ∧ ∀ c, e.memUsed ≤ c → e.mem.cells c = .unwritten

/-- **An end of the first stretch that is not 23**, in the run from the call `s0`: a failed allocation, or a named end inside a setup. The setup's ends are said at `exitHost A`, so the run to them steps from no address of `A`:

- `TOPOLOGY`'s, a `TopologyInitEnd TopoEnd`: a failed allocation, a kernel that gives no random bytes, or a line of `/proc/self/cgroup` with an empty path; or no stop:
  a request to the system that gets no answer, or for ever one that asks for the same request again; a search of the mounts that reads for ever; or a cgroup mount whose path has no name;
- `POOL`'s, a `PoolSetupEnd`: a failed allocation, a refused thread, an end of a new thread's own start, in `W`, or no memory for a destructor's record. -/
def NamedStop [Host] (A : List Int64) (rt : Runtime) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop := AtAllocFailure st ∨ @NamedSetupStop (exitHost A) rt tb off kl W s0 st

/-- **The publication from the call of `cpu::prove` at `m`**: 23 with the run in memory, a failed allocation, or a named end inside a setup; from 23, if each read was written, 69 of `prove_execution` with the same run; from 69, 118 with the build's inputs, 112 with the range error, or a
failed allocation. Each is the first arrival at the exits of its stretch (`Before`). The run in memory is the serial run with `P` pages, the same `P` at each place, a count that `N` allows. -/
def FirstPublication [Host] (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit) → Nat → Prop) (kp ke Sl : Nat) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off kl : Nat) (W : MachineState → Prop) (x : Input) (program : Program) (bl : List HeapBlock) (y : WalkState GPow) (es : List Emit) (m : MachineData) : Prop :=
  let e₀ := Wave0.publishedRun program y es
  let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
  let exits := [retOf m, Host.addrOf (kp + 67)]
  Before [retOf m, Host.addrOf (kp + 23)] (fun out ↦ NamedStop (exitAddrs kp ke (retOf m)) rt tb off kl W ⟨m, Host.addrOf kp⟩ out ∨
    ∃ P ebl kbl, N e₀ P ∧ let e := withPages e₀ P
      Wave0.PublishedWords kp rt σ x bl m e ks ebl kbl out ∧
      (e.unconstrainedReads = [] → Before (Host.addrOf (ke + 69) :: exits) (fun layout ↦
        ∃ σL, Wave0.LayoutWords ke Sl rt σ x program m e ks ebl kbl σL layout ∧
          Before (Host.addrOf (ke + 118) :: Host.addrOf (ke + 112) :: exits) (fun next ↦
            Wave0.BuildWords ke Sl rt σ tb off x program bl m e ks ebl kbl σL layout next ∨
              (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr rt (Sl + 8) σL proveLayoutOfLoc layout.data next.data) ∨ AtAllocFailure next) layout) out)) ⟨m, Host.addrOf kp⟩

/-! ## The proof -/

private theorem own_apart : (ownBodies.all fun F ↦ offOk F F.length Prove.LeanvmProverProve.code 75) = true := by heavy_decide

section
variable [Host]

/-- At a place of placed code there is an instruction, so no entry of the C library. -/
private theorem siteOk_noLib {F : List Directive} {j k : Nat} (h : siteOk F j = true) (hp : Placed F k) : ¬ Host.library.entry (Host.addrOf (k + j)) := by
  obtain ⟨f, hf, h⟩ := List.any_eq_true.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have hl : ∀ m ≤ f, Host.addrOf (k + (j + m)) = Host.addrOf (k + j) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      have h3 := List.all_eq_true.1 h1 m (List.mem_range.2 (by omega))
      split at h3
      · next l hl => exact (addrOf_label (hp.1.getElem?_of hl rfl)).trans (ih (by omega))
      · cases h3
  split at h2
  · next i hi =>
      rw [← hl f (Nat.le_refl _)]
      exact fun he ↦ Host.library.off _ _ (hp.1.getElem?_of hi rfl) (Sym.instr_size_pos (hp.1.getElem?_of hi rfl)) he
  · cases h2

/-- **A call that returns to directive 75 of Prove has `ReturnOff`.** Prove calls `cpu::prove` with this return address (`Execute.ExecOnce.CallKnown.ret`). -/
theorem returnOff_prove {k : Nat} {m : MachineData} (hp : Placed Prove.LeanvmProverProve.code k) (hr : retOf m = Host.addrOf (k + 75)) : ReturnOff m := by
  refine ⟨fun F hF _ hk a ha ↦ ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 ha
    rw [hr]
    exact off_site (List.all_eq_true.1 own_apart F hF) hk hp
  · rw [hr]
    exact siteOk_noLib (by have h := List.all_eq_true.1 own_apart _ List.mem_cons_self; unfold offOk at h; simp only [Bool.and_eq_true] at h; exact h.1.2) hp

private theorem Clear.sub {Fs Gs : List (List Directive)} {A : List Int64} (h : Clear Gs A) (hs : ∀ F ∈ Fs, F ∈ Gs) : Clear Fs A := fun F hF ↦ h F (hs F hF)

omit [Host] in
private theorem code_lengths : 67 ≤ Prove.CpuProve.code.length ∧ 112 ≤ Prove.CpuProveExecution.code.length := by decide +kernel

theorem ReturnOff.outside {kp ke : Nat} {m : MachineData} (h : ReturnOff m) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) : RetOutside kp ke (retOf m) := by
  have up : ∀ {k n n' : Nat} {a : Int64}, n ≤ n' → InBody k n a → InBody k n' a := fun hn ⟨j, hj, h⟩ ↦ ⟨j, Nat.lt_of_lt_of_le hj hn, h⟩
  exact ⟨fun hb ↦ h.1 _ List.mem_cons_self _ hp _ List.mem_cons_self (up code_lengths.1 hb), fun hb ↦ h.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ he _ List.mem_cons_self (up code_lengths.2 hb)⟩

/-- The bodies of a call of `execute_with` are placed. -/
private theorem call_placed (hl : ListPlaced) (hm : MorePlaced) {ke : Nat} (he : Placed Prove.CpuProveExecution.code ke) : ∀ F ∈ callBodies, ∃ k, Placed F k := fun F hF ↦ by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Execute.ExecOnce.execFns_of_listPlaced hl hm
  rcases List.mem_append.1 hF with hF | hF
  · simp only [Execute.ExecOnce.execBodies, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(ProverAsm.Contract.Prove.PlacedCode.runCode hl hm he).executeWith, h1, h2, h3, h4, h5]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Execute.ExecOnce.execCode_sub hF)
    exact hl g hg

/-- `CleanStep` in the thread of `Host.tp`. -/
private def CleanG (E : List Int64) (st : MachineState) (next : MachineState → Prop) : Prop := st.data.fsBase = Host.tp → CleanStep E st next

/-- From a state of the thread the guard says nothing: no step changes the FS base. -/
private theorem _root_.Eventually.clean_unguard {E : List Int64} {P : MachineState → Prop} {s : MachineState} (h : Eventually (CleanG E) P s) (hb : s.data.fsBase = Host.tp) :
    Eventually (CleanStep E) (fun t ↦ P t ∧ t.data.fsBase = Host.tp) s := by
  induction h with
  | done s h => exact .done _ ⟨h, hb⟩
  | step s mid h _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h hb
    exact .step _ _ ⟨h1, h2, h3, fun _ ↦ stepOn_fs (h4 hb)⟩ fun t ht ↦ ih t ht.1 (ht.2.trans hb)

omit [Host] in
private theorem first_sites : (siteOk Prove.CpuProve.code 23 && siteOk Prove.CpuProve.code 67 && siteOk Prove.CpuProveExecution.code 69 && siteOk Prove.CpuProveExecution.code 112 && siteOk Prove.CpuProveExecution.code 118 && noStops Prove.CpuProve.code &&
    apart Prove.CpuProve.code Prove.CpuProveExecution.code) = true := by heavy_decide

/-- The exits but the stop entries are no entries of the C library. -/
private theorem quiet_exits {kp ke : Nat} {m : MachineData} (hq : QuietAt (stopLabels.map fun l ↦ Kraken.label! l)) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : ReturnOff m) : QuietAt (exitAddrs kp ke (retOf m)) := by
  intro s ha hl
  have S := first_sites
  simp only [Bool.and_eq_true] at S
  obtain ⟨⟨⟨⟨⟨⟨s23, s67⟩, s69⟩, s112⟩, s118⟩, -⟩, -⟩ := S
  rcases List.mem_append.1 ha with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e | e <;> rw [e] at hl
    exacts [absurd hl hr.2, absurd hl (siteOk_noLib s23 hp), absurd hl (siteOk_noLib s67 hp), absurd hl (siteOk_noLib s69 he), absurd hl (siteOk_noLib s112 he), absurd hl (siteOk_noLib s118 he)]
  · exact hq s h hl

/-- A step from no address of the masked places is one from none of `E`, from no stop entry and from no failed allocation. -/
private theorem clean_of_exits {kp ke : Nat} {r : Int64} {E : List Int64} (hE : ∀ a ∈ E, a ∈ exitAddrs kp ke r) (s : MachineState) (P : MachineState → Prop) (h : OffStep (exitAddrs kp ke r) s P) : CleanG E s P := by
  intro hb
  replace h := h hb
  have hs : ∀ l ∈ stopLabels, s.pc ≠ Kraken.label! l := fun l hl e ↦ h.1 (List.mem_append_right _ (List.mem_map.2 ⟨l, hl, e.symm⟩))
  exact ⟨fun ha ↦ h.1 (hE _ ha), fun ⟨l, hl, e⟩ ↦ hs l (List.mem_append_left _ hl) e, fun ⟨l, hl, e⟩ ↦ hs l (List.mem_append_right _ hl) e, fun _ ↦ h.2⟩

/-- `cpu::prove`'s own steps to 23 are at none of the masked places. -/
private theorem own23_off {kp ke : Nat} {r : Int64} (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : RetOutside kp ke r) {s : MachineState} {P : MachineState → Prop} (h : DispKit.stepOn (OnTo23 kp) s P) :
    OffStep (exitAddrs kp ke r) s P := by
  refine fun _ ↦ ⟨fun ha ↦ ?_, h.2⟩
  have S := first_sites
  simp only [Bool.and_eq_true] at S
  obtain ⟨⟨⟨⟨⟨⟨s23, s67⟩, s69⟩, s112⟩, s118⟩, n0⟩, ap⟩ := S
  have hb : InBody kp 23 s.pc := h.1
  have l23 : 23 ≤ Prove.CpuProve.code.length := Nat.le_trans (by decide) code_lengths.1
  rcases List.mem_append.1 ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with e | e | e | e | e | e <;> rw [e] at hb
    · exact hr.1 (hb.imp fun j h ↦ ⟨Nat.lt_trans h.1 (by decide), h.2⟩)
    · exact not_before s23 hp (Nat.le_refl _) hb
    · exact not_before s67 hp (by decide) hb
    · exact off_site (offOk_mk ap s69 l23) hp he hb
    · exact off_site (offOk_mk ap s112 l23) hp he hb
    · exact off_site (offOk_mk ap s118 l23) hp he hb
  · obtain ⟨l, hl, e⟩ := List.mem_map.1 ha
    exact off_stops hs n0 l23 hp hb l hl e.symm

/-- A run that steps from no address of `A` is a run of the masked host. -/
private theorem mask_of_run {A : List Int64} {P : MachineState → Prop} {s : MachineState} (h : Eventually (OffStep A) P s) : Eventually (@NativeRustcX64.step1 (exitHost A) (@Host.exe (exitHost A))) P s := by
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    by_cases hb : s.data.fsBase = Host.tp
    swap
    · exact .step _ mid (fun h ↦ absurd h hb) ih
    obtain ⟨ha, hs | ⟨hl, hs⟩⟩ := hs hb
    · exact .step _ mid (stepOff.mask fun _ ↦ .inl hs) ih
    by_cases hc : ∃ k, k < Host.prog.length ∧ Host.addrOf k = s.pc ∧ 0 < Host.layout.size k
    · obtain ⟨k, h1, h2, h3⟩ := hc
      exact .step _ mid (stepOff.mask fun _ ↦ .inr ⟨hl, fun hx ↦ ha (h2 ▸ hx k h1 h2 h3), hs⟩) ih
    · exact ih s ((step_none (a := s.pc) (m := s.data) (Q := mid) fun k h1 h2 ↦ Nat.eq_zero_of_not_pos fun h3 ↦ hc ⟨k, h1, h2, h3⟩).1 hs)

variable {kp ke S Sl Sb Sc Sw : Nat} {At : Attrs} {Ks : PthreadKeys} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {off kl : Nat} {W : MachineState → Prop} {H : BitVec 64 → Prop} {x : Input} {program : Program} {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData}

/-- The same with the stack `T - 3968` for `layout_of`. -/
private theorem first_at {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit) → Nat → Prop} (hNp : ∀ {e P}, N e P → e.mem.pages ≤ P) {T : Nat} (F : FileFacts kp ke kl) (b0 : 3968 ≤ T) (b2 : 28288 ≤ T) (b3 : rt.budget + 27184 ≤ T) (b4 : 2 * rt.budget + 9936 ≤ T) (b5 : rt.budget + 8224 ≤ Sw) (L : LibraryPassesNoExit (exitAddrs kp ke (retOf m)) rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset (exitAddrs kp ke (retOf m)) rt Sb) (Th : ThreadsPassNoExit (exitAddrs kp ke (retOf m)) rt Sc Sw Ks tb off W)
    (hN : PoolUninit m.dmem → @SetupSystem (exitHost (exitAddrs kp ke (retOf m))) ⟨m, Host.addrOf kp⟩)
    (I : ProgramCall shimShape rt T σ x program bl tb off H m) (hret : ReturnOff m) (hbase : m.fsBase = Host.tp) (hρ : x.RateOk) (hv : ValidInput x) (made : Shim.StartProgram x program) (hcomp : Wave0.Completed x program y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    (hpg : EachPages (Block := Unit) N x program y es) : FirstPublication N kp ke (T - 3968) rt σ tb off kl W x program bl y es m := by
  obtain ⟨hkp, hke, hl, hm, link, ⟨_, _, _, _, _, E⟩, hs, hqs, hcl0, ht, hP⟩ := F
  have hq := quiet_exits hqs hkp hke hret
  have A := I.atProve made kp
  obtain ⟨_, hser⟩ := hcomp.serial
  have hout := hret.outside hkp hke
  have ex : ∀ a ∈ [retOf m, Host.addrOf (kp + 23), Host.addrOf (kp + 67), Host.addrOf (ke + 69), Host.addrOf (ke + 112), Host.addrOf (ke + 118)], a ∈ exitAddrs kp ke (retOf m) := fun a ha ↦ List.mem_append_left _ ha
  have hcl : Clear layoutBodies (exitAddrs kp ke (retOf m)) := layout_clear hs hkp hke (hret.1.sub fun F hF ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hF)))
  have hcc : Clear callBodies (exitAddrs kp ke (retOf m)) := call_clear hs hkp hke (hret.1.sub fun F hF ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hF))))
  have hcs : Clear setupBodies (exitAddrs kp ke (retOf m)) := setup_clear hs hkp hke (hret.1.sub fun F hF ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hF))))
  have LC := runtime_exitHost hcs hl hcl0 ht hP (by omega) L V Th
  have hdk := libDf_exitHost hcs hl hcl0 ht hP L V Th
  have e1 : Execute.SegRun.workerFrame = 2096 := rfl
  have e2 : Execute.WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  have e4 : Execute.ExecOnce.segRunFrame = 5136 := rfl
  have e5 : Execute.ExecOnce.frameSize = 2896 := rfl
  have hlay : ∀ (d : MachineData) (r : RtState), ReturnsBy (OffStep (exitAddrs kp ke (retOf m))) AllocAbort (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (LayoutEntry rt (T - 3968) ke d r) (LayoutBack rt (T - 3968) d r) :=
    fun d r m' hm' ↦ layoutOf_first (Sr := rt.budget + 176) (layoutCode hl hm.layout) E hcl hq (@LayoutLib.of_contracts (exitHost _) _ _ _ _ _ _ LC.1 (Nat.le_add_right _ 176)) (by omega) (by omega) (by omega) (by omega) hm'.1
  have hcopy : Shim.CpuProve.MemcpyBy rt (OffStep (exitAddrs kp ke (retOf m))) (T - 1024) := fun m' hm' ↦ by
    have h := (@contracts_up (exitHost _) _ _ _ _ _ _ LC.1 (show rt.budget ≤ T - 1024 by omega)).1 m' hm'
    have e : @instLabelsOfHost (exitHost (exitAddrs kp ke (retOf m))) = @instLabelsOfHost _ := mask_inst
    have h := run_of_exitHost hq h
    rwa [e] at h
  have K := Execute.ExecOnce.legSteps_of (tc := OffStep (exitAddrs kp ke (retOf m))) (tr := OffStep (exitAddrs kp ke (retOf m))) (tr' := CleanG [Host.addrOf (ke + 69), retOf m, Host.addrOf (kp + 67)])
    (tr₃ := CleanG [Host.addrOf (ke + 118), Host.addrOf (ke + 112), retOf m, Host.addrOf (kp + 67)]) (Stp := fun st ↦ (AllocAbort st ∨ @DispKit.SetupStopOf (exitHost (exitAddrs kp ke (retOf m))) (@OrUnmet (exitHost (exitAddrs kp ke (retOf m))) (@TopologyInitEnd (exitHost (exitAddrs kp ke (retOf m))) (@TopoEnd (exitHost (exitAddrs kp ke (retOf m))))) ⟨m, Host.addrOf kp⟩)
      (@OrUnmet (exitHost (exitAddrs kp ke (retOf m))) (@DispKit.PoolSetupEnd (exitHost (exitAddrs kp ke (retOf m))) kl W ⟨m, Host.addrOf kp⟩) ⟨m, Host.addrOf kp⟩) rt tb off ⟨m, Host.addrOf kp⟩ st) ∨
      ¬ @DispKit.Runs (exitHost (exitAddrs kp ke (retOf m))) (@Host.exe (exitHost (exitAddrs kp ke (retOf m)))) ⟨m, Host.addrOf kp⟩ st) (Ly := fun _ ↦ AllocAbort) (m := m) hkp hke (by
      rw [show (reg m .r9).toNat = x.rho from A.pre.2.2.2.2.2.2.2.2.2.1]
      exact hρ)
    (fun _ _ h ↦ own23_off hs hkp hke hout h) (fun _ _ h _ ↦ own69 hs hkp hke hout h) (fun _ _ h _ ↦ own118 hs hkp hke hout h)
    (fun _ _ h ↦ h) (clean_of_exits fun a ha ↦ ex a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto))
    (clean_of_exits fun a ha ↦ ex a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto))
  have h := Execute.ExecOnce.nested_pages (b := progCtx kp rt T σ m) (N := N) hNp hke hkp link b0 hv hρ A I.apart hcomp
    (fun C hC ↦ executor_first (fun hu ↦ @SetupConditions.ends (exitHost (exitAddrs kp ke (retOf m))) _ _ _ _ _ _ (setups_exitHost hcs hl hcl0 ht hP L V Th (hN hu))) (Sc := rt.budget + 6128) (S := rt.budget + 5896) (Sw := Sw) (T := T - 1024) hcc hq (call_placed hl hm hke) LC V.dbgProf hpg hf (publish_start A.pre A.shared I.apart hρ link.path) I.loaded made hv hdk (Nat.le_refl _) (by omega) (by omega) (by omega) hser hC)
    hcopy hlay K
  rw [show execStack (progCtx kp rt T σ m) = T - 3968 from rfl, show Kraken.label! Shim.cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl] at h
  -- the first stretch is a run of the masked host, so a stop is at a state that it reaches
  have h0 := mask_of_run (Eventually.monoR h fun _ h ↦ h.symm)
  have h0' := letI := exitHost (exitAddrs kp ke (retOf m)); eventually_tied h0
  have h1 : Eventually (OffStep (exitAddrs kp ke (retOf m))) _ _ := run_of_exitHost hq h0'
  have h2 := (Eventually.of_imp (clean_of_exits (E := [retOf m, Host.addrOf (kp + 23)]) fun a ha ↦ ex a (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)) h1).clean_unguard hbase
  refine before_iff.2 (Eventually.monoR h2 fun _ ⟨h, hb1⟩ ↦ h.symm.imp (Or.imp (fun h ↦ h.1) (@namedSetupStop_of (exitHost (exitAddrs kp ke (retOf m))) _ _ _ _ _ _ _)) fun ⟨P, ebl, kbl, hP, w, h⟩ ↦ ?_)
  exact ⟨P, ebl, kbl, hP, w, fun hu ↦ before_iff.2 (Eventually.monoR ((h hu).clean_unguard hb1) fun _ ⟨⟨σL, w, h⟩, hb2⟩ ↦
    ⟨σL, w, before_iff.2 (Eventually.monoR (h.clean_unguard hb2) fun _ h ↦ h.1.imp_right (·.imp_right fun h ↦ h.1))⟩)⟩

/-- **The publication, each place reached for the first time**, for each call that meets `FirstPremises`, with the page counts that `N` allows, where each run has such a count (`hpg`). -/
theorem publication_first {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit) → Nat → Prop} (hNp : ∀ {e P}, N e P → e.mem.pages ≤ P) (L : LibraryPassesNoExit (exitAddrs kp ke (retOf m)) rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset (exitAddrs kp ke (retOf m)) rt Sb) (Th : ThreadsPassNoExit (exitAddrs kp ke (retOf m)) rt Sc Sw Ks tb off W)
    (P : FirstPremises kp ke kl S Sl Sw rt σ tb off H x program bl y es m) (hpg : EachPages (Block := Unit) N x program y es) :
    FirstPublication N kp ke Sl rt σ tb off kl W x program bl y es m := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := P.room
  have h := first_at hNp (T := Sl + 3968) P.file (by omega) (by omega) (by omega) (by omega) b5 L V Th P.system (P.call.down b1) P.back P.thread P.rate P.valid P.made P.completed P.hints hpg
  rwa [Nat.add_sub_cancel] at h

omit [Host] in
/-- **Each run of a valid program has the serial run's pages, or one more with no written cell**, also where an instruction reads a cell that nobody wrote. -/
theorem oneMorePage_each (hv : ValidInput x) (made : Shim.StartProgram x program) (hc : Wave0.Completed x program y es) : EachPages (Block := Unit) OneMorePage x program y es := by
  obtain ⟨_, hser⟩ := hc.serial
  intro _ _ _ _ hrun
  obtain ⟨h1, h2⟩ := Execute.ExecOnce.pagesOf_each (Block := Unit) hv made hser hrun
  exact (hser.pages_cases hv made h1 h2).imp id fun h ↦ ⟨h.1, h.2, ProverAsm.Model.Segments.walk_clean hser.walk (Execute.ExecOnce.start_zero hser.start).2⟩

/-- **The publication for each valid program.** -/
theorem publication_each (L : LibraryPassesNoExit (exitAddrs kp ke (retOf m)) rt Sb Sc Sw At Ks tb off) (V : EnvironmentUnset (exitAddrs kp ke (retOf m)) rt Sb) (Th : ThreadsPassNoExit (exitAddrs kp ke (retOf m)) rt Sc Sw Ks tb off W)
    (P : FirstPremises kp ke kl S Sl Sw rt σ tb off H x program bl y es m) : FirstPublication OneMorePage kp ke Sl rt σ tb off kl W x program bl y es m :=
  publication_first (fun h ↦ h.elim (fun h ↦ Nat.le_of_eq h.symm) fun h ↦ h.1 ▸ Nat.le_succ _) L V Th P (oneMorePage_each P.valid P.made P.completed)

/-- **Prove's own call meets the two premises on the state**: at `cpu::prove`'s entry in a run of Prove, placed at `b.k` and returning to its directive 75, on the program that `start` made. `AtCpuProve` and the return address are what the landed walk of Prove gives there. -/
theorem prove_call {b : Shim.Ctx} {Hm : DataMem → BitVec 64 → Prop} {st : MachineState} (hp : Placed Prove.LeanvmProverProve.code b.k) (h : Execute.ExecOnce.AtCpuProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x st)
    (hr : retOf st.data = Host.addrOf (b.k + 75)) : ∃ σ program bl, Shim.StartProgram x program ∧ ProgramCall shimShape b.rt b.S σ x program bl tb off (Hm st.data.dmem) st.data ∧ ReturnOff st.data := by
  obtain ⟨σ, program, bl, h1, h2⟩ := Execute.ExecOnce.programCall_of_prove rfl h
  exact ⟨σ, program, bl, h1, h2, returnOff_prove hp hr⟩

end

end Frozen.P08

#guard_axioms Frozen.P08.publication_first
#guard_axioms Frozen.P08.publication_each
#guard_axioms Frozen.P08.returnOff_prove
#guard_axioms Frozen.P08.prove_call
