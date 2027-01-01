import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
import ProverX64V3Clmul.Execute.ExecOnce.StopToLayout
import ProverX64V3Clmul.Shim.P08.FrozenPublicationRun

/-!
# The fixed text of the publication from the landed proofs (x86-64)

**`frozen_p08_of`**: `P08ExecutionPublication`, word for word, from the landed proofs of the executor, of `cpu::prove`, of `prove_execution` and of the `layout_of` fragment. Each clause that these proofs need and the text does not give is one named premise.
A premise speaks of a `Call`: one choice of all that the text quantifies over. It is asked only of a call that meets the text's own premises (`Call.Premises`).

The premises are of five kinds:

- **facts of the linked file**: `h_stopLabels`, `h_calleesPlaced`, `h_dlogTable`;
- **facts of the call that the text leaves out**: `h_returnOutside`, `h_resultApart`, `h_publicApart`, `h_publicGot`, `h_programOffHeap`, `h_setupWordsOff`, `h_sharedOffFixed`, `h_executorObjects`;
- **the library and the stacks**: `h_runtimeFits`, `h_posixMemalign`, `h_log10`, `h_threadAtexit`, `h_dbgProf`, `h_drainStacks`, `h_setupRoom`;
- **the run**: `h_eventsFit`, `h_pages`, `h_countsAligned`;
- **first arrivals**: `h_executorFirst`, `h_memcpyFirst`, `h_layoutFirst`. The landed contracts of these callees say where a run comes to, and not that it passes no exit before.

**`not_p08_of_return`**: without `h_returnOutside` the text fails on a host with a call that returns into `cpu::prove`'s entry and meets the text's premises. No such call is shown here.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Orch (Blocks Callees)
open ProverAsm.Contract.Prove (RunTrace)
open ProverAsm.Contract.Prove.EntryImage hiding ImageHere readyVocab
open ProverAsm.Contract.Bus.Callees (LayoutOfSpec LayoutOfPre LayoutOfPost layoutOfLabel)
open ProverAsm.Contract.Layout (LayoutOfFragPre LayoutOfFragOk LayoutOfFragErr proveLayoutOfLoc proveBuildLoc execAt)
open ProverAsm.Layout.X64.Frag (LayoutCalled PowLens)
open ProverX64V3Clmul.Execute.ExecOnce (PagesExact EachPages ObjectsAt ExecLoaded ExecLink OnceCode execImage execRest onceCode)
open ProverX64V3Clmul.Execute (ExtraPlaced)
open ProverX64V3Clmul.DispKit (InBody siteOk stopLabels StepTo RunTo ColdStop OnTo23 OnTo69 OnTo118 entry_body afterExec_body afterCopy_body okRun_body head_body)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

/-! ## The call -/

/-- **All that the text quantifies over**: the places of the four functions, the stacks, the runtime and its state, the thread's block, the input, the program and its run, and the state at the call. -/
structure Call where
  kp : Nat
  kx : Nat
  ko : Nat
  ke : Nat
  S : Nat
  Sr : Nat
  Sd : Nat
  Si : Nat
  Sl : Nat
  rt : Runtime
  σ : RtState
  tb : BitVec 64
  tlsOff : Nat
  x : Input
  program : Program
  bl : List HeapBlock
  y : WalkState GPow
  es : List Emit
  m : MachineData

namespace Call

/-- **The premises of the text**, one field for each, in its order. -/
structure Premises [Host] (c : Call) : Prop where
  prove : Placed Prove.CpuProve.code c.kp
  executeWith : Placed Execute.ExecuteExecuteWith.code c.kx
  executeOnce : Placed Execute.ExecuteExecuteOnce.code c.ko
  execution : Placed Prove.CpuProveExecution.code c.ke
  callees : PublicationCalleesPlaced
  entry : PublicationEntry c.S c.σ c.tb c.tlsOff c.program c.bl c.m
  calls : PublicationCalls c.rt c.Sr c.Sd c.Si c.tb c.tlsOff
  stack : PublicationStack c.rt c.S c.Sr c.Sd c.Si c.Sl
  rate : c.x.RateOk
  valid : ValidInput c.x
  made : Shim.StartProgram c.x c.program
  pre : Shim.CpuProvePre shimRepr c.rt c.S c.σ c.x c.program c.bl c.x.rho c.m
  completed : Completed c.x c.program c.y c.es

/-- The larger of the two stacks that the text has for the library and for the setups. The landed proofs take one stack for both. -/
def lib (c : Call) : Nat := max c.Sr c.Si

/-- The published run of the call. -/
def run (c : Call) : PublishedRun := publishedRun c.program c.y c.es

/-- The step relation inside the calls of `execute_with` and `memcpy`: no exit of the two stretches before 69 is passed. -/
def Clean [Host] (c : Call) : MachineState → (MachineState → Prop) → Prop :=
  CleanStep [retOf c.m, Host.addrOf (c.kp + 23), Host.addrOf (c.ke + 69), Host.addrOf (c.kp + 67)]

/-! ## What the text does not say of the call -/

section
variable [Kraken.Labels]

/-- **The result's 296 bytes and the program's 216 are apart.** -/
def ResultApart (c : Call) : Prop := ∀ q, InRange (reg c.m .rsi) 216 q → ¬ InRange (reg c.m .rdi) 296 q

/-- **The public input's 48 bytes are apart from the program and from the result.** -/
def PublicApart (c : Call) : Prop := ∀ q, InRange (reg c.m .r8) 48 q → ¬ InRange (reg c.m .rsi) 216 q ∧ ¬ InRange (reg c.m .rdi) 296 q

/-- **The public input is off the words of the loader** that hold the library's addresses. -/
def PublicGot (c : Call) : Prop := GotApart (reg c.m .r8) 48

/-- **The program's 216 bytes are in no live heap block.** The text says it of the last 32 only. -/
def ProgramOffHeap (c : Call) : Prop := ∀ q, InRange (reg c.m .rsi) 216 q → ∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 q

/-- **A worker's thread-locals are none of the statics that the two setups write**, for a pool of two threads or more that is set up at the call. -/
def SetupWords (c : Call) : Prop := SetupWordsOff c.σ c.tb (c.tb + addrOf workerIdDtpoffLabel) c.tlsOff c.m.dmem

/-- **The shared memory of the text has no byte that the executor's image fixes**: the text's last clause of `PublicationEntry`, with this one fact added. -/
def SharedOffFixed (c : Call) : Prop :=
  ∃ H, SharedAt (readyVocab c.tb (c.tb + addrOf workerIdDtpoffLabel) c.tlsOff c.σ c.m) c.S c.σ H [(reg c.m .rdi, 296), (reg c.m .rsi, 216), (reg c.m .r8, 48)] c.m ∧
    InputsOff shimRepr H (InRange (reg c.m .rdi) 296) c.S c.σ c.program c.bl c.m ∧ ∀ q, H q → ¬ InRegions execImage.fixed q

/-- **The read-only objects of the executor that Prove's image does not list** are in memory, off the stack, the heap, the runtime and the call's objects. -/
def ExecutorObjects (c : Call) : Prop :=
  ObjectsAt proveImage execRest c.σ c.tb c.S 0 (fun _ ↦ False) 0 0 c.m ∧
    ∀ o ∈ [((reg c.m .rdi, 296) : HeapBlock), (reg c.m .rsi, 216), (reg c.m .r8, 48)], ∀ q, InRange o.1 o.2 q → ¬ InRegions execRest.readOnly q

/-- **No own instruction of `cpu::prove` before 67 or of `prove_execution` before 112 is at the return address of the call.** The text has the return address among its exits. -/
def ReturnOutside [Host] (c : Call) : Prop := RetOutside c.kp c.ke (retOf c.m)

end

/-! ## The stacks and the library -/

/-- **Room for the setups' stack**: 752 bytes more than the text's `setup`. -/
def SetupRoom (c : Call) : Prop := c.Si + 15624 ≤ c.S

/-- **`drain`'s contract at each stack from the library's to a worker's.** The text has it at the one stack `Sd`. -/
def DrainStacks [Host] (c : Call) : Prop := ∀ S', c.lib ≤ S' → S' ≤ c.lib + 8224 → DrainSpecMachine c.rt S' (c.tb + addrOf workerIdDtpoffLabel) c.tlsOff

/-- **The runtime has the program's cell of the current thread, and no condition on its state.** -/
def RuntimeOk [Kraken.Labels] (c : Call) : Prop := c.rt.current = addrOf currentDtpoffLabel ∧ ∀ σ, c.rt.pre σ

/-! ## The run -/

/-- **No instruction's hints look at more cells than the bound of `eventsFit`.** -/
def EventsFit (c : Call) : Prop := ProverAsm.Model.Segments.eventsFit c.x.adv = true

/-- **Each run of the program on the input has as many memory pages as the serial run.** -/
def SamePages (c : Call) : Prop := EachPages (Block := Unit) PagesExact c.x c.program c.y c.es

/-- **The buffer of the instructions' counts is at a multiple of 8** where the published run is in memory, at 23, 69 and 118 on a run from the call. The older form of the run in memory says it; this tree's says a multiple of 4, as the code asks of the allocator. -/
def CountsAt8 [Host] (c : Call) : Prop :=
  ∀ st ea ebl, RunTo Host.exe ⟨c.m, Host.addrOf c.kp⟩ st →
    (st.pc = Host.addrOf (c.kp + 23) ∧ ea = off (rspOf st.data) 376) ∨ (st.pc = Host.addrOf (c.ke + 69) ∧ ea = execAt st.data) ∨ (st.pc = Host.addrOf (c.ke + 118) ∧ ea = proveBuildLoc.exec st.data) →
    (ProverAsm.Contract.Prove.runRepr Unit).execAt st.data.dmem ea c.run ebl → CountsAligned st.data.dmem (off ea 56)

/-! ## First arrivals -/

/-- **The call of `execute_with` passes no exit**: its contract by steps of the machine is one by `Clean` steps. -/
def ExecutorFirst [Host] (c : Call) : Prop :=
  ∀ (C : Callees (EntryTypes RunTrace Unit)) (Z : BitVec 64 → Prop),
    ExecuteWithShared ColdStop (publishVocab c.tb c.tlsOff c.σ c.m c.m.dmem) (shimRepr.only (· = c.program)) C (ProverAsm.Contract.Prove.pagedReprOf Unit PagesExact) (c.rt.withBudget c.lib) (c.S - 1024) c.x Z c.σ c.m →
    ExecuteWithSharedBy c.Clean ColdStop (publishVocab c.tb c.tlsOff c.σ c.m c.m.dmem) (shimRepr.only (· = c.program)) C (ProverAsm.Contract.Prove.pagedReprOf Unit PagesExact) (c.rt.withBudget c.lib) (c.S - 1024) c.x Z c.σ c.m

/-- **`memcpy` passes no exit.** -/
def MemcpyFirst [Host] (c : Call) : Prop := Shim.CpuProve.MemcpyBy c.rt (step1 Host.exe) (c.S - 1024) → Shim.CpuProve.MemcpyBy c.rt c.Clean (c.S - 1024)

/-- **The call of `layout_of` from `prove_execution` passes no exit**: what the text's `LayoutOfSpec` says of it by steps of the machine holds by steps that pass none. -/
def LayoutFirst [Host] (c : Call) : Prop :=
  LayoutOfSpec c.rt c.Sl → ∀ (σL : RtState) (d m' : MachineData),
    LayoutOfPre c.rt c.Sl σL (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d) m' ∧ LayoutCalled c.ke d m' →
      Eventually (CleanStep [Host.addrOf (c.ke + 118), Host.addrOf (c.ke + 112), retOf c.m, Host.addrOf (c.kp + 67)])
        (fun st ↦ (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧ LayoutOfPost c.rt c.Sl σL (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d) m' st.data) ∨ AtStop st)
        ⟨m', Kraken.label! layoutOfLabel⟩

end Call

/-- **The bodies that the executor runs and the text's list does not have**: `format!`'s functions, four growths of a buffer, and the rehash of `segments::run`'s cells. -/
def missingBodies : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code,
    Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code, Isa.RawVecInnerFinishGrow.code, Isa.RawVecInnerFinishGrow2.code, Isa.RustcRustAlloc.code, Bus.LeafBlockGrowOne.code,
    Bus.LeafSourceGrowOne.code, Field.Gf264F64GrowOne.code, Std.RawVecInnerFinishGrow.code, Std.RawVecGrowOne4.code, Execute.SegmentsOverClosure0.code]

/-! ## The premises of the landed proofs -/

section
variable [Host]

private theorem both {L M N : List (List Directive)} (h : ProverAsm.Commit.X64.Absorb.CodePlaced L) (h' : ProverAsm.Commit.X64.Absorb.CodePlaced M) (hs : N ⊆ L ++ M) : ∀ b ∈ N, ∃ k, Placed b k :=
  fun b hb ↦ (List.mem_append.1 (hs hb)).elim (h b) (h' b)

/-- **The executor's bodies are placed**, from the text's list and the missing ones. -/
theorem placed_bodies (h : PublicationCalleesPlaced) (h' : ProverAsm.Commit.X64.Absorb.CodePlaced missingBodies) : OnceCode ∧ Execute.SegRun.Top.SegRunPlaced ∧ ExtraPlaced := by
  unfold PublicationCalleesPlaced at h
  unfold missingBodies at h'
  refine ⟨.of_codes (both h h' ?_), both h h' ?_, both h h' ?_⟩
  · simp only [onceCode, List.cons_subset, List.nil_subset, List.mem_append, List.mem_cons, true_or, or_true, and_true]
  · simp only [Execute.SegRun.Top.segRunCode, Execute.WalkMem.walkMemCode, Execute.WalkMem.walkHintsCode, Execute.WalkMem.walkFmtCode, Execute.SegRun.Top.Merge.mergeFnCodes, List.append_subset, List.cons_subset, List.nil_subset, List.mem_append,
      List.mem_cons, true_or, or_true, and_true]
  · simp only [Execute.extraCode, List.cons_subset, List.nil_subset, List.mem_append, List.mem_cons, true_or, or_true, and_true]

private theorem beyond_split {I J : Image} (h : J.SameRest I) {r : BitVec 64 × Nat} (hr : r ∈ J.fixed) : r ∈ I.fixed ∨ r ∈ (J.beyond I).readOnly := by
  have h0 := (Execute.ExecOnce.sub_beyond h).fixed hr
  simp only [Image.fixed, Image.readOnly, Image.loaderWords, Image.add, Image.beyond, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append, List.append_nil] at h0 ⊢
  tauto

/-- What the executor's image fixes is fixed by Prove's image or is one of the executor's own objects. -/
private theorem fixed_split {q : BitVec 64} (h : InRegions execImage.fixed q) : InRegions proveImage.fixed q ∨ InRegions execRest.readOnly q := by
  obtain ⟨r, hr, hq⟩ := h
  exact (beyond_split Execute.ExecOnce.execImage_sameRest hr).imp (fun h ↦ ⟨r, h, hq⟩) fun h ↦ ⟨r, h, hq⟩

omit [Host] in
private theorem exits_first {p q r s : Int64} : ∀ a ∈ [p, q], a ∈ [p, q, r, s] := by simp +contextual [or_imp]

omit [Host] in
private theorem exits_second {p q r s : Int64} : ∀ a ∈ [r, p, s], a ∈ [p, q, r, s] := by simp +contextual [or_imp]

variable {c : Call}

/-- **The entry of `cpu::prove` as the landed proofs take it.** -/
theorem start_of (H : c.Premises) (h1 : c.ResultApart) (h2 : c.PublicApart) (h3 : c.PublicGot) (h4 : c.ProgramOffHeap) (h5 : c.SetupWords) (h6 : c.SharedOffFixed) (h7 : c.ExecutorObjects)
    (hx : ExtraPlaced) (ht : (addrOf Hints.tableLabel).toNat % 8 = 0 ∧ 0 < (addrOf Hints.tableLabel).toNat) :
    ∃ Hm, PublishStart (c.rt.withBudget c.lib) c.tb c.tlsOff c.S c.x c.program c.bl c.x.rho c.σ Hm c.m ∧
      ExecLoaded (fun q ↦ callMine c.S c.m q ∨ HeldMem c.σ Hm q) c.σ c.m c.tb c.tlsOff := by
  obtain ⟨Hm, hsh, ⟨g1, wbl, g2, g3⟩, hfix⟩ := h6
  obtain ⟨hI, -, hobjs, hgot, hstk, -⟩ := H.entry
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := H.pre
  obtain ⟨hR, hRo⟩ := h7
  have I := hI.today
  have offrun : ∀ r ∈ imageRegions proveImage c.tb, ∀ q, InRange r.1 r.2 q → OffRun c.σ c.S 0 (fun _ ↦ False) 0 0 c.m q := fun r hr q hq ↦ by
    refine ⟨((I.image r hr).2 q hq).1, ((I.image r hr).2 q hq).2, ?_⟩
    rintro (h | h | h | h)
    · exact h
    · exact hobjs (reg c.m .rsi, 216) (by simp) q (Nat.lt_trans (m := 32) h (show 32 < 216 by decide)) ⟨r, hr, hq⟩
    · exact absurd h (Nat.not_lt_zero _)
    · exact I.stk q h ⟨r, hr, hq⟩
  have A : CallImage proveImage c.σ c.tb c.tlsOff c.S 0 (fun _ ↦ False) 0 0 c.m := {
    link := I.link.link
    file := I.file
    loader := I.loader
    held := {
      held := fun r hr ↦ ⟨(I.image r (List.mem_append_left _ hr)).1, offrun r (List.mem_append_left _ hr)⟩
      cells := fun r hr ↦ ⟨(I.image r (List.mem_append_right _ hr)).1, offrun r (List.mem_append_right _ hr)⟩
      cellsNoWrap := I.link.cellsNoWrap
      cellsGot := I.link.cellsGot
      cellsOff := I.link.cellsOff
      cellsApart := I.link.cellsApart } }
  have B := A.widen Execute.ExecOnce.execImage_sameRest hR
  have hheld : ∀ q, HeldMem c.σ Hm q → ¬ InRegions execImage.fixed q := fun q hq hf ↦ by
    rcases hq with hq | ⟨b, hb, -, hq⟩
    · exact hfix q hq hf
    · obtain ⟨r, hr, hx⟩ := hf
      exact ((B.held.held r (List.mem_append_left _ hr)).2 q hx).2.1 b hb hq
  refine ⟨Hm, ?_, .of_callImage B (fun q hf hz ↦ ?_) I.hole ⟨I.link.path, ht.1, ht.2⟩ hx⟩
  · exact {
      pre := ⟨p1, ⟨p13, p2⟩, p3, p4, p5, p6, p7, p8, p9, p10, p11, ⟨p12, hgot⟩, p13⟩
      rate := H.rate
      shared := ⟨readyVocab_today hsh.1 h5, hsh.2⟩
      inputs := ⟨g1, wbl, g2, fun b hb ↦ ⟨(g3 b hb).1, (g3 b hb).2.1, fun i hi ↦ ⟨((g3 b hb).2.2 i hi).1, id⟩⟩⟩
      image := I
      objs := hobjs
      stack := hstk
      got := hgot
      fixed := fun q hq ⟨r, hr, hx⟩ ↦ hheld q hq ⟨r, (Image.sub_add_left proveImage Execute.ExecOnce.execOnly).fixed hr, hx⟩
      prog := h4
      result := h1
      input := fun q hq ↦ by
        obtain ⟨-, -, -, -, -, h, -⟩ := H.entry
        exact (h (reg c.m .r8, 48) (by simp)).2 q hq
      inputGot := h3
      inputOff := h2 }
  · rcases hz with (hz | ⟨o, ho, hz⟩) | hz
    · obtain ⟨r, hr, hx⟩ := hf
      exact ((B.held.held r (List.mem_append_left _ hr)).2 q hx).2.2 (.inr (.inr (.inr hz)))
    · rcases fixed_split hf with ⟨r, hr, hx⟩ | hf
      · exact hobjs o ho q hz ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩
      · exact hRo o ho q hz hf
    · exact hheld q hz hf

/-- **The contracts of the library and of the setups at one stack.** -/
theorem contracts_of (H : c.Premises) (h1 : c.RuntimeOk) (h2 : PosixMemalignSpec c.rt c.Sr) (h3 : Log10Spec c.rt c.Sr) (h4 : CxaThreadAtexitSpec c.rt c.Sr) (h5 : c.DrainStacks) :
    RuntimeContracts c.rt c.lib (c.lib + 8224) c.tb (c.tb + addrOf workerIdDtpoffLabel) c.tlsOff := by
  have hr : c.Sr ≤ c.lib := Nat.le_max_left _ _
  have hi : c.Si ≤ c.lib := Nat.le_max_right _ _
  have C := H.calls
  obtain ⟨_, ho⟩ : ∃ k, Placed Isa.OnceCall.code k := by
    have h := H.callees
    unfold PublicationCalleesPlaced at h
    exact h _ (by simp only [List.mem_cons, true_or, or_true])
  exact ⟨⟨⟨Nat.le_trans H.stack.runtimeBudget hr, h1⟩, rfl, C.memcpy.up hr, C.move.up hr, C.memset.up hr, C.compare.up hr, C.malloc.up hr, C.calloc.up hr, C.realloc.up hr, h2.up hr, C.free.up hr, C.futexWake.up hr, C.tls.up hr, C.tlsPlt, h3.up hr,
    h4.up hr, C.topo.up hi, C.pool.up hi, h5 _ (Nat.le_refl _) (by omega), ProverAsm.Runtime.OnceWalk.onceCall_spec ho⟩, h5, fun _ ↦ ProverAsm.Runtime.OnceWalk.onceCall_spec ho⟩

end

/-! ## The text -/

section
variable [Host]

/-- **The fixed text of the publication**, from the landed proofs and the named premises. The module's text says of what kind each is.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear. The fixed text asks for both in `CpuProvePre`.

**Build nothing on this theorem: use `p08_fixed`.** It only records what the fixed text lacks. A premise of the form `∀ c, c.Premises → …` speaks of each call that the text's premises allow, and can fail for one of them: `h_returnOutside` fails for a call
that returns to `cpu::prove`'s entry (`not_p08_of_return`). -/
theorem frozen_p08_of
    -- The linked file.
    (h_stopLabels : LabelsAlone stopLabels)
    (h_calleesPlaced : ProverAsm.Commit.X64.Absorb.CodePlaced missingBodies)
    (h_dlogTable : (addrOf Hints.tableLabel).toNat % 8 = 0 ∧ 0 < (addrOf Hints.tableLabel).toNat)
    -- The call.
    (h_returnOutside : ∀ c : Call, c.Premises → c.ReturnOutside)
    (h_resultApart : ∀ c : Call, c.Premises → c.ResultApart)
    (h_publicApart : ∀ c : Call, c.Premises → c.PublicApart)
    (h_publicGot : ∀ c : Call, c.Premises → c.PublicGot)
    (h_programOffHeap : ∀ c : Call, c.Premises → c.ProgramOffHeap)
    (h_setupWordsOff : ∀ c : Call, c.Premises → c.SetupWords)
    (h_sharedOffFixed : ∀ c : Call, c.Premises → c.SharedOffFixed)
    (h_executorObjects : ∀ c : Call, c.Premises → c.ExecutorObjects)
    -- The library and the stacks.
    (h_runtimeFits : ∀ c : Call, c.Premises → c.RuntimeOk)
    (h_posixMemalign : ∀ c : Call, c.Premises → PosixMemalignSpec c.rt c.Sr)
    (h_log10 : ∀ c : Call, c.Premises → Log10Spec c.rt c.Sr)
    (h_threadAtexit : ∀ c : Call, c.Premises → CxaThreadAtexitSpec c.rt c.Sr)
    (h_dbgProf : ∀ c : Call, c.Premises → GetenvDbgProfSpec (c.rt.withBudget c.lib) c.lib)
    (h_drainStacks : ∀ c : Call, c.Premises → c.DrainStacks)
    (h_setupRoom : ∀ c : Call, c.Premises → c.SetupRoom)
    -- The run.
    (h_eventsFit : ∀ c : Call, c.Premises → c.EventsFit)
    (h_pages : ∀ c : Call, c.Premises → c.SamePages)
    (h_countsAligned : ∀ c : Call, c.Premises → c.CountsAt8)
    -- First arrivals.
    (h_executorFirst : ∀ c : Call, c.Premises → c.ExecutorFirst)
    (h_memcpyFirst : ∀ c : Call, c.Premises → c.MemcpyFirst)
    (h_layoutFirst : ∀ c : Call, c.Premises → c.LayoutFirst) :
    P08ExecutionPublication := by
  intro kp kx ko ke S Sr Sd Si Sl rt σ tb tlsOff x program bl y es m a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 prog e ks loc exits
  let c : Call := ⟨kp, kx, ko, ke, S, Sr, Sd, Si, Sl, rt, σ, tb, tlsOff, x, program, bl, y, es, m⟩
  have H : c.Premises := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  -- the entry, the library and the executor
  obtain ⟨c1, c2, c3⟩ := placed_bodies a5 h_calleesPlaced
  obtain ⟨Hm, hs, hld⟩ := start_of H (h_resultApart c H) (h_publicApart c H) (h_publicGot c H) (h_programOffHeap c H) (h_setupWordsOff c H) (h_sharedOffFixed c H) (h_executorObjects c H) c3 h_dlogTable
  have hRC := contracts_of H (h_runtimeFits c H) (h_posixMemalign c H) (h_log10 c H) (h_threadAtexit c H) (h_drainStacks c H)
  have hcomp : Wave0.Completed x program y es := a13
  obtain ⟨m1, hser⟩ := hcomp.serial
  have hroom : c.lib + 15624 ≤ S := by
    have h1 := a8.drain
    have h2 := a8.worker
    have h3 : Si + 15624 ≤ S := h_setupRoom c H
    have h4 : drainFrame = 128 := rfl
    show max Sr Si + 15624 ≤ S
    omega
  have hbody := a5
  unfold PublicationCalleesPlaced at hbody
  have hret := h_returnOutside c H
  have hexec : ∀ C : Callees (EntryTypes RunTrace Unit), (∀ p, OnceRuns C (oneRun (Execute.ExecOnce.serialExec (Block := Unit) program y es) ⟨y.2.2.toList⟩) x p) →
      ExecuteWithSharedBy c.Clean ColdStop (publishVocab tb tlsOff σ m m.dmem) (shimRepr.only (· = program)) C (ProverAsm.Contract.Prove.pagedReprOf Unit PagesExact) (rt.withBudget c.lib) (S - 1024) x (fun q ↦ callMine S m q ∨ HeldMem σ Hm q) σ m := fun C hC ↦ by
    refine h_executorFirst c H C _ fun σ' H' program' bl' m' hm' ↦ ?_
    obtain ⟨_, hkm⟩ : ∃ k, Placed Execute.ExecuteMemMem.code k := hbody _ (by simp only [List.mem_cons, true_or, or_true])
    obtain ⟨_, hps⟩ : ∃ k, Placed Execute.SegmentsRun.code k := hbody _ (by simp only [List.mem_cons, true_or, or_true])
    have h := Execute.ExecOnce.executor_any_pages (Block := Unit) (N := PagesExact) (Sc := c.lib + 6128) (S := c.lib + 5896) (T := S - 1024) (h_pages c H) (h_eventsFit c H) a2 a3 hps hkm
      (hbody _ (by simp only [List.mem_cons, true_or, or_true])) (hbody _ (by simp only [List.mem_cons, true_or, or_true])) c1 c2 c3 hs hld a11 a10 hRC.withBudget (ProverX64V3Clmul.DispKit.LibDf.of_contracts a7.df hRC.withBudget) (h_dbgProf c H)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by
        have h1 : Execute.ExecOnce.segRunFrame = 5136 := rfl
        have h2 : Execute.ExecOnce.frameSize = 2896 := rfl
        omega) ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩ (fun _ ↦ (ProverX64V3Clmul.DispKit.SetupsEnd.wide (s0 := ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩))) hser hC σ' H' program' bl' m' hm'
    exact Eventually.monoR (DispKit.eventually_tied h) fun _ ↦ Or.imp_right fun h ↦ h.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.setupStop
  have hcopy : Shim.CpuProve.MemcpyBy c.rt c.Clean (S - 1024) := h_memcpyFirst c H (a7.memcpy.up (show Sr ≤ S - 1024 by
    have h1 : Sr ≤ c.lib := Nat.le_max_left _ _
    omega))
  -- the sizes of the run and of the program
  obtain ⟨hml, hrl⟩ := ProverAsm.Contract.Prove.run_sizes a10 a11 hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  obtain ⟨p1, p2, p3⟩ := ProverAsm.Contract.Prove.prog_size a10 a11
  have hlen : program.decoded.prog.length = 2 ^ program.decoded.prog.length.log2 := by rw [p2, Nat.log2_two_pow]
  have hlog : program.decoded.prog.length.log2 ≤ 31 := by
    have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  have hpow : y.1.used.nextPowerOfTwo = 2 ^ y.1.used.nextPowerOfTwo.log2 := by
    obtain ⟨k, hk⟩ := ProverAsm.Model.Bus.Leaves.nextPowerOfTwo_pow y.1.used
    rw [hk, Nat.log2_two_pow]
  have hrate : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4 := by
    rw [show (reg m .r9).toNat = x.rho from hs.pre.2.2.2.2.2.2.2.2.2.1]
    exact a9
  have hal := h_countsAligned c H
  have hlink : ImageLinkPairwise proveImage tb := by
    obtain ⟨hI, -⟩ := a6
    exact hI.link
  -- the run from the call to 23 and to `prove_execution`'s entry
  have run := publish_to_execution (tc := c.Clean) (tr := CleanStep [retOf m, Host.addrOf (kp + 23)]) (tr' := CleanStep [Host.addrOf (ke + 69), retOf m, Host.addrOf (kp + 67)]) (N := PagesExact) (Sc := S - 1024) (fun h ↦ Nat.le_of_eq (Eq.symm h)) a1 hs hexec
    ((entry_body a1 hrate).imp fun _ _ h ↦ own23 h_stopLabels a1 hret h)
    (fun _ _ _ _ _ _ h ↦ h.of_imp fun _ _ ↦ CleanStep.sub exits_first)
    ((afterExec_body a1).imp fun _ _ h ↦ own69 h_stopLabels a1 a4 hret h) ((afterCopy_body a1).imp fun _ _ h ↦ own69 h_stopLabels a1 a4 hret h) ((okRun_body a1).imp fun _ _ h ↦ own69 h_stopLabels a1 a4 hret h)
    (fun _ _ _ _ _ _ h ↦ h.of_imp fun _ _ ↦ CleanStep.sub exits_second) hlog hml (hrl _ rfl) hcopy (show S - 1024 + 1024 ≤ S by omega)
  rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from a1.label (j := 0) rfl] at run
  have hSl := a8.layout
  have hP : hF.P = 2936 := rfl
  refine before_iff.2 (Eventually.monoR (runTo_along run) fun out ⟨hout, hto⟩ ↦ hout.imp_right ?_)
  rintro ⟨P, ebl, kbl, σO, HO, hNP, h23, hev⟩
  obtain rfl : P = (Wave0.publishedRun program y es).mem.pages := hNP
  obtain ⟨w1, w2, w3, w4, σ1, w5, w6, w7, w8, w9, w10⟩ := Wave0.publishedWords_of a10 a11 hs.pre h23
  refine ⟨w1, w2, w3, w4, σ1, ebl, kbl, w5, w6, w7, packet_of w8 (hal out _ ebl hto (.inl ⟨w1, rfl⟩) w8.1), w9, w10, fun hu ↦ ?_⟩
  -- from there to 69
  refine before_iff.2 (Eventually.bindR (runTo_along hev) fun st' ⟨⟨mx, σL, HL, hst, ha, E0⟩, hto'⟩ ↦ ?_)
  subst hst
  have E := E0.mono (S' := Sl + hF.P + 8) (by omega)
  obtain ⟨_, _, hh, hur, -⟩ := headPre_of (headRepr_run Unit) E.pre
  rw [show Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel = Host.addrOf ke from a4.label (j := 0) rfl] at hto' ⊢
  refine Eventually.monoR (runTo_along ((head_body a4 hh (hur.trans (congrArg List.length hu))).of_imp fun _ _ h ↦ own69 h_stopLabels a1 a4 hret h)) fun layout ⟨⟨hpc, hA⟩, hto69⟩ ↦ ?_
  obtain ⟨d, pc⟩ := layout
  obtain rfl : pc = _ := hpc
  have L := E.layoutCall ha hA h23.nodup
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := Wave0.layoutWords_of (layout := ⟨d, Host.addrOf (ke + 69)⟩) a10 a11 hs.pre rfl L
  have hto2 := runTo_trans hto (runTo_trans hto' hto69)
  refine ⟨v1, v2, v3, v4, v5, v6, v7, σL, packet_of v8 (hal _ _ ebl hto2 (.inr (.inl ⟨rfl, rfl⟩)) v8.1), v9, v10, fun hlo _ ↦ ?_⟩
  -- from there to 118 or 112
  have hpw : PowLens d := ⟨by rw [L.progLen]; exact hlen, by rw [L.memLen]; exact hpow⟩
  have h118 := execution_to_build (tr := CleanStep [Host.addrOf (ke + 118), Host.addrOf (ke + 112), retOf m, Host.addrOf (kp + 67)]) a4 (fun _ _ h ↦ own118 h_stopLabels a1 a4 hret h) E ha hA h23.nodup hu hpw (h_layoutFirst c H hlo σL d)
  refine before_iff.2 (Eventually.monoR (runTo_along h118) fun next ⟨hn, hto118⟩ ↦ hn.imp_left ?_)
  rintro ⟨hpc, σB, a, B, hin⟩
  obtain ⟨bs, hfrag, -⟩ := id B.layout
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, _⟩ := Wave0.buildWords_of (layout := ⟨d, Host.addrOf (ke + 69)⟩) a10 a11 hs.pre hcomp (Nat.le_refl _) hu hpc L B
  refine ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, σB, hfrag, B.frame, B.run, Wave0.powers_preserved B.state.1, buildInputs_of (rt := rt) a10 a11 hcomp (Nat.le_refl _) hu L B hin hlink ?_⟩
  exact hal _ _ ebl (runTo_trans hto2 hto118) (.inr (.inr ⟨hpc, rfl⟩)) B.exec

/-- **Without `h_returnOutside` the text fails**: a call that meets the text's premises and returns to `cpu::prove`'s entry is at an exit before its first step. -/
theorem not_p08_of_return (hs : LabelsAlone stopLabels) (hs' : LabelsAlone ProverX64V3Clmul.Execute.ExecOnce.poolEndLabels) {c : Call} (hs'' : ProverX64V3Clmul.Execute.ExecOnce.TopoEndsOff c.kp c.ke) (H : c.Premises) (hr : retOf c.m = Host.addrOf c.kp) : ¬ P08ExecutionPublication := fun h ↦ by
  have h0 := h c.kp c.kx c.ko c.ke c.S c.Sr c.Sd c.Si c.Sl c.rt c.σ c.tb c.tlsOff c.x c.program c.bl c.y c.es c.m H.prove H.executeWith H.executeOnce H.execution H.callees H.entry H.calls H.stack H.rate H.valid H.made H.pre H.completed
  obtain ⟨e1, e2⟩ := entry_clear hs H.prove
  have off := ProverX64V3Clmul.Execute.ExecOnce.entry_off_topoEnds H.prove hs''
  cases h0 with
  | done _ h =>
    rcases h with (⟨l, hl, e⟩ | ⟨⟨l, hl, e⟩ | ⟨l, hl, e, -⟩ | ⟨e, -, -, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, -, h⟩) | ⟨e, -⟩
    · exact e1 l (List.mem_append_right _ hl) e
    · exact e1 l (List.mem_append_left _ hl) e
    · exact off ⟨_, List.mem_append_right _ hl, e⟩
    · exact off ⟨_, by simp [ProverX64V3Clmul.Execute.ExecOnce.topoEndLabels], e⟩
    · exact off ⟨_, by simp [ProverX64V3Clmul.Execute.ExecOnce.topoEndLabels], e⟩
    · exact ProverX64V3Clmul.Execute.ExecOnce.poolInitEnd_off_entry H.prove hs hs' rfl h
    · exact e2 e
  | step _ _ h _ => exact h.1 (by rw [← hr]; exact List.mem_cons_self)

end

end Frozen.P08

#guard_axioms Frozen.P08.frozen_p08_of
#guard_axioms Frozen.P08.not_p08_of_return
