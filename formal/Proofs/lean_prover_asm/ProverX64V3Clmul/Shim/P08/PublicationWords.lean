module

public import ProverX64V3Clmul.Shim.P08.PublicationOn
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverAsm.Contract.Prove.PublishBuild
public import ProverAsm.Contract.Prove.ReplayRowsOf
import ProverAsm.Contract.Prove.PublishFacts
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Model.End.ReprLaws
import ProverAsm.Heavy

/-!
# P.08: the words of the publication from the records of the run (x86-64)

- `packet_of`, `build_inputs`, `completed_of`: the parts;
- **`publishedWords_of`** (23, from `AtPublished`), **`layoutWords_of`** (69, from `AtLayoutCall`), **`buildWords_of`** (118, from `AtBuildStart`), for the serial run `y`, `es` in `P` pages;
- each with `_on` for the program in the layout of `[CallShape]` (`callRepr`); `buildWords_of_on` concludes `BuildWordsOn` (`PublicationOn.lean`). The forms without
  `_on` are the C entry's (`shimRepr`).
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout (proveLayoutOfLoc proveBuildLoc execAt)
open ProverX64V3Clmul.Execute.ExecOnce (serialExec)

public section

/-- The serial run of `Completed`. -/
theorem Completed.serial {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (h : Completed x program y es) :
    ∃ m, SerialRun x program m y es := by
  obtain ⟨h1, -, m, h2, h3, h4⟩ := h
  exact ⟨m, h1, h2, h3, h4⟩

/-- **The span of the published run.** `a` holds the three sizes that `build` reads. It needs no replay. -/
theorem published_span {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (hv : ValidInput x)
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs}
    (h1 : a.memUsed = (publishedRun program y es).memUsed) (h2 : a.counts = (publishedRun program y es).trace.counts)
    (h3 : a.prog = (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray) : a.run.span < 2 ^ 60 := by
  obtain ⟨m, hr⟩ := h.serial
  have := span_small hv hsp hr h1 h2 (by simp [h3])
  omega

/-- **`ReplayRows`** of arguments that hold the published run, at a layout entry whose memory holds the run and the program. -/
theorem replayRows_of_completed [Kraken.Labels] {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit}
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a)
    (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a.prog) : ReplayRows x layout a := by
  intro hv specRun hex replay hparts
  obtain ⟨m, hr⟩ := h.serial
  have hrows := rows_of_serial hv hsp hr hp hex replay hparts
  exact ⟨hrows, layoutWords_of_args hrows he hpr⟩

/-- `ProgramPowersPreserved` from the shared memory's state. -/
theorem powers_preserved [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms : MachineData} {w d : DataMem} {H : BitVec 64 → Prop}
    (h : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ' d H) : ProgramPowersPreserved σ σ' w d :=
  fun hb ↦ ProverAsm.Contract.Prove.EntryImage.powers_kept h hb.2

/-- `ReplayRows` where the layout entry's memory holds the run at other addresses: `a'` has the layout entry's pointers, `a` the build's. -/
theorem replayRows_of_published [Kraken.Labels] {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (hsp : Shim.StartProgram x program)
    (h : Completed x program y es) {a a' : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) (hp' : Publishes program y es P a') {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a') (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a'.prog) :
    ReplayRows x layout a := fun hv specRun hex replay hparts ↦ by
  obtain ⟨_, hr⟩ := h.serial
  exact ⟨rows_of_serial hv hsp hr hp hex replay hparts, (replayRows_of_completed hsp h hp' he hpr hv specRun hex replay hparts).2⟩

/-- `ExecutionPacket` from its parts. -/
theorem packet_of [Host] {rt : Runtime} {σ : RtState} {d : DataMem} {ea va : BitVec 64} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)}
    {ks : ProverAsm.Model.Orch.Blocks} {ebl kbl : List HeapBlock} (h1 : (runRepr Unit).execAt d ea e ebl) (h2 : (runRepr Unit).vecAt d va ks kbl) (h3 : NoWrap ea 296 ∧ NoWrap va 24)
    (h4 : RtAt rt σ d) (h5 : ∀ b ∈ ebl ++ kbl, b ∈ σ.live) (h6 : (ebl ++ kbl).Nodup) : ExecutionPacket rt σ ea va e ks ebl kbl d :=
  ⟨h1, h2, h3.1, h3.2, h4, blocks_packet h4 h5 h6⟩

/-- **`BuildExecutionInputsOn` from `AtBuildStart`** for the published run, with `P` pages, for the program in the layout `callRepr`. The replay side is `rows_of_serial`'s. -/
theorem build_inputs_on [CallShape] [Host] {rt : Runtime} {tb : BitVec 64} {tlsOff Sl P : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
    {y : WalkState GPow} {es : List Emit} {σ σL σB : RtState} {m d n : MachineData} {H HL : BitVec 64 → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}
    (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es) (hP : y.1.pages ≤ P) (hu : (publishedRun program y es).unconstrainedReads = [])
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed Sl program bl (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL d)
    (B : AtBuildStart rt tb tlsOff Sl program bl (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL d σB H a n) :
    BuildExecutionInputsOn rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl (program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables)
      (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl (proveLayoutOfLoc.layoutRs d) d n := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  obtain ⟨g, buf, cap, inputs, rfl⟩ := B.args
  have rf := ready_facts B.state.1.1
  have hpb : ∀ g buf cap inputs, Publishes program y es P (argsOf (withPages (publishedRun program y es) P) g program ⟨y.2.2.toList⟩ buf cap (proveLayoutOfLoc.layoutRs d) inputs) :=
    fun _ _ _ _ ↦ {
      pages := hP
      mem := rfl
      memUsed := rfl
      trace := rfl
      bytecodeCount := rfl
      counts := rfl
      prog := rfl
      blocks := by simp [argsOf] }
  have hspan := published_span hv hsp hcomp (a := argsOf (withPages (publishedRun program y es) P) g program ⟨y.2.2.toList⟩ buf cap (proveLayoutOfLoc.layoutRs d) inputs) rfl rfl rfl
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (L.pre.2.2.2.1.2.2.1.2.2 b (L.live b (List.mem_append_left _ hb))).2.1
  obtain ⟨g', hR', -⟩ := L.exec
  refine ⟨packet_of B.exec B.lanes B.wrap ⟨B.run.2.1, B.run.2.2.1, B.run.2.2.2.2.1⟩ (fun b hb ↦ B.live b (List.mem_append_right _ hb)) B.nodup,
    _, B.at_ n.dmem fun _ _ ↦ rfl, rfl, B.at_, B.layoutOff, B.inputs, ⟨B.image, rf.2.2.1, B.stackImage, B.stackLive, rf.2.1, rf.1, ?_, ?_, B.progOwned, B.owned, B.heldOff,
      B.frameOff, B.regions, B.seedWrap, B.seedImage, B.seedOff, B.pool⟩,
    replayRows_of_published hsp hcomp (hpb _ _ _ _) (hpb g' 0 0 fun _ ↦ False) (hR'.execAt L.wrap.1 hu) (progAt_of_programAt L.prog hnw).1, by simp [argsOf], rfl, rfl, rfl, rfl, rfl,
    rfl, by simp [argsOf], by simp [argsOf, publishedRun, withPages], by simp [argsOf, ProverAsm.Contract.Layout.BuildArgs.run, ProverAsm.Model.Witness.Columns.Run.span], hspan,
    fun i _ ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨T, hT⟩ := B.state.2
    exact ⟨T, rf.2.2.2 T hT, hT⟩
  · rw [B.progPtr]
    exact B.prog
  · have h1 := image_count_le hser P i
    show ((imageOf (pagedMem y P)).cell i).count < max (max _ _) (1 + max _ y.1.counts)
    omega
  · show (bcCounts program y)[i] < 1 + max ((bcCounts program y).foldl max 0) y.1.counts
    have := le_foldl_max (bcCounts program y) hi
    omega

/-- **`BuildExecutionInputs` from `AtBuildStart`**: `build_inputs_on` for the C entry's program. -/
theorem build_inputs [Host] {rt : Runtime} {tb : BitVec 64} {tlsOff Sl P : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
    {y : WalkState GPow} {es : List Emit} {σ σL σB : RtState} {m d n : MachineData} {H HL : BitVec 64 → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}
    (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es) (hP : y.1.pages ≤ P) (hu : (publishedRun program y es).unconstrainedReads = [])
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed Sl program bl (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL d)
    (B : AtBuildStart rt tb tlsOff Sl program bl (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL d σB H a n) :
    BuildExecutionInputs rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl (program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables)
      (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl (proveLayoutOfLoc.layoutRs d) d n :=
  build_inputs_on hv hsp hcomp hP hu L B

/-- `Completed` from the serial run. -/
theorem completed_of [Host] {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hv : ValidInput x)
    (hsp : Shim.StartProgram x program) (h : SerialRun x program m1 y es) : Completed x program y es := by
  obtain ⟨-, -, hwit, -⟩ := hsp.context hv
  refine ⟨h.frame, ProverAsm.Model.Execute.givenTwice_eq_false ?_, m1, h.start, h.walk, h.rows⟩
  rw [hwit]
  exact hv.2.2.2.2

section
variable [CallShape] [Host] {rt : Runtime} {tb : BitVec 64} {tlsOff S P kp ke : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {σ σO σL σB : RtState}
  {m : MachineData} {HO HL : BitVec 64 → Prop} {out layout next : MachineState}

/-- The transcript's start in a memory with the caller's bytes, for the program in the layout `callRepr`. -/
theorem seedBytes_of_on (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hpre : Shim.CpuProvePreGot callRepr rt S σ x program bl x.rho m) {d : DataMem}
    (h : ∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → d.get? q = m.dmem.get? q) : TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) d := by
  obtain ⟨-, -, hprog, -, -, -, -, -, hpub, -, hobj, -⟩ := id hpre
  exact seed_bytes_on hv hsp hprog (hobj (reg m .r8, 48) (by simp)).1 hpub h

/-- **The words at 23**, for the program in the layout `callRepr`. -/
theorem publishedWords_of_on (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hpre : Shim.CpuProvePreGot callRepr rt S σ x program bl x.rho m)
    (B : AtPublished kp rt (publishVocab tb tlsOff σ m m.dmem) bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO out) :
    PublishedWords kp rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl out := by
  refine ⟨B.pc, B.rsp, B.df, B.r12, σO, ?_, B.bl, seedBytes_of_on hv hsp hpre B.same, packet_of B.exec B.lanes B.wrap B.run B.live B.nodup, powers_preserved B.state, ?_⟩
  · have := B.tag
    rwa [show ProverAsm.Model.End.fieldOf out.data.dmem (rspOf out.data + BitVec.ofNat 64 376) 0 = ProverAsm.Runtime.wordOf out.data.dmem (off (rspOf out.data) 376) 8 from by
      show ProverAsm.Runtime.wordOf _ (rspOf out.data + BitVec.ofNat 64 376 + BitVec.ofNat 64 (8 * 0)) 8 = _
      rw [Nat.mul_zero, BitVec.add_zero]] at this
  · obtain ⟨T, hT⟩ := B.topo
    exact ⟨T, (ready_facts B.state.1).2.2.2 T hT, hT⟩

/-- **The words at 69**, for the program in the layout `callRepr`. -/
theorem layoutWords_of_on (hv : ValidInput x) (hsp : Shim.StartProgram x program) {Sc : Nat} (hpre : Shim.CpuProvePreGot callRepr rt Sc σ x program bl x.rho m) (hpc : layout.pc = Host.addrOf (ke + 69))
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL layout.data) :
    LayoutWords ke S rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout :=
  ⟨hpc, L.rsi, L.r8, by rw [L.rsi, L.r8]; exact seedBytes_of_on hv hsp hpre L.same, by rw [L.progLen]; simp, L.memLen, L.rows,
    packet_of L.exec L.lanes L.wrap ⟨L.pre.2.2.2.1.2.1, L.pre.2.2.2.1.2.2.1, L.pre.2.2.2.1.2.2.2.2.1⟩ (fun b hb ↦ L.live b (List.mem_append_right _ hb)) L.nodup,
    powers_preserved L.state.1, L.pre⟩

/-- **The words at 118**, for the program in the layout `callRepr`. -/
theorem buildWords_of_on (hv : ValidInput x) (hsp : Shim.StartProgram x program) {Sc : Nat} (hpre : Shim.CpuProvePreGot callRepr rt Sc σ x program bl x.rho m) (hcomp : Completed x program y es) (hP : y.1.pages ≤ P)
    (hu : (publishedRun program y es).unconstrainedReads = []) (hpc : next.pc = Host.addrOf (ke + 118)) {a : ProverAsm.Contract.Layout.BuildArgs}
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL layout.data)
    (B : AtBuildStart rt tb tlsOff S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL layout.data σB HL a next.data) :
    BuildWordsOn ke S rt σ tb tlsOff x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout next := by
  obtain ⟨bs, hfrag, -⟩ := id B.layout
  exact ⟨hpc, B.rsp, ⟨σB, B.layout⟩, B.liveIn, B.progPtr, ⟨B.slot, by rw [B.progPtr]; exact seedBytes_of_on hv hsp hpre B.same⟩, B.rate, B.df, B.align, σB, hfrag, B.frame, B.run, powers_preserved B.state.1,
    build_inputs_on hv hsp hcomp hP hu L B⟩

end

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {tlsOff S P kp ke : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {σ σO σL σB : RtState}
  {m : MachineData} {HO HL : BitVec 64 → Prop} {out layout next : MachineState}

/-- The transcript's start in a memory with the caller's bytes: `seedBytes_of_on` for the C entry's program. -/
theorem seedBytes_of (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hpre : Shim.CpuProvePreGot shimRepr rt S σ x program bl x.rho m) {d : DataMem}
    (h : ∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → d.get? q = m.dmem.get? q) : TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) d :=
  seedBytes_of_on hv hsp hpre h

/-- **The words at 23**: `publishedWords_of_on` for the C entry's program. -/
theorem publishedWords_of (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hpre : Shim.CpuProvePreGot shimRepr rt S σ x program bl x.rho m)
    (B : AtPublished kp rt (publishVocab tb tlsOff σ m m.dmem) bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO out) :
    PublishedWords kp rt σ x bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl out :=
  publishedWords_of_on hv hsp hpre B

/-- **The words at 69**: `layoutWords_of_on` for the C entry's program. -/
theorem layoutWords_of (hv : ValidInput x) (hsp : Shim.StartProgram x program) {Sc : Nat} (hpre : Shim.CpuProvePreGot shimRepr rt Sc σ x program bl x.rho m) (hpc : layout.pc = Host.addrOf (ke + 69))
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL layout.data) :
    LayoutWords ke S rt σ x program m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout :=
  layoutWords_of_on hv hsp hpre hpc L

/-- **The words at 118**: `buildWords_of_on` for the C entry's program; its words are the frozen `BuildWords` (`buildWordsOn_shim`). -/
theorem buildWords_of (hv : ValidInput x) (hsp : Shim.StartProgram x program) {Sc : Nat} (hpre : Shim.CpuProvePreGot shimRepr rt Sc σ x program bl x.rho m) (hcomp : Completed x program y es) (hP : y.1.pages ≤ P)
    (hu : (publishedRun program y es).unconstrainedReads = []) (hpc : next.pc = Host.addrOf (ke + 118)) {a : ProverAsm.Contract.Layout.BuildArgs}
    (L : AtLayoutCall rt (publishVocab tb tlsOff σ m m.dmem).topoed S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL layout.data)
    (B : AtBuildStart rt tb tlsOff S program bl (withPages (serialExec (Block := Unit) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL layout.data σB HL a next.data) :
    BuildWords ke S rt σ tb tlsOff x program bl m (withPages (publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl σL layout next :=
  buildWords_of_on hv hsp hpre hcomp hP hu hpc L B

end

end

end ProverX64V3Clmul.Wave0

#guard_axioms ProverX64V3Clmul.Wave0.build_inputs_on
#guard_axioms ProverX64V3Clmul.Wave0.publishedWords_of_on
#guard_axioms ProverX64V3Clmul.Wave0.layoutWords_of_on
#guard_axioms ProverX64V3Clmul.Wave0.buildWords_of_on
#guard_axioms ProverX64V3Clmul.Wave0.publishedWords_of
#guard_axioms ProverX64V3Clmul.Wave0.layoutWords_of
#guard_axioms ProverX64V3Clmul.Wave0.buildWords_of
