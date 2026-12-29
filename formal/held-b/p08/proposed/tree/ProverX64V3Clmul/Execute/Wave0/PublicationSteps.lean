import ProverX64V3Clmul.Execute.Wave0.Return
import ProverAsm.Contract.Prove.PublishFacts
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Model.End.ReprLaws
import ProverX64V3Clmul.Execute.ExtraPlaced
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Runtime.X64.BcmpDf
import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
import ProverX64V3Clmul.Execute.ExecOnce.ImageOnce
import ProverAsm.Contract.Prove.ReplayRowsOf
import ProverAsm.Heavy

/-!
# P.08: from `execute_once`'s contract to the published run and the build entry (x86-64)

`publication_of_once` has the run in the form `Eventually (step1 …)`, for any stop set. The other theorems take the frozen premises to those of `once_closed_in`.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (PoolReady ScratchPre Regions RegionsApart)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Pool.FinishCall
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage (proveImage)

private abbrev Program := ProverAsm.Model.Shim.Program
private abbrev PublishedRun := ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)

/-- `Completed` as the draft modules name it. -/
theorem Completed.serial {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (h : Completed x program y es) :
    ∃ m, SerialRun x program m y es := by
  obtain ⟨h1, -, m, h2, h3, h4⟩ := h
  exact ⟨m, h1, h2, h3, h4⟩

/-- **P.08b/P.09: the span of the published run.** `a` holds the three sizes that `build` reads. It needs no replay. -/
theorem published_span {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} (hv : ValidInput x)
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs}
    (h1 : a.memUsed = (publishedRun program y es).memUsed) (h2 : a.counts = (publishedRun program y es).trace.counts)
    (h3 : a.prog = (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray) : a.run.span < 2 ^ 60 := by
  obtain ⟨m, hr⟩ := h.serial
  have := span_small hv hsp hr h1 h2 (by simp [h3])
  omega

/-- **P.08b: `ReplayRows`** of arguments that hold the published run, at a layout entry whose memory holds the run and the program. -/
theorem replayRows_of_completed [Kraken.Labels] {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit}
    (hsp : Shim.StartProgram x program) (h : Completed x program y es) {a : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a)
    (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a.prog) : ReplayRows x layout a := by
  intro hv specRun hex replay hparts
  obtain ⟨m, hr⟩ := h.serial
  have hrows := rows_of_serial hv hsp hr hp hex replay hparts
  exact ⟨hrows, layoutWords_of_args hrows he hpr⟩

open ProverAsm.Model.End (fieldOf)
open ProverAsm.Contract.Prove.EntryImage (ExecEntry PublishStart AtPublished publishVocab oneRun callMine SharedAt InputsOff readyVocab ExecuteOnceSharedIn)

/-- The published run with `P` pages of memory. The code reserves the page of each cell that a dispatch reaches, so `P` can be more than the serial run's. -/
abbrev publishedPages (program : Program) (y : WalkState GPow) (es : List Emit) (P : Nat) : PublishedRun := withPages (publishedRun program y es) P

/-- `ProgramPowersPreserved` from the shared memory's state. -/
theorem powers_preserved [Kraken.Labels] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms : MachineData} {w d : DataMem} {H : BitVec 64 → Prop}
    (h : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ' d H) : ProgramPowersPreserved σ σ' w d :=
  fun hb ↦ ProverAsm.Contract.Prove.EntryImage.powers_kept h hb.2

/-- `ReplayRows` where the layout entry's memory holds the run at other addresses: `a'` has the layout entry's pointers, `a` the build's. -/
theorem replayRows_of_published [Kraken.Labels] {x : Input} {program : Program} {y : WalkState GPow} {es : List Emit} (hsp : Shim.StartProgram x program)
    (h : Completed x program y es) {a a' : ProverAsm.Contract.Layout.BuildArgs} {P : Nat} (hp : Publishes program y es P a) (hp' : Publishes program y es P a') {layout : MachineData}
    (he : ProverAsm.Contract.Layout.ExecAt layout.dmem (ProverAsm.Contract.Layout.execAt layout) a') (hpr : ProverAsm.Contract.Layout.ProgAt layout.dmem (reg layout .rsi) a'.prog) :
    ReplayRows x layout a := fun hv specRun hex replay hparts ↦ by
  obtain ⟨_, hr⟩ := h.serial
  exact ⟨rows_of_serial hv hsp hr hp hex replay hparts, (replayRows_of_completed hsp h hp' he hpr hv specRun hex replay hparts).2⟩

/-- **P.08b from the start of `cpu::prove`'s call and `execute_once`'s contract in it** (`once`): the run reaches directive 23 with the published run at some `P` pages, or a stop.
From that state, without unwritten reads, it reaches directive 69 of the same call, and from there the admitted build entry, the range refusal or a stop. Each cut is a state that
the run passes, not the first one with its pc (T10). -/
theorem publication_of_once [Host] {kp kx ke S So Sr Sl : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program}
    {bl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {m : MachineData} {H : BitVec 64 → Prop}
    (hkp : Placed Prove.CpuProve.code kp) (hkx : Placed Execute.ExecuteExecuteWith.code kx) (hke : Placed Prove.CpuProveExecution.code ke)
    (hs : PublishStart rt tb tlsOff S x program bl x.rho σ H m) (hdf : DfKept) (hmc : MemcpySpec Sr)
    (hSr : Sr + 1024 ≤ S) (hSo : So + 1024 + 672 ≤ S) (hSl : Sl + 3968 ≤ S) (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Completed x program y es)
    {Stp : MachineState → Prop} (once : ExecuteOnceSharedIn Stp (publishVocab tb tlsOff σ m m.dmem) (shimRepr.only (· = program))
      (oneRun (publishedRun program y es) ⟨y.2.2.toList⟩) (pagedRepr Unit) rt So x (fun p ↦ callMine S m p ∨ HeldMem σ H p) σ m) :
    let prog := program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables
    let ks : ProverAsm.Model.Orch.Blocks := ⟨y.2.2.toList⟩
    let loc := ProverAsm.Contract.Layout.proveLayoutOfLoc
    Eventually (step1 Host.exe) (fun out ↦
      Stp out ∨
      (out.pc = Host.addrOf (kp + 23) ∧
      rspOf out.data = rspOf m - 1016#64 ∧ out.data.df = false ∧
      reg out.data .r12 = reg m .rsi ∧
      let ea := off (rspOf out.data) 376
      ∃ P ≥ y.1.pages, let e := publishedPages program y es P
      ∃ σO ebl kbl,
      ProverAsm.Runtime.wordOf out.data.dmem ea 8 ≠ 2 ^ 64 - 1 ∧
      (∀ b ∈ bl, b ∈ σO.live) ∧
      TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) out.data.dmem ∧
      ExecutionPacket rt σO ea (rspOf out.data) e ks ebl kbl out.data.dmem ∧
      ProgramPowersPreserved σ σO m.dmem out.data.dmem ∧
      (∃ T < 2 ^ 64, TopologyAt T out.data.dmem) ∧
      (e.unconstrainedReads = [] →
        Eventually (step1 Host.exe) (fun layout ↦
          layout.pc = Host.addrOf (ke + 69) ∧ reg layout.data .rsi = reg m .rsi ∧
          reg layout.data .r8 = reg m .r8 ∧
          TranscriptSeedBytesAt x (reg layout.data .rsi) (reg layout.data .r8) layout.data.dmem ∧
          loc.progLen layout.data = prog.size ∧ loc.memLen layout.data = e.mem.len ∧
          (∀ i : Fin 6, (loc.rows layout.data)[i] = (Shim.ProveExec.rowCounts e.trace).getD i.val 0) ∧
          ∃ σL,
            ExecutionPacket rt σL (ProverAsm.Contract.Layout.execAt layout.data) (reg layout.data .rcx)
              e ks ebl kbl layout.data.dmem ∧
            ProgramPowersPreserved σ σL m.dmem layout.data.dmem ∧
            ProverAsm.Contract.Layout.LayoutOfFragPre rt (Sl + 8) σL loc layout.data ∧
            (ProverAsm.Contract.Bus.Callees.LayoutOfSpec rt Sl →
              ProverAsm.Contract.Layout.LayoutOfFragSpec rt (Sl + 8) Sl
                (Host.addrOf (ke + 69)) (Host.addrOf (ke + 118)) (Host.addrOf (ke + 112)) loc →
              Eventually (step1 Host.exe) (fun next ↦
                (next.pc = Host.addrOf (ke + 118) ∧ rspOf next.data = rspOf layout.data ∧
                  ProverAsm.Contract.Layout.LayoutOfFragOk rt (Sl + 8) σL loc layout.data next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.liveIn next.data ∧
                  ProverAsm.Contract.Layout.proveBuildLoc.program next.data = reg m .rsi ∧
                  BuildTranscriptSeedAt x (reg m .r8) next.data ∧
                  (reg next.data .r13).toNat = x.rho ∧ next.data.df = false ∧
                  (rspOf next.data).toNat % 16 = 0 ∧
                  ∃ σB, ProverAsm.Contract.Layout.FragRt rt (Sl + 8) σL σB (InRegions (loc.frame layout.data))
                      layout.data next.data ∧
                    ProverAsm.Contract.Layout.OwnFrame σB 2888 next.data ∧
                    RtPre rt (Sl + 8) σB next.data ∧
                    ProgramPowersPreserved σ σB m.dmem next.data.dmem ∧
                    BuildExecutionInputs rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl
                      prog e ks ebl kbl (loc.layoutRs layout.data)
                      layout.data next.data) ∨
                (next.pc = Host.addrOf (ke + 112) ∧
                  ProverAsm.Contract.Layout.LayoutOfFragErr rt (Sl + 8) σL loc layout.data next.data) ∨
                AtStop next) layout)) out))) ⟨m, Host.addrOf kp⟩ := by
  intro prog ks loc
  have hpre := hs.pre
  obtain ⟨m1, hser⟩ := hcomp.serial
  obtain ⟨hpub, hmap⟩ : (∀ j < 6, fieldOf m.dmem (reg m .r8) j = (ProverAsm.Statement.publicInputWords x.input).getD j 0) ∧ Mapped m.dmem (reg m .r8) 48 :=
    ⟨hpre.2.2.2.2.2.2.2.2.1, (hpre.2.2.2.2.2.2.2.2.2.2.1 (reg m .r8, 48) (by simp)).1⟩
  obtain ⟨hml, hrl⟩ := run_sizes hv hsp hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  have hrows : ∀ n ∈ Shim.ProveExec.rowCounts (publishedRun program y es).trace, n ≤ 2 ^ 30 := hrl _ rfl
  have hlen : program.decoded.prog.length.log2 ≤ 31 := by
    have h1 := hsp.len.2.1
    by_cases h0 : program.decoded.prog.length = 0
    · rw [h0]
      decide
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  have hsd : ∀ {d : DataMem}, (∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → d.get? q = m.dmem.get? q) → TranscriptSeedBytesAt x (reg m .rsi) (reg m .r8) d :=
    fun h ↦ ProverAsm.Contract.Prove.EntryImage.seed_bytes hv hsp hpre.2.2.1 hmap hpub h
  have hP : Shim.ProveExec.hF.P = 2936 := rfl
  have hrun := ProverAsm.Contract.Prove.EntryImage.publish_run (Sc := S - 1024) (So := So) hkp hkx hke hs once hlen hml hrows hdf (hmc.up (by omega)) (by omega) (by omega) (by omega)
  rw [show Kraken.label! Shim.cpuProveLabel = Host.addrOf kp from hkp.label (j := 0) rfl] at hrun
  refine hrun.mono fun out h ↦ h.imp_right fun ⟨P, ebl, kbl, σO, HO, hpg, A, h69⟩ ↦ ?_
  have packet : ∀ {σ' : RtState} {d : DataMem} {ea va : BitVec 64}, (runRepr Unit).execAt d ea (publishedPages program y es P) ebl → (runRepr Unit).vecAt d va ks kbl →
      NoWrap ea 296 → NoWrap va 24 → RtAt rt σ' d → (∀ b ∈ ebl ++ kbl, b ∈ σ'.live) → ExecutionPacket rt σ' ea va (publishedPages program y es P) ks ebl kbl d :=
    fun h1 h2 h3 h4 h5 h6 ↦ ⟨h1, h2, h3, h4, h5, ProverAsm.Contract.Prove.EntryImage.blocks_packet h5 h6 A.nodup⟩
  refine ⟨A.pc, A.rsp, A.df, A.r12, P, hpg, σO, ebl, kbl, ?_, A.bl, hsd A.same, packet A.exec A.lanes A.wrap.1 A.wrap.2 A.run A.live, powers_preserved A.state, ?_, fun hu ↦ ?_⟩
  · have := A.tag
    rwa [show fieldOf out.data.dmem (rspOf out.data + BitVec.ofNat 64 376) 0 = ProverAsm.Runtime.wordOf out.data.dmem (off (rspOf out.data) 376) 8 from by
      show ProverAsm.Runtime.wordOf _ (rspOf out.data + BitVec.ofNat 64 376 + BitVec.ofNat 64 (8 * 0)) 8 = _
      rw [Nat.mul_zero, BitVec.add_zero]] at this
  · obtain ⟨T, hT⟩ := A.topo
    exact ⟨T, (ProverAsm.Contract.Prove.EntryImage.ready_facts A.state.1).2.2.2 T hT, hT⟩
  refine (h69 hu).mono fun layout ⟨hpc, mx, σL, HL, ha, hA, E0⟩ ↦ ?_
  obtain ⟨d, pc⟩ := layout
  obtain rfl : pc = _ := hpc
  dsimp only at hA ⊢
  have E := E0.mono (S' := Sl + Shim.ProveExec.hF.P + 8) (by omega)
  obtain ⟨⟨⟨hrt, -, hprog, hex, hvec, hlive, -, -, hr9, -, -, hobj⟩, hO⟩, -⟩ := (⟨E.pre, trivial⟩ : _ ∧ True)
  rw [List.append_assoc] at hlive
  have rsi : reg d .rsi = reg m .rsi := (hA.args .rsi (by simp)).trans ha.rsi
  have r8 : reg d .r8 = reg m .r8 := (hA.args .r8 (by simp)).trans ha.r8
  have rcx : reg d .rcx = reg mx .rcx := hA.args .rcx (by simp)
  have hex69 : ProverAsm.Contract.Layout.execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hframe := E.at69 hA
  -- a byte of the caller's is as at the entries
  have off_ : ∀ o ∈ [((reg mx .rdi, 296) : HeapBlock), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)], ∀ q, InRange o.1 o.2 q →
      (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ⟨(hobj o ho).1 i hi, (hobj o ho).2.2 i hi⟩
  have offB : ∀ b ∈ bl ++ (ebl ++ kbl), ∀ q, InRange b.1 b.2 q → (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun b hb q hq ↦ by
    have hs := E.stack b (hlive b hb) q hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact ⟨(hrt.2.2.1.2.2 b (hlive b hb)).1 i hi, hrt.2.2.1.1 b (hlive b hb) i hi, hs⟩
  have seed : ∀ q, InRange (reg m .rsi) 216 q ∨ InRange (reg m .r8) 48 q → (mx.dmem.get? q).isSome ∧ ¬ σL.own q ∧ ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q := fun q hq ↦ by
    rw [← ha.rsi, ← ha.r8] at hq
    exact hq.elim (off_ (reg mx .rsi, 216) (by simp) q) (off_ (reg mx .r8, 48) (by simp) q)
  have same69 : ∀ {q}, ¬ scratchRet mx (Sl + Shim.ProveExec.hF.P + 8) q → d.dmem.get? q = mx.dmem.get? q := fun hq ↦ E.same69 hA hq
  have hr69 : (runRepr Unit).execAt d.dmem (reg mx .rdx) (publishedPages program y es P) ebl ∧ (runRepr Unit).vecAt d.dmem (reg mx .rcx) ks kbl :=
    ProverAsm.Contract.Prove.EntryImage.run_move hex hvec
      (fun q hq ↦ same69 (hq.elim (off_ (reg mx .rdx, 296) (by simp) q) (off_ (reg mx .rcx, 24) (by simp) q)).2.2)
      fun b hb q hq ↦ same69 (offB b (List.mem_append_right _ hb) q hq).2.2
  have hp69 : shimRepr.programAt d.dmem (reg mx .rsi) program bl := ProverAsm.Model.End.ProgramRepr.programAt_copy hprog
    (fun i hi ↦ same69 (off_ (reg mx .rsi, 216) (by simp) _ (inRange_offset hi)).2.2)
    fun b hb i hi ↦ same69 (offB b (List.mem_append_left _ hb) _ (inRange_offset hi)).2.2
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ hb))).2.1
  have hpa := progAt_of_programAt hp69 hnw
  have nx := (hobj (reg mx .rdx, 296) (by simp)).2.1
  have nv := (hobj (reg mx .rcx, 24) (by simp)).2.1
  refine ⟨rfl, rsi, r8, ?_, ?_, ?_, fun i ↦ ?_, σL, ?_, powers_preserved (E.state69 hA).1, hframe, fun hlo hfr ↦ ?_⟩
  · rw [rsi, r8]
    exact hsd fun q hq ↦ (same69 (seed q hq).2.2).trans (ha.same q hq)
  · show ProverAsm.Runtime.wordOf d.dmem (off (reg d .rsi) 16) 8 = _
    rw [rsi, ← ha.rsi, (ProverAsm.Bus.X64.wordAt_of_usizeAt hpa.2).2]
    simp [prog]
  · show ProverAsm.Runtime.wordOf d.dmem (off (ProverAsm.Contract.Layout.execAt d) 24) 8 = _
    rw [hex69]
    exact Shim.ProveExec.memLen_word hr69.1
  · show (Vector.ofFn fun t : Fin 6 ↦ ProverAsm.Runtime.wordOf d.dmem (ProverAsm.Contract.Layout.rowCountAt d t.val) 8)[i.val] = _
    rw [Vector.getElem_ofFn]
    show ProverAsm.Runtime.wordOf d.dmem (off (ProverAsm.Contract.Layout.execAt d) (80 + 32 * i.val)) 8 = _
    rw [hex69]
    exact Shim.ProveExec.rows_word hr69.1 i.val i.isLt
  · rw [hex69, rcx]
    exact packet hr69.1 hr69.2 nx nv ⟨hframe.2.2.2.1.2.1, hframe.2.2.2.1.2.2.1, hframe.2.2.2.1.2.2.2.2.1⟩ fun b hb ↦ hlive b (List.mem_append_right _ hb)
  -- the layout's stretch
  refine (hfr (Nat.le_refl _) hlo σL d hframe).mono fun next hn ↦ hn.imp (fun ⟨hpc, hok⟩ ↦ ?_) (Or.imp_left fun h ↦ h)
  obtain ⟨n, pc'⟩ := next
  dsimp only at hpc hok ⊢
  obtain ⟨σB, hok'⟩ := ProverAsm.Contract.Prove.EntryImage.layout_ok hok
  obtain ⟨bs, F⟩ := E.facts118 hA hok'
  obtain ⟨-, hfr, -, -, hregs, hslots, -⟩ := id hok'
  obtain ⟨-, p118, x118, v118⟩ := ProverAsm.Contract.Prove.EntryImage.run_at118 F hprog hex hvec
  obtain ⟨g, buf, cap, inputs, B⟩ := ProverAsm.Contract.Prove.EntryImage.argBytes_of_at118 F hu hprog hex hvec
  obtain ⟨-, hoffL⟩ := ProverAsm.Contract.Prove.EntryImage.layout_facts118 F B
  obtain ⟨hrt118, hfrm, hlv⟩ := ProverAsm.Contract.Prove.EntryImage.frame_facts118 F
  have hst := E.state118 hA hok'
  have hI := E.image118 hA hok'
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := E.admit118 hA hok' hst.1.1 F B
  rw [ha.r8] at k6 k9 k10 k11
  have ef : ∀ k, ProverAsm.Statement.Commit.X64.frameAt n k = ProverAsm.Statement.Commit.X64.frameAt d k := fun k ↦ by
    unfold ProverAsm.Statement.Commit.X64.frameAt
    rw [F.rsp]
  have pn : ProverAsm.Contract.Layout.proveBuildLoc.program n = reg m .rsi := F.program.trans ha.rsi
  have hpool := ProverAsm.Contract.Prove.EntryImage.pool_admit hst.1.1 hI F.rt1 k6
  have rf := ProverAsm.Contract.Prove.EntryImage.ready_facts hst.1.1
  refine ⟨hpc, F.rsp, hok, F.liveIn, pn, ⟨?_, ?_⟩, ?_, F.layout.df, by rw [F.rsp]; exact F.align, σB, hfr, ?_, hrt118, powers_preserved hst.1, ?_, ?_⟩
  · have := hslots (ProverAsm.Statement.Commit.X64.frameAt d 472, 8, (reg d .r8).toNat) (by simp [ProverAsm.Contract.Layout.proveLayoutOfLoc])
    rw [ef, ← r8]
    exact this
  · rw [pn]
    exact hsd fun q hq ↦ ((E.carry118 hA hok').1 q (seed q hq).1 (seed q hq).2.1 (seed q hq).2.2).1.trans (ha.same q hq)
  · rw [show reg n .r13 = reg d .r9 from hregs (.r13, fun m ↦ reg m .r9) (by simp [ProverAsm.Contract.Layout.proveLayoutOfLoc]), show reg d .r9 = reg mx .r9 from hA.args .r9 (by simp)]
    exact hr9
  · have fr : ∀ {i}, i < 2888 + 8 → ProverAsm.Runtime.Fragment.InFrag n 2888 (off (rspOf n - BitVec.ofNat 64 8) i) := fun hi ↦ inRange_offset hi
    exact {
      low := by rw [F.rsp]; exact F.own.low
      top := by rw [F.rsp]; exact F.own.top
      map := fun i hi ↦ (hfrm _ (ProverAsm.Contract.Prove.EntryImage.rsp_frag (inRange_offset hi))).1
      own := fun i hi ↦ (hfrm _ (fr hi)).2.1
      got := fun l hl i hi hx ↦ (hfrm _ hx).2.2 l hl i hi (inRange_self (by decide))
      live := hlv }
  · rw [show ProverAsm.Contract.Layout.proveBuildLoc.exec n = reg mx .rdx from F.exec, show ProverAsm.Contract.Layout.proveBuildLoc.blocks n = reg mx .rcx from F.lanes]
    exact packet x118 v118 nx nv F.rt1 fun b hb ↦ (F.old b (List.mem_append_right _ hb)).2.1
  · have hoe := F.objs (reg mx .rdx, 296) (by simp)
    have hop := F.objs (reg mx .rsi, 216) (by simp)
    have hov := F.objs (reg mx .rcx, 24) (by simp)
    have hpb : ∀ g buf cap inputs, Publishes program y es P (argsOf (publishedPages program y es P) g program ks buf cap (loc.layoutRs d) inputs) := fun _ _ _ _ ↦ {
      pages := hpg
      mem := rfl
      memUsed := rfl
      trace := rfl
      bytecodeCount := rfl
      counts := rfl
      prog := rfl
      blocks := by simp [argsOf, ks] }
    have hsp' := published_span hv hsp hcomp (a := argsOf (publishedPages program y es P) g program ks buf cap (loc.layoutRs d) inputs) rfl rfl rfl
    obtain ⟨g', hR', -⟩ := hr69.1
    refine ⟨_, B.at_ n.dmem fun _ _ ↦ rfl, rfl, B.at_, hoffL, fun q hq ↦ ?_, ⟨hI, rf.2.2.1, k8, k7, rf.2.1, rf.1, ?_, ?_, k5, k1, k2, k3, k4, k9, k10, k11, hpool⟩,
      replayRows_of_published hsp hcomp (hpb _ _ _ _) (hpb g' 0 0 fun _ ↦ False) ?_ ?_, by simp [argsOf, prog], rfl, rfl, rfl, rfl, rfl, rfl, by simp [argsOf, ks], by simp [argsOf, publishedRun, withPages],
      by simp [argsOf, prog, ProverAsm.Contract.Layout.BuildArgs.run, ProverAsm.Model.Witness.Columns.Run.span], hsp', fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · have mine : ∀ {q}, ProverAsm.Contract.Prove.EntryImage.CallerByte ProverAsm.Contract.Prove.EntryImage.noHold (Sl + Shim.ProveExec.hF.P + 8) mx σB n q →
          ¬ σB.own q ∧ ¬ scratchRet n (Sl + 8) q ∧ (InRange (rspOf n) 2888 q → InRange (ProverAsm.Contract.Layout.proveBuildLoc.layout n) 208 q) := fun hc ↦
        ⟨hc.own, fun hx ↦ hc.stack (E.stack118 hA F.rsp (Nat.lt_of_lt_of_le hx (by omega))), fun hx ↦
          absurd (F.stack1 _ (.inr (ProverAsm.Contract.Prove.EntryImage.rsp_frag hx))) hc.stack⟩
      rcases (B.inputs q).1 hq with hx | hx | hx | ⟨b, hb, hx⟩ | hx | ⟨b, hb, hx⟩
      · exact mine (hoe.2 q hx).1
      · exact mine (hov.2 q hx).1
      · exact mine (hop.2 q hx).1
      · exact mine (F.blks b hb q hx).1
      · have hf : InRange (rspOf n) 2888 q := by
          obtain ⟨i, hi, rfl⟩ := range_offset hx
          unfold ProverAsm.Statement.Commit.X64.frameAt
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact inRange_offset (by omega)
        have hfg := ProverAsm.Contract.Prove.EntryImage.rsp_frag hf
        refine ⟨(hfrm q hfg).2.1, fun hs ↦ ?_, fun _ ↦ hx⟩
        have h0 := hrt118.1.1
        have ht := F.own.top
        have h8 := F.own.low
        unfold NoWrap at ht
        have e1 : (rspOf n).toNat = (rspOf d).toNat := congrArg _ F.rsp
        have e2 := ProverAsm.Runtime.Fragment.sub_toNat (x := rspOf n) (n := Sl + 8) h0
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        have e3 : (ProverAsm.Statement.Commit.X64.frameAt n 2432 + BitVec.ofNat 64 i).toNat = (rspOf n).toNat + (2432 + i) := by
          unfold ProverAsm.Statement.Commit.X64.frameAt
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
        unfold scratchRet at hs
        rw [NativeRustcX64.Sym.inRange_iff (by omega), e3] at hs
        omega
      · exact mine ((F.news b hb).2.2.2 q hx)
    · obtain ⟨T, hT⟩ := hst.2
      exact ⟨T, rf.2.2.2 T hT, hT⟩
    · rw [pn, ← ha.rsi]
      exact p118
    · rw [hex69]
      exact hR'.execAt nx hu
    · rw [rsi, ← ha.rsi]
      exact hpa.1
    · have h1 := image_count_le hser P i
      show ((imageOf (pagedMem y P)).cell i).count < max (max _ _) (1 + max _ y.1.counts)
      omega
    · show (bcCounts program y)[i] < 1 + max ((bcCounts program y).foldl max 0) y.1.counts
      have := le_foldl_max (bcCounts program y) hi
      omega


/-- **`CpuProvePreGot` from the frozen premises**: `PublicationEntry` says that the program is off the GOT slots. -/
theorem preGot_of_entry [Kraken.Labels] {rt : Runtime} {S ρ : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program} {bl : List HeapBlock}
    {m : MachineData} (h : Shim.CpuProvePre shimRepr rt S σ x program bl ρ m) (hE : PublicationEntry S σ tb tlsOff program bl m) :
    Shim.CpuProvePreGot shimRepr rt S σ x program bl ρ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨h12, hE.2.2.2.1⟩, h13⟩

/-- **The start of the call from the frozen `PublicationEntry`**, with its shared memory `H` named. The frozen text does not give: `fixed` (T12), `program_off` (T13), `result` (T14),
`inputGot`, `inputOff` (T16: the public input is off the GOT slots, the program and the result). `publish_start` has them all from Prove's entry. -/
theorem publishStart_of_entry [Kraken.Labels] {S : Nat} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : Input} {program : Program} {bl : List HeapBlock}
    {m : MachineData} (hent : PublicationEntry S σ tb tlsOff program bl m) (hrate : x.RateOk) (hpre : Shim.CpuProvePre shimRepr rt S σ x program bl x.rho m)
    {H : BitVec 64 → Prop} (hsh : SharedAt (readyVocab tb (tb + addrOf workerIdDtpoffLabel) tlsOff σ m) S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] m)
    (hin : InputsOff shimRepr H (InRange (reg m .rdi) 296) S σ program bl m)
    (fixed : ∀ q, HeldMem σ H q → ¬ ProverAsm.Statement.Commit.X64.InRegions proveImage.fixed q) (program_off : ∀ q, InRange (reg m .rsi) 216 q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (result : ∀ q, InRange (reg m .rsi) 216 q → ¬ InRange (reg m .rdi) 296 q) (inputGot : GotApart (reg m .r8) 48)
    (inputOff : ∀ q, InRange (reg m .r8) 48 q → ¬ InRange (reg m .rsi) 216 q ∧ ¬ InRange (reg m .rdi) 296 q) : PublishStart rt tb tlsOff S x program bl x.rho σ H m := by
  have hpreG := preGot_of_entry hpre hent
  obtain ⟨himg, -, hobjs, hgot, hstk, hseed, -, -⟩ := hent
  obtain ⟨g1, wbl, g2, g3⟩ := hin
  exact {
    pre := hpreG
    rate := hrate
    shared := hsh
    inputs := ⟨g1, wbl, g2, fun b hb ↦ ⟨(g3 b hb).1, (g3 b hb).2.1, fun i hi ↦ ⟨((g3 b hb).2.2 i hi).1, id⟩⟩⟩
    image := himg
    objs := hobjs
    stack := hstk
    got := hgot
    fixed := fixed
    prog := program_off
    result := result
    input := fun q hq b hb hx ↦ (hseed (reg m .r8, 48) (by simp)).2 q hq b hb hx
    inputGot := inputGot
    inputOff := inputOff }

/-- **The lookup at its site from the frozen `PublicationEnvLookup`**: at the call of `execute_once` that would start in the lookup's own memory, with the runtime behind the shared
memory. -/
theorem envSite_of_frozen [Host] {rt : Runtime} {Sr S tlsOff : Nat} (h : PublicationEnvLookup rt Sr tlsOff) (hS : Sr + 512 ≤ S) : Execute.ExecOnce.EnvLookupSite rt S tlsOff := by
  intro Sh hSh σ d m0 hc hrsi hsp hrdi hf hl
  obtain ⟨r, H', rfl, hr, hs, -, hst⟩ := rtPre_unview hc.rtp
  let c : Execute.ExecOnce.Call := ⟨rt, S, r, [], 0, { m0 with dmem := d.dmem }⟩
  have hbase : c.fr.base = rspOf d := hsp.symm
  have hcall : Execute.ExecOnce.EnvCallPre c r [] d := {
    rt := {
      at' := ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩
      own := fun _ ho ↦ .inl ho
      live := fun _ ↦ ⟨.inr, fun h ↦ h.resolve_left List.not_mem_nil⟩
      handed := fun _ hb ↦ absurd hb List.not_mem_nil
      hole := fun _ _ h ↦ h
      threads := ⟨rfl, rfl⟩ }
    rsp := hsp
    kept := fun _ _ h ↦ h
    df := hc.df
    rdi := by rw [hbase]; exact hrdi
    rsi := hrsi
    rdx := hc.len
    areas := fun _ _ _ _ _ ↦ rfl }
  have hkey : BytesAt d.dmem (addrOf Execute.ExecOnce.profKeyLabel) [68, 66, 71, 95, 80, 82, 79, 70] := by
    have := hc.key
    rwa [hrsi] at this
  refine (h c r [] rfl hS d ⟨hcall, hf, hl, hkey, (hSh hs).1⟩).mono fun st ⟨a, b, hdf, ⟨r', hpost, hng, hlive, hhole⟩, w1, w8⟩ ↦ ?_
  rw [hbase, ← hrdi] at hpost w1
  have e : c.fr.base + 224#64 = reg d .rdi + 8#64 := by rw [hbase, hrdi, BitVec.add_assoc]; rfl
  rw [e] at w8
  obtain ⟨p1, p2, p3⟩ := post_plain hs hst (fun q hq hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact (hc.resOff i hi).1 (.inr (.inl hx))) hpost hng hlive
  exact ⟨a, b, hdf, ⟨_, p1, p2, p3, hhole⟩, w1, w8⟩

/-- **The bodies that P.08 needs are placed**: `PublicationCalleesPlaced` has them, but for those of `extraCode` (`ExtraPlaced`). -/
theorem walkPlaced_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.WalkMem.WalkMemPlaced := by
  have h : ∀ c ∈ Execute.WalkMem.walkMemCode, ∃ k, Placed c k := by
    unfold PublicationCalleesPlaced ProverAsm.Commit.X64.Absorb.CodePlaced at hC
    unfold Execute.ExtraPlaced Execute.extraCode at hX
    simp only [Execute.WalkMem.walkMemCode, Execute.WalkMem.walkHintsCode, Execute.WalkMem.walkFmtCode, List.cons_append, List.nil_append, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first
      | (refine hC _ ?_; simp only [List.mem_cons, true_or, or_true]; done)
      | (refine hX _ ?_; simp only [List.mem_cons, true_or, or_true])
      | exact fun _ h ↦ absurd h List.not_mem_nil
  exact .of_codes (fns := Execute.WalkMem.walkMemCode.map fun c ↦ ("", c)) (by rw [List.map_map]; exact fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩) fun f hf ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact h c hc

/-- `isa::keccak::place_value`, which `WalkMemPlaced` does not have. -/
theorem placeValue_of_frozen [Host] (hC : PublicationCalleesPlaced) : ∃ k, Placed Execute.KeccakPlaceValue.code k :=
  hC _ (by simp only [List.mem_cons, true_or, or_true])

/-- The label of a placed function is its first directive's address. -/
theorem label_first [Host] {k o : Nat} {l : Kraken.Label} (hl : Kraken.label! l = Host.addrOf (k + o)) (ho : o = 0) :
    Kraken.label! l = Host.addrOf k := by
  subst ho
  exact hl

/-- `Plan::new`'s closure and what it calls. -/
theorem planCode_of_frozen [Host] (hC : PublicationCalleesPlaced) (W : Execute.WalkMem.WalkMemPlaced) :
    ∃ kc kn kg kf kr ka, Execute.ExecOnce.PlanJob.PlanCode kc kn kg kf kr ka := by
  obtain ⟨kr, hr⟩ : ∃ k, Placed Execute.ExecuteFoldClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kc, hc⟩ : ∃ k, Placed Execute.ExecutePlanClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kn, hn⟩ : ∃ k, Placed Execute.ExecutePlanNext.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  obtain ⟨kg, hg⟩ := W.drowVecGrowOne
  obtain ⟨kf, hf⟩ := W.finishGrow
  obtain ⟨ka, ha⟩ := W.fallibleCapacity
  exact ⟨kc, kn, kg, kf, kr, ka, {
    clos := hc
    closAt := label_first (hc.label Execute.ExecutePlanClosure0.entry_at) rfl
    next := hn
    nextAt := label_first (hn.label Execute.ExecutePlanNext.entry_at) rfl
    grow := hg
    finish := hf
    rehash := hr
    alloc := ha }⟩

/-- **The code that `execute_once` calls**, from the same two premises. -/
theorem onceCode_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.ExecOnce.OnceCode := by
  have W := walkPlaced_of_frozen hC hX
  have h1 : ∃ k, Placed Execute.ExecuteFoldClosure0.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  have h2 : ∃ k, Placed Runtime.GrowOneVerifier.code k := hC _ (by simp only [List.mem_cons, true_or, or_true])
  have h3 : ∃ k, Placed Bus.LeafBlockGrowOne.code k := hX _ (by simp only [Execute.extraCode, List.mem_cons, true_or, or_true])
  have h4 : ∃ k, Placed Isa.RawVecInnerFinishGrow2.code k := hX _ (by simp only [Execute.extraCode, List.mem_cons, true_or, or_true])
  exact ⟨W.format, W.execErrorNew, h1, W.fallibleCapacity, h3, W.finishGrow, h2, h4, W.hints.toDlogPlaced.toClosurePlaced, W.memGrow, W.cellGrowOne,
    planCode_of_frozen hC W⟩

/-- The lookup's contract does not read the budget. -/
theorem envSite_budget [Host] {rt : Runtime} {S tlsOff b : Nat} (h : Execute.ExecOnce.EnvLookupSite rt S tlsOff) :
    Execute.ExecOnce.EnvLookupSite (rt.withBudget b) S tlsOff := fun Sh hSh σ d m0 hc h1 h2 h3 h4 h5 ↦ h Sh hSh σ d m0 { hc with } h1 h2 h3 h4 h5

/-- The contract of `execute_once` does not read the budget. -/
theorem once_budget [Host] {Trace Block : Type} {Stp : MachineState → Prop} {V : ProverAsm.Contract.Prove.EntryImage.ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {R : ProverAsm.Contract.Prove.EntryImage.OnceRel Trace Block}
    {XR : ProverAsm.Contract.Prove.ExecRepr Trace Block} {rt : Runtime} {S b : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}
    (h : ExecuteOnceSharedIn Stp V PR R XR (rt.withBudget b) S x Z σ0 m0) : ExecuteOnceSharedIn Stp V PR R XR rt S x Z σ0 m0 :=
  fun σ H program bl seg m hm ↦ (h σ H program bl seg m { hm with }).mono fun _ h ↦ h.imp_left fun ⟨a, b, σ', H', hS, hr⟩ ↦ ⟨a, b, σ', H', { hS with }, hr⟩

/-- **The bodies that `segments::run` reaches**, from the same two premises. -/
theorem segPlaced_of_frozen [Host] (hC : PublicationCalleesPlaced) (hX : Execute.ExtraPlaced) : Execute.SegRun.Top.SegRunPlaced := by
  unfold PublicationCalleesPlaced ProverAsm.Commit.X64.Absorb.CodePlaced at hC
  unfold Execute.ExtraPlaced Execute.extraCode at hX
  unfold Execute.SegRun.Top.SegRunPlaced
  simp only [Execute.SegRun.Top.segRunCode, Execute.SegRun.Top.Merge.mergeFnCodes, Execute.WalkMem.walkMemCode, Execute.WalkMem.walkHintsCode, Execute.WalkMem.walkFmtCode,
    List.cons_append, List.nil_append, List.forall_mem_cons]
  repeat' apply And.intro
  all_goals first
    | (refine hC _ ?_; simp only [DropGlue.RunVec2.oCode, DropGlue.RowSet.rsCode, DropGlue.Seg.sCode, List.mem_cons, true_or, or_true]; done)
    | (refine hX _ ?_; simp only [List.mem_cons, true_or, or_true])
    | exact fun _ h ↦ absurd h List.not_mem_nil

end ProverX64V3Clmul.Wave0

#guard_axioms ProverX64V3Clmul.Wave0.published_span
#guard_axioms ProverX64V3Clmul.Wave0.replayRows_of_completed
#guard_axioms ProverX64V3Clmul.Wave0.publication_of_once
#guard_axioms ProverX64V3Clmul.Wave0.publishStart_of_entry
#guard_axioms ProverX64V3Clmul.Wave0.envSite_of_frozen
#guard_axioms ProverX64V3Clmul.Wave0.onceCode_of_frozen
#guard_axioms ProverX64V3Clmul.Wave0.segPlaced_of_frozen
