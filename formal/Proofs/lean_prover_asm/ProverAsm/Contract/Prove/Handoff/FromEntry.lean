module

public import ProverAsm.Contract.Prove.Handoff.WindowRun
public import ProverAsm.Contract.Prove.Handoff.PacketRun
public import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Heavy

/-!
# From `prove_execution`'s entry to the window and the end of its build

- `entry_args118`: `entry_at118` with the way the arguments are read;
- `entry_at118`: each state at 118 that the real run reaches has the build's start (`Entry`, `BuildRest`, `TABLES` built);
- `from_entry`: from the entry through 69 and 118 to the cuts of the build, or to an error before it (`FrontErr`), or to a stop (`FromEntry`). `from_entry_causes` ends in `FromEntryOf`. There each state `d` at 69 that an end names is one that a possible run from the entry comes to, and from `d` one comes to the build's start, to the error exit or to the stop;
- **`prove_execution_packets`**: the same at the call in Prove, from the caller's `ProveLibraryDf`, `BuildRunLink`, `AtProve` and `AtExecution`.

**The caller owes**: these four; that the input is valid; that `execute_with` gives a run of the input's own program (`RunsProg`); that `TABLES` is built at the call; and in `AtProve`, the image
`proveImageAll` at Prove's entry. Nothing here proves that a linked host has them.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)
open NativeRustc.ElfWitness (Sizes FlatSec)

public section

/-- **The program that `start` makes has the bytecode's words** of the input's program. -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.stacked {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    (hv : ProverAsm.Statement.ValidInput x) (h : ProverX64V3Clmul.Shim.StartProgram x program) :
    program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, -, rfl⟩ := h
  obtain ⟨p, hok, -, -, -, hst, -⟩ := ProverAsm.Model.Shim.start_okOr hv henc hmf hI hH hA hNB hNL hS hE hV
  have hpq : q = p := by
    unfold ProverAsm.Model.End.startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  exact hpq ▸ hst

section
variable [Host] {cold : Option Nat} {rt : Runtime} {S T k unit cap tlsOff : Nat} {σ σ1 : RtState}
  {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches} {mx d m1 : MachineData}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ κ : Nat}
  {img : MemoryImage κ} {steps : Array Step} {Block : Type}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **`entry_at118` with the way the arguments are read** (`CallerFacts`, `ArgBytes`): `a` is one choice of the build's arguments, for each replay the same reading of the memory at 118. -/
theorem entry_args118 [CallShape]
    (W : WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb tlsOff bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho)
    (hlate : RegionsApart (proveImage.writable ++ proveImage.cells tb) (lateObjs mx)) :
    ∃ a bs, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
      BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem ∧
        (∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ ebl ++ kbl) ∧
        CallerFacts rt Hw (S + hF.P + 8) (S + 8) σ σ1 mx d m1 bl (ebl ++ kbl) bs ∧ ArgBytes mx d m1 bl (ebl ++ kbl) bs a ∧
        ∃ g buf cap L inputs, a = argsOf e g program ks buf cap L inputs := by
  have hX := headRepr_run Block
  obtain ⟨a, bs, C, A, -, hI, hh, hs⟩ := runIn_of_at118 h1 h hL hC hrun
  have F := h1.start_of W P hpl hT hb hc hpath h hstk C A hI
  have hold : ∀ b ∈ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ σ.live := fun b hb ↦
    (C.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_right _ hb)))).1
  have hrest := h1.rest W hG h F A.layout hold
  obtain ⟨-, -, hprog, hex, hv, -, -, hpi, hr9, hr1, hr4, hobj⟩ := id h.1.1
  have prog1 := (run_at118 C hprog hex hv).2.1
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by rw [← W.tbs]; exact W.poolReady.cellEq
  subst hcell
  have SF : StartFacts cold rt σ σ σ1 mx mx m1 tb tlsOff (S + hF.P + 8) unit R buf cap T pool wp _ sc _ (S + 8) a :=
    ⟨W, P, h.1.1.1.2.2.1, hT, hb, hc, h.2.1, h1.warm, h1.held, hI, by omega⟩
  have seed := h1.seedIn W hM hprog hpi (lateObjs_noWrap hobj)
  have hassoc : argRegions a m1 = buildReads proveBuildLoc m1 ++ a.taken ++
      traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) := by
    unfold argRegions
    rw [List.append_assoc]
  have hbl : ∀ b ∈ bl, b ∈ σ1.live ∧ RegIn (S + 8) σ1 T pool wp (tb + addrOf workerIdDtpoffLabel) sc m1 b :=
    fun b hb ↦ by
      obtain ⟨-, k1, k2, k3⟩ := C.old b (List.mem_append_left _ hb)
      exact ⟨k1, SF.caller_in k3 k2 fun q hq ↦ (C.blks b (List.mem_append_left _ hb) q hq).1⟩
  have hla := C.rt1.2.1
  have hrate : (reg m1 .r13).toNat = ρ := by
    obtain ⟨-, -, -, -, hregs, -⟩ := id h1.layout
    rw [(hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans (h1.head.args .r9 (by simp)), hr9]
  have hstackSeed : ∀ q, scratchRet m1 (S + 8) q → scratch m1 (S + 8) q ∨ Fragment.InFrag m1 2888 q := fun q hq ↦
    frameRegion_cases (Nat.lt_of_lt_of_le (show (q - (rspOf m1 - BitVec.ofNat 64 (S + 8))).toNat < S + 8 + 8 from hq)
      (show S + 8 + 8 ≤ S + 8 + 2888 by omega))
  have hsub : ∀ r ∈ proveImage.fixed ++ proveImage.writable ++ proveImage.cells tb, r ∈ imageList tb := fun r hr ↦
    (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h))
      fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)
  have hscr : ScratchPre T sc (frameRegion (S + 8) m1 :: (buildReads proveBuildLoc m1 ++ a.taken ++
      traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) ++ layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++
      (bl ++ gPowBlocks m1.dmem) ++ seedRegions (reg mx .r8) m1)) := fun q hq ⟨r, hr, hx⟩ ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact F.scratchOff q hq ⟨_, List.mem_cons_self, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rw [← hassoc] at hr
        exact F.scratchOff q hq ⟨r, List.mem_cons_of_mem _ hr, hx⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hbl r hr).2.1.scratch q hx hq
        · exact (SF.buffer_in hr).1.scratch q hx hq
    · exact seed.scratch q hq ⟨r, hr, hx⟩
  have hpoolOff : BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (frameRegion (S + 8) m1 ::
      (buildReads proveBuildLoc m1 ++ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) ++
      layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1) ++ (bl ++ gPowBlocks m1.dmem) ++
      seedRegions (reg mx .r8) m1)) := fun r hr q hx hq ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact F.offPool _ List.mem_cons_self q hx hq
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rw [← hassoc] at hr
        exact F.offPool r (List.mem_cons_of_mem _ hr) q hx hq
      · rcases List.mem_append.mp hr with hr | hr
        · exact (hbl r hr).2.1.shared q hx (late_shared hq)
        · exact (SF.buffer_in hr).1.shared q hx (late_shared hq)
    · exact seed.offPool r hr q hx hq
  refine ⟨a, bs, ?_, hrest, ⟨F.tables, ?_⟩, fun b hb ↦ A.perm.subset hb, C, A.toArgBytes, hs⟩
  swap
  · rcases F.tables.2.2.2.2 with h3 | ⟨h0, -⟩
    · exact absurd (h3.2.symm.trans F.built) (by decide)
    · exact h0
  exact {
    rows := F.rows
    layout := F.layout
    admitted := F.admitted
    args := hI.at_ hh _ fun _ _ ↦ rfl
    argsStable := hI.at_ hh
    layoutOff := hI.layoutOff
    counts := hI.rows.counts
    spanBound := by obtain ⟨_, _, _, _, _, e⟩ := hs; rw [e]; exact hspan _ _ _ _ _
    bytecodeCounts := hI.rows.counters
    bytecodeCountSize := F.counters.size.trans F.rows.size.symm
    liveIn := F.liveIn
    rate := ⟨hrate.trans hρ, hρ ▸ hr1, hρ ▸ hr4⟩
    seed := ⟨seed.slot, by have := seed.iv; rwa [hstack] at this, seed.pi⟩
    seedBounds := ⟨seed.noWrap _ List.mem_cons_self, seed.noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    seedOff := fun q hq ↦ by
      have hq : InRegions (seedRegions (reg mx .r8) m1) q := hq
      rw [h1.seedRegions_eq] at hq
      obtain ⟨-, k1, k2, k3, -⟩ := h1.late q hq
      exact ⟨k1.1, fun hx ↦ (hstackSeed q hx).elim k2 k3, k3, fun hx ↦ hlate q hx hq, k1.2⟩
    frame := F.frame
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := F.runtime
    dispatcher := (F.ready.tls 0 W.pos).2.2.2.2.1.trans F.tbs
    link := F.link.prove
    file := fileAt_sub F.file
    fillsPlaced := fillRodata_placed F.link.link
    powersConst := ⟨gPowersConst_word F.file, gPowersConst_align F.link.link⟩
    loader := loaderAt_sub F.loader
    image := fun r hr ↦ F.image r (hsub r hr)
    imageOffFrame := fun q ⟨r, hr, hq⟩ ↦ F.imageOffFrame q ⟨r, hsub r hr, hq⟩
    hole := F.hole
    tables := F.tables
    inTask := F.inTask
    owned := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · exact F.owned b hb
      · exact (List.mem_append.mp hb).elim (fun h ↦ (hbl b h).1) fun h ↦ gPow_live F.tables h
    holdOff := fun q ⟨b, hb, hq⟩ ⟨r, hr, hx⟩ ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · refine hC.new b hb ?_
        rw [live_eq hla (hbl b hb).1 (hI.live r hr) hq hx]
        exact A.perm.subset hr
      · exact F.tablesOff q ⟨b, hb, hq⟩ ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hx⟩
    programOwned := by
      obtain ⟨⟨p, ⟨cp, hv0, hv1, hv2, hle, -⟩, -⟩, -⟩ := progAt_of_programAt prog1 fun b hb ↦
        (C.old b (List.mem_append_left _ hb)).2.2.1
      have hpos := C.count
      rw [wordOf_usizeAt hv2] at hpos
      have w0 : wordOf m1.dmem (reg mx .rsi) 8 = cp := wordOf_usizeAt hv0
      have hcf : ProverAsm.Model.End.fieldOf m1.dmem (reg mx .rsi) 0 = cp := by
        show wordOf m1.dmem (reg mx .rsi + BitVec.ofNat 64 (8 * 0)) 8 = cp
        rw [Nat.mul_zero, BitVec.add_zero]
        exact w0
      refine List.mem_append_left _ ?_
      rw [C.program, prog1.2.2]
      unfold ProverAsm.Model.End.programBlocks vecBlock
      simp only [List.append_assoc]
      refine List.mem_append_left _ ?_
      unfold ProverAsm.Model.End.vecBlock
      rw [hcf, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), w0]
      exact List.mem_singleton_self _
    tablesOwned := fun b hb ↦ List.mem_append_right _ hb
    frameOff := hassoc ▸ F.frameOff
    regions := hassoc ▸ F.regions
    inputsOff := fun p hp ↦ by
      rcases hI.inputs p hp with hx | hx
      · obtain ⟨k1, k2⟩ := SF.off_stack hx.stack
        exact ⟨hx.own, k1, fun hq ↦ absurd (rsp_frag hq) k2⟩
      · have hfr : Fragment.InFrag m1 2888 p := by
          obtain ⟨i, hi, rfl⟩ := range_offset hx
          have : proveBuildLoc.layout m1 + BitVec.ofNat 64 i = rspOf m1 + BitVec.ofNat 64 (2432 + i) := by
            rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
          rw [this]
          exact rsp_frag (inRange_offset (by omega))
        refine ⟨(hI.frame p hfr).2.1, fun hq ↦ ?_, fun _ ↦ hx⟩
        obtain ⟨i, hi, rfl⟩ := range_offset hx
        have e1 : proveBuildLoc.layout m1 + BitVec.ofNat 64 i - (rspOf m1 - BitVec.ofNat 64 (S + 8)) =
            BitVec.ofNat 64 (S + 8 + (2432 + i)) := by
          rw [show proveBuildLoc.layout m1 = rspOf m1 + BitVec.ofNat 64 2432 from rfl, BitVec.ofNat_add (S + 8),
            BitVec.ofNat_add 2432]
          ring
        have hq : (proveBuildLoc.layout m1 + BitVec.ofNat 64 i - (rspOf m1 - BitVec.ofNat 64 (S + 8))).toNat < S + 8 + 8 :=
          hq
        have t1 := F.runtime.1.1
        have t2 := F.frame.top
        unfold NoWrap at t2
        rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
        omega
    dispatch := by
      rcases cold with _ | n
      · refine .inr ⟨T, pool, wp, sc, F.tbs, F.offEq, ?_, F.ready, F.places,
          ⟨F.placed.scratch, F.placed.starts, F.placed.tables, F.placed.buffers⟩, hscr, hpoolOff⟩
        by_cases hT2 : 2 ≤ T
        · obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, -⟩ := (F.ready.1.2.1 hT2).pool
          unfold NoWrap workerBytes at hn
          omega
        · omega
      · obtain ⟨hn, line, rfl, hcold, -⟩ := hG
        obtain ⟨rfl, hno⟩ := F.ready
        have himg := image_stack W rfl
        refine .inl ⟨n, line, hn, hno.1,
          h1.coldAt hX h (fun r hr q hq ↦ ((himg r hr).2 q hq).2.2) hcold F.link.prove, fun q hq ↦ hscr q ?_⟩
        obtain ⟨r, hr, hq⟩ := hq
        exact ⟨r, by simpa [Scratches.regions, coldScratch] using hr, hq⟩ }

/-- **The build's start in the real run**: each state at 118 that the run from `prove_execution`'s entry reaches (`At118At`) has `Entry`, `BuildRest` and `TABLES` built. The
blocks that the caller keeps are the program's and `TABLES`' buffers. Those that the build and the trace's drop free are the run's and the lanes'. -/
theorem entry_at118 [CallShape]
    (W : WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (P : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb tlsOff bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho)
    (hlate : RegionsApart (proveImage.writable ++ proveImage.cells tb) (lateObjs mx)) :
    ∃ a, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧
      BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem ∧
        ∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ ebl ++ kbl := by
  obtain ⟨a, _, h2, h3, h4, h5, -⟩ := entry_args118 W P hpl hG hT hb hc hpath h hstk hL hM hC hrun hspan h1 hstack hρ hlate
  exact ⟨a, h2, h3, h4, h5⟩

/-- **The error exit at 112 from the state `d` at 69**: the stack of the layout that `layout_of` made from `d` is too large. It is the second case of `FrontErr`, for this `d`. -/
structure ErrAt112 (H : HoldSet) (rt : Runtime) (S k : Nat) (σ : RtState) (mx d : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 112)
  at69 : At69 mx d
  err : LayoutOfFragHeldErr H rt (S + 8) σ d st.data

theorem ErrAt112.front {Block : Type} {H : HoldSet} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {rt : Runtime} {S k : Nat} {σ : RtState}
    {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    {ebl kbl : List HeapBlock} {ρ : Nat} {mx d : MachineData} {st : MachineState} (h : ErrAt112 H rt S k σ mx d st) : FrontErr H C rt S k σ x program e ks ebl kbl ρ mx st :=
  .inr ⟨h.pc, d, h.at69, h.err⟩

/-- **`FrontErr` at `st`, in the run from `prove_execution`'s entry `mx`**: where the run `e` has no unconstrained read, the exit is at 112, and a possible run from the entry comes to the
state `d` at 69 that it speaks of, and from `d` to `st`. It is not said that the run which came to `st` is this one. -/
structure FrontErrFrom {Block : Type} (H : HoldSet) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (rt : Runtime) (S k : Nat) (σ : RtState)
    (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (mx : MachineData) (st : MachineState) : Prop where
  err : FrontErr H C rt S k σ x program e ks ebl kbl ρ mx st
  from69 : e.unconstrainedReads = [] → ∃ d, Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩ ∧ Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ st ∧ ErrAt112 H rt S k σ mx d st

/-- **A possible run from `prove_execution`'s entry `mx` comes to `d` at 69, and from `d` to the build's start `m1` at 118.** -/
structure Through69 (k : Nat) (mx d m1 : MachineData) : Prop where
  to69 : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩
  from69 : Runs Host.exe ⟨d, Host.addrOf (k + 69)⟩ ⟨m1, Host.addrOf (k + 118)⟩

theorem Through69.runs {k : Nat} {mx d m1 : MachineData} (h : Through69 k mx d m1) : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨m1, Host.addrOf (k + 118)⟩ := h.to69.trans h.from69

/-- **`FromEntry` for any causes `Lc` of a stop in `layout_of`.** **Where the run from `prove_execution`'s entry `mx` ends**, for a property `Q` of the build's cuts:
- `build`: a state with `Q`, for a build's start `m1` at 118 that a possible run from the entry comes to through the state `d` at 69 (`Through69`), with its arguments `a`;
- `front`: an error before the build (`FrontErrFrom`);
- `layout`: a stop inside the call of `layout_of` that a possible run makes from a state `d` at 69 (`LayoutStopOf Lc`): that call has not returned. -/
inductive FromEntryOf (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) {Block : Type} (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (rt : Runtime) (S k : Nat) (σ : RtState)
    (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (bl ebl kbl : List HeapBlock) (ρ : Nat)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData)
    (Q : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop) (st : MachineState) : Prop
  | build (d m1 : MachineData) (σ1 : RtState) (a : BuildArgs) (runs : Through69 k mx d m1)
      (at_ : At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
      (entry : Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1)
      (cut : Q σ1 (bl ++ gPowBlocks m1.dmem) a m1 st)
  | front (err : FrontErrFrom (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st)
  | layout (d : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩) (h69 : At69 mx d) (stop : LayoutStopOf Lc rt S k d st)

/-- **Where the run from `prove_execution`'s entry `mx` ends**, for a property `Q` of the build's cuts:
- `build`: a state with `Q`, for a start `m1` of the build at 118 that a run from `mx` reaches, with its arguments `a`;
- `front`: an error before the build (`FrontErr`);
- `layout`: a stop that a run from a state `d` at 69 reaches inside its call of `layout_of` (`LayoutStopIn`): on this way that call has not returned. -/
inductive FromEntry {Block : Type} (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (rt : Runtime) (S k : Nat) (σ : RtState)
    (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (bl ebl kbl : List HeapBlock) (ρ : Nat)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData)
    (Q : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop) (st : MachineState) : Prop
  | build (d m1 : MachineData) (σ1 : RtState) (a : BuildArgs) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨m1, Host.addrOf (k + 118)⟩)
      (at_ : At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
      (entry : Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1)
      (cut : Q σ1 (bl ++ gPowBlocks m1.dmem) a m1 st)
  | front (err : FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx st)
  | layout (d : MachineData) (runs : Runs Host.exe ⟨mx, Host.addrOf k⟩ ⟨d, Host.addrOf (k + 69)⟩) (h69 : At69 mx d) (stop : LayoutStopIn rt S k d st)

/-- `FromEntryOf` gives `FromEntry`. -/
theorem FromEntryOf.main {Block : Type} {cold : Option Nat} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {rt : Runtime} {S k : Nat} {σ : RtState}
    {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock} {ρ : Nat}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {mx : MachineData}
    {Q : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop} {st : MachineState} (h : FromEntryOf ProverAsm.Contract.Prove.EntryImage.LayoutCause cold C rt S k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx Q st) :
    FromEntry cold C rt S k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx Q st := by
  cases h with
  | build d m1 σ1 a runs at_ en cut => exact .build d m1 σ1 a runs.runs at_ en cut
  | front err => exact .front err.err
  | layout d runs h69 stop => exact .layout d runs h69 stop

variable {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)}
  {sp sq sv : FlatSec Instr ConstExpr} {Q : RtState → List (BitVec 64 × Nat) → BuildArgs → MachineData → MachineState → Prop}

/-- **`from_entry` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem from_entry_causes [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData} {n Sf Sl : Nat} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell tlsOff σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink)
    (hpath : addrOf hrkPathError ≠ 0) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho)
    (hQ : ∀ σ1 hold a m1, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps hold a m1 → BuildRest (S + 8) σ1 tb tlsOff a m1 →
      ProgramPowersAt σ1 m1.dmem → (∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ ebl ++ kbl) →
      Eventually (step1 Host.exe) (Q σ1 hold a m1) ⟨m1, Host.addrOf (k + 118)⟩) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C rt S k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx Q)
        ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hP⟩ := pool_shared h himg hZ hu hpath ht
  have hK := h.coldCaller himg hZ fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1
  obtain ⟨_, hp2⟩ := K.dropTrace
  refine ⟨cold, T, pool, wp, sc, W, ?_⟩
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (prove_head K.main hp2 hSf hfree C (headRepr_run Block) hpre.1)).bind fun st ⟨hs, hd⟩ ↦ ?_
  rcases hs with ⟨h0, hpc, hA⟩ | hs
  swap
  · exact .done _ (.front ⟨.inl hs, fun h ↦ absurd h hs.1⟩)
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (front_cut_alloc W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM h0 hA
    (powLens_of hrun hpre.1 hL hA))).bind fun st ⟨hs, hr⟩ ↦ ?_
  rcases hs with ⟨hpc, σ1, h1⟩ | ⟨hpc, he⟩ | hs
  · obtain ⟨m1, pc⟩ := st
    obtain rfl : pc = _ := hpc
    obtain ⟨a, he, hR, hpow, hfr⟩ := entry_at118 W hP hpl hG hT hb hc hpath hpre hstk hL hM hC hrun hspan h1 hstack hρ hK.late
    exact (hQ _ _ a m1 he hR hpow hfr).mono fun _ hx ↦ .build d m1 σ1 a ⟨hd, hr⟩ h1 he hx
  · exact .done _ (.front ⟨.inr ⟨hpc, d, hA, he⟩, fun _ ↦ ⟨d, hd, hr, hpc, hA, he⟩⟩)
  · exact .done _ (.layout d hd hA (hs.to hLc))

/-- **From `prove_execution`'s entry in `cpu::prove`'s run through 118 to the cuts `Q` of the build.** `hQ`: the build's run from a start at 118 that has `Entry`, `BuildRest` and
`TABLES` built. The arrival at 118 is `front_run`'s. The other ends of the run are `FrontErr` and the stops of `layout_of` and of the build.

The premises that no theorem here gives: on the image and the pool at the call `himg`, `hZ`, `hu`, `ht`, `hb`; on the linked file `K`, `hlo`, `hc`, `hpath`; on the caller `h`,
`hstk`, `hL`, `hM`, `hC`; on the run `hrun` (its rows are those of a run of `x.prog`), `hspan`, `hstack` and `hρ`; and the library (`hSf`, `hfree`). -/
theorem from_entry [CallShape] {Z H : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData} {n Sf Sl : Nat} (K : RunCode k)
    (h : SharedEntry (runRepr Block) rt tb cell tlsOff σs ms Z σ0 m0 (S + hF.P + 8) σ H x program bl e ks ebl kbl ρ mx)
    (himg : CallImage proveImageAll σ0 tb tlsOff n unit R buf cap m0) (hZ : ∀ q, Z q → ¬ InRegions proveImageAll.fixed q)
    (hu : HoleUnmapped m0.dmem) (ht : ∃ nt < 2 ^ 64, TopologyAt nt mx.dmem) (hb : TablesBuilt mx.dmem) (hc : BuildLink)
    (hpath : addrOf hrkPathError ≠ 0) (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hlo : LayoutCall rt S Sl szs secs sp sq sv)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt x.prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (hstack : program.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray) (hρ : ρ = x.rho)
    (hQ : ∀ σ1 hold a m1, Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps hold a m1 → BuildRest (S + 8) σ1 tb tlsOff a m1 →
      ProgramPowersAt σ1 m1.dmem → (∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ ebl ++ kbl) →
      Eventually (step1 Host.exe) (Q σ1 hold a m1) ⟨m1, Host.addrOf (k + 118)⟩) :
    ∃ cold T pool wp sc, WarmBaseAt cold σ mx tb tlsOff (S + hF.P + 8) 0 (fun _ ↦ False) 0 0 T pool wp cell sc ∧
      Eventually (step1 Host.exe) (FromEntry cold C rt S k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx Q)
        ⟨mx, Host.addrOf k⟩ :=
  let ⟨cold, T, pool, wp, sc, W, h⟩ := from_entry_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K h himg hZ hu ht hb hc hpath hSf hfree hlo hstk hL hM hC hrun hspan hstack hρ hQ
  ⟨cold, T, pool, wp, sc, W, h.mono fun _ ↦ FromEntryOf.main⟩

end

/-! ## At the call in Prove -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The executor's model gives a run of the input's program**: each run that `execute_with` returns has the rows and the counters of a run of `x.prog`, with fewer than `2^60`
accesses. It says more than `ProveModel.known`, which names some program. -/
@[expose] def RunsProg (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) : Prop :=
  ∀ e ks, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    (∃ (κ : Nat) (img : MemoryImage κ) (steps : Array Step), RunKnownAt x.prog img steps e program ks) ∧
      ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60

/-- **`prove_execution` in a call of Prove, from its entry to the cuts of the build** (`PacketCuts`, with the window at 1856 in them), or to `FrontErr`, or to a stop. `e` and `ks` are what `execute_with` returned. The stacks
of the build's library follow from `ProveLibraryDf`. `RunsProg` and `ValidInput` are the caller's. -/
theorem prove_execution_packets_on [CallShape] (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (hX : RunsProg C x program) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (κ : Nat) (img : MemoryImage κ) (steps : Array Step),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) hold a m1) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨⟨κ, img, steps, hrun⟩, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts B.contracts B.df (by omega) B.worker
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry (C := C) K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl fun σ' hold a m1 F R hpow _ ↦ packets_run K F hB hpow R
  exact ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, κ, img, steps, hran, hrun'⟩

/-- **`prove_execution_packets_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_packets (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (hX : RunsProg C x program) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (κ : Nat) (img : MemoryImage κ) (steps : Array Step),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps st.data
        fun σ' hold a m1 ↦ PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg st.data .r8) hold a m1) st :=
  prove_execution_packets_on K L E B hv hX A h hb

end

end

#guard_axioms entry_args118
#guard_axioms entry_at118
#guard_axioms from_entry
#guard_axioms from_entry_causes
#guard_axioms prove_execution_packets

end ProverAsm.Contract.Prove.Handoff
