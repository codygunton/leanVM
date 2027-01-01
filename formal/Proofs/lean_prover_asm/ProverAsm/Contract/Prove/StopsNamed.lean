module

public import ProverAsm.Contract.Prove.WarmBuild
public import ProverAsm.Contract.Prove.WarmEnd
public import ProverAsm.Contract.Prove.WarmReturn
public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Layout.X64.Build.NamedRun
public import ProverAsm.Layout.X64.Build.S4.Fills
public import ProverAsm.Layout.X64.Build.CalleeEnds
public import ProverAsm.Layout.X64.Tables.KeccakPadding
import ProverAsm.Heavy

/-!
# C7.08:stopsAfter1856, part 1: the build from 118 to 2656 with its stops named

`WarmStart.stage` ends at 2656 or at a failed allocation (`FailStop`), with no cause. `WarmStart.named_of` ends at 2656
or at a named stop of the build's stage (`buildStage`, `StageStop`) from the start:

- the build's own failed allocations (118 to 1038, `build_1038C`): a `malloc` or `__rust_alloc` of the stage answered
  `0`, and the run is at its `handle_error`;
- a callee's stops, as its own ends (`StageStop.sub`). After 1856 the build's own code makes no allocation that may
  fail and its `resume_unwind`s are refuted by the drain contract, so every stop there is a callee's or a claim's;
- a claim's stop in `witness::run`'s dispatch (`StageStop.claim`): one of its two `calloc`s failed (`runCalls`).

**The callees.** A callee's ends are its row's, and its contract in the form with its own ends is a hypothesis
of `WarmStart.named_of`:

- `ReserveE`: `do_reserve_and_handle` of `split_stack`'s pairs (`reserveSub`: `finish_grow`'s failed `malloc` or
  `realloc`), proved from the code (`ReserveE.of_placed`);
- `SortE`: `ipnsort` (`sortSub`), which stops nowhere, proved (`SortE.of_placed`);
- `PaddingE`: the tables' `padding` functions (`paddingSubs`: their failed `calloc`), proved (`PaddingE.of_placed`);
- `BlockLanesE`: `block_lanes_into` (`blockLanesSub`: its failed `malloc` or `calloc`), proved
  (`BlockLanesE.of_placed`).

`WarmStart.named` discharges them from the placed code: it has no open premise on a stop. At 2656 it gives the post of the build; `stopsAfter1856_placed` gives the columns, the trace and the seed from it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
  ProverAsm.Layout.X64.Build.S3
open ProverAsm.Runtime.X64.RustAlloc (RustAllocStageSpec rust_alloc_stage)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverAsm.Model.Witness.Columns ProverAsm.Contract.Bus.LayoutDrop
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.DispKit (Runs)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

/-- The tables' `padding` functions' contract with their own ends (`paddingSubs`). -/
def PaddingE [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ,
    SpecE (paddingSub v.padding) (PaddingPre rt S σ kind) (PaddingKeptPost rt S σ kind)

end

public section

variable [Host] {rt : Runtime} {S Sr Ss Sd Sf Sm : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat}
  {pool wp : BitVec 64} {sc : Scratches} {m : MachineData} {cd kt kj ka kc km : Nat}
  {G : Stage} {Stp : MachineState → Prop}

/-- The padding functions' contract with their ends gives it with the stops `Stp` of a stage that lists them. -/
theorem PaddingS.of_sub [StopOkC G Stp a]
    (hd : ∀ p ∈ tableKinds, paddingSub p.1.padding ∈ G.subs) (h : PaddingE rt S) : S4.PaddingS Stp rt S :=
  fun v kind hv σ m hm ↦ StopOkC.spec (G := G) (a := a) (hd _ hv) (h v kind hv σ) m hm

/-- **The padding functions with their own ends**, from their placed code (`FillsCode`) and `calloc`'s contract: a
stop is their `calloc` answering `0`, then `handle_error`. -/
theorem PaddingE.of_placed {Sc : Nat} (hfc : S4.FillsCode) (hcal : CallocSpec rt Sc) (hS : Sc + 512 ≤ S) :
    PaddingE rt S := by
  obtain ⟨⟨_, p3⟩, ⟨_, p4⟩, ⟨_, p2⟩, ⟨_, p5⟩, ⟨_, p1⟩⟩ := hfc.pad
  intro v kind hv σ m hm
  exact (ProverAsm.Layout.X64.Tables.paddingSpecN p3 p4 p2 p5 p1 hcal hS v kind hv σ m hm).mono fun _ h ↦
    h.imp_right fun ⟨hf, e, ha⟩ ↦ ⟨e, .lib List.mem_cons_self hf ha⟩

/-- **118 to 2656 from the start, with the cuts at 1856, 2009 and 2624, every stop in `Stp` named** (`StopOkC G`):
the build's failed allocations, D3's site's stops (`SiteNamed`), the fills' (`FillsRunP`), the callees' (`ReserveS`,
`SortS`, `BlockLanesS`). The libraries' contracts of 118 to 1856 are at `Sr`, of 2009 to 2656 at `Sf`. -/
theorem build_nestedC [StopOkC G Stp a] {cell : BitVec 64}
    (h : BuildPreAt none rt S σ T pool wp cell tb sc proveBuildLoc a m) (hL : a.LanesHeld) (hf : StopFacts a)
    (hP : PoolPlaced σ T pool wp cell sc m.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem)
    (hG : MallocsIn G cd) (hGr : RustAllocIn G cd ka)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss) (hbl : BlockLanesS Stp rt Sr)
    (hSf : Sf + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfreeF : FreeSpec rt Sf) (hcpy : MemcpySpec rt Sf)
    (hcpyM : MemcpySpec rt Sm) (hτ : TausFit a.layout) (hsite : SiteNamed Stp rt S σ T pool wp cell sc a cd tb m)
    (hfills : FillsRunP Stp rt S cd T pool wp cell tb sc) :
    Eventually (step1 Host.exe) (fun cut ↦ Stp cut ∨ (cut.pc = Host.addrOf (cd + 1856) ∧
      (∃ σw, StateWindow rt S σ σw T pool wp cell tb sc a m cut.data) ∧
      Eventually (step1 Host.exe) (fun joined ↦ Stp joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
        KsAt joined.data.dmem (windowBase cut.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
          Exec2624 rt S a (stackQ cut.data) mid.data ∧
          Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
            BuildPostRtTabs rt S σ T pool wp cell tb sc proveBuildLoc a m stop.data ∧
            StackAt (stackQ cut.data) stop.data) mid)) joined)) cut))
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (build_1856C (Stp := Stp) hG hGr hp hpT hpJ h hSr hSs hmal htls hplt hd (by omega) hSd hal hfree hres hsort
    hms hbl).mono fun st hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · obtain ⟨σw, W⟩ := state_window h hL (by omega) hP hpl hA
    obtain ⟨k, hk⟩ := hf.memLen
    exact .inr ⟨hA.pc, ⟨σw, W⟩, nested_runC hp hpC hpM h hL hd hbud hSd hSf hSm hfreeF hcpy hcpyM hk hτ hsite
      hfills hA W⟩
  · exact .inl hx

/-- **118 to 2656 with a ready pool, each stop named, from the callees' ends**: at 2656 the post of the build and the window `cut` at 1856 that the run had, or a named stop of the build's
stage (`buildStage`) from the start, in the place of any failed allocation. The callees' contracts are with their own ends, at the runtime
that owns the hole's unmapped bytes (`holeRt`): `ReserveE`, `BlockLanesE` at `Sc`, `SortE` at `Ss`, `PaddingE` at
`Sp`. The stage's dispatch is `witness::run`'s, placed at `kR`. The libraries'
contracts of 118 to 1856 are taken at `Sc`, above `ColdLibsDf`'s `Sr`. -/
theorem WarmStart.named_of {Sr Sd S2 Sm Si Sc Ss Sp kR kL kn : Nat}
    (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode)
    (hSc : Sr + 16 ≤ Sc) (hSc8 : Sc + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hSp : Sp + 8 ≤ S)
    (hres : ReserveE (holeRt rt m.dmem) Sc) (hsort : SortE (holeRt rt m.dmem) Ss)
    (hbl : BlockLanesE (holeRt rt m.dmem) Sc) (hpad : PaddingE (holeRt rt m.dmem) Sp) :
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ cut, (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut) ∧
        BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ cut) st.data)) ⟨m, Host.addrOf (cd + 118)⟩ := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hf' : StopFacts ((onFoot a m).mappedIn m.dmem) :=
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  have hP := F.placed
  have hτ : TausFit a.layout := by
    have h := F.admitted
    rw [F.layout] at h ⊢
    exact tausFit_of_layoutOf h
  have hdr : DrainSpecMachine (holeRt rt m.dmem) Sd (tb + addrOf workerIdDtpoffLabel) sc.off := by
    rw [F.offEq]; exact drainSpec_hole C.drain
  have := named_stopOkC (G := buildStage (runCalls kR) cd ka) (a := (onFoot a m).mappedIn m.dmem) ⟨m, Host.addrOf (cd + 118)⟩ hf'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt m.dmem).budget) (Sd := Sd) C.fillB C.fillS
  have hfills := S4.fills_run_ofP hcode.main hfc (fun e ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ e ∨
      ¬ Runs Host.exe ⟨m, Host.addrOf (cd + 118)⟩ e) (rt := holeRt rt m.dmem) (Sr := Sr) (Sp := Sp) (Sd := Sd)
    (Sf := S - 8) (T := T) (pool := pool) (wp := wp) (cell := tb + addrOf workerIdDtpoffLabel) (tb := tb) (sc := sc)
    (by have := C.fillL; omega) hSp (by have := C.fillD; omega) (by have := C.fillL; omega) b1 b2 b3 b4 b5 b6 b7
    (free_hole C.free) (memcpy_hole C.memcpy) (tls_get_addr_hole C.tls) C.plt
    (C.mem.of_inv fun _ d ⟨σ0, e, h1, _⟩ ↦ ⟨σ0, d, h1, fun q hq ↦ ⟨by rw [e]; exact .inl hq, rfl⟩⟩) hdr
    (PaddingS.of_sub (G := buildStage (runCalls kR) cd ka) (a := (onFoot a m).mappedIn m.dmem)
      (fun _ hp ↦ buildStage_padding (List.of_mem_zip (show _ ∈ ProverAsm.Statement.Build.X64.tableVtables.zip _ from hp)).1) hpad) (cd := cd)
  have E := build_nestedC (G := buildStage (runCalls kR) cd ka) (rt := holeRt rt m.dmem) (σ := withHole σ m.dmem)
    (a := (onFoot a m).mappedIn m.dmem) (buildPre_hole F.eight F.buildPre) hL hf'
    ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩
    (fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩)
    (fun _ hd ↦ buildStage_malloc hd) buildStage_rustAlloc hcode.main hcode.gPowers hcode.padTail hcode.counters
    hcode.memory hSc8 hSs (malloc_hole (C.malloc.up (by omega))) (tls_get_addr_hole (C.tls.up (by omega))) C.plt hdr
    (by have := C.fillB; omega) (by have := C.fillD; omega)
    (rust_alloc_stage hpA (malloc_hole (C.malloc.up (by omega))) (posix_memalign_hole C.aligned) hSc)
    (free_hole (C.free.up (by omega))) (memset_hole (C.memset.up (by omega)))
    (ReserveS.of_sub (G := buildStage (runCalls kR) cd ka) (a := (onFoot a m).mappedIn m.dmem) reserveSub_mem hres)
    (SortS.of_sub (G := buildStage (runCalls kR) cd ka) (a := (onFoot a m).mappedIn m.dmem) sortSub_mem hsort)
    (BlockLanesS.of_sub (G := buildStage (runCalls kR) cd ka) (a := (onFoot a m).mappedIn m.dmem) blockLanesSub_mem hbl)
    (by have := C.fillL; omega) C.copyM (free_hole C.free) (memcpy_hole C.memcpy) (memcpy_hole C.memcpyM) hτ
    (site_namedC (G := buildStage (runCalls kR) cd ka) buildStage_run hcode.main hcode.run hcode.lanes hcode.linear
      (buildPre_hole F.eight F.buildPre) hL hdr C.budget C.claim (by have := C.fillD; have : drainFrame = 128 := rfl; omega) C.linear
      (loneLib_hole (F.tbs.symm ▸ C.lone))) hfills
  refine (ProverAsm.Layout.X64.Build.untie (G := buildStage (runCalls kR) cd ka)
      (Q := fun st ↦ st.pc = Host.addrOf (cd + 2656) ∧ ∃ cut, (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut) ∧
        BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ cut) st.data) ?_).mono fun _ hx ↦ hx.symm
  refine E.bind fun cut hcut ↦ ?_
  rcases hcut with hcut | ⟨-, ⟨_, hw⟩, hcut⟩
  · exact .done _ (.inr hcut)
  refine hcut.bind fun st hst ↦ ?_
  rcases hst with hst | ⟨-, -, hst⟩
  · exact .done _ (.inr hst)
  refine hst.bind fun mid hmid ↦ ?_
  rcases hmid with hmid | ⟨-, -, hmid⟩
  · exact .done _ (.inr hmid)
  exact hmid.mono fun e ⟨hpc, hE, hQ⟩ ↦ .inl ⟨hpc, _, window_unhole hw, buildPost_unhole hE, hQ⟩

/-- **118 to 2656 with a ready pool, each stop named, from the placed code.** `WarmStart.named_of` with `ReserveE`,
`SortE`, `BlockLanesE` and `PaddingE` proved from the placed callees (`Callees1856`, the tables' `padding` functions
in `FillsCode`) and the allocator's contracts: the reserve's stops are `finish_grow`'s failed `malloc` or `realloc`,
`block_lanes_into`'s its failed `malloc` or `calloc`, the paddings' their failed `calloc`, and the sort has none. The reserve and `block_lanes_into` take their stack at `Sc`: 128 bytes
above the allocator's `Sr`, and 1,400 above `block_lanes_into`'s callees' `Sl`; the paddings at `Sp`, 512 above
`Sr`; the sort at `Ss`, at least 13,696 bytes. -/
theorem WarmStart.named {Sr Sd S2 Sm Si Sc Ss Sp Sl kR kL kn kr kf kb kl : Nat}
    (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode)
    (hcs : Callees1856 kr kf kb kl kn)
    (hSc : Sr + 128 ≤ Sc) (hSc8 : Sc + 8 ≤ S) (hSo : 13696 ≤ Ss) (hSs : Ss + 8 ≤ S) (hSpr : Sr + 512 ≤ Sp)
    (hSp : Sp + 8 ≤ S) (hSlr : Sr ≤ Sl) (hSl : Sl + 1400 ≤ Sc)
    (hSln : ProverAsm.Statement.Keccak.linearStack ≤ Sl) (hSl744 : 744 ≤ Sl) :
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ cut, (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut) ∧
        BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m st.data ∧ StackAt (stackQ cut) st.data)) ⟨m, Host.addrOf (cd + 118)⟩ :=
  F.named_of hL hspan C hcode hpA hfc (by omega) hSc8 hSs hSp
    (ReserveE.of_placed hcs.reserve hcs.grow (malloc_hole C.malloc) (realloc_hole C.realloc) hSc)
    (SortE.of_placed hcs.sort hSo)
    (BlockLanesE.of_placed hcs.blockLanes hcs.lanes hcs.linear (malloc_hole (C.malloc.up hSlr))
      (calloc_hole (C.calloc.up hSlr)) (free_hole (C.free.up hSlr)) hSl hSln hSl744)
    (PaddingE.of_placed hfc (calloc_hole C.calloc) hSpr)


/-- **C7.08:stopsAfter1856, part 1, with the callees' ends from their code**: `WarmStart.named` with the layout's columns, the trace and the transcript's seed at 2656. -/
theorem stopsAfter1856_placed {Sr Sd S2 Sm Si Sc Ss Sp Sl kR kL kn kr kf kb kl : Nat}
    (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode)
    (hcs : Callees1856 kr kf kb kl kn)
    {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}
    (hs : SeedIn S σ T pool wp tb sc iv pi w m)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) (hh : Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56))
    (hSc : Sr + 128 ≤ Sc) (hSc8 : Sc + 8 ≤ S) (hSo : 13696 ≤ Ss) (hSs : Ss + 8 ≤ S) (hSpr : Sr + 512 ≤ Sp)
    (hSp : Sp + 8 ≤ S) (hSlr : Sr ≤ Sl) (hSl : Sl + 1400 ≤ Sc)
    (hSln : ProverAsm.Statement.Keccak.linearStack ≤ Sl) (hSl744 : 744 ≤ Sl) :
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' lines W,
        EndAt rt S σ σ' T pool wp tb tlsOff { sc with lines := lines } a W Q iv pi w hold
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) { sc with lines := lines } a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (F.named hL hspan C hcode hpA hfc hcs hSc hSc8 hSo hSs hSpr hSp hSlr hSl hSln hSl744).mono fun st h ↦ h.imp_right fun ⟨hpc, cut, _, hE, hQ⟩ ↦ ⟨hpc, ?_⟩
  obtain ⟨σ', lines, W, E, D⟩ := F.endAt_of_post hE hQ hs hrate hh hlt
  exact ⟨_, σ', lines, W, E, D, hE.2⟩

end

#guard_axioms PaddingS.of_sub
#guard_axioms PaddingE.of_placed
#guard_axioms stopsAfter1856_placed
#guard_axioms build_nestedC
#guard_axioms WarmStart.named

end ProverAsm.Contract.Prove.EntryImage
