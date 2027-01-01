module

public import ProverAsm.Contract.Prove.WarmWindow
public import ProverAsm.Layout.X64.Build.Nested
public import ProverAsm.Layout.X64.Build.Hole
public import ProverX64V3Clmul.Runtime.HoleDrain
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 for a pool that is set up, with its cuts kept

`WarmStart.nested`: from a warm start the machine reaches 1856 with the window of the KECCAK states ready; from there
2009 with the steps' lanes in that window; from there 2656 with the build's result, whose committed stack is the buffer
of 1856 with its length (`StackAt`), and which leaves the hole alone (`HoleKept`, in `BuildPostTabs`). The only stop
is a
failed allocation (`FailStop`).

The table fills are a premise here (`FillsRun`); `WarmStart.build` (`WarmBuild.lean`) has them for the placed tables.

**Open.** A `WarmStart` at 118, the contracts of the library and of the pool's drain; a pool that is not set up yet.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
  ProverAsm.Layout.X64.Build.S3
open ProverAsm.Model.Witness.Columns
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **118 to 2656 from the start, with the cuts at 1856, 2009 and 2624.** `hpad`, `hbud`: as in `build_cut`.
`hS2` to `hlin`: the stacks of the padding claims after 1856, of the pool's jobs and of the memory's copies. `Lo`: the
library at the budget of a claim. -/
theorem build_nested {cell : BitVec 64} (h : BuildPreAt none rt S σ T pool wp cell tb sc proveBuildLoc a m)
    (hL : a.LanesHeld) (hf : StopFacts a)
    (hP : PoolPlaced σ T pool wp cell sc m.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2)
    (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hSj : Sd + 768 ≤ S) (hSm : Sm + 488 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hτ : TausFit a.layout)
    (hfills : FillsRun FailStop rt S cd T pool wp cell tb sc) :
    Eventually (step1 Host.exe) (fun cut ↦ FailStop cut ∨ (cut.pc = Host.addrOf (cd + 1856) ∧
      (∃ σw, StateWindow rt S σ σw T pool wp cell tb sc a m cut.data) ∧
      Eventually (step1 Host.exe) (fun joined ↦ FailStop joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
        KsAt joined.data.dmem (windowBase cut.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Eventually (step1 Host.exe) (fun mid ↦ FailStop mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
          Exec2624 rt S a (stackQ cut.data) mid.data ∧
          Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
            BuildPostRtTabs rt S σ T pool wp cell tb sc proveBuildLoc a m stop.data ∧
            StackAt (stackQ cut.data) stop.data) mid)) joined)) cut))
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (build_cut h hf hp hpT hpJ hpA hc hpad hmal hcal hre hpos hfree hms htls hplt hd (by omega) hSd).mono
    fun st hx ↦ ?_
  rcases hx with ⟨g, hA⟩ | hx
  · obtain ⟨σw, W⟩ := state_window h hL (by omega) hP hpl hA
    obtain ⟨k, hk⟩ := hf.memLen
    have := StopOk.failStop hf
    exact .inr ⟨hA.pc, ⟨σw, W⟩, nested_run (S2 := S2) hp hpR hpL hc.linear hpC hpM h hL hd hbud hS2 hSj hSd (by omega)
        hSm
      hlin Lo hfree hcpy hcpyM hk hτ hfills hA W⟩
  · exact .inl hx

/-- **The window at `rt`**, from the one with the hole owned. -/
theorem window_unhole {cell : BitVec 64} {d0 : DataMem} {σw : RtState} {m' : MachineData}
    (h : StateWindow (holeRt rt d0) S (withHole σ d0) σw T pool wp cell tb sc (a.mappedIn d0) m m') :
    ∃ σ1, StateWindow rt S σ σ1 T pool wp cell tb sc a m m' := by
  obtain ⟨σ1, rfl, hr, -⟩ := rtPre_hole h.runtime
  exact ⟨σ1, { h with
    runtime := hr
    frame := { h.frame with own := fun i hi ↦ not_own_of_withHole (h.frame.own i hi) }
    ready := poolReady_unhole h.ready
    places := fun hT ↦ ⟨(h.places hT).start, (h.places hT).lines, (h.places hT).cells, (h.places hT).words⟩
    placed := ⟨h.placed.scratch, h.placed.starts, h.placed.tables, h.placed.buffers⟩ }⟩

/-- **The library at a claim's budget, with the hole owned.** -/
theorem loneLib_hole {d0 : DataMem} {t : BitVec 64} (L : LoneLib rt t) : LoneLib (holeRt rt d0) t :=
  ⟨L.mem.of_inv fun _ d ⟨σ0, e, h1, _⟩ ↦ ⟨σ0, d, h1, fun q hq ↦ ⟨by rw [e]; exact .inl hq, rfl⟩⟩, L.plt, tls_get_addr_hole L.tls, cxa_thread_atexit_hole L.cxa, posix_memalign_hole L.memalign,
    malloc_hole L.malloc, calloc_hole L.calloc, free_hole L.free, realloc_hole L.realloc⟩

/-- **118 to 2656 for a warm start, with the cuts at 1856, 2009 and 2624**, the hole left alone (`HoleKept`, in
`BuildPostTabs`). The premises are those of `build_nested`; the table fills are taken at the runtimes that own the
hole's
unmapped bytes. -/
theorem WarmStart.nested (F : WarmStart rt S σ tb tlsOff prog img steps a T pool wp sc m) (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hc : Callees1856 kr kf kb kl kn)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) tlsOff) (hbud : rt.budget ≤ S2)
    (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hSj : Sd + 768 ≤ S) (hSm : Sm + 488 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0))
    (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm)
    (hfills : ∀ d0, FillsRun FailStop (holeRt rt d0) S cd T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc) :
    Eventually (step1 Host.exe) (fun cut ↦ FailStop cut ∨ (cut.pc = Host.addrOf (cd + 1856) ∧
      (∃ σw, StateWindow rt S σ σw T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m cut.data) ∧
      Eventually (step1 Host.exe) (fun joined ↦ FailStop joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
        KsAt joined.data.dmem (windowBase cut.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
        Eventually (step1 Host.exe) (fun mid ↦ FailStop mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
          Exec2624 rt S a (stackQ cut.data) mid.data ∧
          Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
            BuildPostTabs rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m
              stop.data ∧ StackAt (stackQ cut.data) stop.data) mid)) joined)) cut))
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hP := F.placed
  have hτ : TausFit a.layout := by
    have h := F.admitted
    rw [F.layout] at h ⊢
    exact tausFit_of_layoutOf h
  refine (build_nested (rt := holeRt rt m.dmem) (σ := withHole σ m.dmem) (a := (onFoot a m).mappedIn m.dmem) (S2 := S2)
    (Sm := Sm) (buildPre_hole F.eight F.buildPre) hL
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory,
    hf.ops⟩
    ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩
    (fun hT ↦ ⟨(F.places hT).start, (F.places hT).lines, (F.places hT).cells, (F.places hT).words⟩) hp hpT hpJ hpA hc hpR hpL hpC hpM hpad
    (malloc_hole hmal) (calloc_hole hcal) (realloc_hole hre) (posix_memalign_hole hpos) (free_hole hfree) (memset_hole hms)
    (tls_get_addr_hole htls) hplt (by rw [F.offEq]; exact drainSpec_hole hd) hbud hS2 hSd hSj hSm hlin (loneLib_hole Lo)
    (memcpy_hole hcpy) (memcpy_hole hcpyM) hτ (hfills _)).mono fun _ hx ↦ hx.imp_right fun ⟨h1, ⟨_, h2⟩, h3⟩ ↦
      ⟨h1, window_unhole h2, h3.mono fun _ hx ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦
        ⟨h1, h2, h3.mono fun _ hx ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦
          ⟨h1, h2.unhole, h3.mono fun _ ⟨h4, h5, h6⟩ ↦ ⟨h4, buildPost_unhole h5, h6⟩⟩⟩⟩

end

#guard_axioms build_nested
#guard_axioms WarmStart.nested

end ProverAsm.Contract.Prove.EntryImage
