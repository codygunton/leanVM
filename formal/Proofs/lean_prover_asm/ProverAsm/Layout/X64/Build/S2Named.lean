module

public import ProverAsm.Layout.X64.Build.S2Run
public import ProverAsm.Layout.X64.Build.CalleeStages
public import ProverAsm.Runtime.X64.RustAlloc

/-!
# `split_stack` (S2) with its stops named

`s2_run` takes `StopOk`: every failed allocation is a stop, with no cause. Here the stops `Stp` meet `StopOkC G`: a
failed allocation is a stop only as a failed call of the stage `G`, which the run keeps from the call to its exit.
S2's failed allocations are:

- the `malloc`s of the allocations (533 to 823), before `handle_error` at 361, 595, 635, 7599 and 7604
  (`s2a_named`);
- the `malloc` of the pairs' first block (852), before `handle_error` at 7844 (`aleg_named`);
- the windows' `__rust_alloc` (915), before `handle_error` at 7839 (`wleg_named`): a `0` answer means that its own
  `malloc` or `posix_memalign` failed (`rust_alloc_stage`, `rustAllocStage`), and the stop names that call too;
- the callees' stops: `do_reserve_and_handle` of the pairs and `ipnsort` (`ReserveS`, `SortS`).

`s2_named`: from `c339` to `c1038` or a stop of `Stp`, for any stage `G` with these calls. `s2_stage`: the build's
stage (`buildStage`), every stop a `StageStop` from `s0` with its cause, or a state that no run from `s0` reaches.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.RustAlloc (RustAllocStageSpec)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr Ss : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState} {Stp : MachineState → Prop} {G : Stage}

/-- **The windows' `__rust_alloc` is a call of the stage `G`**, `prove_execution` at `k`, `__rust_alloc` at `ka`:
its `0` answer fails because of a failed call inside it (`rustAllocStage`). -/
abbrev RustAllocIn (G : Stage) (k ka : Nat) : Prop :=
  LibSite.through rustAllocLabel (Host.addrOf (k + 916)) (rustAllocStage ka (Host.addrOf (k + 916))) VecExit ∈ G.libs

/-- **The scan's leg with the first block's failed `malloc` named** (852, before `handle_error` at 7844). -/
theorem aleg_named [StopOkC G Stp a] (hG : MallocsIn G k) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) (hW : ScanWalks) :
    ALeg Stp cold rt S σs T pool wp cell tb sc m0 a k := fun n {g} {st} hA => by
  obtain ⟨σ, hx⟩ := atB_X hA
  refine (cA_stepC (Stp := Stp) hp h hS8 hSr hmal (hW.wA n hx.2.2.1) hA).bind fun st2 hs => ?_
  rcases hs with hA' | ⟨g', hM⟩ | hJ | hst
  · exact .done _ (.inl hA')
  · obtain ⟨-, -, _, -, -, hxM, hres, hc⟩ := id hM.p
    have hG' : LibSite.c "malloc" (Host.addrOf (k + (cM1 n).i)) VecExit ∈ G.libs := hG 852 (by decide)
    refine (StopOkC.named (a := a) hG' hM.pc hc ((cM1_stepF (Stp := Stp) hp h hS8 (hW.wM1 n hxM.2.2.1)
      { hM with p := hM.p.imp fun _ h => h.1 }).mono fun _ h =>
        h.imp_right (Or.imp_right fun ⟨hf, h0⟩ => ⟨hf, by rw [← hres]; exact h0⟩))).mono fun _ h => ?_
    exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))
  · exact .done _ (.inr (.inr (.inl hJ)))
  · exact .done _ (.inr (.inr (.inr hst)))

/-- **The windows' leg with the failed `__rust_alloc` named** (915, before `handle_error` at 7839), and the failed
call inside it. -/
theorem wleg_named [StopOkC G Stp a] {ka : Nat} (hG : RustAllocIn G k ka) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hal : RustAllocStageSpec rt Sr ka) :
    WLeg Stp cold rt S σs T pool wp cell tb sc m0 a k := fun {g} {st} hA => by
  unfold RustAllocStageSpec at hal
  refine (c907_stepR (R := Stp) (E := fun m m' ↦
      (reg m' .rax = 0 → (rustAllocStage ka (retOf m)).FailedIn ⟨m, Kraken.label! rustAllocLabel⟩ ⟨m', retOf m⟩) ∧
        rspOf m' = rspOf m + 8#64 ∧
        ProverX64V3Clmul.DispKit.Runs Host.exe ⟨m, Kraken.label! rustAllocLabel⟩ ⟨m', retOf m⟩) hp h hS8 hSr
    (fun σ m hm ↦ (Spec.runs (hal σ) m hm).mono fun _ ⟨h1, h2, ⟨hA', hF⟩, hr, hR⟩ ↦ ⟨h1, h2, hA', hF, hr, hR⟩)
    w907G_ok hA).bind fun s hs => ?_
  rcases hs with ⟨g2, hA2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨-, -, _, -, -, -, h173, m1, hn1, hret1, hF, hrsp, hruns⟩ := id hA2.p
  have hc : CallRecVia Stp rustAllocLabel (Host.addrOf (k + 916))
      (rustAllocStage ka (Host.addrOf (k + 916))).FailedIn s.data := by
    unfold CallRecVia
    refine ⟨⟨m1, Kraken.label! rustAllocLabel⟩, hn1, rfl, hret1, ?_, hrsp, ?_⟩ <;> rw [← hret1]
    · exact hruns
    · exact hF
  exact StopOkC.namedVia (a := a) hG hA2.pc hc ((c916_stepF (Stp := Stp) hp h hS8 w916G_ok
    { hA2 with p := hA2.p.imp fun _ h => h.1 }).mono fun _ h =>
      h.imp_right (Or.imp_right fun ⟨hf, h0⟩ => ⟨hf, by rw [← h173]; exact h0⟩))

/-- **`split_stack` from `c339` to `c1038`** (the pad tail's dispatch), or a stop of `Stp`, every failed allocation
named (`StopOkC`): the `malloc`s of the allocations (533 to 823) and of the pairs' first block (852), the windows'
`__rust_alloc` (915) with the failed call inside it; the callees' stops are `Stp`'s by `hres` and `hsort`. -/
theorem s2_named [StopOkC G Stp a] {ka : Nat} (hG : MallocsIn G k) (hGr : RustAllocIn G k ka) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr)
    (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss)
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339 (PFAt cold rt S σs T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st :=
  have hS8 : 8 ≤ S := by omega
  s2_runL hp h hSr hSs hfree hres hsort (aleg_named hG hp h hS8 hSr hmal scan_walks)
    (wleg_named hGr hp h hS8 hSr hal) (s2a_named hG hp h hSr hmal { hA with p := PA.of_front hA.p })

/-- **The build from its start (118) to `c1038`, or to `g_powers`' publication (230)**, or a stop of `Stp`, for a pool
that is ready or not set up, every failed allocation named (`front_openC`, `s2_named`). The publication is reached only
with two threads or more and more than `4096` words. -/
theorem open_1038C [StopOkC G Stp a] {ka : Nat} (hG : MallocsIn G k) (hGr : RustAllocIn G k ka) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr)
    (hsort : SortS Stp rt Ss) :
    Eventually (step1 Host.exe) (fun e => ((∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < a.run.span ∧ AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
        (PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
            Stp e) ⟨m0, Host.addrOf (k + 118)⟩ :=
  (front_openC (Stp := Stp) (hG 186 (by decide)) hp h hSr hmal htls hplt).bind fun _ hs => by
    rcases hs with (⟨_, hA⟩ | hs) | hs
    · exact (s2_named hG hGr hp h hSr hSs hmal hal hfree hres hsort hA.wide339).mono fun _ hx => hx.imp_left .inl
    · exact .done _ (.inl (.inr hs))
    · exact .done _ (.inr hs)

/-- **The build from its start (directive 118) to `c1038`**, or a stop of `Stp`, every failed allocation named:
`g_powers`' buffer (`front_runC`), `split_stack`'s (`s2_named`). -/
theorem build_1038C [StopOkC G Stp a] {ka kt : Nat} (hG : MallocsIn G k) (hGr : RustAllocIn G k ka)
    (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (h : BuildPreAt .none rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame) (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr)
    (hres : ReserveS Stp rt Sr) (hsort : SortS Stp rt Ss) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e)
      ⟨m0, Host.addrOf (k + 118)⟩ :=
  ev_then (front_runC (Stp := Stp) (hG 186 (by decide)) hp hpT h hSr hmal htls hplt hd h40 hSd hbud) fun _ ⟨_, hA⟩ =>
    s2_named hG hGr hp h hSr hSs hmal hal hfree hres hsort hA.wide339

/-- **`split_stack` from `c339` to `c1038`, every stop named for the build's stage**: a run from `c339` comes to
`c1038`, or to a `StageStop` of `buildStage calls k ka` from `s0` with its cause (a failed `malloc` or `__rust_alloc` of the
build, or an end of a callee of the build's), or to a state that no run from `s0` reaches. `StopFacts` refutes the
panics; the reserve's and the sort's contracts are with their own ends (`ReserveE`, `SortE`). -/
theorem s2_stage {calls : List LibSite} (s0 : MachineState) (hf : StopFacts a) {ka : Nat} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr)
    (hres : ReserveE rt Sr) (hsort : SortE rt Ss)
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c339 (PFAt cold rt S σs T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PEAt cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
        StageStop (buildStage calls k ka) s0 e ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe s0 e) st :=
  haveI := named_stopOkC (G := buildStage calls k ka) (a := a) s0 hf
  s2_named (G := buildStage calls k ka) (ka := ka)
    (Stp := fun e => StageStop (buildStage calls k ka) s0 e ∨ ¬ ProverX64V3Clmul.DispKit.Runs Host.exe s0 e)
    (fun _ hd => buildStage_malloc hd) buildStage_rustAlloc hp h hSr hSs hmal hal hfree
    (ReserveS.of_sub (G := buildStage calls k ka) (a := a) reserveSub_mem hres)
    (SortS.of_sub (G := buildStage calls k ka) (a := a) sortSub_mem hsort) hA

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.s2_named
#guard_axioms ProverAsm.Layout.X64.Build.s2_stage
#guard_axioms ProverAsm.Layout.X64.Build.open_1038C
#guard_axioms ProverAsm.Layout.X64.Build.build_1038C
