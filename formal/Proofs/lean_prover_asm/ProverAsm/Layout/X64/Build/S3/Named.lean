module

public import ProverAsm.Layout.X64.Build.S3.Join
public import ProverAsm.Layout.X64.Build.S2Named

/-!
# From the build's start (118) to D3's start (1856) with its stops named (x86-64)

`build_1856` takes `StopOk`: every failed allocation is a stop, with no cause. `build_1856C` takes `StopOkC G`: a
failed allocation is a stop only as a failed call of the stage `G` (`build_1038C`). From 1038 on the build's own code
makes no allocation that may fail: the pad tail's dispatch (D2, `d2_run`) has no stop, and S3 (`s3_run`) only its
panics (`PanicOk`) and `block_lanes_into`'s stops (`BlockLanesS`), a callee of the stage.

`build_1856_stage`: the build's stage (`buildStage`), every stop a `StageStop` from the start with its cause, or a
state that no run from the start reaches. The callees' contracts are with their own ends (`ReserveE`, `SortE`,
`BlockLanesE`), which are `False` until their rows give them.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.RustAlloc (RustAllocStageSpec)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr Ss Sd : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {cd kt kj ka : Nat} {m0 : MachineData} {calls : List LibSite}

/-- **118 to 1856, every failed allocation named** (`StopOkC`): S1, D1, S2 (`build_1038C`), D2, S3. -/
theorem build_1856C {G : Stage} {Stp : MachineState → Prop} [StopOkC G Stp a] (hG : MallocsIn G cd)
    (hGr : RustAllocIn G cd ka) (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr) (hres : ReserveS Stp rt Sr)
    (hsort : SortS Stp rt Ss) (hms : MemsetSpec rt Sr) (hbl : BlockLanesS Stp rt Sr) :
    Eventually (step1 Host.exe) (At1856 Stp none rt S σ0 T pool wp cell sc a cd tb m0) ⟨m0, Host.addrOf (cd + 118)⟩ :=
  (build_1038C (Stp := Stp) hG hGr hp hpT h hSr hSs hmal htls hplt hd (by omega) hSd (by omega) hal hfree hres
    hsort).bind fun _ hx ↦ by
    rcases hx with ⟨_, hA⟩ | hx
    · refine (d2_run hp hpJ h hSr hms hd hbud hSd hA).bind fun _ hy ↦ ?_
      obtain ⟨_, hB⟩ := hy
      exact s3_run hp h hSr hbl hB
    · exact .done _ (.inr hx)

/-- **118 to 1856 for the build's stage**: a run from the start `s0` comes to 1856, or to a `StageStop` of
`buildStage calls cd ka` from `s0` with its cause, or to a state that no run from `s0` reaches. `StopFacts` refutes the
panics; the reserve's, the sort's and `block_lanes_into`'s contracts are with their own ends. -/
theorem build_1856_stage (hf : StopFacts a) (hp : NativeRustcX64.Sym.PlacedBut 1856 code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hSs : Ss + 8 ≤ S) (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr")
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hal : RustAllocStageSpec rt Sr ka) (hfree : FreeSpec rt Sr) (hres : ReserveE rt Sr)
    (hsort : SortE rt Ss) (hms : MemsetSpec rt Sr) (hbl : BlockLanesE rt Sr) :
    Eventually (step1 Host.exe) (At1856 (fun e ↦ StageStop (buildStage calls cd ka) ⟨m0, Host.addrOf (cd + 118)⟩ e) none rt
      S σ0 T pool wp cell sc a cd tb m0) ⟨m0, Host.addrOf (cd + 118)⟩ :=
  haveI := named_stopOkC (G := buildStage calls cd ka) (a := a) ⟨m0, Host.addrOf (cd + 118)⟩ hf
  untie (G := buildStage calls cd ka) (Q := fun st ↦ ∃ g, AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g st)
    (build_1856C (G := buildStage calls cd ka) (Stp := fun e ↦ StageStop (buildStage calls cd ka) ⟨m0, Host.addrOf (cd + 118)⟩ e ∨
        ¬ ProverX64V3Clmul.DispKit.Runs Host.exe ⟨m0, Host.addrOf (cd + 118)⟩ e)
      (fun _ hd ↦ buildStage_malloc hd) buildStage_rustAlloc hp hpT hpJ h hSr hSs hmal htls hplt hd hbud hSd hal hfree
      (ReserveS.of_sub (G := buildStage calls cd ka) (a := a) reserveSub_mem hres)
      (SortS.of_sub (G := buildStage calls cd ka) (a := a) sortSub_mem hsort) hms
      (BlockLanesS.of_sub (G := buildStage calls cd ka) (a := a) blockLanesSub_mem hbl))

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.build_1856C
#guard_axioms ProverAsm.Layout.X64.Build.build_1856_stage
