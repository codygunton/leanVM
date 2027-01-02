module

public import ProverAsm.Layout.X64.Build.D3.Join
public import ProverAsm.Layout.X64.Build.Back.BackRun
public import ProverAsm.Layout.X64.Build.Back.StartLen
public import ProverAsm.Layout.X64.Build.Hole
import ProverAsm.Heavy

/-!
# The build's fragment, 118 to 2656 (x86-64)

- `build_run`: from the build's start to its result (`BuildPostRtTabs`) or to a stop. `build_2009` goes to the end
  of D3's
site, `FillsRun` over the tables'
  fills (2009 to 2126), `back_run` to the end. The code itself checks that the memory's length is a power of two
  (`start_stop`).
- `BuildLibs`: the contracts that `build_run` takes at one runtime.
- `build_fragment`: the fragment with `BuildPostTabs`, so with the hole left alone, from `BuildLibs` at the runtimes
  that
own the hole's unmapped bytes.

**Supplier.** `FillsRun`, the walk of the tables' fills, is `S4.fills_run`, under `Contract.Layout.TableFill.FillsSpec`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Runtime (holeRt memcpy_hole memset_hole)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
    ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- **The tables' fills** (S4, 2009 to 2126), from D3's end to the facts that the back part starts from, or to a stop
in `Stp`.
The start may be at another runtime `rt₀`. -/
def FillsRun [Host] (Stp : MachineState → Prop) (rt : Runtime) (S cd : Nat) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop :=
  ∀ rt₀ Q σ0 a m0 st, (∃ κ, a.mem.len = 2 ^ κ) → TausFit a.layout → StopOk Stp a → a.LanesHeld →
    BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0 →
      At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0
      st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ g, AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st') st

/-- **The tables' fills with their stops named**: `FillsRun` for stops that refute the panics (`PanicOk`) but need
not hold a failed allocation; the fills' callees' stops are in `Stp` by the supplier's contracts (`S4.fills_runP`). -/
def FillsRunP [Host] (Stp : MachineState → Prop) (rt : Runtime) (S cd : Nat) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop :=
  ∀ rt₀ Q σ0 a m0 st, (∃ κ, a.mem.len = 2 ^ κ) → TausFit a.layout → PanicOk Stp a → a.LanesHeld →
    BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0 →
      At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st →
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ g, AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st') st

/-- **The code that the build's fragment runs**: `prove_execution`'s at `cd`, and the jobs' closures. -/
structure BuildCode [Host] (cd kt kj kR kL kLin kc km : Nat) : Prop where
  main : Placed code cd
  gPowers : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt
  padTail : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj
  run : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR
  lanes : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL
  linear : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin
  counters : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc
  memory : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km

/-- **`BuildCode` at a host where `prove_execution` is placed but for its directive `c`** (`PlacedBut`), for the stretch that ends at `c`. -/
structure BuildCodeBut [Host] (c cd kt kj kR kL kLin kc km : Nat) : Prop where
  main : PlacedBut c code cd
  gPowers : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt
  padTail : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj
  run : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR
  lanes : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL
  linear : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin
  counters : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc
  memory : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km

theorem BuildCode.but [Host] {cd kt kj kR kL kLin kc km : Nat} (h : BuildCode cd kt kj kR kL kLin kc km) (c : Nat) : BuildCodeBut c cd kt kj kR kL kLin kc km :=
  ⟨h.main.but, h.gPowers, h.padTail, h.run, h.lanes, h.linear, h.counters, h.memory⟩

/-- **The stacks of the build's callees** within the `S` bytes below its frame: the runtime's functions `Sr`, `ipnsort`
`Ss`, `drain` `Sd` with a claim's `S2`, the memory's `memcpy` `Sm`. -/
structure BuildStacks (rt : Runtime) (S Sr Ss Sd S2 Sm : Nat) : Prop where
  lib : Sr + 8 ≤ S
  sort : Ss + 8 ≤ S
  copy : Sm + 488 ≤ S
  budget : rt.budget ≤ S2
  claim : S2 + 2728 ≤ Sd
  drain : Sd + drainFrame + 8 ≤ S
  job : Sd + 768 ≤ S
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328

/-- **The contracts that the build's fragment takes** at the runtime `rt`, the stops of its callees in `Stp`. -/
structure BuildLibs [Host] (Stp : MachineState → Prop) (rt : Runtime) (S Sr Ss Sd : Nat) (cd T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) : Prop where
  malloc : MallocSpec rt Sr
  tls : TlsGetAddrSpec rt Sr tb
  drain : DrainSpecMachine rt Sd cell sc.off
  lone : LoneLib rt (sc.tbs 0)
  alloc : RustAllocSpec rt Sr
  free : FreeSpec rt Sr
  reserve : ReserveS Stp rt Sr
  sort : SortS Stp rt Ss
  blockLanes : BlockLanesS Stp rt Sr
  fills : FillsRun Stp rt S cd T pool wp cell tb sc

end

public section

variable [Host] {rt : Runtime} {S Sr Ss Sd S2 Sm : Nat} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {cd kt kj kR kL kLin kc km : Nat}

/-- **118 to 2656**: the build's fragment, to its result or to a stop in `Stp`. -/
theorem build_run {Stp : MachineState → Prop} (hc : BuildCode cd kt kj kR kL kLin kc km) (hs : BuildStacks rt S Sr Ss Sd S2 Sm)
    (hl : BuildLibs Stp rt S Sr Ss Sd cd T pool wp cell tb sc) (hplt : PltJmp "__tls_get_addr") (hms : MemsetSpec rt Sr)
    (hcpy : MemcpySpec rt Sr)
    (hcpyM : MemcpySpec rt Sm) {σ0 : RtState} {a : BuildArgs} [hst : StopOk Stp a] {m0 : MachineData} (h : BuildPreAt .none rt S σ0 T pool wp
    cell tb sc
    proveBuildLoc a m0) (hτ : TausFit a.layout) (hL : a.LanesHeld) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      st'.pc = Host.addrOf (cd + 2656) ∧ BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st'.data)
          ⟨m0, Host.addrOf (cd + 118)⟩ := by
  obtain ⟨lib, sort, copy, budget, claim, drain, job, linear⟩ := hs
  by_cases hκ : ∃ κ, a.mem.len = 2 ^ κ
  · obtain ⟨κ, hκ⟩ := hκ
    refine (build_2009 (Stp := Stp) hc.main hc.gPowers hc.padTail hc.run hc.lanes hc.linear h hL lib sort hl.malloc
        hl.tls hplt hl.drain
        budget claim job drain linear
      hl.lone hl.alloc hl.free hl.reserve hl.sort hms hl.blockLanes).bind fun s1
          ⟨Q, h1⟩ ↦ ?_
    refine (hl.fills rt Q σ0 a m0 s1 ⟨κ, hκ⟩ hτ hst hL h h1).bind fun s2 h2 ↦ ?_
    rcases h2 with h2 | ⟨g, h2⟩
    · exact .done _ (.inl h2)
    exact (back_run (Stp := Stp) hc.main hc.memory hc.counters h hl.drain (by omega) drain lib copy hl.free hcpy
        hcpyM hκ h2).mono
      fun _ hx ↦ hx.imp id fun hx ↦ ⟨hx.1, hx.2.1⟩
  · exact (start_stop hc.main h (by omega) hκ).mono fun _ hx ↦ .inl (hst.panic.elim (fun hf ↦ absurd hf.memLen hκ) fun hs ↦ hs _ hx)

/-- **The build's fragment leaves the hole alone**: `BuildPostTabs` at `rt`, from the contracts at the runtimes that own
the
hole's unmapped bytes. -/
theorem build_fragment (hc : BuildCode cd kt kj kR kL kLin kc km) (hs : BuildStacks rt S Sr Ss Sd S2 Sm)
    (hl : ∀ d0, BuildLibs AtStop (holeRt rt d0) S Sr Ss Sd cd T pool wp cell tb sc) (hplt : PltJmp "__tls_get_addr")
    (hms : MemsetSpec rt Sr)
    (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (σ : RtState) (a : BuildArgs)
    (hτ : TausFit a.layout) (hL : a.LanesHeld) :
    FragmentOrStop (Host.addrOf (cd + 118)) (Host.addrOf (cd + 2656)) (BuildPreAt .none rt S σ T pool wp cell tb sc
        proveBuildLoc a)
      (BuildPostTabs rt S σ T pool wp cell tb sc proveBuildLoc a) :=
  build_hole (by have := hs.lib; omega) σ a
    (fun d0 _ _ ha hl' _ hm ↦ (build_run (rt := holeRt rt d0) hc ⟨hs.lib, hs.sort, hs.copy, hs.budget, hs.claim,
    hs.drain,
    hs.job, hs.linear⟩ (hl d0) hplt (memset_hole hms) (memcpy_hole hcpy)
      (memcpy_hole hcpyM) hm (ha ▸ hτ) (hl' hL)).mono
      fun _ hx ↦ hx.symm)

end

#guard_axioms build_run
#guard_axioms build_fragment

end ProverAsm.Layout.X64.Build
