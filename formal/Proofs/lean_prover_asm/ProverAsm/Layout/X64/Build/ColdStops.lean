module

public import ProverAsm.Layout.X64.Build.D1Cold
public import ProverAsm.Layout.X64.Build.Front
public import ProverAsm.Contract.Prove.ColdEnv

/-!
# `g_powers`' cold route (118 to 339) with its stops named

On the cold route the build starts with no pool: `g_powers`' dispatch (D1) sets `POOL` up. Its stops are named by
`coldPowersStage k` (`StageStop`), each with its cause:

- `g_powers`' buffer: `malloc` (186) answered `0`, and the run is at `raw_vec::handle_error` (7571);
- `TOPOLOGY`'s setup (`⟨topologyInitLabel, TopologyInitEnd AtStop⟩`): an end of the setup's contract;
- `POOL`'s setup (`⟨poolInitLabel, PoolInitEnd⟩`): a named end of the setup entered on the run;
- the claims of `g_powers`' dispatch (`claimsSite`, `drain`, 271): open (`False`) until a claims end definition exists.

The panics of the shared dispatch code (177, 1289 to 1394, 7243) are refuted by `StopFacts` (`named_stopOkC`), and
`drain`'s contract (`DrainSpecMachine`) returns.

- `PoolEndIn.stageStop`, `PoolStopIn.stageStop`, `ColdEndStop.named`: main's stops inside `POOL`'s setup
  (`PoolStopInOf` of `PoolStopFrom`) are named stops of any stage that lists `POOL`'s setup;
- `poolInitIn_named`: `POOL`'s setup with its ends named, or at a state that no run from `s0` reaches;
- `cold_339C`: 118 to 339 with no pool, the stops `Stp` with the failed allocation's call (`StopOkC`);
- `cold_339_named`: the same with the stops of `coldPowersStage k`, and no other.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.DispKit (Runs PoolEndIn PoolInitIn PoolInitEnds)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The claims of a dispatch**, at `drain`'s call `c`, with the ends `Worker c st`. A claim that fails runs on a
worker: `raw_vec::handle_error` goes on to `handle_alloc_error`, which aborts on that thread, and only a panic comes
back to the caller (through `drain`'s `resume_unwind`, which is no named stop). So `Worker c st` is to say that a
worker of the dispatch entered at `c` stands at a named failed call of its claim, in a state `st` of its own thread, as
`PoolInitEnd.start` says it of a new thread. That definition is to come from the claims' stage (the callees of the
dispatch's closure, C7.05 to C7.07 and C12.13) and the thread model of the pool (`Spawn`); until it exists the ends
are `False`. -/
def claimsSite (Worker : MachineState → MachineState → Prop) : SubSite := ⟨ProverAsm.Runtime.drainLabel, Worker⟩

/-- **`TOPOLOGY`'s setup with the ends of its contract** (`TopologyInitEnd`, its stops the stop entries). -/
def topoSite [Host] : SubSite := ⟨topologyInitLabel, fun _ st ↦ TopologyInitEnd AtStop st⟩

/-- **The cold route's stage**, for `prove_execution` placed at `k`: `g_powers`' buffer (`malloc` at 186, returning to
187, then `handle_error`); `TOPOLOGY`'s setup with the ends of its contract (`topoSite`); `POOL`'s setup with its named
ends (`PoolInitEnd`); the claims of `g_powers`' dispatch, open until a claims end definition exists. -/
def coldPowersStage [Host] (k : Nat) : Stage where
  libs := [LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit]
  subs := [topoSite, ⟨poolInitLabel, PoolInitEnd⟩, claimsSite fun _ _ ↦ False]

end

public section

variable [Host] {G : Stage} {rt : Runtime} {Si : Nat} {tb : BitVec 64} {off : Nat} {s0 st : MachineState}

theorem coldPowersStage_malloc (k : Nat) :
    LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ (coldPowersStage k).libs := List.mem_cons_self

theorem coldPowersStage_pool (k : Nat) : (⟨poolInitLabel, PoolInitEnd⟩ : SubSite) ∈ (coldPowersStage k).subs :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem coldPowersStage_topo (k : Nat) : topoSite ∈ (coldPowersStage k).subs := List.mem_cons_self

/-- **A named end of `POOL`'s setup on a run from `s0` is a named stop** of each stage that lists the setup. -/
theorem PoolEndIn.stageStop (hG : (⟨poolInitLabel, PoolInitEnd⟩ : SubSite) ∈ G.subs) (h : PoolEndIn tb off s0 st) :
    StageStop G s0 st :=
  let ⟨_, _, _, _, _, _, hr, _, he⟩ := h
  .sub hG (Runs.reaches hr) rfl he

/-- **Main's stop inside `POOL`'s setup (`PoolStopIn`) is a named stop** of each stage that lists the setup. -/
theorem PoolStopIn.stageStop (hG : (⟨poolInitLabel, PoolInitEnd⟩ : SubSite) ∈ G.subs)
    (h : PoolStopIn rt Si tb off s0 st) : StageStop G s0 st :=
  let ⟨_, _, h1, _, _, r1, r2⟩ := h
  PoolEndIn.stageStop hG (h1.resolve_right fun hn ↦ hn (r1.trans (r2.mono fun _ h ↦ h.elim)))

/-- **Main's stops of the cold build (`ColdEndStop`)**: a failed allocation, or a named stop of each stage that lists
`POOL`'s setup. -/
theorem ColdEndStop.named (hG : (⟨poolInitLabel, PoolInitEnd⟩ : SubSite) ∈ G.subs)
    (h : ColdEndStop rt Si tb off s0 st) : FailStop st ∨ StageStop G s0 st :=
  h.imp_right (PoolStopIn.stageStop hG)

/-- **`POOL`'s setup with its ends named**, for a stage that lists it: each end of a setup entered on a run from `s0`
is a named stop, else the entry is a state that no run from `s0` reaches. -/
theorem poolInitIn_named (hG : (⟨poolInitLabel, PoolInitEnd⟩ : SubSite) ∈ G.subs) (h : PoolInitEnds rt Si tb off)
    (s0 : MachineState) : PoolInitIn (fun st ↦ StageStop G s0 st ∨ ¬ Runs Host.exe s0 st) rt Si tb off :=
  fun σ T m hm ↦ by
    by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
    · exact (h σ T m hm).mono fun _ h1 ↦ h1.imp_right fun he ↦ .inl (.sub hG (Runs.reaches hr) rfl he)
    · exact .done _ (.inr (.inr hr))

end

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Sr Si off n : Nat} {σ0 : RtState} {tb : BitVec 64}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line : BitVec 64 × Nat}
      {m0 : MachineData}
  {Stp : MachineState → Prop}

/-- **From the build's start (118) to `split_stack`'s start (339) with no pool**, `n` threads detected: from the same
start, or from a moved start with the pool that D1 set up, or a stop of `Stp`, which has the failed allocation of
`g_powers`' buffer with its call (`StopOkC`) and the setup's stops (`Gs`). -/
theorem cold_339C {G : Stage} [StopOkC G Stp (onFoot a m0)]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) {Gs : MachineState → Prop}
    (hstop : ∀ e, Gs e → Stp e)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hup : PoolUpAt rt Si tb off (Disp.PlAt tb off) Gs) (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 c339F
          (PFAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0)
            k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
        2 ≤ n ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦
          ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g e) ∨ Stp e)
      ⟨m0, Host.addrOf (k + 118)⟩ :=
  (front_openC (Stp := Stp) hG hp F.buildPre hSr hmal htls hplt).bind fun _ hs ↦ by
    rcases hs with (hs | ⟨h2, g, -, hA⟩) | hs
    · exact .done _ (.inl (.inl hs))
    · exact (d1_cold hp hpT F hreads hl hc hup h2 hlt h8 hSi hd h40 hSd hbud hA).mono fun e h ↦
        h.elim (fun h ↦ .inr (hstop e h)) fun h ↦ .inl (.inr ⟨h2, h⟩)
    · exact .done _ (.inr hs)

/-- **`g_powers`' cold route with its stops named**: from the build's start (118) with no pool, `n` threads detected,
to `split_stack`'s start (339) as in `cold_339C`, or to a named stop of `coldPowersStage k` with its cause: the failed
allocation of `g_powers`' buffer, or a named end of `POOL`'s setup. `StopFacts` refutes the panics. -/
theorem cold_339_named (hf : StopFacts a) (hE : PoolInitEnds rt Si tb off)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 c339F
          (PFAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0)
            k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨
        2 ≤ n ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦
          ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g e) ∨ StageStop (coldPowersStage k) ⟨m0, Host.addrOf (k + 118)⟩ e)
      ⟨m0, Host.addrOf (k + 118)⟩ :=
  have hf' : StopFacts (onFoot a m0) :=
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  haveI := named_stopOkC (G := coldPowersStage k) ⟨m0, Host.addrOf (k + 118)⟩ hf'
  untie (cold_339C (coldPowersStage_malloc k) (fun _ h ↦ h) hp hpT F hreads hl hc
    (Disp.poolUpAt_placed (poolInitIn_named (coldPowersStage_pool k) hE _)) hlt h8 hSi hd h40 hSd hbud hSr hmal htls
    hplt)

end

#guard_axioms PoolStopIn.stageStop
#guard_axioms ColdEndStop.named
#guard_axioms poolInitIn_named
#guard_axioms cold_339C
#guard_axioms cold_339_named

end ProverAsm.Layout.X64.Build
