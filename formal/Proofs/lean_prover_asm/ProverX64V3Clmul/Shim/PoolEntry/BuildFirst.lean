module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public import ProverX64V3Clmul.Execute.ExecOnce.BuildOutside
public import ProverX64V3Clmul.Runtime.FirstOutReturn
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import ProverX64V3Clmul.Shim.PoolEntry.Build
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverX64V3Clmul.Shim.PoolEntry.FillInTask
import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Contract.Prove.ProgressLibs
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Layout.X64.Build.CalleesAlloc
import ProverAsm.Layout.X64.Tables.NCommitted
import ProverAsm.Layout.X64.Tables.KeccakPadding
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Layout.TableFill.Keccak.Claim
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc

/-!
# The pool over the build, with the first arrival at each cut (x86-64)

**`p05_buildProgress_first`** (`P05BuildProgressFirst`): P.05's clause on a build that starts with a pool, for one execution. From a state at 118 of `prove_execution` with its precondition, the execution comes to 1856, from there to 2009, and from there to 2656, or to a stop. Each place before, from the last cut on, at the next cut's address is
inside a dispatch of the pool (`OutCuts`, `InDispatch`). At 2656 it has the clause's result. So a run that is at 2656 without the result outside a dispatch, and that stops later, does not meet it.

**How**: each of the three stretches is a theorem for each host, taken at the host where a run stands still at a wrong arrival (`firstAtWorld`).

**Not here**: the build that sets the pool up (`BuildAtStart.lean`).
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 NativeRustcX64.Sym Wave0.Runtime Frozen.P05
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Progress
open ProverAsm.Contract.Prove.EntryImage (SameLabels joinedAt_same at2_same pd_same)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.TableFill
open ProverAsm.Runtime.X64.PoolInit (LibraryAt)
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Prove (CpuProveExecution.code)
open ProverX64V3Clmul.Witness

@[expose] public section

/-- The functions that the build calls and the lists of `P05BuildProgressFixed` do not name, where that clause has their contracts: `finish_grow`, `block_lanes_into` with a closure, `__rust_alloc`, and the numbers of the tables' columns. -/
def BuildCallees : List (List Directive) :=
  [ProverX64V3Clmul.Runtime.FinishGrowCore.code, ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code, ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code,
    TableNCommittedColumns5.code, TableNCommittedColumns.code, TableNCommittedColumns2.code, TableNCommittedColumns3.code, TableNCommittedColumns4.code]

/-- **The functions that the build runs**, beside `prove_execution` and `drain`. -/
def BuildRun : List (List Directive) := BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore ++ BuildCallees

/-- **The result of the build's clause** at the end `m'` of a build from `m`: the pool after one dispatch, its placement, and `IN_TASK` clear. -/
def BuildKept [Host] (rt : Runtime) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m m' : MachineData) : Prop :=
  ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧ PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧ WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0

/-- **The pool over the build** in one execution `r` that is at directive 118 of `prove_execution` at the place `i`, in a state `m` with the pool ready for `T` threads and `IN_TASK` clear (`BuildPreHeld`), the pool's placement, and each table's exponent below 64 (`TausFit`): `r` comes to 1856, from there to 2009, and from there to 2656, or to a stop.
Each place before, from the last cut on, at the next cut's address is inside a dispatch of the pool (`OutCuts`, `InDispatch`). At 2656: the runtime and the pool after one dispatch, the pool's placement, and `IN_TASK` clear (`BuildKept`). At 1856 and at 2009 the text claims the address alone.

With one thread (`T = 1`) the state needs no pool: the build runs each job itself. A start with no pool and two threads or more is in `P05BuildAtStartFirst`.

**Where `r` stops**: at a failed allocation (`FailStop`); only where the arguments do not refute the build's panics (`¬ StopFacts a`) it can be at any stop entry.

**Premises on the code and the library**: the functions that the build runs are placed (`BuildRun`); the C library answers as its contracts say; the linkage table's entry of `__tls_get_addr` does not pass a cut (`StubOff`). `S`: the stack of a call of the library, with room for a function that grows a `Vec`; the other numbers are the stacks of the build's callees. -/
def P05BuildProgressFirst [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: BuildRun) → RuntimeContracts rt S Sw tb cell off → LibraryAnswers rt rt.budget tb → rt.budget + 128 ≤ S →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm, Placed CpuProveExecution.code k → (∀ n ∈ [1856, 2009, 2656], StubOff (Host.addrOf (k + n))) →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw → S ≤ Si → rt.budget ≤ Sm → max rt.budget 40984 + 1400 ≤ Sb →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    S + 2728 ≤ Sw → ClaimStack rt SdFill → 13696 ≤ Ss → S + 512 ≤ Sp →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      ∀ m, BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m → PoolPlacement σ T p wp cell sc m.dmem → TausFit a.layout →
        ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, r i = ⟨m, Host.addrOf (k + 118)⟩ →
          OutCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (InDispatch rt S Sw cell off r) (fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ StopFacts a)) (fun _ ↦ True) (fun _ _ ↦ True)
            (fun _ st ↦ BuildKept rt σ T p wp cell tb sc a m st.data) i

end

host_same StopOk BuildKept

private theorem run_apart : (BuildRun.all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

private theorem cut_apart : ((ProverX64V3Clmul.Pool.ParallelDrain.code :: BuildRun).all fun F ↦ apart F CpuProveExecution.code) = true := by heavy_decide

private theorem exec_apart : apart CpuProveExecution.code ProverX64V3Clmul.Pool.ParallelDrain.code = true := by heavy_decide

private theorem cut_codes : ([(1856, 1856), (2009, 2010), (2656, 2656)].all fun p ↦ (match CpuProveExecution.code[p.2]? with | some (Kraken.Directive.instr _) => true | _ => false) && siteOk CpuProveExecution.code p.1 &&
    (p.1 == p.2 || p.1 + 1 == p.2 && match CpuProveExecution.code[p.1]? with | some (.label _) => true | _ => false)) = true := by heavy_decide

public section

/-! ## The three stretches at any host -/

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sw Sbuild Sb Sm Ss Sr Sd S2 : Nat} {tb cell : BitVec 64} {off k e : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kLin kc km : Nat}

/-- The contracts of `BuildContracts` at the stacks of the walk. -/
private structure Lib (Stp : MachineState → Prop) (rt : Runtime) (Sr Ss Sd : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  malloc : MallocSpec rt Sr
  tls : TlsGetAddrSpec rt Sr tb
  plt : PltJmp "__tls_get_addr"
  drain : DrainSpecMachine rt Sd cell off
  lone : LoneLib rt tb
  alloc : RustAllocSpec rt Sr
  free : FreeSpec rt Sr
  reserve : ReserveS Stp rt Sr
  sort : SortS Stp rt Ss
  memset : MemsetSpec rt Sr
  memcpy : MemcpySpec rt Sr
  lanes : BlockLanesS Stp rt Sr

private theorem lib_of (A : LibraryAt rt rt.budget tb) (hbc : BcmpSpecDf rt.budget) (hd : DrainSpec rt Sd cell off) (hst : ∀ s, FailStop s → Stp s) (hb : BodiesPlaced BuildRun) (hS : rt.budget + 128 ≤ S) (hSs : 13696 ≤ Ss) (h1 : S ≤ Sr) (h2 : Sb ≤ Sr) (hSb : max rt.budget 40984 + 1400 ≤ Sb) :
    Lib Stp (rt.withBudget S) Sr Ss Sd tb cell off := by
  have pl : ∀ {c}, c ∈ BuildRun → ∃ k, Placed c k := fun hc ↦ hb _ hc
  have plC : ∀ {c}, c ∈ BuildCallees → ∃ k, Placed c k := fun hc ↦ hb _ (List.mem_append_right _ hc)
  have plM : ∀ {c}, c ∈ BuildBodiesMore → ∃ k, Placed c k := fun hc ↦ hb _ (List.mem_append_left _ (List.mem_append_right _ hc))
  obtain ⟨_, p1⟩ := pl (c := ProverX64V3Clmul.Runtime.ReserveCore.code) (by simp [BuildRun, BuildBodies])
  obtain ⟨_, p2⟩ := plC (c := ProverX64V3Clmul.Runtime.FinishGrowCore.code) (by simp [BuildCallees])
  obtain ⟨_, p3⟩ := plC (c := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code) (by simp [BuildCallees])
  obtain ⟨_, p4⟩ := plC (c := ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code) (by simp [BuildCallees])
  obtain ⟨_, p5⟩ := plM (c := ProverX64V3Clmul.Keccak.WitnessXor.code) (by simp [BuildBodiesMore])
  obtain ⟨_, p6⟩ := plC (c := ProverX64V3Clmul.Isa.RustcRustAlloc.code) (by simp [BuildCallees])
  have B := A.up (show rt.budget ≤ S by omega)
  have D := A.up (show rt.budget ≤ Sr by omega)
  have Z := A.up (Nat.le_max_left rt.budget 40984)
  have hRes : ReserveS Stp rt S := fun σ v m hm ↦ (ReserveS.of_placed p1 p2 A.malloc A.realloc hS σ v m hm).mono fun _ h ↦ h.imp_right (hst _)
  have hBL : BlockLanesS Stp rt Sb := fun σ d m hm ↦ (BlockLanesS.of_placed p3 p4 p5 Z.malloc Z.calloc Z.free hSb (Nat.le_max_right _ _) (Nat.le_trans (by decide) (Nat.le_max_right rt.budget 40984)) σ d m hm).mono fun _ h ↦ h.imp_right (hst _)
  exact {
    malloc := D.malloc
    tls := D.tls
    plt := D.plt
    drain := hd.withBudget (by omega)
    lone := ⟨⟨B.memcpy, B.memmove, B.memset, hbc.up (show rt.budget ≤ S by omega)⟩, B.plt, B.tls, B.cxa, B.memalign, B.malloc, B.calloc, B.free, B.realloc⟩
    alloc := rustAllocSpec_up (ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec p6 B.malloc A.memalign (by omega)) h1
    free := D.free
    reserve := hRes.up h1
    sort := .of_placed ⟨plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore]), plM (by simp [BuildBodiesMore])⟩ hSs
    memset := D.memset
    memcpy := D.memcpy
    lanes := hBL.up h2 }

private theorem code_of (hp : PlacedBut e CpuProveExecution.code k) (hb : BodiesPlaced BuildRun) : ∃ kt kj kR kL kLin kc km, BuildCodeBut e k kt kj kR kL kLin kc km := by
  have pl : ∀ {c}, c ∈ BuildRun → ∃ k, Placed c k := fun hc ↦ hb _ hc
  obtain ⟨kt, h1⟩ := pl (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [BuildRun, BuildBodies])
  obtain ⟨kj, h2⟩ := pl (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [BuildRun, BuildBodies])
  obtain ⟨kR, h3⟩ := pl (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [BuildRun, BuildBodies])
  obtain ⟨kL, h4⟩ := pl (c := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code) (by simp [BuildRun, BuildBodiesMore])
  obtain ⟨kLin, h5⟩ := pl (c := ProverX64V3Clmul.Keccak.WitnessXor.code) (by simp [BuildRun, BuildBodiesMore])
  obtain ⟨kc, h6⟩ := pl (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [BuildRun, BuildBodies])
  obtain ⟨km, h7⟩ := pl (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [BuildRun, BuildBodies])
  exact ⟨kt, kj, kR, kL, kLin, kc, km, hp, h1, h2, h3, h4, h5, h6, h7⟩

/-- 1856 in the run from `m`, where the memory's length is a power of two. -/
private def X18 (rt : Runtime) (Sbuild k : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s : MachineState) : Prop :=
  (∃ κ, a.mem.len = 2 ^ κ) ∧ ∃ g, AtT k m S3.c1856 (S3.PD none rt Sbuild σ T p wp cell sc a k tb m) g s

/-- 2009 in that run, from `s` at 1856. -/
private def X20 (rt : Runtime) (Sbuild k : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s e : MachineState) : Prop :=
  (∃ κ, a.mem.len = 2 ^ κ) ∧ ∃ g, JoinedAt none rt Sbuild σ T p wp cell sc a k tb m g s e

private theorem to1856 [hst : StopOk Stp a] (hc : BuildCodeBut 1856 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) :
    Eventually (step1 Host.exe) (fun s ↦ X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩ := by
  have h1 := hs.budget
  have h2 := hs.claim
  have h3 := hs.lib
  by_cases hκ : ∃ κ, a.mem.len = 2 ^ κ
  · exact (build_1856 (Stp := Stp) hc.main hc.gPowers hc.padTail ((buildPreAt_withBudget (b := S)).2 h.1) hs.lib hs.sort L.malloc L.tls L.plt L.drain (by omega) hs.drain L.alloc L.free L.reserve L.sort L.memset L.lanes).mono
      fun _ h ↦ h.imp_left (⟨hκ, ·⟩)
  · exact (start_stop hc.main h.1 (by omega) hκ).mono fun _ hx ↦ .inr (hst.panic.elim (fun hf ↦ absurd hf.memLen hκ) fun hs ↦ hs _ hx)

private theorem to2009 [StopOk Stp a] (hc : BuildCodeBut 2010 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off) (htb : sc.tbs 0 = tb)
    (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) {s : MachineState} (hX : X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ e.pc = Host.addrOf (k + 2009) ∧ True ∧ X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) s := by
  obtain ⟨hκ, g, hA⟩ := hX
  exact (site_2009 (Stp := Stp) hc.main hc.run hc.lanes hc.linear ((buildPreAt_withBudget (b := S)).2 h.1) h.2 L.drain hs.budget hs.claim hs.job hs.linear (htb ▸ L.lone) hA).mono fun _ hx ↦ hx.imp_right fun hJ ↦ by
    have hJ' := hJ
    obtain ⟨_, _, _, _, -, -, -, -, h9⟩ := hJ
    exact ⟨h9.pc, trivial, hκ, g, hJ'⟩

private theorem to2656 [StopOk Stp a] (hc : BuildCodeBut 2656 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (hcpy : MemcpySpec rt Sm) (hf : FillsRun Stp (rt.withBudget S) Sbuild k T p wp cell tb sc) (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) (hP : PoolPlacement σ T p wp cell sc m.dmem) (hτ : TausFit a.layout)
    {s e : MachineState} (hX : X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = Host.addrOf (k + 2656) ∧ BuildKept rt σ T p wp cell tb sc a m st.data) e := by
  have h1 := hs.budget
  have h2 := hs.claim
  obtain ⟨⟨κ, hκ⟩, g, hJ⟩ := hX
  refine (run_2009 (Stp := Stp) (Q := (g 94, g 95)) hc.main hc.counters hc.memory ((buildPreAt_withBudget (b := S)).2 h.1) h.2 L.drain (by omega) hs.drain hs.lib hs.copy L.free L.memcpy hcpy hκ hτ hf (.inr ⟨g, s, rfl, hJ⟩)).bind fun _ hx ↦
    hx.elim (fun hx ↦ .done _ (.inl hx)) fun hx ↦ hx.2.2.mono fun _ ⟨hpc, hq, _⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := Back.placed_of_build h.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-- The walk of the fills at a host where `prove_execution` is placed but for 2656. -/
private theorem fills_of {Sp Sf SdFill : Nat} (hp : PlacedBut 2656 CpuProveExecution.code k) (A : LibraryAt rt rt.budget tb) (hbc : BcmpSpecDf rt.budget) (hd : DrainSpec rt SdFill cell sc.off) (hbud : rt.budget ≤ S) (hb : BodiesPlaced BuildRun) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (hSr : Sr + 8 ≤ Sbuild) (hSp : Sp + 8 ≤ Sbuild) (hSf : Sf + 8 ≤ Sbuild) (h1 : S ≤ SdFill) (h3 : S + 72464 ≤ Sf) (h4 : 72464 + SdFill + drainFrame ≤ Sf) (hcs : ClaimStack rt SdFill) (hSp2 : S + 512 ≤ Sp) :
    FillsRun Stp (rt.withBudget S) Sbuild k T p wp cell tb sc := by
  have hbf : BodiesPlaced FillBodies := fun c hc ↦ hb c (by simp only [BuildRun, List.mem_append]; exact .inl (.inl (.inl (.inr hc))))
  have hkf : BodiesPlaced FillBodiesMore := fun c hc ↦ hb c (by simp only [BuildRun, List.mem_append]; exact .inl (.inl (.inr hc)))
  have plM : ∀ {c}, c ∈ BuildBodiesMore → ∃ k, Placed c k := fun hc ↦ hb _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have plC : ∀ {c}, c ∈ BuildCallees → ∃ k, Placed c k := fun hc ↦ hb _ (List.mem_append_right _ hc)
  obtain ⟨_, q1⟩ := plM (c := TablePadding3.code) (by simp [BuildBodiesMore])
  obtain ⟨_, q2⟩ := plM (c := TablePadding4.code) (by simp [BuildBodiesMore])
  obtain ⟨_, q3⟩ := plM (c := TablePadding2.code) (by simp [BuildBodiesMore])
  obtain ⟨_, q4⟩ := plM (c := TablePadding5.code) (by simp [BuildBodiesMore])
  obtain ⟨_, q5⟩ := plM (c := TablePadding.code) (by simp [BuildBodiesMore])
  obtain ⟨_, n1⟩ := plC (c := TableNCommittedColumns5.code) (by simp [BuildCallees])
  obtain ⟨_, n2⟩ := plC (c := TableNCommittedColumns.code) (by simp [BuildCallees])
  obtain ⟨_, n3⟩ := plC (c := TableNCommittedColumns2.code) (by simp [BuildCallees])
  obtain ⟨_, n4⟩ := plC (c := TableNCommittedColumns3.code) (by simp [BuildCallees])
  obtain ⟨_, n5⟩ := plC (c := TableNCommittedColumns4.code) (by simp [BuildCallees])
  have B := A.up hbud
  have hpk : PaddingKeptSpec (rt.withBudget S) Sp := ProverAsm.Layout.X64.Tables.paddingSpec q1 q2 q3 q4 q5 (rt := rt.withBudget S) B.calloc hSp2
  have hfs : FillsSpecOn rt Sf cell tb sc.off Stp := by
    intro v kind hk σ T pool wp sc a ho hst m he
    obtain ⟨Stp', hok, hst', hs⟩ := hst.dispatch
    exact (fillClause_of hbf hbud hd B.memcpy B.tls B.plt h1 h3 h4 ⟨A.memcpy, A.memmove, A.memset, hbc⟩ hk
      ((fillClaimS_placed hbf (hkf _ (List.mem_singleton_self _)) hcs.1 hcs.2 kind).claimAt Stp') σ T pool wp sc a ho hst' hok m he).mono fun _ h ↦ h.imp_right (hs _)
  exact S4.fills_run (Sr := Sr) (Sp := Sp) hp hSr hSf L.free (ProverAsm.Layout.X64.Tables.nCommitted_spec n1 n2 n3 n4 n5) hSp hpk (fillsSpecOn_withBudget hfs)

end

/-! ## The same facts at each host -/

section
variable {H H' : Host}

private theorem x18_same (hs : SameLabels H H') : @X18 H' = @X18 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold X18
  simp only [AtT, at2_same hs, pd_same hs]

private theorem x20_same (hs : SameLabels H H') : @X20 H' = @X20 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  unfold X20
  simp only [joinedAt_same hs]

/-- The instruction `e` of the cut `n`. -/
private theorem cut_at [Host] {k e n : Nat} (hp : Placed CpuProveExecution.code k) (hn : (n, e) ∈ [(1856, 1856), (2009, 2010), (2656, 2656)]) :
    ((∃ i, CpuProveExecution.code[e]? = some (.instr i)) ∧ siteOk CpuProveExecution.code n = true) ∧ Host.addrOf (k + e) = Host.addrOf (k + n) := by
  have h := List.all_eq_true.1 cut_codes _ hn
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, h2⟩, ?_⟩
  · split at h1
    · next i hi => exact ⟨i, hi⟩
    · cases h1
  · rcases h3 with rfl | ⟨rfl, h3⟩
    · rfl
    · split at h3
      · next l hl => exact addrOf_label (hp.1.getElem?_of hl rfl)
      · cases h3

/-- **A stretch of the build on one execution**, from a theorem at each host. -/
private theorem stretch [H : Host] {e n i k S Sw off : Nat} {rt : Runtime} {tb cell : BitVec 64} {r : Nat → MachineState} {G : MachineState → Prop} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hb : BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: BuildRun))
    (C : RuntimeContracts rt S Sw tb cell off) (L : LibraryAnswers rt rt.budget tb) (hp : Placed CpuProveExecution.code k) (hn : (n, e) ∈ [(1856, 1856), (2009, 2010), (2656, 2656)]) (hs : StubOff (Host.addrOf (k + n)))
    (T : ∀ H', BackWorld H H' BuildRun rt S Sw tb cell off → @PlacedBut H' e CpuProveExecution.code k → Eventually (@NativeRustcX64.step1 H' (@Host.exe H')) G (r i)) : FirstBack rt S Sw cell off r i (Host.addrOf (k + n)) G := by
  obtain ⟨⟨⟨_, hi⟩, hsite⟩, ha⟩ := cut_at hp hn
  obtain ⟨_, hkd⟩ := hb _ (List.mem_cons_self ..)
  exact firstAtWorld (E := fun H' ↦ @PlacedBut H' e CpuProveExecution.code k) hr hbase hb run_apart C L (backOff_cut hp hi ha hsite cut_apart) hs hp.but (fun _ ↦ standHost_but hkd hp hi ha exec_apart) T

end

/-! ## One execution -/

/-- **The pool over the build on one execution, with the first arrival at each cut.** -/
theorem p05_buildProgress_first [H : Host] {rt : Runtime} {S Sw Sbuild : Nat} {tb cell : BitVec 64} {off : Nat} : P05BuildProgressFirst rt S Sw Sbuild tb cell off := by
  intro hb C L hS k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hstub hB hS1 hS2 hSi hSm hSbl hSb hSl hSp hSf hSs hD1 hD2 hD3 hF1 hF2 hF3 hroom hcs hSs2 hSp2 σ T p wp sc a htb hoff m h hP hτ r hr hbase i hs
  subst hoff
  have hrt : rt.budget ≤ S := by omega
  let St : MachineState → Prop := fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ StopFacts a)
  have hst : StopOk St a := ⟨fun _ h ↦ .inl h, (Classical.em _).imp_right fun hf _ h ↦ .inr ⟨h, hf⟩⟩
  have hz : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm := {
    runtime := hrt
    reserve := hB.reserve
    setup := hB.setup
    drain := hB.drain
    sort := hB.sort
    padding := hB.padding
    workerRuntime := hB.workerRuntime
    claim := hB.claim
    linear := hB.linear
    inlineClaim := hB.inlineClaim
    laterCopy := hB.laterCopy
    fillClaim := hB.fillClaim
    fillDrain := hB.fillDrain
    fillLibc := hB.fillLibc
    fillSetup := hB.fillSetup
    jobLow := hS1
    jobHigh := hS2
    setupLow := hSi
    blockLanes := hSb
    lanes := hSl
    pad := hSp
    fill := hSf
    fillLow := hD1
    fillHigh := hD2
    fillJob := hD3
    fillRuntime := hF1
    fillInit := hF2
    fillPool := hF3 }
  obtain ⟨Sr, Sd, S2', hk, h1, h2, h3, h4⟩ := hz.stacks hroom
  have go := fun {e n i : Nat} {G : MachineState → Prop} hn hx ↦ stretch (e := e) (n := n) (i := i) (G := G) hr hbase hb C L hpk hn (hstub n hx)
  -- what a stretch gets at a host
  have world : ∀ H', BackWorld H H' BuildRun rt S Sw tb cell sc.off → SameLabels H H' ∧ @StopOk H' St a ∧ @BuildPreHeld (@instLabelsOfHost H') rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧ @Lib H' St (rt.withBudget S) Sr Ss Sd tb cell sc.off := fun H' W ↦ by
    have hst' : @StopOk H' St a := by rw [StopOk.hostSame _ _ W.same]; exact hst
    exact ⟨⟨W.same.labels, fun k ↦ congrFun W.same.addr k⟩, hst', by rw [W.same.labels]; exact h, lib_of W.library W.bcmp (W.drain Sd h3 h4) hst'.fail W.code hS hSs2 h1 h2 hSbl⟩
  have e1 := go (i := i) (e := 1856) (n := 1856) (G := fun s ↦ X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s ∨ St s) (by simp) (by simp) fun H' W hp ↦ by
    obtain ⟨hs', hst', h', L'⟩ := world H' W
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of hp W.code
    have run := to1856 (Stp := St) hc hk L' h'
    rw [x18_same hs', hs'.addr] at run
    rw [hs]
    exact run
  have e2 := fun (i : Nat) (hX : X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m (r i)) ↦ go (i := i) (e := 2010) (n := 2009) (G := fun e ↦ St e ∨ e.pc = Host.addrOf (k + 2009) ∧ True ∧ X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m (r i) e) (by simp) (by simp) fun H' W hp ↦ by
    obtain ⟨hs', hst', h', L'⟩ := world H' W
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of hp W.code
    have run := to2009 (Stp := St) hc hk L' htb h' (s := r i) (by rw [x18_same hs']; exact hX)
    rw [x20_same hs', hs'.addr] at run
    exact run
  have e3 := fun (i2 i : Nat) (hX : X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m (r i2) (r i)) ↦ go (i := i) (e := 2656) (n := 2656) (G := fun st ↦ St st ∨ st.pc = Host.addrOf (k + 2656) ∧ BuildKept rt σ T p wp cell tb sc a m st.data) (by simp) (by simp) fun H' W hp ↦ by
    obtain ⟨hs', hst', h', L'⟩ := world H' W
    obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of hp W.code
    have run := to2656 (Stp := St) hc hk L' (W.library.memcpy.up hSm) (fills_of hp W.library W.bcmp (W.drain SdFill hD1 hD2) hrt W.code L' hk.lib hSp hSf hD1 hF1 hF3 hcs hSp2) h' (by rw [W.same.labels]; exact hP) hτ (s := r i2) (e := r i) (by rw [x20_same hs']; exact hX)
    rw [BuildKept.hostSame _ _ W.same, hs'.addr] at run
    exact run
  obtain ⟨i2, p2, q2, n2⟩ := e1
  refine ⟨i2, p2, ?_, n2⟩
  rcases q2 with q2 | q2
  swap
  · exact .inl q2
  obtain ⟨i3, p3, q3, n3⟩ := e2 _ q2
  have hpc : (r i2).pc = Host.addrOf (k + 1856) := by obtain ⟨_, _, hA⟩ := q2; exact hA.pc
  exact .inr ⟨hpc, trivial, i3, p3, q3.imp_right fun ⟨a1, a2, q3⟩ ↦ ⟨a1, a2, e3 _ _ q3⟩, n3⟩

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_buildProgress_first
