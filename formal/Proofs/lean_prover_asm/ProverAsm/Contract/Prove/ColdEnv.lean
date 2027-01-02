module

public import ProverX64V3Clmul.Runtime.SetupNarrow
public import ProverAsm.Contract.Prove.ColdHole
public import ProverAsm.Contract.Prove.ColdFinal
public import ProverAsm.Contract.Prove.WarmBuild
public import ProverAsm.Contract.Prove.StopFacts
public import ProverAsm.Layout.X64.Build.CalleesAlloc
public import ProverAsm.Layout.X64.Build.Disp.PoolPlace
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# The premises of the arms, for the prover's build

`coldCx`: the data of the build's run from a start `m` with no pool, at the runtime that owns the hole (`holeRt`). Its
stops are a failed
allocation, and a stop that a run from the start reaches inside the pool's setup (`ColdEndStop`); in the walk also each state that
no run from the start reaches
(`ColdTied`), which `Cx.Nest.untie` takes away at the end.

- `ColdLibsDf`: the contracts of the library, of the pool's setup and of its drain, and their stacks;
- `coldCx_env`: `Cx.Env` of `coldCx`, from the start's facts, `ColdLibsDf` and the placed code;
- `coldCx_head`: the contracts before 1038 (`Cx.Head`), from the same;
- `coldCx_fills`: the contracts of the table fills (`Cx.Fills`), from the same;
- `coldCx_run`: 118 to 2656, for each count of threads;
- `Cx.nest_untie`: the nested cuts with the stops that a run from the start reaches.

-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.DispKit (PoolStopFrom SetupStop Runs RunsBy StopsIn EndsIn PoolInitIn callOrStop_tied eventually_runsBy)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **An end in `Ep` that a run from `s` reaches inside `POOL`'s setup**: at the setup's entry its precondition holds, and on
this way it has not returned. -/
def PoolStopInOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  ∃ σ T, EndsIn Ep (Kraken.label! poolInitLabel) (PoolInitPre rt Si σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt Si off σ T m m' σ' p wp) ∧ m'.df = false) s e

/-- **`PoolStopInOf` with the named ends of the trusted contract**, for the entry at which the run from `s` called the setup (`PoolStopFrom`). -/
abbrev PoolStopIn [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  PoolStopInOf (PoolStopFrom tb off s) rt Si tb off s e

/-- **The ends of the build's run from `s` with no pool that are no result**: a failed allocation, or a stop inside the
pool's setup that this
run calls. -/
def ColdEndStopOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  FailStop e ∨ PoolStopInOf Ep rt Si tb off s e

/-- **`ColdEndStopOf` with the named ends of the trusted contract.** -/
abbrev ColdEndStop [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  ColdEndStopOf (PoolStopFrom tb off s) rt Si tb off s e

/-- The same, or a state that no run from `s` reaches. The walk is for these stops; no walk carries `s`
(`setupStops_tied`). -/
def ColdTiedOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  ColdEndStopOf Ep rt Si tb off s e ∨ ¬ Runs Host.exe s e

/-- **`ColdTiedOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ColdTied [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  ColdTiedOf (PoolStopFrom tb off s) rt Si tb off s e

/-- **The data of the build's run from `m` with no pool**, `n` threads detected, with the hole owned; its stops are in `G`. -/
def coldCxS (G : MachineState → Prop) (rt : Runtime) (S Si off n cd : Nat) (σ : RtState) (tb pool wp : BitVec 64) (line : BitVec 64 × Nat)
    (prog : LeanIsaProgram)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (m : MachineData) : Cx where
  rt := holeRt rt m.dmem
  S := S
  Si := Si
  off := off
  n := n
  cd := cd
  σ0 := withHole σ m.dmem
  tb := tb
  pool := pool
  wp0 := wp
  line := line
  prog := prog
  img := img
  steps := steps
  a := a
  m0 := m
  Stp := G

/-- **The data of the build's run from `m` with no pool**, `n` threads detected, with the hole owned; its setup of `POOL` ends in `Ep`. -/
def coldCxOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si off n cd : Nat) (σ : RtState) (tb pool wp : BitVec 64) (line : BitVec 64 × Nat)
    (prog : LeanIsaProgram)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (m : MachineData) : Cx :=
  coldCxS (ColdTiedOf Ep (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩) rt S Si off n cd σ tb pool wp line prog img steps a m

/-- **`coldCxOf` where that setup ends at one of its named ends**, as the trusted contract says. -/
abbrev coldCx [Host] (rt : Runtime) (S Si off n cd : Nat) (σ : RtState) (tb pool wp : BitVec 64) (line : BitVec 64 × Nat)
    (prog : LeanIsaProgram)
    {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs) (m : MachineData) : Cx :=
  coldCxOf (PoolStopFrom tb off ⟨m, Host.addrOf (cd + 118)⟩) rt S Si off n cd σ tb pool wp line prog img steps a m

/-- **The library of the build**: the contracts of the C library, of `POOL`'s setup with the direction flag clear at the return, and of its drain, with their stacks. -/
structure ColdLibsDf [Host] (rt : Runtime) (S Sr Sd S2 Sm Si : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  malloc : MallocSpec rt Sr
  calloc : CallocSpec rt Sr
  realloc : ReallocSpec rt Sr
  aligned : PosixMemalignSpec rt Sr
  free : FreeSpec rt Sr
  memset : MemsetSpec rt Sr
  memcpy : MemcpySpec rt Sr
  memcpyM : MemcpySpec rt Sm
  mem : MemSpecs rt rt.budget
  tls : TlsGetAddrSpec rt Sr tb
  plt : PltJmp "__tls_get_addr"
  drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off
  lone : LoneLib rt tb
  /-- `POOL`'s setup returns with the direction flag clear. -/
  df : ProverX64V3Clmul.DispKit.PoolInitEnds rt Si tb off
  pool : PoolInitSpec rt Si tb off
  si8 : 8 ≤ Si
  si : Si + 8 ≤ S
  pad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S
  copyM : Sm + 488 ≤ S
  budget : rt.budget ≤ S2
  claim : S2 + 2728 ≤ Sd
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  fillB : rt.budget + 51608 ≤ Sd
  fillS : 51888 ≤ Sd
  fillD : 72464 + Sd + drainFrame + 8 ≤ S
  fillL : Sr + 72464 + 8 ≤ S
  fillI : Si + 72464 + 8 ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat} {prog
    : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {line : BitVec 64 × Nat}
      {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- The memory functions at the runtime that owns the hole. -/
theorem memSpecs_hole {d0 : DataMem} {B : Nat} (h : MemSpecs rt B) : MemSpecs (holeRt rt d0) B :=
  h.of_inv fun _ d ⟨σ0, e, h1, _⟩ ↦ ⟨σ0, d, h1, fun q hq ↦ ⟨by rw [e]; exact .inl hq, rfl⟩⟩

/-- **The table fills for each place of the pool**, with the hole owned. -/
theorem ColdLibsDf.fills (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off)
    (hp : PlacedBut 2656 ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hfc : S4.FillsCode) (Stp : MachineState → Prop) (d0 : DataMem) (T : Nat) (p wp : BitVec 64) (sc : Scratches)
        (ho : sc.off = off) :
    FillsRun Stp (holeRt rt d0) S cd T p wp (tb + addrOf workerIdDtpoffLabel) tb sc := by
  have h1 := C.fillB
  have h2 := C.fillS
  have h3 := C.fillD
  have h4 := C.fillL
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt d0).budget) (Sd := Sd) h1 h2
  exact S4.fills_run_ofB hp hfc Stp (Sr := Sr) (Sc := Sr) (Sd := Sd) (Sf := S - 8) (by omega) (by omega) (by omega)
      (by omega)
    b1 b2 b3 b4 b5 b6 b7 (free_hole C.free) (calloc_hole C.calloc) (memcpy_hole C.memcpy)
    (tls_get_addr_hole C.tls) C.plt (memSpecs_hole C.mem) (by rw [ho]; exact drainSpec_hole C.drain)

/-- **A stop that a run from `s` reaches inside the setup**, as runs: from `s` to the setup's entry, and from there to the
stop. -/
theorem PoolStopIn.run {s e : MachineState} (h : PoolStopIn rt Si tb off s e) : SetupStop e ∧ ∃ m' : MachineData,
    ProverX64V3Clmul.DispKit.RunTo Host.exe s ⟨m', Kraken.label! poolInitLabel⟩ ∧
      ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m', Kraken.label! poolInitLabel⟩ e := by
  obtain ⟨_, _, h1, m1, -, r1, r2⟩ := h
  obtain ⟨_, _, _, _, m', -, r1', r2', he⟩ := h1.resolve_right fun hn ↦ hn (r1.trans (r2.mono fun _ h ↦ h.elim))
  exact ⟨.inr ⟨m', r2'.runTo, he⟩, m', r1'.runTo, r2'.runTo⟩

/-- **The setup for each end in `Ep` that a run from `s` reaches**, with the hole owned. -/
theorem poolUp_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (d0 : DataMem) (s : MachineState) :
    PoolUpAt (holeRt rt d0) Si tb off (Disp.PlAt tb off) (ColdTiedOf Ep (holeRt rt d0) Si tb off s) :=
  Disp.poolUpAt_placed fun σ T ↦ callOrStop_tied (hE d0 σ T) fun _ h ↦ .inr ⟨σ, T, h⟩

/-- A run with the tied stops, from a state that a run from `s` reaches. -/
theorem untie {P G : MachineState → Prop} {s e : MachineState} (hr : Runs Host.exe s e)
    (h : Eventually (step1 Host.exe) (fun st ↦ (G st ∨ ¬ Runs Host.exe s st) ∨ P st) e) :
    Eventually (step1 Host.exe) (fun st ↦ (G st ∨ P st) ∧ Runs Host.exe s st) e :=
  (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ ⟨h, h'⟩ ↦
    have hs := hr.trans h'
    ⟨h.imp_left fun h ↦ h.resolve_right fun hn ↦ hn hs, hs⟩

/-- The start's facts do not name the stops. -/
theorem Cx.Started.stops {c : Cx} (G : MachineState → Prop) {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64}
    {sc : Scratches}
    {a1 : BuildArgs} {m1 : MachineData} (h : c.Started rt₀ σ1 T p wp sc a1 m1) :
    { c with Stp := G }.Started rt₀ σ1 T p wp sc a1 m1 := ⟨h.regs, h.ret, h.off, h.args, h.pre, h.main, h.count, h.kept⟩

/-- **The nested cuts with the stops that a run from the start reaches**, from those with the tied stops. -/
theorem Cx.nest_untie {c : Cx} {G : MachineState → Prop} {s : MachineState}
    (hS : c.Stp = fun e ↦ G e ∨ ¬ Runs Host.exe s e)
    (h : Eventually (step1 Host.exe) c.Nest s) : Eventually (step1 Host.exe) { c with Stp := G }.Nest s := by
  unfold Cx.Nest Cx.Tail Cx.Last at h
  rw [hS] at h
  exact (untie (.refl s) h).mono fun cut ⟨hx, hr⟩ ↦ hx.imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1,
    h2.imp_right fun ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, St, W⟩ ↦
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, St.stops G, W⟩,
    (untie hr h3).mono fun st ⟨hy, hr2⟩ ↦ hy.imp_right fun ⟨p1, p2, p3⟩ ↦ ⟨p1, p2, (untie hr2 p3).mono fun _ hz ↦
      hz.1.imp_right fun ⟨q1, qE, q2⟩ ↦ ⟨q1, qE, q2.mono fun _ ⟨r1, y1, y2, y3, y4, y5, y6, y7, y8, St, r2⟩ ↦
        ⟨r1, y1, y2, y3, y4, y5, y6, y7, y8, St.stops G, r2⟩⟩⟩⟩

/-- **The premises of the arms but for the fills, for the prover's build**, for stops `G` that hold the ends of the setup of `POOL` (`hup`) and of `block_lanes_into` (`hbl`). `K`: the placed code. `F`: the start's facts with no pool; `hl`, `hreads`, `hi`, `hc`: the image, the dispatcher's scratch and the process with no pool. -/
theorem coldCxS_envP {G : MachineState → Prop} {K : Prop} (hbl : BlockLanesS G (holeRt rt m.dmem) (max Sr ProverAsm.Statement.Keccak.linearStack + 1400)) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : K) :
    (coldCxS G rt S Si off n cd σ tb pool wp line prog img steps a m).EnvP K
        (max Sr ProverAsm.Statement.Keccak.linearStack + 1400)
      Sd S2 Sm := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hτ : TausFit a.layout := by
    have h := F.admitted
    rw [F.layout] at h ⊢
    exact tausFit_of_layoutOf h
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have h0 := C.pad
  have h3 := C.fillD
  have hle : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack + 1400 := by omega
  exact {
    code := hcode
    start := F.hole_owned
    link := hl
    reads := hreads
    offFrame := hi
    cold := hc.hole_owned
    up := hup
    held := hL
    threads := hn
    memLen := hf.memLen
    taus := hτ
    panicOk := fun i ↦ ⟨.inl ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt,
        hf.window, hf.memory, hf.ops⟩⟩
    si8 := C.si8
    si := C.si
    sr := by show max Sr ProverAsm.Statement.Keccak.linearStack + 1400 + 8 ≤ S; omega
    sm := C.copyM
    budget := C.budget
    claim := C.claim
    job := by show Sd + 768 ≤ S; omega
    drainS := by show Sd + drainFrame + 8 ≤ S; omega
    linear := C.linear
    memset := (memset_hole C.memset).up hle
    memcpy := (memcpy_hole C.memcpy).up hle
    memcpyM := memcpy_hole C.memcpyM
    free := (free_hole C.free).up hle
    blockLanes := hbl
    drain := drainSpec_hole C.drain
    lone := loneLib_hole C.lone }

/-- **The premises of the arms but for the fills, for the prover's build**, for stops `G` that hold a failed allocation (`hF`) and the ends of the setup of `POOL` (`hup`): `coldCxS_envP`. -/
theorem coldCxS_env {G : MachineState → Prop} {K : Prop} (hF : ∀ e, FailStop e → G e) (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : K) (hcs : Callees1856 kr kf kb kl kn) :
    (coldCxS G rt S Si off n cd σ tb pool wp line prog img steps a m).EnvOf K (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) Sd S2 Sm := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have hle1 : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack := by omega
  have hbl : BlockLanesS G (holeRt rt m.dmem) (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) := fun s d m' hm ↦ (BlockLanesS.of_placed hcs.blockLanes hcs.lanes hcs.linear ((malloc_hole C.malloc).up hle1)
    ((calloc_hole C.calloc).up hle1) ((free_hole C.free).up hle1) (Nat.le_refl _) (by omega) (by omega) s d m' hm).mono fun _ hx ↦ hx.imp_right (hF _)
  exact { coldCxS_envP hbl hup F hL hspan hl hreads hi hc hn C hcode with fail := hF }

/-- **The premises of the arms, for the prover's build.** `F`: the start's facts with no pool; `hl`, `hreads`, `hi`,
`hc`: the image, the
dispatcher's scratch and the process with no pool. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem coldCx_env_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km) (hfc : S4.FillsCode)
    (hcs : Callees1856 kr kf kb kl kn) :
    (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).Env
        (max Sr ProverAsm.Statement.Keccak.linearStack + 1400)
      Sd S2 Sm kt kj kR kL kn kc km where
  toEnvOf := coldCxS_env (fun _ h ↦ .inl (.inl h)) (poolUp_ends hE m.dmem _) F hL hspan hl hreads hi hc hn C hcode hcs
  fills := fun T p wp' sc ho ↦ C.fills hcode.main.but hfc _ _ T p wp' sc ho

/-- **The premises of the arms, for the prover's build.** `F`: the start's facts with no pool; `hl`, `hreads`, `hi`,
`hc`: the image, the
dispatcher's scratch and the process with no pool. -/
theorem coldCx_env (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km) (hfc : S4.FillsCode)
    (hcs : Callees1856 kr kf kb kl kn) :
    (coldCx rt S Si off n cd σ tb pool wp line prog img steps a m).Env
        (max Sr ProverAsm.Statement.Keccak.linearStack + 1400)
      Sd S2 Sm kt kj kR kL kn kc km :=
  coldCx_env_ends (fun _ ↦ (C.df.hole _).from) F hL hspan hl hreads hi hc hn C hcode hfc hcs

/-- **The contracts before 1038**, for the prover's build and stops `G` that hold a failed allocation. -/
theorem coldCxS_head {G : MachineState → Prop} (hF : ∀ e, FailStop e → G e) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hd : σ.tls 0 = tb)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hcs : Callees1856 kr kf kb kl kn) :
    (coldCxS G rt S Si off n cd σ tb pool wp line prog img steps a m).Head
        (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) 13696 := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have h0 := C.pad
  have hle : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack + 1400 := by omega
  have hle1 : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack := by omega
  exact {
    ss := by show 13696 + 8 ≤ S; omega
    dispatcher := hd
    malloc := (malloc_hole C.malloc).up hle
    tls := (tls_get_addr_hole C.tls).up hle
    plt := C.plt
    alloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hpA ((malloc_hole C.malloc).up hle)
        ((posix_memalign_hole C.aligned).up hle1)
      (by omega)
    reserve := fun s h m' hm ↦ (ReserveS.of_placed hcs.reserve hcs.grow ((malloc_hole C.malloc).up hle1)
        ((realloc_hole C.realloc).up hle1)
      (by omega) s h m' hm).mono fun _ hx ↦ hx.imp_right (hF _)
    sort := .of_placed hcs.sort (Nat.le_refl _) }

/-- **The contracts before 1038**, for the prover's build. -/
theorem coldCx_head {Ep : MachineState → Prop} (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hd : σ.tls 0 = tb)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hcs : Callees1856 kr kf kb kl kn) :
    (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).Head
        (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) 13696 :=
  coldCxS_head (fun _ h ↦ .inl (.inl h)) C hd hpA hcs

/-- **The contracts of the table fills**, with a pool and with none, for the prover's build and the stops `G`; and those with none once more, with the setup's call and return named (`ColdFillsSpecBy`). -/
theorem coldCxS_fills_named {G : MachineState → Prop} (hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) G) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    (coldCxS G rt S Si off n cd σ tb pool wp line prog img steps a m).Fills (S - 8) (Sr + 512) ∧
      ProverAsm.Layout.TableFill.ColdFillsSpecBy (holeRt rt m.dmem) (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) G := by
  have h1 := C.fillB
  have h2 := C.fillS
  have h3 := C.fillD
  have h4 := C.fillL
  have h5 := C.fillI
  have e2 : drainFrame = 128 := rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt m.dmem).budget) (Sd := Sd) h1 h2
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩, ⟨_, pC⟩,
      ⟨_, pI⟩, ⟨_, pF⟩,
    ⟨⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩⟩, ⟨_, n1⟩, ⟨_, n2⟩, ⟨_, n3⟩, ⟨_, n4⟩, ⟨_, n5⟩⟩ := id hfc
  have hK := keccak_claim (rt := holeRt rt m.dmem) (Sd := Sd) tK pC pP b5 b6 b7
  have hcall : ProverAsm.Layout.TableFill.ColdFillsSpecBy (holeRt rt m.dmem) (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) G :=
    cold_fills_spec_call pS pD pJ pK pA tS tD tJ tA pC pI pF (Sr := Sr) (Sd := Sd) (by omega) (by omega) b1 b2 b3
      b4 (memcpy_hole C.memcpy) (tls_get_addr_hole C.tls) C.plt (memSpecs_hole C.mem) (drainSpec_hole C.drain) hK
          (by show 72464 + Si ≤ S - 8; omega) C.si8
      hup fun _ _ _ _ _ _ h ↦ h.scratch
  exact ⟨{
    sf := by show S - 8 + 8 ≤ S; omega
    sp := by show Sr + 512 + 8 ≤ S; omega
    columns := nCommitted_spec n1 n2 n3 n4 n5
    padding := paddingSpec q1 q2 q3 q4 q5 (calloc_hole C.calloc) (Nat.le_refl _)
    cold := fun _ _ hk ↦ (hcall _ _ hk).clause
    warm := fills_spec pS pD pJ pK pA tS tD tJ tA pC pI pF (Sr := Sr) (Sd := Sd) (by omega) (by omega) b1 b2 b3
      b4 (memcpy_hole C.memcpy) (tls_get_addr_hole C.tls) C.plt (memSpecs_hole C.mem) (drainSpec_hole C.drain) hK }, hcall⟩

/-- **The contracts of the table fills**, with a pool and with none, for the prover's build; and those with none once more, with the setup's call and return named (`ColdFillsSpecBy`). The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem coldCx_fills_named_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).Fills (S - 8) (Sr + 512) ∧
      ProverAsm.Layout.TableFill.ColdFillsSpecBy (holeRt rt m.dmem) (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) (ColdTiedOf Ep (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩) :=
  coldCxS_fills_named (poolUp_ends hE m.dmem _) C hfc

/-- **The contracts of the table fills**, with a pool and with none, for the prover's build. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem coldCx_fills_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).Fills (S - 8) (Sr + 512) :=
  (coldCx_fills_named_ends hE C hfc).1

/-- **The contracts of the table fills**, with a pool and with none, for the prover's build. -/
theorem coldCx_fills (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    (coldCx rt S Si off n cd σ tb pool wp line prog img steps a m).Fills (S - 8) (Sr + 512) :=
  coldCx_fills_ends (fun _ ↦ (C.df.hole _).from) C hfc

/-- **118 to 2656 with no pool at 118, for the prover's build and each count of threads**: the nested cuts of
`Cx.Nest`, the stops those that
a run from the start reaches (`ColdEndStop`). The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem coldCx_run_ends {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (hd : σ.tls 0 = tb) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) :
    Eventually (step1 Host.exe) { coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m with
      Stp := ColdEndStopOf Ep (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ }.Nest ⟨m, Host.addrOf (cd + 118)⟩ :=
  Cx.nest_untie rfl ((coldCx_env_ends hE F hL hspan hl hreads hi hc hn C hcode hfc hcs).run (coldCx_head C hd hpA hcs)
    (coldCx_fills_ends hE C hfc))

/-- **118 to 2656 with no pool at 118, for the prover's build and each count of threads**: the nested cuts of
`Cx.Nest`, the stops those that
a run from the start reaches (`ColdEndStop`). -/
theorem coldCx_run (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld)
    (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb)
        (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (hd : σ.tls 0 = tb) (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) :
    Eventually (step1 Host.exe) { coldCx rt S Si off n cd σ tb pool wp line prog img steps a m with
      Stp := ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ }.Nest ⟨m, Host.addrOf (cd + 118)⟩ :=
  coldCx_run_ends (fun _ ↦ (C.df.hole _).from) F hL hspan hl hreads hi hc hn hd C hcode hpA hfc hcs

end

#guard_axioms coldCx_run
#guard_axioms PoolStopIn.run
#guard_axioms coldCx_env
#guard_axioms coldCxS_env
#guard_axioms coldCxS_envP
#guard_axioms coldCx_head
#guard_axioms Cx.nest_untie
#guard_axioms coldCx_fills_named_ends

end ProverAsm.Contract.Prove.EntryImage
