module

public import ProverX64V3Clmul.Runtime.SetupNarrow
public import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Heavy

/-!
# 118 to 1856 with no pool at 118, alone

`coldCx_run` goes to 2656 and takes the premises of the whole run. `coldCx_window` stops at 1856, and takes only what
the code before 1856 needs: no table's fill, no claim of the writer's, no copy of the memory.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.DispKit (Runs PoolInitIn callOrStop_tied)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- What the arms before 1856 take: `Cx.Env` without what the later code asks. -/
structure Cx.EnvW [Host] (c : Cx) (Sr Sd kt kj : Nat) : Prop where
  main : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code c.cd
  gPowers : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt
  padTail : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj
  start : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0
  link : ImageLink proveImage c.tb
  reads : RegionsApart (imageList c.tb) (buildReads proveBuildLoc c.m0)
  offFrame : ImageOffFrame c.S c.tb c.m0
  cold : ColdAt proveImage c.rt c.σ0 c.tb c.off c.line c.m0
  up : PoolUpAt c.rt c.Si c.tb c.off (Disp.PlAt c.tb c.off) c.Stp
  held : c.a.LanesHeld
  threads : c.n < 2 ^ 64
  stopOk : ∀ i, StopOk c.Stp { c.a with inputs := i }
  si8 : 8 ≤ c.Si
  si : c.Si + 8 ≤ c.S
  sr : Sr + 8 ≤ c.S
  budget : c.rt.budget + 48 ≤ Sd
  drainS : Sd + drainFrame + 8 ≤ c.S
  memset : MemsetSpec c.rt Sr
  free : FreeSpec c.rt Sr
  blockLanes : BlockLanesS c.Stp c.rt Sr
  drain : DrainSpecMachine c.rt Sd c.cell c.off

/-- A stop, or the window at 1856. -/
def Cx.WinAt [Host] (c : Cx) (e : MachineState) : Prop :=
  c.Stp e ∨ (e.pc = Host.addrOf (c.cd + 1856) ∧ c.Window e.data)

end

public section

section
variable [Host] {c : Cx} {Sr Ss Sd kt kj : Nat} (E : c.EnvW Sr Sd kt kj)
include E

/-- **1552 to 1856 from a start with a pool.** -/
theorem Cx.EnvW.win1552 {rt₀ : Runtime} {σ1 : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a1 : BuildArgs}
    {m1 : MachineData} {s : MachineState} (St : c.Started rt₀ σ1 T p wp sc a1 m1) (hL : a1.LanesHeld)
    (hP : PoolPlaced σ1 T p wp c.cell sc m1.dmem) (hpl : 2 ≤ T → PoolPlaces σ1 T p wp c.cell sc m1.dmem)
    (hA : D2.EndAt none c.rt c.S σ1 T p wp c.cell sc a1 c.cd c.tb m1 s) : Eventually (step1 Host.exe) c.WinAt s := by
  obtain ⟨i, rfl | rfl⟩ := St.args
  swap
  · exact absurd rfl hL
  have := E.stopOk i
  have h8 := E.si8
  have hsi := E.si
  obtain ⟨_, hA⟩ := hA
  refine (s3_run (Stp := c.Stp) E.main St.pre E.sr E.blockLanes hA).mono fun s2 h2 ↦ h2.elim (fun ⟨_, h2⟩ ↦ ?_) .inl
  obtain ⟨σw, W⟩ := state_window St.pre hL (by omega) hP hpl h2
  exact .inr ⟨h2.pc, .inr ⟨rt₀, σ1, T, p, wp, sc, _, m1, σw, St, hL, W⟩⟩

/-- **From 1038 with a pool.** -/
theorem Cx.EnvW.moved {s : MachineState} (h : c.Warm1038 s) : Eventually (step1 Host.exe) c.WinAt s := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, g, St, hL, -, hP, hpl, hA⟩ := h
  exact (D2.d2_run E.main E.padTail St.pre E.sr E.memset (St.off.symm ▸ E.drain) E.budget E.drainS hA).bind
    fun s1 h1 ↦ E.win1552 St hL hP hpl h1

/-- **From 1038 with no pool.** -/
theorem Cx.EnvW.unmoved {s : MachineState} (h : c.Cold1038 s) : Eventually (step1 Host.exe) c.WinAt s := by
  obtain ⟨g, hA⟩ := h
  have : StopOk c.Stp (onFoot c.a c.m0) := E.stopOk (argFoot c.a c.m0)
  have h := E.start.buildPre
  refine (D2.d2_cold E.main E.up E.link E.offFrame E.cold h E.threads E.si8 E.si E.sr E.memset hA).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨_, h1⟩ | h1 | h1
  · refine (s3_run (Stp := c.Stp) E.main h E.sr E.blockLanes h1).mono fun s2 h2 ↦ h2.elim (fun ⟨_, h2⟩ ↦ ?_) .inl
    exact .inr ⟨h2.pc, .inl (cold_window E.link E.offFrame E.cold h E.held E.start.eight h2)⟩
  · exact .done _ (.inl h1)
  · obtain ⟨hpc, hn, g, d, σ, m, σ', p, wp', h0, hT, En⟩ := h1
    have h8 := E.si8
    have hsi := E.si
    obtain ⟨m1, N, W, K⟩ := Disp.newPool (k := c.cd) E.start E.link E.reads E.cold (hT.p.past.toPast h) En hn (by omega)
      hsi
    exact (D2.d2_warm E.main E.padTail N rfl hT h0 hpc E.drain E.budget E.drainS).bind fun s1 h1 ↦
      E.win1552 ⟨N.startRegs, N.startRet, rfl, ⟨_, .inl rfl⟩, N.pre, W.tbs, rfl,
        ⟨_, _, .inl rfl, ⟨_, rfl⟩, fun b hb ↦ .inl (List.mem_singleton.mp hb),
          fun _ ↦ W.line_live rfl, W, K⟩⟩ E.held W.placed W.places h1

/-- **118 to 1856 with no pool at 118** and two threads or more. -/
theorem Cx.EnvW.window (H : c.Head Sr Ss) : Eventually (step1 Host.exe) c.WinAt ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have hb := E.budget
  have : ∀ m, StopOk c.Stp (onFoot c.a m) := fun m ↦ E.stopOk (argFoot c.a m)
  have h0 : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
    cold_1038 (fun _ h ↦ h) E.main E.gPowers E.start E.reads E.link E.cold E.up E.threads E.si8 E.si E.drain
      (by omega) E.drainS (by omega) E.sr H.ss H.malloc H.tls H.plt H.alloc E.free H.reserve H.sort
  refine h0.bind fun s hs ↦ ?_
  rcases hs with (hs | ⟨-, hs⟩) | hs
  · exact E.unmoved hs
  · exact E.moved (Cx.warm1038 E.held hs)
  · exact .done _ (.inl hs)

end

variable [Host] {rt : Runtime} {S Sr Sd Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {line : BitVec 64 × Nat}
  {m : MachineData} {cd kt kj ka kr kf kb kl kn : Nat}

/-- **118 to 1856 with no pool at 118, for the prover's build**, two threads or more: the window, with a pool there or
with none, or a stop of this run. `hbud`: a claim's stack. -/
theorem coldCx_window
    (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m)) (hi : ImageOffFrame S tb m)
    (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64) (hd : σ.tls 0 = tb)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpJ : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kj)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hcs : Callees1856 kr kf kb kl kn)
    (hpad : max Sr ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S) (hmal : MallocSpec rt Sr)
    (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hpos : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hms : MemsetSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hdk : ProverX64V3Clmul.DispKit.PoolInitEnds rt Si tb off)
    (hdr : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (_hinit : PoolInitSpec rt Si tb off) (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) :
    Eventually (step1 Host.exe) { coldCx rt S Si off n cd σ tb pool wp line prog img steps a m with
      Stp := ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ }.WinAt
      ⟨m, Host.addrOf (cd + 118)⟩ := by
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have hle : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack + 1400 := by omega
  have hle1 : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack := by omega
  have E : (coldCx rt S Si off n cd σ tb pool wp line prog img steps a m).EnvW
      (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) Sd kt kj := {
    main := hp
    gPowers := hpT
    padTail := hpJ
    start := F.hole_owned
    link := hl
    reads := hreads
    offFrame := hi
    cold := hc.hole_owned
    up := Disp.poolUpAt_placed fun σ T ↦ callOrStop_tied ((hdk.hole _).from σ T)
      fun _ h ↦ .inr ⟨σ, T, h⟩
    held := hL
    threads := hn
    stopOk := fun i ↦ ⟨fun _ h ↦ .inl (.inl h), .inl ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt,
        hf.window, hf.memory, hf.ops⟩⟩
    si8 := h8
    si := hSi
    sr := by show max Sr ProverAsm.Statement.Keccak.linearStack + 1400 + 8 ≤ S; omega
    budget := hbud
    drainS := hSd
    memset := (memset_hole hms).up hle
    free := (free_hole hfree).up hle
    blockLanes := fun s d m' hm ↦ (BlockLanesS.of_placed hcs.blockLanes hcs.lanes hcs.linear
        ((malloc_hole hmal).up hle1) ((calloc_hole hcal).up hle1) ((free_hole hfree).up hle1) (Nat.le_refl _)
          (by omega) (by omega) s d m' hm).mono fun _ hx ↦ hx.imp_right fun h ↦ .inl (.inl h)
    drain := drainSpec_hole hdr }
  have H : (coldCx rt S Si off n cd σ tb pool wp line prog img steps a m).Head
      (max Sr ProverAsm.Statement.Keccak.linearStack + 1400) 13696 := {
    ss := by show 13696 + 8 ≤ S; omega
    dispatcher := hd
    malloc := (malloc_hole hmal).up hle
    tls := (tls_get_addr_hole htls).up hle
    plt := hplt
    alloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hpA ((malloc_hole hmal).up hle)
        ((posix_memalign_hole hpos).up hle1) (by omega)
    reserve := fun s h m' hm ↦ (ReserveS.of_placed hcs.reserve hcs.grow ((malloc_hole hmal).up hle1)
        ((realloc_hole hre).up hle1) (by omega) s h m' hm).mono fun _ hx ↦ hx.imp_right fun h ↦ .inl (.inl h)
    sort := .of_placed hcs.sort (Nat.le_refl _) }
  have h := E.window H
  unfold Cx.WinAt at h
  exact (untie (.refl _) h).mono fun cut ⟨hx, _⟩ ↦ hx.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1,
    h2.imp_right fun ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, St, W⟩ ↦
      ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, St.stops _, W⟩⟩

end

#guard_axioms coldCx_window

end ProverAsm.Contract.Prove.EntryImage
