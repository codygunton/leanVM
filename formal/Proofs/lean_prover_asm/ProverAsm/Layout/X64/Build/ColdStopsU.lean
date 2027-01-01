module

public import ProverAsm.Layout.X64.Build.ColdStops
public import ProverAsm.Layout.X64.Build.TopoMoved
public import ProverAsm.Runtime.X64.Topology.InitDf

/-!
# `g_powers`' cold route (118 to 339) with `TOPOLOGY` not set

On the cold route the build may start before `TOPOLOGY` is set: its `Once` word is `3`. Then `g_powers`' dispatch calls
its setup (1298) before the rest of D1. After the setup the run is that of a start with `TOPOLOGY` set (`topo_moved`):
the start `m1` is `m0` with the setup's bytes (`TopoW`), the runtime the start's.

- `TopoStopIn s0 st`: `st` is an end of `TOPOLOGY`'s setup entered on a run from `s0`; `TopoStopIn.stageStop`: a named
  stop of each stage that lists the setup (`topoSite`); `topoInit_tied`: the setup's contract with its ends so tied;
- `cold_339CU`: 118 to 339 from that start, the stops `Stp` with the failed allocation's call (`StopOkC`), the ends of
  `POOL`'s setup (`Gs`) and of `TOPOLOGY`'s (`Gt`);
- `cold_339_namedU`: the same with the stops of `coldPowersStage k`, and no other.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.DispKit (Runs PoolInitEnds)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **An end of `TOPOLOGY`'s setup on a run from `s0`**: a possible run from `s0` entered the setup at `c`, and `st` is an
end of its contract (`TopologyInitEnd`). -/
def TopoStopIn [Host] (s0 st : MachineState) : Prop :=
  ∃ c : MachineState, Reaches s0 c ∧ c.pc = Kraken.label! topologyInitLabel ∧ TopologyInitEnd AtStop st

end

public section

variable [Host] {G : Stage} {rt : Runtime} {Si : Nat} {tb : BitVec 64} {s0 st : MachineState}

/-- **An end of `TOPOLOGY`'s setup on a run from `s0` is a named stop** of each stage that lists the setup. -/
theorem TopoStopIn.stageStop (hG : topoSite ∈ G.subs) (h : TopoStopIn s0 st) : StageStop G s0 st :=
  let ⟨_, hr, hpc, he⟩ := h
  .sub hG hr hpc he

/-- **`TOPOLOGY`'s setup with its ends tied to `s0`**: each end of a setup entered on a run from `s0` is `TopoStopIn s0`,
else the entry is a state that no run from `s0` reaches. -/
theorem topoInit_tied (h : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt Si tb) (s0 : MachineState) :
    Topo.TopologyInitDfIn (fun st ↦ TopoStopIn s0 st ∨ ¬ Runs Host.exe s0 st) rt Si tb := fun σ m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! topologyInitLabel⟩
  · exact (h σ m hm).mono fun _ h1 ↦ h1.imp_right fun he ↦ .inl ⟨_, Runs.reaches hr, rfl, he⟩
  · exact .done _ (.inr (.inr hr))

variable {k kt : Nat} {S Sr n0 : Nat} {σ0 : RtState} {off : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 : BitVec 64} {line : BitVec 64 × Nat}
  {m0 : MachineData} {Stp : MachineState → Prop}

/-- **From the build's start (118) with `TOPOLOGY` not set to `split_stack`'s start (339)**: past `TOPOLOGY`'s setup,
the run is that of the start `m1` (`{ m0 with dmem := d1 }`) with the setup's bytes (`TopoW`), `TOPOLOGY` set with `nT`
threads, no pool (`WarmStartAt (some nT)`, `ColdAt` at the start's runtime); from `m1` it reaches 339 as `cold_339C` says.
Or a stop of `Stp`, which has the failed allocation of `g_powers`' buffer with its call (`StopOkC`), the setup's stops of
`POOL` (`Gs`) and of `TOPOLOGY` (`Gt`). -/
theorem cold_339CU {G : Stage} [StopOkC G Stp (onFoot a m0)]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) {Gs Gt : MachineState → Prop}
    (hstop : ∀ e, Gs e → Stp e) (htstop : ∀ e, Gt e → Stp e)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartCore (some n0) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hB : BuildPreCore (some n0) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line)
      proveBuildLoc (onFoot a m0) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hU : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3)
    (hdfT : Topo.TopologyInitDfIn Gt rt Si tb) (hup : PoolUpAt rt Si tb off (Disp.PlAt tb off) Gs)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦ (∃ nT d1, nT < 2 ^ 64 ∧ TopologyAt nT d1 ∧
        (∀ q, ¬ TopoW tb q → d1.get? q = m0.dmem.get? q) ∧
        WarmStartAt (some nT) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line)
          { m0 with dmem := d1 } ∧
        ColdAt proveImage rt σ0 tb off line { m0 with dmem := d1 } ∧
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a { m0 with dmem := d1 }) (tb + addrOf inTaskDtpoffLabel)
            { m0 with dmem := d1 } c339F
          (PFAt (some nT) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line)
            (onFoot a { m0 with dmem := d1 }) k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 }) g e) ∨
        2 ≤ nT ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a nT line { m0 with dmem := d1 }
          fun σ1 p wp sc m1 ↦ ∃ g, AtB k σ1 nT sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 nT p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g e)) ∨ Stp e)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hS8 := F.eight
  have h16 : 16 ≤ S := by omega
  have hi : ImageOffFrame S tb m0 := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, (List.mem_append.mp hr).elim
    (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)),
    hq⟩ hx
  refine (front_cT (Stp := Stp) hG hp hB hSr hmal htls hplt).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (cT_stepU hp hB hS8 hU hA).bind fun s ⟨g, hA⟩ ↦ (cTopoU_step hp hB hS8 hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (topo_call (Stp := Gt) hp hdfT hSi h8 hl hi hc hB hU hA).bind fun e he ↦ ?_
  rcases he with he | ⟨σ, c, m', hr, hbuf, hC, hcc, -, hQ, hpc, hrsp, hmem, hregs, hdf⟩
  · exact .done _ (.inr (htstop e he))
  obtain ⟨d1, M⟩ := exists_topoMoved tb m0 e.data.dmem
  obtain ⟨nT, htop, hT, hmap, hstd, hrnd, g', hA'⟩ := topo_moved hB hS8 hSi h16 F.link hi hreads F.topoW_mapped hA hr
    hbuf hC hcc hQ hrsp hmem hregs hdf M
  have F1 := F.topoSet hreads M.old hmap htop
  have hc1 := hc.topoSet hl M.old (fun q hw ↦ (M.new q hw).trans (hmem q)) hmap hstd hrnd
  have hB1 := F1.buildPre
  obtain ⟨-, -, -, -, eReads, -⟩ := F.topoSame hreads M.old
  have hreads1 : RegionsApart (imageList tb) (buildReads proveBuildLoc { m0 with dmem := d1 }) := by
    rw [eReads]; exact hreads
  rw [← F.foot_same hreads M.old] at hA'
  have ee : (⟨e.data, Host.addrOf (k + 218)⟩ : MachineState) = e := by rw [← hpc]
  rw [← ee]
  have post : ∀ {x}, ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a { m0 with dmem := d1 })
        (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 } c339F
        (PFAt (some nT) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line)
          (onFoot a { m0 with dmem := d1 }) k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 }) g x) ∨
      2 ≤ nT ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a nT line { m0 with dmem := d1 }
        fun σ1 p wp sc m1 ↦ ∃ g, AtB k σ1 nT sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
          (PF rt S σ1 nT p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
            m1) g x) →
      (∃ nT d1, nT < 2 ^ 64 ∧ TopologyAt nT d1 ∧ (∀ q, ¬ TopoW tb q → d1.get? q = m0.dmem.get? q) ∧
        WarmStartAt (some nT) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line)
          { m0 with dmem := d1 } ∧
        ColdAt proveImage rt σ0 tb off line { m0 with dmem := d1 } ∧
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a { m0 with dmem := d1 }) (tb + addrOf inTaskDtpoffLabel)
            { m0 with dmem := d1 } c339F
          (PFAt (some nT) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line)
            (onFoot a { m0 with dmem := d1 }) k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 }) g x) ∨
        2 ≤ nT ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a nT line { m0 with dmem := d1 }
          fun σ1 p wp sc m1 ↦ ∃ g, AtB k σ1 nT sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 nT p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g x)) ∨ Stp x :=
    fun h ↦ .inl ⟨nT, d1, hT, htop, M.old, F1, hc1, h⟩
  refine (cD218_step hp hB1.core hS8 hA').bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | ⟨h2, g, -, hA⟩
  · exact (inline_run hp hB1 hS8 hA).mono fun e ⟨g, hA⟩ ↦ post (.inl ⟨g, { hA with p := inline_front hB1 hA.p }⟩)
  · exact (d1_cold hp hpT F1 hreads1 hl hc1 hup h2 hT h8 hSi hd h40 hSd hbud hA).mono fun e h ↦
      h.elim (fun h ↦ .inr (hstop e h)) fun h ↦ post (.inr ⟨h2, h⟩)

/-- **`g_powers`' cold route with `TOPOLOGY` not set, with its stops named**: from the build's start (118) as in
`cold_339CU`, or to a named stop of `coldPowersStage k` with its cause: the failed allocation of `g_powers`' buffer, or a
named end of `TOPOLOGY`'s or `POOL`'s setup. `StopFacts` refutes the panics. -/
theorem cold_339_namedU (hf : StopFacts a) (hE : PoolInitEnds rt Si tb off)
    (hT : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt Si tb)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartCore (some n0) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hB : BuildPreCore (some n0) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line)
      proveBuildLoc (onFoot a m0) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hU : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦ (∃ nT d1, nT < 2 ^ 64 ∧ TopologyAt nT d1 ∧
        (∀ q, ¬ TopoW tb q → d1.get? q = m0.dmem.get? q) ∧
        WarmStartAt (some nT) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line)
          { m0 with dmem := d1 } ∧
        ColdAt proveImage rt σ0 tb off line { m0 with dmem := d1 } ∧
        ((∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a { m0 with dmem := d1 }) (tb + addrOf inTaskDtpoffLabel)
            { m0 with dmem := d1 } c339F
          (PFAt (some nT) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line)
            (onFoot a { m0 with dmem := d1 }) k tb (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d1 }) g e) ∨
        2 ≤ nT ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a nT line { m0 with dmem := d1 }
          fun σ1 p wp sc m1 ↦ ∃ g, AtB k σ1 nT sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 nT p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g e)) ∨ StageStop (coldPowersStage k) ⟨m0, Host.addrOf (k + 118)⟩ e)
      ⟨m0, Host.addrOf (k + 118)⟩ :=
  have hf' : StopFacts (onFoot a m0) :=
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  haveI := named_stopOkC (G := coldPowersStage k) ⟨m0, Host.addrOf (k + 118)⟩ hf'
  untie (cold_339CU (coldPowersStage_malloc k) (fun _ h ↦ h)
    (fun _ h ↦ h.imp_left (TopoStopIn.stageStop (coldPowersStage_topo k))) hp hpT F hB hreads hl hc hU
    (topoInit_tied hT _) (Disp.poolUpAt_placed (poolInitIn_named (coldPowersStage_pool k) hE _)) h8 hSi hd h40 hSd hbud
    hSr hmal htls hplt)

end

#guard_axioms TopoStopIn.stageStop
#guard_axioms topoInit_tied
#guard_axioms cold_339CU
#guard_axioms cold_339_namedU

end ProverAsm.Layout.X64.Build
