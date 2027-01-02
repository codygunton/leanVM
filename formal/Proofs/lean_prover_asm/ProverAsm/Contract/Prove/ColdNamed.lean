module

public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.StopsNamed
public import ProverAsm.Layout.X64.Build.S2ColdNamed
import ProverAsm.Heavy

/-!
# The build from 118 to 2656 with no pool at its start, with its stops named (x86-64)

`coldCx_run` ends at 2656, at a failed allocation with no cause, or inside `POOL`'s setup. Here each failed allocation is a named stop of the build's stage, as `WarmStart.named` has it for a pool that is ready:

- `StopOkC.mono`: more stops;
- **`Cx.EnvP.named`**: 118 to 2656 with two threads or more, for stops that hold the named stops of a stage `G` (`StopOkC`): the build's result with the window that the run had at 1856, or a stop;
- **`coldCx_named`**: the same for the prover's build. A stop is one of `buildStage` from the start, or an end in `Ep` of a call of `POOL`'s setup that the run makes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverAsm.Runtime.X64.RustAlloc (RustAllocStageSpec rust_alloc_stage)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverX64V3Clmul.DispKit (Runs PoolInitIn callOrStop_tied)
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

/-- **More stops** hold the stage's named stops too. -/
theorem _root_.ProverAsm.Layout.X64.Build.StopOkC.mono [Host] {G : Stage} {Stp Stp' : MachineState → Prop} {a : BuildArgs} (h : StopOkC G Stp a) (hs : ∀ e, Stp e → Stp' e) : StopOkC G Stp' a where
  panic := h.panic.imp_right fun f st hst ↦ hs _ (f st hst)
  fail := fun s hm c r st hc hg he ↦ hs _ (h.fail s hm c r st (fun h ↦ hc (hs _ h)) hg he)
  sub := fun d hm c st hc hpc hr he ↦ hs _ (h.sub d hm c st (fun h ↦ hc (hs _ h)) hpc hr he)
  claim := fun d hm c st hc hpc hr he ↦ hs _ (h.claim d hm c st (fun h ↦ hc (hs _ h)) hpc hr he)

/-- **118 to 2656 with no pool at 118 and two threads or more**, for stops that hold the named stops of the stage `G`: the build's result and the window `cut` at 1856 that the run had, or a stop. `hG`, `hGr`, `hGd`: the build's own calls that may fail, and the dispatch of `run` (D3), are of the stage. -/
theorem Cx.EnvP.named [Host] {c : Cx} {G : Stage} {Sr Ss Sd S2 Sm Sf Sp kt kj kR kL kLin kc km ka : Nat} (E : c.EnvP (BuildCode c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm) (hst : ∀ i, StopOkC G c.Stp { c.a with inputs := i })
    (hG : MallocsIn G c.cd) (hGr : RustAllocIn G c.cd ka) (hGd : runDisp (runCalls kR) c.cd ∈ G.disps) (hSs : Ss + 8 ≤ c.S) (hmal : MallocSpec c.rt Sr) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr")
    (hal : RustAllocStageSpec c.rt Sr ka) (hres : ReserveS c.Stp c.rt Sr) (hsort : SortS c.Stp c.rt Ss) (hSf : Sf + 8 ≤ c.S) (hSp : Sp + 8 ≤ c.S) (hnc : NCommittedSpec) (hpad : S4.PaddingS c.Stp c.rt Sp)
    (hcf : ColdFillsSpecS c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off) c.Stp) (hfs : FillsSpecS c.rt Sf c.cell c.tb c.off)
    (hf : ∀ T p wp sc, sc.off = c.off → FillsRunP c.Stp c.rt c.S c.cd T p wp c.cell c.tb sc) (hn : 2 ≤ c.n) :
    Eventually (step1 Host.exe) (fun st ↦ c.Stp st ∨ st.pc = Host.addrOf (c.cd + 2656) ∧ ∃ cut, c.Window cut ∧ c.Ended cut st.data) ⟨c.m0, Host.addrOf (c.cd + 118)⟩ := by
  have hb := E.budget
  have hs := E.claim
  have : ∀ m, StopOkC G c.Stp (onFoot c.a m) := fun m ↦ hst (argFoot c.a m)
  have h0 : Eventually (step1 Host.exe) c.First ⟨c.m0, Host.addrOf (c.cd + 118)⟩ :=
    cold_1038C (G := G) hG hGr (fun _ h ↦ h) E.code.main.but E.code.gPowers E.start E.reads E.link E.cold E.up E.threads E.si8 E.si E.drain (by omega) E.drainS (by omega) E.sr hSs hmal htls hplt hal E.free hres hsort
  have cut : ∀ e, c.EnvP (BuildCodeBut e c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm := fun e ↦ { E with code := E.code.but e }
  refine ((cut 1856).front h0).bind fun s hs ↦ ?_
  rcases hs with hs | hs
  swap
  · exact .done _ (.inl hs)
  refine ((cut 2010).to2009 (fun s e h1 h2 h3 h4 ↦ (hst c.a.inputs).claim _ hGd s e h1 h2 h3 h4) hs).bind fun e he ↦ ?_
  rcases he with he | ⟨-, -, he⟩
  · exact .done _ (.inl he)
  exact ((cut 2656).to2656 hSf hSp hnc hpad hcf hfs hf hn he).mono fun _ h ↦ h.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, s.data, Cx.window_at E.start E.link E.offFrame E.cold E.held hs, h2⟩

/-- **The stops of the prover's build with no pool at its start `s`**: a named stop of its stage, or an end in `Ep` of a call of `POOL`'s setup that a run from `s` makes; or a state that no run from `s` reaches. -/
@[expose] def ColdNamedStop [Host] (Ep : MachineState → Prop) (rt : Runtime) (Si cd ka kR : Nat) (tb : BitVec 64) (off : Nat) (s e : MachineState) : Prop :=
  (StageStop (buildStage (runCalls kR) cd ka) s e ∨ PoolStopInOf Ep rt Si tb off s e) ∨ ¬ Runs Host.exe s e

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64}
  {line : BitVec 64 × Nat} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **118 to 2656 with no pool at 118 and two threads or more, for the prover's build, each stop named**: a stop of `buildStage` from the start, or an end in `Ep` of a call of `POOL`'s setup that the run makes. The setup ends in `Ep` only (`hE`). -/
theorem coldCx_named {Ep : MachineState → Prop} (hE : ∀ d, PoolInitIn Ep (holeRt rt d) Si tb off) (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hi : ImageOffFrame S tb m) (hc : ColdAt proveImage rt σ tb off line m) (h2 : 2 ≤ n) (hn : n < 2 ^ 64)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km) (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn) :
    Eventually (step1 Host.exe) (fun st ↦ (StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨ PoolStopInOf Ep (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st) ∨
      st.pc = Host.addrOf (cd + 2656) ∧ ∃ cut, (coldCxS (ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) rt S Si off n cd σ tb pool wp line prog img steps a m).Window cut ∧
        (coldCxS (ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) rt S Si off n cd σ tb pool wp line prog img steps a m).Ended cut st.data) ⟨m, Host.addrOf (cd + 118)⟩ := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have h0 := C.pad
  have hle : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack + 1400 := by omega
  have hle1 : Sr ≤ max Sr ProverAsm.Statement.Keccak.linearStack := by omega
  have hf := stopFacts_of_run F.rows F.layout F.admitted hspan
  have hst : ∀ i, StopOkC (buildStage (runCalls kR) cd ka) (ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) { a with inputs := i } := fun i ↦
    (named_stopOkC (G := buildStage (runCalls kR) cd ka) (a := { a with inputs := i }) ⟨m, Host.addrOf (cd + 118)⟩
      ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩).mono fun _ h ↦ h.imp_left .inl
  have := hst a.inputs
  have hup : PoolUpAt (holeRt rt m.dmem) Si tb off (Disp.PlAt tb off) (ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) :=
    Disp.poolUpAt_placed fun σ T ↦ callOrStop_tied (hE m.dmem σ T) fun _ h ↦ .inr ⟨σ, T, h⟩
  have hbl := BlockLanesS.of_sub (G := buildStage (runCalls kR) cd ka) (Stp := ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) (a := { a with inputs := a.inputs }) blockLanesSub_mem
    (BlockLanesE.of_placed hcs.blockLanes hcs.lanes hcs.linear (malloc_hole (d0 := m.dmem) (C.malloc.up hle1)) (calloc_hole (C.calloc.up hle1)) (free_hole (C.free.up hle1)) (Nat.le_refl _) (by omega) (by omega))
  have E := coldCxS_envP (cd := cd) hbl hup F hL hspan hl hreads hi hc hn C hcode
  have I := (coldCxS_fills_named (σ := σ) (n := n) (cd := cd) (pool := pool) (wp := wp) (line := line) (prog := prog) (img := img) (steps := steps) (a := a) hup C hfc).1
  have hpad := PaddingS.of_sub (G := buildStage (runCalls kR) cd ka) (Stp := ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) (a := { a with inputs := a.inputs })
    (fun _ hp ↦ buildStage_padding (List.of_mem_zip (show _ ∈ ProverAsm.Statement.Build.X64.tableVtables.zip _ from hp)).1) (PaddingE.of_placed hfc (calloc_hole (d0 := m.dmem) C.calloc) (Nat.le_refl _))
  have h1 := C.fillB
  have h3 := C.fillD
  have h4 := C.fillL
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt m.dmem).budget) (Sd := Sd) C.fillB C.fillS
  have run := E.named (Ss := 13696) hst (fun _ hd ↦ buildStage_malloc hd) buildStage_rustAlloc buildStage_run (by show 13696 + 8 ≤ S; omega) (malloc_hole (C.malloc.up hle)) (tls_get_addr_hole (C.tls.up hle)) C.plt
    (rust_alloc_stage hpA (malloc_hole (C.malloc.up hle)) (posix_memalign_hole C.aligned) (by omega))
    (ReserveS.of_sub (G := buildStage (runCalls kR) cd ka) (Stp := ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) (a := { a with inputs := a.inputs }) reserveSub_mem (ReserveE.of_placed hcs.reserve hcs.grow (malloc_hole C.malloc) (realloc_hole C.realloc) (by omega)))
    (SortS.of_sub (G := buildStage (runCalls kR) cd ka) (Stp := ColdNamedStop Ep (holeRt rt m.dmem) Si cd ka kR tb off ⟨m, Host.addrOf (cd + 118)⟩) (a := { a with inputs := a.inputs }) sortSub_mem (SortE.of_placed hcs.sort (Nat.le_refl _)))
    I.sf I.sp I.columns hpad I.cold I.warm
    (fun T p wp' sc ho ↦ S4.fills_run_ofP hcode.main.but hfc _ (rt := holeRt rt m.dmem) (Sr := Sr) (Sd := Sd) (Sf := S - 8) (by omega) I.sp (by omega) I.sf b1 b2 b3 b4 b5 b6 b7
      (free_hole C.free) (memcpy_hole C.memcpy) (tls_get_addr_hole C.tls) C.plt (memSpecs_hole C.mem) (by rw [show sc.off = off from ho]; exact drainSpec_hole C.drain) hpad) h2
  exact (EntryImage.untie (.refl _) run).mono fun _ h ↦ h.1

end

#guard_axioms ProverAsm.Layout.X64.Build.StopOkC.mono
#guard_axioms Cx.EnvP.named
#guard_axioms coldCx_named

end ProverAsm.Contract.Prove.EntryImage
