module

public import ProverAsm.Contract.Prove.BuildEnds
public import ProverAsm.Contract.Prove.LayoutEnds
public import ProverAsm.Contract.Prove.RunCode
public import ProverAsm.Contract.Prove.CallerPlaces
import ProverAsm.Heavy

/-!
# The stages of the run, from its placed code

Each stage from Prove's entry to `ood_sample` asks where the functions that it runs are. Here one premise gives them
all: `K : RunCode cd`. `runCode` proves it from the two lists of the ingested functions, `ListPlaced` and `MorePlaced`,
at each place `cd` of `prove_execution`; `exists_runCode` gives such a place.

| stage | here | the theorem with its own places |
| --- | --- | --- |
| Prove's entry to `prove_execution`'s | `prove_to_execution_run` | `prove_to_execution_k` |
| `cpu::prove`'s entry to `prove_execution`'s | `cpu_prove_to_execution_run` | `cpu_prove_to_execution` |
| `layout_of` | `LayoutCall.of_run` | `layout_cut_placed`, `front_cut` take `LayoutCall` |
| the error exit before the build | `FrontErr.ret_run` | `FrontErr.ret` |
| 118 to 2656, no pool at 118 | `WarmStartAt.stage_run` | `WarmStartAt.stage` |
| 118 to 2656, a pool at 118 | `WarmStart.stage_run` | `WarmStart.stage` |
| 2656 to 3748 | `Built2656.toOod_run` | `commit_chain` |

`prove_to_execution_run` keeps one placement, of Prove at `b.k`: it names the place where the run starts.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Contract.Prove.PlacedCode (RunCode FrontCode)

public section

section
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood.Entry (commit_chain)
open ProverAsm.Commit.X64.Keep (ImageSource jobStack commitStack)
open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

variable [Host] {rt : Runtime} {S cd : Nat}

/-- **What the call of `layout_of` needs**, from the placed code, the library, the checked sections and the stack. -/
theorem LayoutCall.of_front {Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (K : FrontCode cd) (L : LayoutLib rt Sr) (E : LayoutSecs l secs p q v)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutCall rt S Sr l secs p q v :=
  ⟨K.layout, L, E, hr, h1, h2, h3⟩

/-- `LayoutCall.of_front` where all the code is placed. -/
theorem LayoutCall.of_run {Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)}
    {p q v : FlatSec Instr ConstExpr} (K : RunCode cd) (L : LayoutLib rt Sr) (E : LayoutSecs l secs p q v)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) :
    LayoutCall rt S Sr l secs p q v :=
  .of_front K.front L E hr h1 h2 h3

/-- **From the build's end (2656) to the end of `ood_sample` (3748)**, or to a stop entry. `Sf` is the stack of `free`
in the trace's drop. -/
theorem Built2656.toOod_run {S0 Sw Sf T off : Nat} {σ : RtState} {pool wp cell tb p w : BitVec 64} {sc : Scratches}
    {msg : List K} {iv pi : Digest256} {len : Nat} {m : MachineData} (K : RunCode cd)
    (h : Built2656 rt S σ T pool wp cell sc msg iv pi p len w m) (hI : ImageSource S σ T cell sc m)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbc : BcmpSpecDf S0) (hfree : FreeSpec rt Sf)
    (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S) (hSf : Sf + 56 ≤ S) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (cd + 3748) ∧ OodDoneAt rt S σ T pool wp cell sc iv pi msg m st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (cd + 2656)⟩ := by
  obtain ⟨_, hp⟩ := K.dropTrace
  refine (commit_chain K.commit K.main hR hbc
    (ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop hp hfree (Nat.le_refl _)) hSw hS (by omega) htb hoff h.commit
    h.start h.trace h.regions h.lend h.late hI h.msgNe).mono fun st hs ↦ hs.imp_left ?_
  exact fun ⟨hpc, h⟩ ↦ ⟨hpc, h⟩

end

section
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Runtime (holeRt withHole)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64}
  {line : BitVec 64 × Nat} {m : MachineData} {cd : Nat}

/-- The addresses of the image's part that the build uses, from those of the whole image. -/
private theorem WarmStartAt.linkProve {cold : Option Nat} {T : Nat} {sc : Scratches}
    (F : WarmStartAt cold rt S σ tb off prog img steps a T pool wp sc m) : ImageLink proveImage tb where
  link := F.link.link.of_sub prove_sub_all
  cellsNoWrap r hr := F.link.cellsNoWrap r (prove_sub_all.cells tb hr)
  cellsGot r hr := F.link.cellsGot r (prove_sub_all.cells tb hr)
  cellsOff r hr c hc := F.link.cellsOff r (prove_sub_all.all hr) c (prove_sub_all.cells tb hc)
  cellsApart a ha b hb := F.link.cellsApart a (prove_sub_all.locals ha) b (prove_sub_all.locals hb)
  path := F.link.path

/-- That part of the image is off the stack and the frame. -/
private theorem WarmStartAt.offFrameProve {cold : Option Nat} {T : Nat} {sc : Scratches}
    (F : WarmStartAt cold rt S σ tb off prog img steps a T pool wp sc m) : ImageOffFrame S tb m :=
  fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, (List.mem_append.mp hr).elim
    (fun hr ↦ List.mem_append_left _ (prove_sub_all.all hr))
    (fun hr ↦ List.mem_append_right _ (prove_sub_all.cells tb hr)), hq⟩ hx

/-- **118 to 2656 with no pool at 118** (`WarmStartAt.stage`), from the placed code. The start's facts `F` and `hc` give
that stage's `hl`, `hi` and `hd`. -/
theorem WarmStartAt.stage_run (K : RunCode cd)
    (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off)
    {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}
    (hs : SeedIn S σ 1 pool wp tb (coldScratch tb off line) iv pi w m)
    (hx : ∀ q, InRegions (seedRegions w m) q → ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4)
    (hh : Keeps σ 1 pool wp (coldScratch tb off line) a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56)) :
    Eventually (step1 Host.exe) (fun st ↦ ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' p wp' sc W,
        EndAt rt S σ σ' n p wp' tb off sc a W Q iv pi w hold (traceBlocks st.data.dmem (frameAt st.data 536)) m
          st.data ∧
        TraceEnd S σ' n p wp' (tb + addrOf workerIdDtpoffLabel) sc a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        sc.tbs 0 = tb ∧ sc.off = off ∧ HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hcode, hcs⟩ := K.build
  let ⟨_, hpA⟩ := K.alloc
  F.stage hL hspan F.linkProve hreads F.offFrameProve hc hn hc.main C hcode hpA K.fills hcs hs hx hrate hh hlt

/-- **118 to 2656 with a pool that is ready at 118** (`WarmStart.stage`), from the placed code. -/
theorem WarmStart.stage_run {T : Nat} {sc : Scratches} (K : RunCode cd)
    (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibsDf rt S Sr Sd S2 Sm Si tb off)
    {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}
    (hs : SeedIn S σ T pool wp tb sc iv pi w m)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) (hh : Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56)) :
    Eventually (step1 Host.exe) (fun st ↦ FailStop st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' lines W,
        EndAt rt S σ σ' T pool wp tb off { sc with lines := lines } a W Q iv pi w hold
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) { sc with lines := lines } a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩ :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hcode, hcs⟩ := K.build
  let ⟨_, hpA⟩ := K.alloc
  F.stage hL hspan C hcode hpA K.fills hcs hs hrate hh hlt

end

section
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr)
open ProverAsm.Model.End (HeapBlock)

variable [Host] {rt : Runtime} {S k : Nat} {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
  {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {σ : RtState} {mx : MachineData}

/-- **The error exit before the build returns** (`FrontErr.ret`), from the placed code. -/
theorem FrontErr.ret_run {H : HoldSet} {Sf : Nat} (K : RunCode k)
    (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hmodel : ∀ d, At69 mx d → e.unconstrainedReads = [] →
      (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu =
        (proveLayoutOfLoc.layoutRs d).shape.mu) (hu : e.unconstrainedReads = []) {st : MachineState}
    (hE : FrontErr H C rt S k σ x program e ks ebl kbl ρ mx st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf mx ∧ rspOf st'.data = rspOf mx + 8#64 ∧
      HoleKept mx st'.data ∧ ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ mx st'.data)
      st :=
  let ⟨_, hp2⟩ := K.dropTrace
  let ⟨_, hp3⟩ := K.dropLayout
  let ⟨_, hp4⟩ := K.dropCoords
  FrontErr.ret K.main hp2 hp3 hp4 hS hfree hX h hL hmodel hu hE

end

section
open ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

section
variable [Host] {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {rt : Runtime}
  {tb cell : BitVec 64} {off S Sc : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- **From `cpu::prove`'s entry to `prove_execution`'s** (`cpu_prove_to_execution`), from the placed code. -/
theorem cpu_prove_to_execution_run [CallShape] {cd So : Nat} (K : RunCode cd) {R : OnceRel Trace Block}
    (hpre : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0)
    (hsh : SharedCall callRepr tb cell off σs ms H0 S σ0 program bl m0) (hrun : ∀ program, OnceRuns C R x program)
    (hone : ExecuteOnceShared (readyVocab tb cell off σs ms) callRepr R XR rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st ∨
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' H',
        CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧
        (readyVocab tb cell off σs ms).Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
          st.data.dmem) ∨ AtAllocFailure st) ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  let ⟨_, hp⟩ := K.cpuProve
  let ⟨_, hpw⟩ := K.executeWith
  cpu_prove_to_execution (Stp := AtAllocFailure) hp hpw hpre hsh hrun hone hmc hfree hSo hS

end

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}

/-- **From Prove's entry to `prove_execution`'s** (`prove_to_execution_k`), from the placed code. `hp` names the place
where the run starts. -/
theorem prove_to_execution_run {cd : Nat} (K : RunCode cd) {Trace Block : Type} {C : Callees (EntryTypes Trace Block)}
    {XR : ExecRepr Trace Block}
    {Rel : OnceRel Trace Block} {tb cell : BitVec 64} {off So Sc : Nat} {M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hstart : ProverX64V3Clmul.Shim.StartK.StartSpecK ProverAsm.Model.End.Repr.shimRepr b.rt b.S
      (ProverAsm.Statement.TranscriptTier.InRegions (ProverX64V3Clmul.Shim.StartK.startWrites tb)) tb)
    (hpath : addrOf hrkPathError ≠ 0)
    (hkeys : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p)
    (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hfree : FreeSpec b.rt b.S)
    (hdrop : ProverX64V3Clmul.Shim.ProgramDropSpec ProverAsm.Model.End.Repr.shimRepr b.rt b.S)
    (hrun : ∀ program, OnceRuns C Rel x program)
    (hone : ∀ σ program bl m, SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0
        (sharedMem tb (withTables M m.dmem) t) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) ProverAsm.Model.End.Repr.shimRepr Rel XR b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) σ m)
    (hmc : MemcpySpec b.rt Sc) (hfree' : FreeSpec b.rt Sc) (hSo : So + 672 ≤ Sc)
    (hS : Sc + 1024 ≤ b.S) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ σ program bl m, StartProgram x program ∧
        CpuProvePreGot ProverAsm.Model.End.Repr.shimRepr b.rt b.S σ x program bl x.rho m ∧
        SharedCall ProverAsm.Model.End.Repr.shimRepr tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M m.dmem) t) b.S σ
          program bl m ∧ CallerPlaces b.S σ m ∧
        ((AtExecution C XR b.rt tb cell off b.σ₀ b.m0 (sharedMem tb
          (withTables M m.dmem) t) σ m b.S Sc x program bl x.rho
            st ∧ TablesBuilt st.data.dmem) ∨
          st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' H',
            CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨
              HeldMem σ (sharedMem tb (withTables M m.dmem) t) p)
              (fun p ↦ False ∨ HeldMem σ (sharedMem tb (withTables M m.dmem) t) p) m st.data ∧ st.data.df = false ∧
            (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')) ∨ FinalK C b tb x st)
      ⟨b.m0, Host.addrOf b.k⟩ :=
  let ⟨_, hp'⟩ := K.cpuProve
  let ⟨_, hpw⟩ := K.executeWith
  prove_to_execution_k he himg hh hr hs hm hcw hR hcall hp hp' hpw hstart hpath hkeys hRm hstk hfree hdrop hrun hone hmc
    hfree' hSo hS

end

end

#guard_axioms LayoutCall.of_run
#guard_axioms Built2656.toOod_run
#guard_axioms WarmStartAt.stage_run
#guard_axioms WarmStart.stage_run
#guard_axioms FrontErr.ret_run
#guard_axioms cpu_prove_to_execution_run
#guard_axioms prove_to_execution_run

end ProverAsm.Contract.Prove.EntryImage
