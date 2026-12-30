module

public import ProverAsm.Runtime.X64.RustAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.FinDone
import ProverAsm.Heavy

/-!
# What `finish` takes of the program and the runtime (x86-64)

`FinishCalls`: the placed code of `finish`'s callees and the contracts that they take, at the runtime `rt`, `segments::run`'s stack `S` for its callees and a
claim's stack `Sd`. It names no call, so one object serves the call and the one that goes on after a setup of the pool.

- `FinishCalls.of_parts`: from the C library's contracts at a stack `Sr`, at most `Sd`, and the pool's dispatch at `Sd`;
- `FinishCalls.of_contracts`: from `RuntimeContracts`. A contract goes up in stack only, and the pool's dispatch is given from `S0` to `Sw`: so `S0 ≤ Sd ≤ Sw`;
- `AtFin.finish_calls_words`, `AtFin.finish_calls`: `AtFin.finish_drops_words` and `AtFin.finish_drops` with these.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DropsDone)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The code of every function that `finish` reaches** is in the program: the passes' closures, `RowSet::append` and its jobs, the drops of an output, of its
`RowSet` and of its `Segment`, and the growth of a `Vec`. -/
structure FinishPlaced [Host] : Prop where
  c02 : ∃ k, Placed Execute.ExecuteRunClosure02.code k
  c20 : ∃ k, Placed Execute.FinishClosure2Closure0.code k
  append : ∃ k, Placed Execute.RowSetAppend.code k
  t0 : ∃ k, Placed Execute.TraceRowsClosure0.code k
  t03 : ∃ k, Placed Execute.TraceRowsClosure03.code k
  t02 : ∃ k, Placed Execute.TraceRowsClosure02.code k
  outDrop : ∃ k, Placed DropGlue.RunVec2.oCode k
  rowSet : ∃ k, Placed DropGlue.RowSet.rsCode k
  seg : ∃ k, Placed DropGlue.Seg.sCode k
  event : ∃ k, Placed Execute.SegmentsEventGrowOne.code k
  reserve : ∃ k, Placed ReserveCore.code k
  finishGrow : ∃ k, Placed FinishGrowCore.code k

/-- **What `finish` takes of the program and the runtime `rt`**, with `S` bytes of stack for `segments::run`'s callees and `Sd` for a claim, for the calling thread's
block `tls`, `WORKER_ID` at `cell` and `SCRATCH` at the offset `off`. -/
structure FinishCalls [Host] (rt : Runtime) (S Sd : Nat) (tls cell : BitVec 64) (off : Nat) : Prop where
  code : FinishPlaced
  df : DfKept
  budget : rt.budget ≤ Sd
  cellE : cell = tls + addrOf workerIdDtpoffLabel
  memcpy : MemcpySpec Sd
  malloc : MallocSpec rt Sd
  realloc : ReallocSpec rt Sd
  free : FreeSpec rt Sd
  tlsGet : TlsGetAddrSpec rt Sd tls
  plt : PltJmp "__tls_get_addr"
  drain : DrainSpec rt Sd cell off
  alloc : RustAllocSpec rt S
  h208 : 208 ≤ Sd
  /-- `RowSet::append`'s frame, its call of `drain` and `drain`'s own frame are below `segments::run`'s. -/
  fit : Sd + drainFrame + 232 ≤ S

end

public section

variable [Host] {rt : Runtime} {S Sr Sd S0 Sw off : Nat} {tls cell : BitVec 64}

/-- `__rust_alloc`'s contract with more stack. -/
theorem _root_.ProverAsm.Runtime.RustAllocSpec.up (h : RustAllocSpec rt Sr) (hle : Sr ≤ S) : RustAllocSpec rt S := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ ↦ ⟨RtPre.down hle a, r⟩) fun _ _ hm ⟨⟨σ', al⟩, d⟩ ↦ ⟨⟨σ', Allocated.up hm.1 hle al⟩, d⟩

/-- **From the C library's contracts at `Sr`** and the pool's dispatch at a claim's stack `Sd`. -/
theorem FinishCalls.of_parts (code : FinishPlaced) (df : DfKept) (hb : rt.budget ≤ Sr) (hcell : cell = tls + addrOf workerIdDtpoffLabel)
    (hcpy : MemcpySpec Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tls)
    (hplt : PltJmp "__tls_get_addr") (halloc : RustAllocSpec rt Sr) (hd : DrainSpec rt Sd cell off) (hle : Sr ≤ Sd) (h208 : 208 ≤ Sd)
    (hfit : Sd + drainFrame + 232 ≤ S) : FinishCalls rt S Sd tls cell off where
  code := code
  df := df
  budget := Nat.le_trans hb hle
  cellE := hcell
  memcpy := hcpy.up hle
  malloc := hmal.up hle
  realloc := hre.up hle
  free := hfree.up hle
  tlsGet := htls.up hle
  plt := hplt
  drain := hd
  alloc := halloc.up (by omega)
  h208 := h208
  fit := hfit

/-- **From the runtime's contracts of the end statements**, at a claim's stack `Sd` from their `S0` to the workers' `Sw`. `hra`: `__rust_alloc`'s placed code. -/
theorem FinishCalls.of_contracts (hR : RuntimeContracts rt S0 Sw tls cell off) (code : FinishPlaced)
    (hra : ∃ k, Placed Isa.RustcRustAlloc.code k) (df : DfKept) (hle : S0 ≤ Sd) (hw : Sd ≤ Sw) (h208 : 208 ≤ Sd)
    (hfit : Sd + drainFrame + 232 ≤ S) : FinishCalls rt S Sd tls cell off := by
  obtain ⟨_, hra⟩ := hra
  obtain ⟨⟨⟨hb, -⟩, hcell, hcpy, -, -, -, hmal, -, hre, hpm, hfree, -, htls, hplt, -⟩, hd, -⟩ := hR
  exact
    { code := code
      df := df
      budget := Nat.le_trans hb hle
      cellE := hcell
      memcpy := hcpy.up hle
      malloc := hmal.up hle
      realloc := hre.up hle
      free := hfree.up hle
      tlsGet := htls.up hle
      plt := hplt
      drain := hd Sd hle hw
      alloc := X64.RustAlloc.rust_alloc_spec hra (hmal.up (by omega)) hpm (by omega)
      h208 := h208
      fit := hfit }

variable {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- **`AtFin.finish_calls` with `FinishWords`** at the same state. The premises are the same. -/
theorem AtFin.finish_calls_words (h : AtFin c s t yp p n es bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l st.data.dmem) (I : FinInput c P σ l tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hp : Placed Execute.SegmentsRun.code c.k)
    (F : FinishCalls c.rt (c.S + WalkMem.walkFrame) Sd tls cell off) (hSd : P.Sd = Sd) (hoff : P.off = off) (h0 : c.σ0.tls 0 = tls) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      (∃ es2 bl' own' σ' tb', DropsDone c s t yp p n es2 bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ExecOnce.LinksStatic st'.data.dmem c.ma) ∧ ∃ obl fx z, z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧ FinishWords c P σ l obl fx z st.data.dmem st') st := by
  have hT : 0 < c.threads := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := A.ready.1.1
    exact h1
  have e0 : P.tbs 0 = tls := ((A.ctx.tls 0 hT).2.2.2.2.1.symm.trans (congrFun h.base.sofar.threads.1 0)).trans h0
  have ec : P.cell = cell := A.ready.1.2.2.2.2.1.trans ((congrArg (· + addrOf workerIdDtpoffLabel) e0).trans F.cellE.symm)
  subst hSd hoff e0 ec
  obtain ⟨⟨_, f1⟩, ⟨_, f2⟩, ⟨_, f3⟩, ⟨_, f4⟩, ⟨_, f5⟩, ⟨_, f6⟩, ⟨_, f7⟩, ⟨_, f8⟩, ⟨_, f9⟩, ⟨_, f10⟩, ⟨_, f11⟩, ⟨_, f12⟩⟩ := F.code
  have hfit := F.fit
  have hf : drainFrame = 128 := rfl
  have hz : (⟨c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame - 232, c.S + WalkMem.walkFrame - 232⟩ : StackParts).Fit (c.S + WalkMem.walkFrame) P.Sd :=
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega⟩
  exact (h.finish_drops_words hpre hLy A S0 I hls
    (z := ⟨c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame, c.S + WalkMem.walkFrame - 232, c.S + WalkMem.walkFrame - 232⟩)
    hz hp f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
    F.df F.drain.claims F.h208 F.budget (by dsimp only; omega) (F.memcpy.up (by dsimp only; omega)) F.alloc F.malloc F.realloc
    (F.tlsGet.up (by dsimp only; omega)) F.plt (F.free.up (by dsimp only; omega)) F.free (by dsimp only; omega)).mono fun _ h ↦
      h.imp_right fun ⟨h, obl, fx, w⟩ ↦ ⟨h, obl, fx, _, hz, w⟩

/-- **`finish`, from its first block (3625) to its end (4690)**, with its callees: `AtFin.finish_drops`. `hSd`, `hoff`, `h0`: the pool at the cut is the one of the
contracts, for the calling thread. -/
theorem AtFin.finish_calls (h : AtFin c s t yp p n es bl own σ tb st) (hpre : EntryPre c) (hLy : Layout c)
    (A : AtSite c P σ l tb (bl ++ own) st.data.dmem) (S0 : PoolHeld c P σ l st.data.dmem) (I : FinInput c P σ l tb st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hp : Placed Execute.SegmentsRun.code c.k)
    (F : FinishCalls c.rt (c.S + WalkMem.walkFrame) Sd tls cell off) (hSd : P.Sd = Sd) (hoff : P.off = off) (h0 : c.σ0.tls 0 = tls) :
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ yp.2.2.size ≤ yp.2.1.steps) st' ∨
      ∃ es2 bl' own' σ' tb', DropsDone c s t yp p n es2 bl' own' σ' tb' st' ∧ SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ExecOnce.LinksStatic st'.data.dmem c.ma) st :=
  (h.finish_calls_words hpre hLy A S0 I hls hp F hSd hoff h0).mono fun _ h ↦ h.imp_right And.left

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinishCalls.of_parts
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinishCalls.of_contracts
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.finish_calls
