module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk

/-!
# The pool's setup, for a call that names a condition on its outputs' array (x86-64)

`CtxPin` is `Ctx` with one more field, `pin`: what the outputs' array's address is held to while they merge. The setup of the pool does not read it. `cold_setup_pin` is `cold_setup` for such a context, with any `pin`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall (FrameFit SiteG wakeSt_stk)
open ProverX64V3Clmul.Pool.SegRun
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **`Ctx` with a condition on the outputs' array.** -/
structure CtxPin [Kraken.Labels] where
  K : MemWalkKit
  /-- The segment workers' kit's shared reads (`Ctx.KS`). -/
  KSreads : BitVec 64 → Prop
  /-- The segment workers' kit's streams' entries' predicate (`Ctx.KS`). -/
  KSentries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop
  E : DispatchEnv
  rt : Runtime
  S : Nat
  σ0 : RtState
  plan : Plan
  prog : LeanIsaProgram
  threads : Nat
  x0 : WalkState GPow
  es0 : List ProverAsm.Model.Trace.Emit
  bl0 : List Region
  tb0 : Option GPowHdr
  m0 : MachineData
  k : Nat
  /-- What the outputs' array's address is held to while they merge. No fact about the setup reads it. -/
  pin : BitVec 64 → Prop := fun _ ↦ True

/-- The context without the condition. -/
def CtxPin.toCtx [Kraken.Labels] (c : CtxPin) : Ctx :=
  ⟨c.K, c.KSreads, c.KSentries, c.E, c.rt, c.S, c.σ0, c.plan, c.prog, c.threads, c.x0, c.es0, c.bl0, c.tb0, c.m0, c.k⟩

end

public section

variable [Host] {I : Image} {c : CtxPin} {σ : RtState} {tb : BitVec 64} {off Si Sd : Nat} {line : BitVec 64 × Nat} {d : DataMem}

/-- **`cold_setup` for a context with a condition on the outputs' array.** The premises and the stop are `cold_setup`'s. -/
theorem cold_setup_pin {k : Nat} (hp : NativeRustcX64.Placed code k) (hdk : DfKept) (hpool : PoolInitSpec c.toCtx.rt Si tb off)
    (h : ColdSite I c.toCtx σ tb off line d) (hF : FrameFit (c.toCtx.S + WalkMem.walkFrame) c.toCtx.R) (hal : c.toCtx.R.toNat % 16 = 0) (hSi : Si ≤ c.toCtx.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.toCtx.S + WalkMem.walkFrame)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.toCtx.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.toCtx.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ ColdStop c.toCtx.rt st' ∨
      (st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.toCtx.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        (∀ o < 2448, st'.data.dmem.get? (c.toCtx.R + BitVec.ofNat 64 o) = d.get? (c.toCtx.R + BitVec.ofNat 64 o)) ∧
        ∃ σ' p wp, PoolHome c.toCtx (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
          (∀ q, PoolMem p wp c.toCtx.threads st'.data.dmem q ∨ LateOwn σ' c.toCtx.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
          (∀ q, PoolBytes σ' c.toCtx.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
            ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.toCtx.threads) q → ColdSrc σ d tb line q) ∧
          SetupStep c.toCtx (fun q ↦ PoolWrites tb c.toCtx.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem)) st :=
  cold_setup hp hdk hpool h hF hal hSi h16 hit hwit hpc hrsp hdf hmem

#guard_axioms cold_setup_pin

end

end ProverX64V3Clmul.Execute.SegRun.Top
