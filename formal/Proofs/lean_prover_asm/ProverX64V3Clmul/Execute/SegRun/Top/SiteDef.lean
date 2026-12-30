module

public import ProverX64V3Clmul.Execute.SegRun.Top.CtxDef
public import ProverX64V3Clmul.Pool.FinishCall.FinCtx

/-!
# `segments::run`'s pool where it has one (x86-64): the definitions

`site`: the call as a dispatch site, the pool at the places `PoolPlace`; `PoolHome`: the pool between two dispatches; `SetupStep`: what a setup of the pool does.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (SiteG)
open ProverX64V3Clmul.Trace.Append (InLive)

@[expose] public section

/-- **Where the pool and its threads are**: the `Pool`, its workers, `WORKER_ID`, the threads' blocks of thread-local storage, `SCRATCH`'s `@DTPOFF`; and
`drain`'s stack. None of it changes in the call once the pool is set up. -/
structure PoolPlace where
  p : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  Sd : Nat

variable [Kraken.Labels]

/-- **The call's dispatch site** at memory `d`, the runtime at `σ`, the scratches' lines `l`: `segments::run`'s frame, and the stack of the call itself. -/
abbrev site (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : SiteG where
  m0 := c.virt d
  S0 := c.S + segRunFrame
  R := c.R
  T := c.threads
  p := P.p
  wp := P.wp
  cell := P.cell
  tbs := P.tbs
  off := P.off
  lines := l
  σ := σ
  S := c.S + WalkMem.walkFrame
  Sd := P.Sd

/-- **The image's and the dispatcher's words that no heap block holds**: the statics that a dispatch reads or a thread's start writes, `IN_TASK`, and
with two threads or more the read-only words of the threads' code. -/
def ImageWord (F : SiteG) (q : BitVec 64) : Prop :=
  Statics q ∨ InRange F.it 1 q ∨ 2 ≤ F.T ∧ (ThreadRo q ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q)

/-- **The pool between two dispatches, at memory `d` of the call.** Producers: at the entry `execute_once`'s shared state; after the call's own setup of the
pool, the setup's post.
- `ready`, `start`, `tlt`: the pool and its threads' words as a dispatch needs them;
- `nw`: the link;
- `bytes`: the pool's bytes and the image's words are the program's, off the call's stack and in no thread's `SCRATCH`;
- `scr`: no thread's `SCRATCH` is on the call's stack;
- `image`: the image's words and `IN_TASK` are no heap memory;
- `itOff`: `IN_TASK` is none of the words that a dispatch or a thread's start reads. -/
structure PoolHome (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d
  start : StartReady σ c.threads P.tbs d
  tlt : c.threads < 2 ^ 64
  nw : NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes ∧ NoWrap (addrOf globalPanicCountLabel) 8
  bytes : ∀ q, PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∨ ImageWord (site c P σ l d) q →
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧
      ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q
  scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q → ¬ scratchRet c.m0 (c.S + segRunFrame) q
  image : ∀ q, ImageWord (site c P σ l d) q → ¬ InLive σ q
  itOff : ∀ q, Statics q ∨ InRange P.cell 8 q ∨ 2 ≤ c.threads ∧ ThreadRo q → ¬ InRange (site c P σ l d).it 1 q

end

@[expose] public section

/-- **What a setup of the pool in the call does**, memory `d` to `d'`, the runtime from `σ` to `σ'`: it writes the runtime's memory, unmapped bytes, the
call's stack and the setup's statics `W`; it takes no memory of the program and frees nothing; and its new blocks are of the runtime's or unmapped
memory. -/
structure SetupStep [Kraken.Labels] (c : Ctx) (W : BitVec 64 → Prop) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) : Prop where
  kept : KeptOff σ.own d d'
  same : SameOutside d d' fun q ↦ σ.own q ∨ (d.get? q).isNone ∨ scratch c.m0 (c.S + segRunFrame) q ∨ W q
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  new : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone
  hole : HoleKept (c.virt d) (c.virt d')
  rt : RtAt c.rt σ' d'

end

public section

/-- **`finish`'s stack is the call's own.** -/
theorem stk_iff [Kraken.Labels] (c : Ctx) (d : DataMem) (q : BitVec 64) :
    Pool.FinishCall.stk c.R (c.S + WalkMem.walkFrame) q ↔ scratchRet (c.virt d) (c.S + segRunFrame) q := by
  have e : c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) = rspOf (c.virt d) - BitVec.ofNat 64 (c.S + segRunFrame) := by
    show rspOf c.m0 - BitVec.ofNat 64 2440 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) = rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 2440 + (c.S + WalkMem.walkFrame + 8) = c.S + segRunFrame by unfold segRunFrame; omega]
  unfold Pool.FinishCall.stk scratchRet
  rw [e, show c.S + WalkMem.walkFrame + 2456 = c.S + segRunFrame + 8 by unfold segRunFrame; omega]

variable [Host]

omit [Host] in
theorem not_none {x : Option UInt8} (h : x.isSome) : ¬ x.isNone := by
  cases x <;> simp_all

end

end ProverX64V3Clmul.Execute.SegRun.Top
