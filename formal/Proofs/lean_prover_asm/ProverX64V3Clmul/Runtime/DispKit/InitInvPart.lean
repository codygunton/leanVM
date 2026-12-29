module

public import ProverX64V3Clmul.Runtime.DispKit.InitCall
public import ProverX64V3Clmul.Runtime.DispKit.InitEntryPart
public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import Elf.X64.Sym.Cfg.RtPost

/-!
# Part of `InitInv` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.DispKit.InitInv`:
`SharedU`, `HeadInvU`, `sharedU_it`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubPre PubBytes)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The dispatch's shared bytes before the setup**: the dispatcher's scratch lines `line`, the
statics, `IN_TASK`, `WORKER_ID`. -/
def SharedU (c : DispCtx) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  InRange (lineBlock line).1 (lineBlock line).2 q ∨ PubBytes c.X.it c.X.cell q

/-- **The context's facts at the head before `POOL`'s setup** (`HeadInv` with no pool, one worker's
scratch), the runtime at `σ`, the dispatcher's scratch at `c.X.tbs 0` holding `line`: `c.X.p`, `c.X.wp`
and the other blocks `c.X.tbs i` are not read. `POOL` is not initialized; its `16` bytes are data
memory, not wrapping, no GOT slot's, and none of the call's stack, `IN_TASK`, `WORKER_ID`,
`TOPOLOGY`, the dispatcher's scratch and the vtable's slot; no thread is panicking. -/
structure HeadInvU (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (d : MachineData) : Prop where
  fr : FrameOk K c
  stkMapped : ∀ q, K.Stk c q → (d.dmem.get? q).isSome
  stackX : ∀ q, K.Stk c q → ¬ SharedU c line q
  stkOwn : ∀ q, K.Stk c q → ¬ σ.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk c (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt c.rt σ d.dmem
  pub : PubPre c.X.T c.X.it c.X.cell c.X.w0 σ d.dmem
  tls : TlsScratch σ 1 c.X.tbs c.X.off (fun _ ↦ line) d.dmem
  scr : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q →
    ¬ K.Stk c q ∧ q ≠ c.X.it
  own : ∀ q, SharedU c line q → ¬ σ.own q ∧
    (¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q → GotApart q 1)
  mapped : ∀ q, SharedU c line q → (d.dmem.get? q).isSome
  lineApart : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ PubBytes c.X.it c.X.cell q
  vt : VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
    ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ SharedU c line (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  uninit : PoolUninit d.dmem
  noPanic : NoPanic d.dmem
  poolMap : Mapped d.dmem (addrOf poolLabel) 16
  poolNw : NoWrap (addrOf poolLabel) 16
  poolGot : GotApart (addrOf poolLabel) 16
  poolOff : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i

end

end

public section

variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {σ : RtState} {line : BitVec 64 × Nat}
  {d0 m : MachineData}

/-- `IN_TASK` is a shared byte. -/
theorem sharedU_it : SharedU c line c.X.it := .inr (.inr (.inl (inRange_self _)))

end

end ProverX64V3Clmul.DispKit
