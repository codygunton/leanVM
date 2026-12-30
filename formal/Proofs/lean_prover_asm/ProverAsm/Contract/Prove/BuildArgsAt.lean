module

public import ProverAsm.Contract.Prove.BuildRows
public import ProverAsm.Contract.Prove.LayoutCut
public import ProverAsm.Layout.X64.Build.PoolStart
public import ProverAsm.Contract.Prove.Hold

/-!
# The build's arguments at 118: whose bytes they are

- `CallerByte`: a byte of the caller: data memory, none of the runtime's, off the stack of the call, and none that the
  warm call holds.
- `argRegions`: the regions that the build's arguments are read from. `BuildIn`: they are the caller's.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover

@[expose] public section

variable {cold : Option Nat}
variable {Block : Type}

/-- **A byte of the caller's** at the state `m1` with the runtime at `σ1`, since the entry `mx` with `Sx` bytes of
stack. -/
structure CallerByte [Kraken.Labels] (H : HoldSet) (Sx : Nat) (mx : MachineData) (σ1 : RtState) (m1 : MachineData)
    (q : BitVec 64) : Prop where
  some : (m1.dmem.get? q).isSome
  own : ¬ σ1.own q
  got : GotApart q 1
  stack : ¬ scratchRet mx Sx q
  held : ¬ H.F q

/-- The regions of the build's arguments: what it reads, the blocks that it frees and the trace's. -/
def argRegions (a : BuildArgs) (m1 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m1 ++ (a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56))

/-- **What `BuildPre` asks of the build's arguments** `a` at 118, and of the frame and the runtime there. -/
structure BuildIn [Kraken.Labels] (rt : Runtime) (H : HoldSet) (Sx S : Nat) (mx : MachineData) (σ1 : RtState)
    (m1 : MachineData) (a : BuildArgs) : Prop where
  df : m1.df = false
  align : (rspOf m1).toNat % 16 = 0
  rt : RtPre rt S σ1 m1
  low : 8 ≤ (rspOf m1).toNat
  top : NoWrap (rspOf m1) 2888
  stack : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q
  frame : ∀ q, Fragment.InFrag m1 2888 q → (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧ GotApart q 1
  offLive : StackOffLive σ1 (Fragment.fragBase m1) (2888 + 8)
  liveIn : proveBuildLoc.liveIn m1
  atStart : a.AtStart proveBuildLoc m1 m1.dmem
  at_ : a.LanesHeld → ∀ d, (∀ p, a.inputs p → d.get? p = m1.dmem.get? p) → a.At proveBuildLoc m1 d
  inputs : ∀ p, a.inputs p → CallerByte H Sx mx σ1 m1 p ∨ InRange (proveBuildLoc.layout m1) 208 p
  mine : ∀ r ∈ argRegions a m1, 0 < r.2 ∧ NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → CallerByte H Sx mx σ1 m1 q
  apart : (argRegions a m1).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  live : ∀ b ∈ a.taken ++ traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56), b ∈ σ1.live
  rows : BuildRows a
  shifts : ShiftsFit a.layout
  placeWrap : NoWrap (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).1
    (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).2
  place : ∀ p, InRange (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).1
    (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).2 p → a.inputs p ∧ CallerByte H Sx mx σ1 m1 p
  layoutOff : LayoutOff proveBuildLoc a m1

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {q : BitVec 64}

theorem byte_got {a : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 :=
  fun l hl i hi hx ↦ h l hl i hi (BarFix.one hx ▸ hq)

omit [Kraken.Labels] in
/-- The frame above the callees' return address is in the frame with it. -/
theorem rsp_frag {m : MachineData} (hq : InRange (rspOf m) 2888 q) : Fragment.InFrag m 2888 q := by
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  have := inFrag_slot (m := m) (o := 0) (n := 2888) (Nat.le_refl _) hi
  rwa [show frameAt m 0 = rspOf m from BitVec.add_zero _] at this

end

end

end ProverAsm.Contract.Prove.EntryImage
