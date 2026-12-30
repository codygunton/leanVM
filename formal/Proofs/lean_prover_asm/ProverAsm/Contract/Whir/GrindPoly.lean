module

public import ProverAsm.Contract.Prove.GrindSite
public import ProverAsm.Contract.Whir.AddScalarSite

/-!
# The last polynomial and its `grind` in `whir::recursive_prover_with_prepared_basis` (7687 to 7698)

`ps.add_scalars(poly); ps.grind(..)`: a loop over the polynomial's scalars, each one a call of `ProverState::add_scalar`
(7691), then the call of `grind` (7697). The loop's counter is in R15 (the bytes left), its pointer in RBX.

`PolyPre` is what the body owes at the loop's head, `PolyPost` the state at `grind`'s return (7698).
-/

@[expose] public section

namespace ProverAsm.Contract.Whir.GrindPoly

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.GrindSite
open ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The bytes of scalars, one after the other. -/
def scalarsBytes (xs : List E) : List UInt8 := xs.flatMap E.toBytes

/-- **What steps of the transcript keep**, from `m` with the runtime at `σ` to `d` with the runtime at `σ'`, the proof's
header `pv0` before and `pv` after, `S` bytes of stack below RSP:

- `byte`: a byte of data memory that is not the runtime's, not in the proof's block, not on the stack below RSP and not
  the `ProverState`'s keeps its value, is still not the runtime's and is in no new block;
- `live`: the other live blocks stay live;
- `threads`: the threads are the same. -/
structure PsKept (S : Nat) (ps : BitVec 64) (σ : RtState) (pv0 : VecHdr) (m : MachineData) (σ' : RtState) (pv : VecHdr)
    (d : MachineData) : Prop where
  byte : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InRegions (pv0.block 1) q → ¬ scratch m S q →
    ¬ InRange ps psSize q → d.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q ∧ ¬ InRegions (pv.block 1) q
  live : ∀ b ∈ σ.live, b ∉ pv0.block 1 → b ∈ σ'.live ∧ b ∉ pv.block 1
  threads : SameThreads σ σ'

section
variable [Kraken.Labels]

/-- **The state at the loop's head** (7687), the scalars `xs` left to append, at least one:

- `site`: the frame, the stack, the runtime and the `ProverState` (`SiteAt`);
- `ready`: what `grind` needs besides (`GrindReady`);
- `scalars`, `own`, `apart`: the scalars at RBX, none of the runtime's, apart from the stack, the frame, the round
  constants, the `ProverState` and its blocks;
- `count`: R15 is the number of bytes left. -/
structure PolyPre (rt : Runtime) (S S' : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (xs : List E)
    (ps : BitVec 64) (m : MachineData) : Prop where
  site : SiteAt whirSite rt S σ sponge proof openings h ps m
  ready : GrindReady rt S' tb cell σ T p wp sc sponge proof openings h ps whirSite.frame m
  ne : xs ≠ []
  count : (reg m .r15).toNat = 24 * xs.length
  scalars : BytesAt m.dmem (reg m .rbx) (scalarsBytes xs)
  own : NotOwned σ [(reg m .rbx, 24 * xs.length)]
  apart : Disjoint ((rspOf m - BitVec.ofNat 64 S, S + whirSite.frame) :: (rcAddr, rcSize) ::
    (reg m .rbx, 24 * xs.length) :: (ps, psSize) :: h.blocks)

/-- **The state at `grind`'s return** (7698): some state `d` at its call met `GrindPre` with all the scalars observed
and
appended, the runtime at `σ'` and the proof's header `pv`, and `grind` returned from it as `GrindPost`. Up to `d` the
transcript changed only what `PsKept` says; RBX holds the `ProverState`'s address. -/
def PolyPost (rt : Runtime) (S S' : Nat) (tb cell : BitVec 64) (σ : RtState) (T : Nat) (p wp : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (xs : List E)
    (ps : BitVec 64) (m m' : MachineData) : Prop :=
  ∃ (d : MachineData) (σ' : RtState) (pv : VecHdr),
    PsKept S ps σ h.proof m σ' pv d ∧ (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg d r = reg m r) ∧
    reg d .rbx = ps ∧ reg d .rdi = ps ∧ rspOf d = rspOf m - 8#64 ∧
    GrindPre rt S' tb cell σ' T p wp sc (xs.foldl observed sponge) (proof ++ scalarsBytes xs) openings
      { h with proof := pv } d ∧
    rspOf m' = rspOf m ∧
    GrindPost rt S' tb cell σ' T p wp sc (xs.foldl observed sponge) (proof ++ scalarsBytes xs) openings
      { h with proof := pv } d m'

end

end ProverAsm.Contract.Whir.GrindPoly

end
