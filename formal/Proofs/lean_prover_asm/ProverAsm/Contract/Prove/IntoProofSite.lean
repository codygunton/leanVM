module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The call of `ProverState::into_proof` at the end of `prove_execution` (6489 to 6492)

`prove_execution` moves the `ProverState` to `480(%rsp)` (`memcpy`, 6488) and calls `into_proof` once, for the proof's
bytes in the `Vec` at `1344(%rsp)`.
-/

@[expose] public section

namespace ProverAsm.Contract.IntoProofSite

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

section
variable [Kraken.Labels]

/-- **The state before the call** (6489), with `S` bytes of stack below RSP and the runtime at `σ`: the frame's 2888
bytes are data memory, none of the runtime's, off its GOT slots, apart from the state's blocks; the `ProverState` is at
`480(%rsp)`, whose address is in RBX. -/
structure IntoPre (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 0
  rtPre : RtPre rt S σ m
  frame : Mapped m.dmem (rspOf m) 2888
  own : NotOwned σ [(rspOf m, 2888)]
  got : GotApart (rspOf m) 2888
  psAt : ProverStateAt σ m.dmem (frameAt m 480) sponge proof openings h
  slot : reg m .rbx = frameAt m 480
  apart : Disjoint ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: h.blocks)

/-- **The state after it** (6492): `into_proof` returned (`IntoProofPost`) from a state `d` that differs from `m` by the
call's return slot, with the `Vec` at `1344(%rsp)` in RDI and the `ProverState` at `480(%rsp)` in RSI; RSP and the
callee-saved registers as before. -/
def IntoPost (rt : Runtime) (S S' : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m m' : MachineData) : Prop :=
  ∃ d : MachineData, IntoProofPre rt S' σ sponge proof openings h d ∧ reg d .rdi = frameAt m 1344 ∧
    reg d .rsi = frameAt m 480 ∧ rspOf d = rspOf m - 8#64 ∧
    SameOutside m.dmem d.dmem (InRange (rspOf m - 8#64) 8) ∧ intoProofStack S' + 8 ≤ S ∧
    IntoProofPost rt S' σ proof openings h d m' ∧ rspOf m' = rspOf m ∧
    ∀ r, calleeSaved r = true → r ≠ .rsp → reg m' r = reg m r

end

end ProverAsm.Contract.IntoProofSite

end
