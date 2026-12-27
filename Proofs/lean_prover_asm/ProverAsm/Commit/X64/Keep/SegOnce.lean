module

public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Commit.X64.Absorb.OnceInit
public import ProverAsm.Commit.X64.Keep.SegPrefix
import ProverAsm.Runtime.Mono

/-!
# What a sink call reads and writes up to the claim of its block

- `sinkCallPre_sees`: the call's precondition holds at any runtime state `σ₀` that the pool's machine can be in
  (`SinkSees`, the premise of `SinkCodeSteps.seg`), so the calls of the C library can start from it (`rt.at σ₀`).
- `callRd`, `callWr`: what the call reads and writes from the closure's entry to `absorb`'s cut `c13` or `cO`, through
  the flags' `OnceLock`, complete or initialized by this call.

`SinkSees` does not say that the builder's blocks are live in `σ₀`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The runtime state of a segment -/

/-- **A call's precondition at the runtime state `σ₀` of the pool's machine** (`SinkSees`), from the one at any state.
-/
theorem sinkCallPre_sees [Host] {rt : Runtime} {S : Nat} {Sk : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt S Sk j J H σ k first xs m) (hs : SinkSees rt S j J H xs σ₀ m m.dmem) :
    Sink.SinkCallPre rt S Sk j J H σ₀ k first xs m := by
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal, hsJ, hJo, -, hoff, -, hrgot, hrJ,
    hrH, -, hHS⟩ := hpre
  obtain ⟨⟨hinv, hla, hgs⟩, hHl, hfr, hown⟩ := hs
  exact ⟨⟨hst, hinv, hla, fun p hp => hown p (.inl hp), hgs, hgo⟩, hrdi, hrsi, hrcx, hks, hInv, hP, hD, hF, hdf, hal,
    hsJ, fun p hj => ⟨hown p (.inr (.inr (.inl hj))), (hJo p hj).2⟩, hHl, hoff,
    fun i hi => hown _ (.inr (.inl (Runtime.inRange_add hi))), hrgot, hrJ, hrH, hfr, hHS⟩

/-! ## The run -/

/-- **What a sink call, entered at `m` with `S` bytes of stack, writes up to the claim**: its stack and the `OnceLock`
of the builder that its environment names. -/
def callWr (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ InRange (off (word m.dmem (reg m .rdi)) 288) 24 q

/-- **What it reads**: what it writes, `prefixRd`, the closure's `call_mut` slot and `calloc`'s GOT slot. -/
def callRd [Kraken.Labels] (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  callWr S m q ∨ prefixRd S m q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

end

#guard_axioms sinkCallPre_sees

end ProverAsm.Commit.X64.Keep
