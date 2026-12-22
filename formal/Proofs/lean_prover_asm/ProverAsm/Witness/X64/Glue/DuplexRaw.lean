module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `duplex` on a raw state (hypothesis until lane A's `DuplexRawSpec` lands)

`FiatShamirState::new(iv, public_input)` writes the IV and the public input into lanes `0..8` and calls `duplex`
on that state, which is no `Sponge`'s (`FsAt`: a sponge's rate lanes are its pending scalars and their tags).
`DuplexRawSpec` is `duplex`'s contract on any 240 bytes of a `FiatShamirState`: the ground `ground`, the lanes
`lanes` and the count `n` (`RawFsAt`). It leaves the sponge of the permutation of `lanes`, nothing waiting, the
ground kept, and the challenge of the permutation's output. `DuplexSpec` is its case `lanes := duplexInput sponge`,
`n := sponge.pending.length`.

Stated here, in lane A's terms (`TranscriptTier`), for lane A to adopt verbatim (`prover-fv/a-duplexraw`); the
announce fragment's proof takes it as a hypothesis until then.
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- The 240 bytes at `a` are a `FiatShamirState` with ground `ground`, lanes `lanes` and `n` scalars counted
pending. -/
def RawFsAt (d : DataMem) (a : BitVec 64) (ground : Option E) (lanes : KeccakState) (n : Nat) : Prop :=
  ∃ spare : List UInt8, spare.length = scalarSize ∧
    BytesAt d a (groundBytes ground spare ++ lanesBytes lanes ++ wordBytes n.toUInt64)

/-- `duplex(out, fs)`'s precondition on a raw state: the stack, the round constants, the state at RSI and 24
bytes at RDI, apart. -/
def DuplexRawPre [Kraken.Labels] (ground : Option E) (lanes : KeccakState) (n : Nat) (m : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  m.df = false ∧ StackOk m duplexStack ∧ RcAt m.dmem ∧ RawFsAt m.dmem fs ground lanes n ∧
    Mapped m.dmem out scalarSize ∧
    Disjoint [stackRegion m duplexStack, (rcAddr, rcSize), (fs, stateSize), (out, scalarSize)]

/-- `duplex`'s postcondition on a raw state: the challenge of the permutation of `lanes` at `out`; at `fs` the
sponge of that permutation, nothing waiting, the ground kept; memory changed only there and on the scratch
stack. -/
def DuplexRawPost (ground : Option E) (lanes : KeccakState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let fs := reg m .rsi
  BytesAt m'.dmem out (challengeOf (keccakF1600 lanes)).toBytes ∧
    FsAt m'.dmem fs { state := keccakF1600 lanes, pending := [], ground := ground } ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange fs stateSize p ∨ InRange out scalarSize p ∨ scratch m duplexStack p) ∧
    Saved m m' ∧ m'.df = false

/-- **`duplex`'s contract on a raw state.** -/
def DuplexRawSpec [Host] : Prop :=
  ∀ ground lanes n, Spec (Kraken.label! duplexSym) (DuplexRawPre ground lanes n) (DuplexRawPost ground lanes)

end ProverAsm.Statement.TranscriptTier

end
