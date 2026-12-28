module

public import ProverAsm.Runtime.LocalJob

/-! # A `Once` cell that the claims of a dispatch share

A `static` with a `Once` word, that a claim of the dispatch may build: the word at `a`, the value's bytes `V`, the heap blocks `H d` of the value that these
bytes describe, and `I d`: the value is built. A claim is in one of three modes (`OnceMode`):

- `closed`: it knows nothing of the cell and touches it only by an atomic load of the word or by a call of `Once::call`;
- `run o`: its call `o` of `Once::call` is open and its code is the initializer: the bytes `V` are its own to read and write;
- `seen hs`: it saw the word COMPLETE, or published it: the word, `V` and the blocks `hs` are its own to read, and nobody writes them any more.

`Z` names bytes of the job that a claim knows not to be the runtime's or a block's, though it has no right to use them: another claim may write them. No mode gives
them (`Rd`, `Wr`). -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The cell** (see the module's docstring). -/
structure OnceCell where
  a : BitVec 64
  V : BitVec 64 → Prop
  H : DataMem → List (BitVec 64 × Nat)
  I : DataMem → Prop
  /-- Bytes of the job off the cell, the runtime's memory and each claim's blocks. A claim may use such a byte only if it is among its own bytes. -/
  Z : BitVec 64 → Prop := fun _ ↦ False

/-- What a claim knows of the cell. -/
inductive OnceMode where
  | closed
  | run (o : OnceRun)
  | seen (hs : List (BitVec 64 × Nat))

namespace OnceMode

/-- The call of `Once::call` that the claim has open. -/
def open? : OnceMode → Option OnceRun
  | run o => some o
  | _ => none

end OnceMode

namespace OnceCell

/-- **The published value** in `d`: the word is COMPLETE, the value is built, and its blocks are `hs`. -/
def Built (O : OnceCell) (hs : List (BitVec 64 × Nat)) (d : DataMem) : Prop := WordAt d O.a 4 0 ∧ O.H d = hs ∧ O.I d

/-- What a claim with the bytes `R` may read of its own and of the cell. -/
def Rd (O : OnceCell) (md : OnceMode) (R : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  R q ∨ match md with
    | .closed => False
    | .run _ => O.V q
    | .seen hs => InRange O.a 4 q ∨ O.V q ∨ InWords hs q

/-- What a claim with the bytes `W` may write. -/
def Wr (O : OnceCell) (md : OnceMode) (W : BitVec 64 → Prop) (q : BitVec 64) : Prop := W q ∨ md.open?.isSome ∧ O.V q

end OnceCell

end

end ProverAsm.Runtime
