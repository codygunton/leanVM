module

public import ProverX64V3Clmul.Execute.WalkMem.Plan

/-!
# A hint's and an op's fields in memory (x86-64)

`PlanAt` (`WalkMem/Plan.lean`) fixes a hint's and an op's tag; this module states the rest of their
bytes, as `walk::<Mem>`'s handlers read them: `hintFields`, `opFields`, one arm per variant, each a
definition of its own. An `RHint` is 40 bytes, its tag a `u32` at `0`; an `Off` or a `u32` field is a
`u32`. A `BitsDest` is 8 bytes: its tag (`u32`, `Stack` `0`, `Heap` `1`, the code tests `= 1`) and
its offset at `4`. The offsets are the pinned assembly's, read off each handler's loads from the hint
(R14 at the handler's entry).

An arm stated `True` is a variant whose handler's group has not stated its fields yet.

`hintWF` is what the model needs of a hint for the code to compute it: the shifts the Rust does
in `u128` or `usize` (which wrap in the release build, the model's `Nat` does not) below the
width. `Model.Execute`'s header excludes them ("a shift by `128` or more").
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-! ## The hints -/

/-- A `BitsDest`'s tag. -/
def bitsTag : Exec.BitsDest → Nat
  | .stack _ => 0
  | .heap _ => 1

/-- A `BitsDest`'s offset. -/
def bitsOff : Exec.BitsDest → Nat
  | .stack o => o
  | .heap o => o

/-- **The `BitsDest` at `a`**: its tag, its offset at `4`. -/
def bitsFields (d : DataMem) (a : BitVec 64) (b : Exec.BitsDest) : Prop :=
  WordAt d a 4 (bitsTag b) ∧ WordAt d (a + 4#64) 4 (bitsOff b)

/-- `Log2Ceil { bits, dst, nbits, floor }` (`.LBB484_183`): `dst` at `4`, `nbits` at `8`, `floor` at
`12`, `bits` at `16`. -/
def log2CeilFields (d : DataMem) (a : BitVec 64) (bits : Exec.BitsDest) (dst nbits floor : Nat) :
    Prop :=
  WordAt d (a + 4#64) 4 dst ∧ WordAt d (a + 8#64) 4 nbits ∧ WordAt d (a + 12#64) 4 floor ∧
    bitsFields d (a + 16#64) bits

/-- `BitDecompose { value, bits, nbits }` (`.LBB484_71`): `value` at `4`, `nbits` at `8`, `bits` at
`12`. -/
def bitDecomposeFields (d : DataMem) (a : BitVec 64) (value : Nat) (bits : Exec.BitsDest)
    (nbits : Nat) : Prop :=
  WordAt d (a + 4#64) 4 value ∧ WordAt d (a + 8#64) 4 nbits ∧ bitsFields d (a + 12#64) bits

/-- `BitDecomposeExp { value, bits, nbits }` (`.LBB484_176`): as `BitDecompose`'s. -/
def bitDecomposeExpFields (d : DataMem) (a : BitVec 64) (value : Nat) (bits : Exec.BitsDest)
    (nbits : Nat) : Prop :=
  bitDecomposeFields d a value bits nbits

/-- An `Option<Off>`'s tag byte (the code reads the byte alone) and value. -/
def optFields (d : DataMem) (a : BitVec 64) : Option Nat → Prop
  | none => WordAt d a 1 0
  | some c => WordAt d a 1 1 ∧ WordAt d (a + 4#64) 4 c

/-- `DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell }`
(`.LBB484_43`): `value` at `4`, `nbits` at `8`, `ndigits` at `12`, `digit_bits` at `16`, `start` at
`20`, `dst` at `24`, `start_cell` at `32`. -/
def digitDecomposeExpFields (d : DataMem) (a : BitVec 64) (value : Nat) (dst : Exec.BitsDest)
    (nbits ndigits digitBits start : Nat) (startCell : Option Nat) : Prop :=
  WordAt d (a + 4#64) 4 value ∧ WordAt d (a + 8#64) 4 nbits ∧ WordAt d (a + 12#64) 4 ndigits ∧
    WordAt d (a + 16#64) 4 digitBits ∧ WordAt d (a + 20#64) 4 start ∧
    bitsFields d (a + 24#64) dst ∧ optFields d (a + 32#64) startCell

/-- `WindowsExp { value, dest, at, start, width, count }` (`.LBB484_63`): `value` at `4`, `at` at
`8`, `start` at `12`, `width` at `16`, `count` at `20`, `dest` at `24`. -/
def windowsExpFields (d : DataMem) (a : BitVec 64) (value : Nat) (dest : Exec.BitsDest)
    (pos start width count : Nat) : Prop :=
  WordAt d (a + 4#64) 4 value ∧ WordAt d (a + 8#64) 4 pos ∧ WordAt d (a + 12#64) 4 start ∧
    WordAt d (a + 16#64) 4 width ∧ WordAt d (a + 20#64) 4 count ∧ bitsFields d (a + 24#64) dest

/-- `FieldLimbs { value, base, len }` (`.LBB484_146`): `value` at `4`, `base` at `8`, `len` at
`12`. -/
def fieldLimbsFields (d : DataMem) (a : BitVec 64) (value base len : Nat) : Prop :=
  WordAt d (a + 4#64) 4 value ∧ WordAt d (a + 8#64) 4 base ∧ WordAt d (a + 12#64) 4 len

/-- **The hint at `a` is `h`**, its fields past the tag. -/
def hintFields (d : DataMem) (a : BitVec 64) : RHint → Prop
  | .frameAddress .. => True
  | .allocFrames .. => True
  | .alloc .. => True
  | .allocDyn .. => True
  | .allocArm .. => True
  | .cellAddress .. => True
  | .witnessStack .. => True
  | .witnessHeap .. => True
  | .log2Ceil bits dst nbits floor => log2CeilFields d a bits dst nbits floor
  | .bitDecompose value bits nbits => bitDecomposeFields d a value bits nbits
  | .bitDecomposeExp value bits nbits => bitDecomposeExpFields d a value bits nbits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      digitDecomposeExpFields d a value dst nbits ndigits digitBits start startCell
  | .windowsExp value dest pos start width count =>
      windowsExpFields d a value dest pos start width count
  | .fieldLimbs value base len => fieldLimbsFields d a value base len
  | .inverse .. => True
  | .print .. => True

/-- **A hint the model computes as the code does**: `Log2Ceil`'s word and `BitDecomposeExp`'s bits
are `u128` shifts (`nbits ≤ 128`), `DigitDecomposeExp`'s digit a `u128` mask cast to `usize`
(`digit_bits ≤ 64`), `WindowsExp`'s window a `usize` (`width ≤ 64`). -/
def hintWF : RHint → Prop
  | .log2Ceil _ _ nbits _ => nbits ≤ 128
  | .bitDecomposeExp _ _ nbits => nbits ≤ 128
  | .digitDecomposeExp _ _ _ _ digitBits _ _ => digitBits ≤ 64
  | .windowsExp _ _ _ _ width _ => width ≤ 64
  | _ => True

/-! ## The ops -/

/-- **The op at `a` is `op`**, its fields past the tag. -/
def opFields (_d : DataMem) (_a : BitVec 64) : Op → Prop
  | .xor .. => True
  | .mul .. => True
  | .set .. => True
  | .deref .. => True
  | .jump .. => True
  | .keccak .. => True

end

end ProverX64V3Clmul.Execute.WalkMem
