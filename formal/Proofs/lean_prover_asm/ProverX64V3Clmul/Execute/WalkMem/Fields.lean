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

The `String`s (`WitnessStack`'s and `WitnessHeap`'s names, `Print`'s label) are not stated: the
handlers' success paths do not read them (`Print`'s `eprint` does, a runtime contract of its own).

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

/-- `FrameAddress { offset }` (`.LBB484_50`): `offset` at `4`. -/
def frameAddressFields (d : DataMem) (a : BitVec 64) (offset : Nat) : Prop :=
  WordAt d (a + 4#64) 4 offset

/-- `AllocFrames { ptr, size, end, start_inverse, tail }` (`.LBB484_28`, `.LBB484_29`): `ptr` at
`4`, `size` at `8`, `end` at `12`, `tail` at `16`, `start_inverse`'s lane at `24`. -/
def allocFramesFields (d : DataMem) (a : BitVec 64) (ptr size stop : Nat)
    (startInverse : LeanVM.Parameters.K) (tail : Nat) : Prop :=
  WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 size ∧ WordAt d (a + 12#64) 4 stop ∧
    WordAt d (a + 16#64) 4 tail ∧ WordAt d (a + 24#64) 8 startInverse.lane.toNat

/-- `Alloc { ptr, size }` (`.LBB484_28`): `ptr` at `4`, `size` at `8`. -/
def allocFields (d : DataMem) (a : BitVec 64) (ptr size : Nat) : Prop :=
  WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 size

/-- `AllocDyn { ptr, size }`: as `Alloc`'s. -/
def allocDynFields (d : DataMem) (a : BitVec 64) (ptr size : Nat) : Prop :=
  allocFields d a ptr size

/-- `AllocArm { ptr, sel, sizes }` (`.LBB484_28`, `.LBB484_93`): `ptr` at `4`, `sel` at `8`, the
sizes' slice (pointer at `24`, length at `32`), each size a `u32`. -/
def allocArmFields (d : DataMem) (a : BitVec 64) (ptr sel : Nat) (sizes : List Nat) : Prop :=
  WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 sel ∧ ∃ p : BitVec 64,
    WordAt d (a + 24#64) 8 p.toNat ∧ WordAt d (a + 32#64) 8 sizes.length ∧
    Mapped d p (4 * sizes.length) ∧ NoWrap p (4 * sizes.length) ∧
    ∀ i (hi : i < sizes.length), WordAt d (p + BitVec.ofNat 64 (4 * i)) 4 sizes[i]

/-- `CellAddress { ptr, cell }` (`.LBB484_128`): `ptr` at `4`, `cell` at `8`. -/
def cellAddressFields (d : DataMem) (a : BitVec 64) (ptr cell : Nat) : Prop :=
  WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 cell

/-- `WitnessStack { name, base, len }` (`.LBB484_154`): `base` at `4`, `len` at `8`. -/
def witnessStackFields (d : DataMem) (a : BitVec 64) (base len : Nat) : Prop :=
  WordAt d (a + 4#64) 4 base ∧ WordAt d (a + 8#64) 4 len

/-- `WitnessHeap { name, ptr, lo, len }` (`.LBB484_100`): `ptr` at `4`, `lo` at `8`, `len` at
`12`. -/
def witnessHeapFields (d : DataMem) (a : BitVec 64) (ptr lo len : Nat) : Prop :=
  WordAt d (a + 4#64) 4 ptr ∧ WordAt d (a + 8#64) 4 lo ∧ WordAt d (a + 12#64) 4 len

/-- `Inverse { value, dst }` (`.LBB484_36`): `value` at `4`, `dst` at `8`. -/
def inverseFields (d : DataMem) (a : BitVec 64) (value dst : Nat) : Prop :=
  WordAt d (a + 4#64) 4 value ∧ WordAt d (a + 8#64) 4 dst

/-- `Print { label, cell }` (`.LBB484_83`): `cell` at `4`. -/
def printFields (d : DataMem) (a : BitVec 64) (cell : Nat) : Prop :=
  WordAt d (a + 4#64) 4 cell

/-- **The hint at `a` is `h`**, its fields past the tag. -/
def hintFields (d : DataMem) (a : BitVec 64) : RHint → Prop
  | .frameAddress offset => frameAddressFields d a offset
  | .allocFrames ptr size stop startInverse tail =>
      allocFramesFields d a ptr size stop startInverse tail
  | .alloc ptr size => allocFields d a ptr size
  | .allocDyn ptr size => allocDynFields d a ptr size
  | .allocArm ptr sel sizes => allocArmFields d a ptr sel sizes
  | .cellAddress ptr cell => cellAddressFields d a ptr cell
  | .witnessStack _ base len => witnessStackFields d a base len
  | .witnessHeap _ ptr lo len => witnessHeapFields d a ptr lo len
  | .log2Ceil bits dst nbits floor => log2CeilFields d a bits dst nbits floor
  | .bitDecompose value bits nbits => bitDecomposeFields d a value bits nbits
  | .bitDecomposeExp value bits nbits => bitDecomposeExpFields d a value bits nbits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      digitDecomposeExpFields d a value dst nbits ndigits digitBits start startCell
  | .windowsExp value dest pos start width count =>
      windowsExpFields d a value dest pos start width count
  | .fieldLimbs value base len => fieldLimbsFields d a value base len
  | .inverse value dst => inverseFields d a value dst
  | .print cell => printFields d a cell

/-- **The bytes a hint points to beyond its own 40**: `AllocArm`'s sizes (`4·len` bytes from the
slice's pointer at `24`, its length at `32`); none for the other hints. -/
def hintRefs (d : DataMem) (a : BitVec 64) : RHint → BitVec 64 → Prop
  | .allocArm .. => fun p ↦ ∃ sp len : Nat, WordAt d (a + 24#64) 8 sp ∧
      WordAt d (a + 32#64) 8 len ∧ InRange (BitVec.ofNat 64 sp) (4 * len) p
  | _ => fun _ ↦ False

/-- **A hint the model computes as the code does**: `Log2Ceil`'s word is a `u128` shift
(`nbits ≤ 128`); `BitDecomposeExp`'s and `DigitDecomposeExp`'s `bounded_dlog` counts its giant
steps as `1u64 << (nbits - 17)`, which wraps from `81` bits on (`Hints.boundedDlog_eq`), so
`nbits < 81` (the compiler emits at most `MAX_EXPONENT_BITS = 40`); `DigitDecomposeExp`'s digit is
a `u128` mask cast to `usize` (`digit_bits ≤ 64`), `WindowsExp`'s window a `usize`
(`width ≤ 64`). -/
def hintWF : RHint → Prop
  | .log2Ceil _ _ nbits _ => nbits ≤ 128
  | .bitDecomposeExp _ _ nbits => nbits < 81
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => nbits < 81 ∧ digitBits ≤ 64
  | .windowsExp _ _ _ _ width _ => width ≤ 64
  | _ => True

/-! ## The ops -/

/-- **A `KECCAK`'s flags at `a`** (`isa::KeccakFlags`, 7 bytes, its fields in declaration order):
`in_odd`, `out_odd`, `val`, `state`, `two` a byte each from `0`, `place`'s tag at `5` and, for a
placed write at byte `2c`, its offset `2c` at `6` (the handler reads the word `1416(%rsp)`, bytes
`0` to `3`, and bytes `4`, `5`, `6` apart; `keccak_input` tests bits `0` and `16` of them). -/
def keccakFlagsFields (d : DataMem) (a : BitVec 64) (f : LeanVM.Semantics.KeccakFlags) : Prop :=
  WordAt d a 1 f.odd.toNat ∧ WordAt d (a + 1#64) 1 f.outOdd.toNat ∧
    WordAt d (a + 2#64) 1 f.val.toNat ∧ WordAt d (a + 3#64) 1 f.state.toNat ∧
    WordAt d (a + 4#64) 1 f.two.toNat ∧ WordAt d (a + 5#64) 1 f.place.isSome.toNat ∧
    ∀ c, f.place = some c → WordAt d (a + 6#64) 1 (2 * c.val)

/-- `Keccak { m, tail, b8, cap, out, x, flags }` (`.LBB484_586`): the flags at `1`, `m` at `8` to
`20`, `tail` at `24`, `b8` at `28`, `cap` at `32`, `out` at `36`, `x` at `40` and `44`, each a
`u32` (the handler copies the ten offsets to `1888(%rsp)` in `cell_parts`' order). -/
def keccakFields (d : DataMem) (a : BitVec 64) (m : Vector Nat 4) (tail b8 cap out : Nat)
    (x : Vector Nat 2) (flags : LeanVM.Semantics.KeccakFlags) : Prop :=
  keccakFlagsFields d (a + 1#64) flags ∧
    WordAt d (a + 8#64) 4 m[0] ∧ WordAt d (a + 12#64) 4 m[1] ∧ WordAt d (a + 16#64) 4 m[2] ∧
    WordAt d (a + 20#64) 4 m[3] ∧ WordAt d (a + 24#64) 4 tail ∧ WordAt d (a + 28#64) 4 b8 ∧
    WordAt d (a + 32#64) 4 cap ∧ WordAt d (a + 36#64) 4 out ∧ WordAt d (a + 40#64) 4 x[0] ∧
    WordAt d (a + 44#64) 4 x[1]

/-- Three `u32` operands at `4`, `8`, `12`: `Xor`'s and `Mul`'s `a`, `b`, `c` (`.LBB484_548`, the
handler they share), `Jump`'s `c`, `d`, `f` (`.LBB484_595`). -/
def opsFields (d : DataMem) (a : BitVec 64) (x y z : Nat) : Prop :=
  WordAt d (a + 4#64) 4 x ∧ WordAt d (a + 8#64) 4 y ∧ WordAt d (a + 12#64) 4 z

/-- `Set { o, k }` (`.LBB484_584`): `o` at `4`, `k`'s three lanes at `8`, `16`, `24`. -/
def setFields (d : DataMem) (a : BitVec 64) (o : Nat) (k : LeanVM.Parameters.E) : Prop :=
  WordAt d (a + 4#64) 4 o ∧ WordAt d (a + 8#64) 8 k.c0.lane.toNat ∧
    WordAt d (a + 16#64) 8 k.c1.lane.toNat ∧ WordAt d (a + 24#64) 8 k.c2.lane.toNat

/-- `DerefMode`'s byte (`isa`'s `enum DerefMode`: `Cell`, `Pc`, `Fp`). -/
def derefModeByte : LeanVM.Semantics.DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- `Deref { o1, o2, o3, mode }` (`.LBB484_567`): `mode`'s byte at `1`, `o1`, `o2`, `o3` at `4`, `8`,
`12`. -/
def derefFields (d : DataMem) (a : BitVec 64) (o1 o2 o3 : Nat) (mode : LeanVM.Semantics.DerefMode) :
    Prop :=
  WordAt d (a + 1#64) 1 (derefModeByte mode) ∧ WordAt d (a + 4#64) 4 o1 ∧
    WordAt d (a + 8#64) 4 o2 ∧ WordAt d (a + 12#64) 4 o3

/-- **The op at `a` is `op`**, its fields past the tag. -/
def opFields (d : DataMem) (a : BitVec 64) : Op → Prop
  | .xor x y z => opsFields d a x y z
  | .mul x y z => opsFields d a x y z
  | .set o k => setFields d a o k
  | .deref o1 o2 o3 mode => derefFields d a o1 o2 o3 mode
  | .jump oc od of => opsFields d a oc od of
  | .keccak m tail b8 cap out x flags => keccakFields d a m tail b8 cap out x flags

end

end ProverX64V3Clmul.Execute.WalkMem
