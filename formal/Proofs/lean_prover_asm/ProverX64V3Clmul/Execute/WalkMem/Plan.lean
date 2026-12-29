module

public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverAsm.Model.Execute.Model

/-!
# The executor's plan in memory (x86-64)

Where `walk`'s machine code, both `walk::<Mem>` and `walk::<Segment>`, reads the `Plan`
(`execute.rs:334`) that the model `ProverAsm.Model.Execute.Plan` names. The offsets are the
pinned assembly's, read off both walks' prologues and loop heads:

- `Plan`: `at: Vec<u32>` at `0` (pointer `8`, length `16`), `lists: Vec<(&[RHint], usize, u32)>`
  at `24` (pointer `32`, length `40`), `streams: Vec<u32>` at `48` (pointer `56`, length `64`),
  `program: &Program` at `72`.
- `Program`: `prog: Vec<Op>` at `0` (pointer `8`, length `16`), an `Op` 48 bytes, its tag a byte
  at `0` (`.LJTI484_2`: `Xor`, `Mul`, `Set`, `Deref`, `Jump`, `Keccak`).
- A hint list, 32 bytes: its hints' slice (pointer `0`, length `8`), the index of its first stream
  in `streams` (`16`), its mark (`u32` at `24`, `u32::MAX` for none). An `RHint` is 40 bytes, its tag
  a `u32` at `0` (`.LJTI484_0`, `RHint`'s order).

`at[pc]` is `0` where `pc` has no hint list, else one past the list's index.

An op's and a hint's other fields are each handler's to read. `PlanAt` takes their encodings as
`OpAt` and `HintAt`, which the handlers' groups define, and fixes only the tags the dispatches read.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Plan Op RHint HintList)

@[expose] public section

/-- An `Op`'s tag byte (`isa::Op`'s order). -/
def opTag : Op → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- An `RHint`'s tag (`isa::RHint`'s order). -/
def hintTag : RHint → Nat
  | .frameAddress .. => 0
  | .allocFrames .. => 1
  | .alloc .. => 2
  | .allocDyn .. => 3
  | .allocArm .. => 4
  | .cellAddress .. => 5
  | .witnessStack .. => 6
  | .witnessHeap .. => 7
  | .log2Ceil .. => 8
  | .bitDecompose .. => 9
  | .bitDecomposeExp .. => 10
  | .digitDecomposeExp .. => 11
  | .windowsExp .. => 12
  | .fieldLimbs .. => 13
  | .inverse .. => 14
  | .print .. => 15

/-- A hint list's mark word: `u32::MAX` for none. -/
def markWord : Option Nat → Nat
  | none => 2 ^ 32 - 1
  | some s => s

/-- The plan's pointers and lengths: `at` and its entries, the lists (each list's hints' pointer
and first stream's index), the streams' indices, the program's ops. -/
structure PlanHdr where
  atp : BitVec 64
  atv : Nat → Nat
  lists : BitVec 64
  nLists : Nat
  lhp : Nat → BitVec 64
  lfirst : Nat → Nat
  streams : BitVec 64
  nStreams : Nat
  program : BitVec 64
  ops : BitVec 64

/-- **The hint list at `a` is `l`**, its stream indices the `ns` from `sp`: the hints' slice at
`hp` (each hint's tag, and its fields by `HintAt`), the first stream's index `first` (the hints'
streams are `streams[first + i]`, all of them indices: the code zips the hints with
`streams[first..]`), the mark. -/
structure ListAt (HintAt : DataMem → BitVec 64 → RHint → Prop) (d : DataMem) (a sp : BitVec 64)
    (ns : Nat) (hp : BitVec 64) (first : Nat) (l : HintList) : Prop where
  ptr : WordAt d a 8 hp.toNat
  len : WordAt d (a + 8#64) 8 l.hints.length
  firstW : WordAt d (a + 16#64) 8 first
  fits : first + l.hints.length ≤ ns
  hint : ∀ i (hi : i < l.hints.length),
    WordAt d (hp + BitVec.ofNat 64 (40 * i)) 4 (hintTag l.hints[i].1) ∧
    HintAt d (hp + BitVec.ofNat 64 (40 * i)) l.hints[i].1 ∧ Mapped d (hp + BitVec.ofNat 64 (40 * i)) 40 ∧
    WordAt d (sp + BitVec.ofNat 64 (4 * (first + i))) 4 l.hints[i].2
  mark : WordAt d (a + 24#64) 4 (markWord l.mark)
  /-- A mark is a `u32` below `u32::MAX`, which encodes `None`. -/
  markLt : ∀ m, l.mark = some m → m < 2 ^ 32 - 1

/-- **The `Plan` at `a` is `plan`** (`ph` its pointers): `at` of one entry per op (`ph.atv`), `0`
where the pc has no hint list, else one past its list's index `j`, that list `ListAt` (its hints at
`ph.lhp j`, its first stream `ph.lfirst j`); the program's ops, each its tag and its fields by
`OpAt`. -/
structure PlanAt (HintAt : DataMem → BitVec 64 → RHint → Prop)
    (OpAt : DataMem → BitVec 64 → Op → Prop) (d : DataMem) (a : BitVec 64) (ph : PlanHdr)
    (plan : Plan) : Prop where
  atPtr : WordAt d (a + 8#64) 8 ph.atp.toNat
  atLen : WordAt d (a + 16#64) 8 plan.prog.size
  listsPtr : WordAt d (a + 32#64) 8 ph.lists.toNat
  listsLen : WordAt d (a + 40#64) 8 ph.nLists
  streamsPtr : WordAt d (a + 56#64) 8 ph.streams.toNat
  streamsLen : WordAt d (a + 64#64) 8 ph.nStreams
  program : WordAt d (a + 72#64) 8 ph.program.toNat
  opsPtr : WordAt d (ph.program + 8#64) 8 ph.ops.toNat
  opsLen : WordAt d (ph.program + 16#64) 8 plan.prog.size
  atEntry : ∀ pc < plan.prog.size,
    WordAt d (ph.atp + BitVec.ofNat 64 (4 * pc)) 4 (ph.atv pc) ∧
      match plan.lists pc with
      | none => ph.atv pc = 0
      | some l => 0 < ph.atv pc ∧ ph.atv pc ≤ ph.nLists ∧
          ListAt HintAt d (ph.lists + BitVec.ofNat 64 (32 * (ph.atv pc - 1))) ph.streams ph.nStreams
            (ph.lhp (ph.atv pc - 1)) (ph.lfirst (ph.atv pc - 1)) l
  ops : ∀ i (hi : i < plan.prog.size),
    WordAt d (ph.ops + BitVec.ofNat 64 (48 * i)) 1 (opTag plan.prog[i]) ∧
      Mapped d (ph.ops + BitVec.ofNat 64 (48 * i)) 48 ∧
      OpAt d (ph.ops + BitVec.ofNat 64 (48 * i)) plan.prog[i]
  /-- The program ends in its final slot (`ending_pc`, `prog.len() - 1` as a `u32`). -/
  nonempty : 0 < plan.prog.size
  fits : plan.prog.size < 2 ^ 32

end

end ProverX64V3Clmul.Execute.WalkMem
