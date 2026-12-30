module

public import ProverAsm.Witness.X64.Tramp.Interfaces
public import ProverAsm.Model.KeccakGkr.Witness.Rounds
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `block_lanes_into`'s body: the pieces' contracts

Two pieces of `block_lanes_into`'s body run loops the cut proof does not unroll; each has its own
contract here (a `CodeRange` of `WitnessBlockLanesInto.code`), proved apart:

- `BlSliceSpec` (`62 → 372`): `block`'s first loop on no inputs, `25 · 8` transposes of zero rows
  into the state, which `calloc` zeroed: the state stays zero, the loop writing only the state and
  the frame from offset `128`.
- `BlRoundSpec` (`460 → 590`): a round of `block`'s loop with no slot: `linear` into `u`, χ into the
  state and ι.

The frame: after `andq $-32, %rsp; subq $1248, %rsp`, RSP is `f`, `32`-aligned, and the 1248 bytes
from `f` are the frame (`BlFrameOk`). Its words (offsets from `f`): `0` `depth`, `8` the state,
`16` `u`, `24` the buffer, `40` its length, `56` the last round, `64` the slot's tag, `72` the
result, `120` the state plus `32`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness.X64.Tramp
open ProverAsm.Model.KeccakGkr.Witness (linearB chi iota)
open ProverAsm.Statement.Keccak (linearStack linearTables rcLabel rcBytes)

@[expose] public section

/-- `block_lanes_into`'s code. -/
abbrev blCode : List Directive := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code

/-- The frame's bytes from the aligned RSP. -/
def blFrameBytes : Nat := 1248

/-- **The frame**: RSP `32`-aligned, the frame's bytes data memory that does not wrap around. -/
def BlFrameOk (m : MachineData) : Prop :=
  (rspOf m).toNat % 32 = 0 ∧ Mapped m.dmem (rspOf m) blFrameBytes ∧ NoWrap (rspOf m) blFrameBytes

/-- The frame's bytes and the `n` bytes below it. -/
def BlFrameAndBelow (m : MachineData) (n : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 n) (n + blFrameBytes) p

/-- The frame's word at offset `o`, as an address. -/
def blPtr (m : MachineData) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (frameWord m o)

/-- The slice's constants: the swap masks and the `vpshufb` mask of `block`'s first loop. -/
def sliceTables : List (Label × List UInt8) :=
  ProverAsm.Statement.Build.X64.blockLanesTables.take 5

section
variable [Kraken.Labels]

/-! ## `BlSliceSpec`: the zero inputs sliced (`62 → 372`) -/

/-- **Before the slice** (directive `62`): the frame; RBX the state (102400 bytes), zero, apart
from the frame; the constants, apart from the state and the frame; the direction flag clear. -/
def BlSlicePre (st : BitVec 64) (m : MachineData) : Prop :=
  BlFrameOk m ∧ reg m .rbx = st ∧ Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Apart st stateBytes (rspOf m) blFrameBytes ∧ BufIs m.dmem st 12800 (fun _ ↦ 0) ∧
    (∀ t ∈ sliceTables, TableOff m.dmem t
      (fun p ↦ InRange st stateBytes p ∨ InRange (rspOf m) blFrameBytes p)) ∧ m.df = false

/-- **After the slice** (directive `372`): the state still zero; memory changed only in the state
and in the frame's bytes from `128`; RSP and RBP kept, the direction flag clear. -/
def BlSlicePost (st : BitVec 64) (m m' : MachineData) : Prop :=
  rspOf m' = rspOf m ∧ reg m' .rbp = reg m .rbp ∧ m'.df = false ∧
    BufIs m'.dmem st 12800 (fun _ ↦ 0) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange st stateBytes p ∨ InRange (rspOf m + 128#64) (blFrameBytes - 128) p) ∧
    Kept m.dmem m'.dmem

/-! ## `BlRoundSpec`: a round (`460 → 590`) -/

/-- `linear`'s stack below the frame: its own and its return address. -/
def blRoundStack : Nat := linearStack + 8

/-- **At a round's start** (directive `460`, `.LBB207_48`), round `r = R12` (`1 ≤ r ≤ 24`): the
frame, its word `8` the state, `16` `u`, `64` the slot's tag `0` and `120` the state plus `32`; R13
the state, R15 `u + 32`; the state and `u` (102400 bytes each) apart from each other, the frame and
`linear`'s stack below it; `linear`'s tables and the round constants apart from what is written;
the direction flag clear. -/
def BlRoundPre (m : MachineData) : Prop :=
  let st := blPtr m 8; let u := blPtr m 16
  let r := (reg m .r12).toNat
  let W : BitVec 64 → Prop := fun p ↦
    InRange st stateBytes p ∨ InRange u stateBytes p ∨ BlFrameAndBelow m blRoundStack p
  BlFrameOk m ∧ blRoundStack ≤ (rspOf m).toNat ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 blRoundStack) blRoundStack ∧ 1 ≤ r ∧ r ≤ 24 ∧
    frameWord m 64 = 0 ∧ frameWord m 120 = (st + 32#64).toNat ∧
    reg m .r13 = st ∧ reg m .r15 = u + 32#64 ∧
    Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Mapped m.dmem u stateBytes ∧ NoWrap u stateBytes ∧ Apart st stateBytes u stateBytes ∧
    (∀ p, BlFrameAndBelow m blRoundStack p → ¬ InRange st stateBytes p ∧ ¬ InRange u stateBytes p) ∧
    (∀ t ∈ linearTables, TableOff m.dmem t W) ∧ TableOff m.dmem (rcLabel, rcBytes) W ∧
    m.df = false

/-- **At the round's end** (directive `590`, `.LBB207_63`): `u` is `linearB` of the state and `u`
at the start, the state `iota r` of χ of the two; memory changed only in the state, `u` and
`linear`'s stack below the frame; RSP, RBP, RBX, R13 and R15 kept, R14 the round, R12 the next;
the direction flag clear. -/
def BlRoundPost (m m' : MachineData) : Prop :=
  let f := rspOf m
  let st := blPtr m 8; let u := blPtr m 16
  let r := (reg m .r12).toNat
  let u' := linearB (bufOf m.dmem st) (bufOf m.dmem u)
  rspOf m' = f ∧ reg m' .rbp = reg m .rbp ∧ reg m' .rbx = reg m .rbx ∧ reg m' .r13 = reg m .r13 ∧
    reg m' .r15 = reg m .r15 ∧ reg m' .r14 = reg m .r12 ∧ reg m' .r12 = reg m .r12 + 1#64 ∧
    m'.df = false ∧
    BufIs m'.dmem u 12800 u' ∧ BufIs m'.dmem st 12800 (iota r (chi u' (bufOf m.dmem st))) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange st stateBytes p ∨ InRange u stateBytes p ∨
        InRange (f - BitVec.ofNat 64 blRoundStack) blRoundStack p) ∧
    Kept m.dmem m'.dmem

end

/-- **A piece of the code**: from directive `i` of the code placed at `k`, in any state `m` with
`P m`, the machine reaches directive `j` in a state `m'` with `Q m m'`. -/
def CodeRange [Host] (k i j : Nat) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ st.pc = Host.addrOf (k + j) ∧ Q m st.data) ⟨m, Host.addrOf (k + i)⟩

/-- **The slice** of `block_lanes_into`, the code placed at `k`. -/
def BlSliceSpec [Host] (k : Nat) : Prop := ∀ st, CodeRange k 62 372 (BlSlicePre st) (BlSlicePost st)

/-- **A round** of `block_lanes_into`'s loop, the code placed at `k`. -/
def BlRoundSpec [Host] (k : Nat) : Prop := CodeRange k 460 590 BlRoundPre BlRoundPost

end

end ProverAsm.Witness.X64.BlockLanes.Into
