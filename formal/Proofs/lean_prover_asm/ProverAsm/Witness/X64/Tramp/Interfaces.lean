module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Witness.X64.Lanes.Contract
public import ProverAsm.Runtime.Sites.BlocksLink
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0

/-!
# The Keccak GKR witness's trampolines: the pieces' contracts

`witness::run`'s trampoline (`runTrampoline`, the ingested `RunClosure1Closure0.code`) runs, for
each task `t` of its claim, `block` on block `t` of the inputs (`t < written`), or copies the
padding block's lanes into the column (`t ≥ written`). The proof is split along the code: each
piece below is a contract on a range of the code's directives, from the piece's first directive
`i` to its last `j` (`CodeRangeIn`, its accesses confined), with what holds at `i` and what follows at `j`.
A piece does not stop: its checks hold, and it does not allocate.

The trampoline's frame: after `andq $-32, %rsp; subq $1312, %rsp`, RSP is `f`, `32`-aligned, and
the 1312 bytes from `f` are the frame (`FrameOk`). Its words (offsets from `f`): `0` the state,
`8` `u` (both `calloc`'d, 102400 bytes), `16` the slot's base, `24` `depth`, `32` the last round,
`40` the extent's capacity word (`-1` for none), `64` the state plus `32`, `88` `4096·t + 63`, `96`
`-4096·t`, `104` `102400·t`, `112` and `136` `t`, `120` `&column`, `128` the slot's stride, `144`
the environment's closure, `152` the claim's end. Bytes `160` to `1312` are the transpose's (its rows from `256`).

The pieces (directive indices of `RunClosure1Closure0.code`):

- `SliceSpec` (`98 → 507`): `block`'s first loop, the input state sliced: for each lane and word
  the gather of 64 rows of the block's inputs (zero past the inputs), `transpose64` and the store
  into the state. Afterwards the state is `sliceIn` of the block's inputs.
- `RoundSpec` (`586 → 718`): one round of `block`'s loop, with no extent: `linear` from the state
  into `u`, χ from `u` into the state, ι. Afterwards `u` is `linearB` of the state and `u`, the
  state `iota r (chi u' st)`.
- `PadSpec` (`749 → 34`): a task past the inputs: the padding block's lanes copied into block `t`
  of every slot of the column (`Column::write_block`, by `memcpy` and non-temporal stores).

`ProverAsm.Witness.X64.Tramp.Run` assembles them, with `calloc`, `free`, the `lanes` closure
(`LanesSpec`) and the task loop, into the claims' confined walk for the pool's one contract (`run_dispatch`).
`FcJobTarget` is
`from_committed`'s trampoline's contract, for `fromCommitted_site`.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness.X64.Lanes
open ProverAsm.Model.KeccakGkr.Witness (sliceIn linearB chi iota)
open ProverAsm.Statement.Keccak (linearStack linearTables rcLabel rcBytes)
open ProverAsm.Statement (tableAlign)

@[expose] public section

/-- `run`'s trampoline's code. -/
abbrev runCode : List Directive := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code

/-- **A piece of the code, its accesses confined**: from directive `i` of the code placed at `k`, in any state `m` with
`P m`, the machine reaches directive `j` in a state `m'` with `Q m m'`; it reads only `Rd` and writes only `Wr`, any
sets
that hold what the piece accesses (`In`). The run is inside a segment (`RunStepIn`): a call of `memcpy` is one step. -/
def CodeRangeIn [Host] (rt : Runtime) (k i j : Nat) (In : (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineData → Prop)
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ Rd Wr m, In Rd Wr m → P m → Eventually (RunStepIn Host.exe rt Rd Wr)
    (fun st ↦ st.pc = Host.addrOf (k + j) ∧ Q m st.data) ⟨m, Host.addrOf (k + i)⟩

/-- **A piece of the code, its accesses confined**: from directive `i` of the code placed at `k`, in any state `m`
with
`P m`, the machine reaches directive `j` in a state `m'` with `Q m m'`; it reads only `Rd` and writes only `Wr`, any
sets
that hold what the piece accesses (`In`). The run is inside a segment (`RunStepIn`): a call of `memcpy` is one step.
-/
def CodeRangeIn [Host] (rt : Runtime) (k i j : Nat) (In : (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineData → Prop)
    (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ Rd Wr m, In Rd Wr m → P m → Eventually (RunStepIn Host.exe rt Rd Wr)
    (fun st ↦ st.pc = Host.addrOf (k + j) ∧ Q m st.data) ⟨m, Host.addrOf (k + i)⟩

/-! ## Words and buffers -/

/-- The buffer of words at `a`: word `k` the 8 bytes at `a + 8·k`. -/
def bufOf (d : DataMem) (a : BitVec 64) : ProverAsm.Model.KeccakGkr.Witness.Buf :=
  fun k ↦ UInt64.ofNat (wordOf d (a + BitVec.ofNat 64 (8 * k)) 8)

/-- The `n` words at `a` hold `f`. -/
def BufIs (d : DataMem) (a : BitVec 64) (n : Nat) (f : ProverAsm.Model.KeccakGkr.Witness.Buf) : Prop :=
  ∀ k < n, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (f k).toNat

/-- A state's or `u`'s bytes: 1600 positions of 8 words. -/
def stateBytes : Nat := 102400

/-- The frame's bytes from the aligned RSP. -/
def frameBytes : Nat := 1312

/-- The frame's word at offset `o`. -/
def frameWord (m : MachineData) (o : Nat) : Nat := wordOf m.dmem (rspOf m + BitVec.ofNat 64 o) 8

/-- **The frame**: RSP `32`-aligned, the frame's bytes data memory that does not wrap around. -/
def FrameOk (m : MachineData) : Prop :=
  (rspOf m).toNat % 32 = 0 ∧ Mapped m.dmem (rspOf m) frameBytes ∧ NoWrap (rspOf m) frameBytes

/-- **Stack below the frame**: the `n` bytes below RSP data memory. -/
def BelowOk (m : MachineData) (n : Nat) : Prop :=
  n ≤ (rspOf m).toNat ∧ Mapped m.dmem (rspOf m - BitVec.ofNat 64 n) n

/-- The frame's bytes and the `n` bytes below it. -/
def FrameAndBelow (m : MachineData) (n : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 n) (n + frameBytes) p

/-- A read-only table at its label: its bytes, not wrapping, apart from `W`. -/
def TableOff [Kraken.Labels] (d : DataMem) (t : Label × List UInt8) (W : BitVec 64 → Prop) :
    Prop :=
  BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0 ∧
    ∀ i < t.2.length, ¬ W ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)

/-- `run`'s trampoline's constants: the transpose's `vpshufb` mask and its swap masks. -/
def runTables : List Table :=
  [(".LCPI213_4", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28,
      29, 22, 23, 30, 31, 22, 23, 30, 31], 32),
    (".LCPI213_1", qwordBytes 1085102592571150095, 1),
    (".LCPI213_2", qwordBytes 3689348814741910323, 1),
    (".LCPI213_3", qwordBytes 6148914691236517205, 1),
    (".LCPI213_5", [255, 0], 1)]

section
variable [Kraken.Labels]

/-! ## `SliceSpec`: `block`'s first loop (`98 → 507`) -/

/-- The block's inputs at directive `98`: R14 the inputs' address plus the frame word `104`
(`102400·t`, block `t`'s first instance). -/
def sliceInputs (m : MachineData) : BitVec 64 := reg m .r14 + BitVec.ofNat 64 (frameWord m 104)

/-- **Before the first loop** (directive `98`, after the two allocations): the frame; R13 the state
(102400 bytes); the block's inputs, RBX of them (at most `512`), each `25` words, at `sliceInputs`;
the inputs, the state and the frame apart; the transpose's constants, apart from the state and the
frame. -/
def SlicePre (m : MachineData) : Prop :=
  let f := rspOf m; let st := reg m .r13; let inp := sliceInputs m; let nr := (reg m .rbx).toNat
  FrameOk m ∧ nr ≤ 512 ∧
    Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Mapped m.dmem inp (200 * nr) ∧ NoWrap inp (200 * nr) ∧
    Apart st stateBytes f frameBytes ∧ Apart inp (200 * nr) st stateBytes ∧
    Apart inp (200 * nr) f frameBytes ∧
    TablesIn m.dmem runTables ∧
    (∀ p, InTables runTables p → ¬ InRange st stateBytes p ∧ ¬ InRange f frameBytes p)

/-- **What the first loop accesses**: the frame and the state; it only reads the block's inputs and the transpose's
constants. -/
structure SliceIn (Rd Wr : BitVec 64 → Prop) (m : MachineData) : Prop where
  frame : ∀ i < frameBytes, Rd (rspOf m + BitVec.ofNat 64 i) ∧ Wr (rspOf m + BitVec.ofNat 64 i)
  state : ∀ i < stateBytes, Rd (reg m .r13 + BitVec.ofNat 64 i) ∧ Wr (reg m .r13 + BitVec.ofNat 64 i)
  inputs : ∀ i < 200 * (reg m .rbx).toNat, Rd (sliceInputs m + BitVec.ofNat 64 i)
  tables : ∀ q, InTables runTables q → Rd q

/-- **After the first loop** (directive `507`): the state is the block's inputs sliced (`sliceIn`
of the `RBX` instances at `sliceInputs`, `decodeInputs`); memory changed only in the state and in
the frame's bytes from `160`; RSP, RBP and R13 kept, the direction flag kept. -/
def SlicePost (m m' : MachineData) : Prop :=
  let f := rspOf m; let st := reg m .r13
  rspOf m' = f ∧ reg m' .rbp = reg m .rbp ∧ reg m' .r13 = st ∧ m'.df = m.df ∧
    BufIs m'.dmem st 12800 (sliceIn (decodeInputs (sliceInputs m) (reg m .rbx).toNat m.dmem)) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange st stateBytes p ∨ InRange (f + 160#64) (frameBytes - 160) p) ∧
    Kept m.dmem m'.dmem

end

/-- **`block`'s first loop** (item 2). -/
def SliceSpec [Host] (rt : Runtime) (k : Nat) : Prop := CodeRangeIn rt k 98 507 SliceIn SlicePre SlicePost

/-! ## `RoundSpec`: a round of `block`'s loop, without an extent (`586 → 718`) -/

/-- `linear`'s stack below the frame: its own and its return address. -/
def roundStack : Nat := linearStack + 8

section
variable [Kraken.Labels]

/-- **At a round's start** (directive `586`, `.LBB213_60`), round `r = RBX` (`1 ≤ r ≤ 24`): the
frame, with the state at word `0`, `u` at `8`, the capacity word `40` `-1` (no extent) and the
state plus `32` at `64`; R12 `u + 32`, R14 `0`; the state and `u` (102400 bytes each) apart from
each other, the frame and `linear`'s stack below it; `linear`'s tables (`PI`, `RHO`) and the round
constants (`rcLabel`) apart from what is written; the direction flag clear. -/
def RoundPre (m : MachineData) : Prop :=
  let st := BitVec.ofNat 64 (frameWord m 0); let u := BitVec.ofNat 64 (frameWord m 8)
  let r := (reg m .rbx).toNat
  let W : BitVec 64 → Prop := fun p ↦
    InRange st stateBytes p ∨ InRange u stateBytes p ∨ FrameAndBelow m roundStack p
  FrameOk m ∧ BelowOk m roundStack ∧ 1 ≤ r ∧ r ≤ 24 ∧
    frameWord m 40 = 2 ^ 64 - 1 ∧ frameWord m 64 = (st + 32#64).toNat ∧
    reg m .r12 = u + 32#64 ∧ reg m .r14 = 0 ∧
    Mapped m.dmem st stateBytes ∧ NoWrap st stateBytes ∧
    Mapped m.dmem u stateBytes ∧ NoWrap u stateBytes ∧ Apart st stateBytes u stateBytes ∧
    (∀ p, FrameAndBelow m roundStack p → ¬ InRange st stateBytes p ∧ ¬ InRange u stateBytes p) ∧
    (∀ t ∈ linearTables, TableOff m.dmem t W) ∧ TableOff m.dmem (rcLabel, rcBytes) W ∧
    m.df = false

/-- **What a round accesses**: the state, `u`, the frame and `linear`'s stack below it; it only reads `linear`'s
tables and the round
constants. -/
structure RoundIn (Rd Wr : BitVec 64 → Prop) (m : MachineData) : Prop where
  state : ∀ q, InRange (BitVec.ofNat 64 (frameWord m 0)) stateBytes q → Rd q ∧ Wr q
  u : ∀ q, InRange (BitVec.ofNat 64 (frameWord m 8)) stateBytes q → Rd q ∧ Wr q
  frame : ∀ q, FrameAndBelow m roundStack q → Rd q ∧ Wr q
  tables : ∀ t ∈ linearTables, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → Rd q
  rc : ∀ q, InRange (Kraken.label! rcLabel).toBitVec rcBytes.length q → Rd q

/-- **At the round's end** (directive `718`, `.LBB213_75`): `u` is `linearB` of the state and `u`
at the start, the state `iota r` of χ of the two; memory changed only in the state, `u` and
`linear`'s stack below the frame; RSP, RBP, R12 and R14 kept, R13 the round, RBX the next; the
direction flag clear. -/
def RoundPost (m m' : MachineData) : Prop :=
  let f := rspOf m
  let st := BitVec.ofNat 64 (frameWord m 0); let u := BitVec.ofNat 64 (frameWord m 8)
  let r := (reg m .rbx).toNat
  let u' := linearB (bufOf m.dmem st) (bufOf m.dmem u)
  rspOf m' = f ∧ reg m' .rbp = reg m .rbp ∧ reg m' .r12 = reg m .r12 ∧ reg m' .r14 = 0 ∧
    reg m' .r13 = reg m .rbx ∧ reg m' .rbx = reg m .rbx + 1#64 ∧ m'.df = false ∧
    BufIs m'.dmem u 12800 u' ∧ BufIs m'.dmem st 12800 (iota r (chi u' (bufOf m.dmem st))) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange st stateBytes p ∨ InRange u stateBytes p ∨
        InRange (f - BitVec.ofNat 64 roundStack) roundStack p) ∧
    Kept m.dmem m'.dmem

end

/-- **A round of `block`'s loop** (item 3), for `LinearSpec`. -/
def RoundSpec [Host] (rt : Runtime) (k : Nat) : Prop := CodeRangeIn rt k 586 718 RoundIn RoundPre RoundPost

/-! ## `PadSpec`: a task past the inputs (`749 → 34`) -/

/-- `memcpy`'s stack below the frame, for a scratch stack of `S` bytes: its own and its return
address. -/
def padStack (S : Nat) : Nat := S + 8

/-- Block `t`'s words of every one of `slots` slots of a column of `n` words per slot at `col`. -/
def ColBlock (col : BitVec 64) (n slots t : Nat) (p : BitVec 64) : Prop :=
  ∃ s < slots, InRange (col + BitVec.ofNat 64 (8 * (s * n + 512 * t))) 4096 p

/-- The frame's offsets the task loop reads after a task. -/
def loopOffsets : List Nat := [88, 96, 104, 112, 144, 152]

section
variable [Kraken.Labels]

/-- **At a task past the inputs** (directive `749`, `.LBB213_81`), task `t` (frame word `112`):
RSI the environment's closure `c`, whose word `48` is `&padding` (the padding lanes' address `pad`,
`0` for none, and their count `padLen`) and word `40` `&column` (the column's words `col`, `n`, and
the slot count `slots`); the frame, its words `88` (`4096·t + 63`) and `96` (`-4096·t`); block `t`
inside the column; the padding there (`pad` not null), `512` lanes a slot; the column, the padding and the frame apart
from each other and from `memcpy`'s stack below the frame; `memcpy`'s GOT slot; the direction flag clear. -/
def PadPre (S : Nat) (m : MachineData) : Prop :=
  ∃ c pd pad padLen cp col n slots : Nat,
    let f := rspOf m; let t := frameWord m 112
    reg m .rsi = BitVec.ofNat 64 c ∧
    WordAt m.dmem (BitVec.ofNat 64 c + 48#64) 8 pd ∧ WordAt m.dmem (BitVec.ofNat 64 pd) 8 pad ∧
    WordAt m.dmem (BitVec.ofNat 64 pd + 8#64) 8 padLen ∧
    WordAt m.dmem (BitVec.ofNat 64 c + 40#64) 8 cp ∧ WordAt m.dmem (BitVec.ofNat 64 cp) 8 col ∧
    WordAt m.dmem (BitVec.ofNat 64 cp + 8#64) 8 n ∧ WordAt m.dmem (BitVec.ofNat 64 cp + 16#64) 8 slots ∧
    FrameOk m ∧ BelowOk m (padStack S) ∧
    frameWord m 88 = (4096 * t + 63) % 2 ^ 64 ∧ frameWord m 96 = (2 ^ 64 - 4096 * t % 2 ^ 64) % 2 ^ 64 ∧
    512 * (t + 1) ≤ n ∧
    (∀ p, ColBlock (BitVec.ofNat 64 col) n slots t p → (m.dmem.get? p).isSome) ∧ NoWrap (BitVec.ofNat 64 col) (8 *
        (slots * n)) ∧
    Mapped m.dmem (BitVec.ofNat 64 pad) (8 * padLen) ∧ NoWrap (BitVec.ofNat 64 pad) (8 * padLen) ∧
    Apart (BitVec.ofNat 64 col) (8 * (slots * n)) (BitVec.ofNat 64 pad) (8 * padLen) ∧
    (∀ p, FrameAndBelow m (padStack S) p → ¬ InRange (BitVec.ofNat 64 col) (8 * (slots * n)) p ∧
      ¬ InRange (BitVec.ofNat 64 pad) (8 * padLen) p) ∧
    GotAt m (padStack S) [(BitVec.ofNat 64 col, 8 * (slots * n)), (BitVec.ofNat 64 pad, 8 * padLen),
      (f, frameBytes)] ["memcpy"] ∧
    NoWrap (BitVec.ofNat 64 c + 40#64) 16 ∧ NoWrap (BitVec.ofNat 64 pd) 16 ∧
    NoWrap (BitVec.ofNat 64 cp) 24 ∧ Apart (BitVec.ofNat 64 c + 40#64) 16 (f - 8#64) (frameBytes + 8) ∧
    Apart (BitVec.ofNat 64 pd) 16 (f - 8#64) (frameBytes + 8) ∧
    Apart (BitVec.ofNat 64 cp) 24 (f - 8#64) (frameBytes + 8) ∧
    BitVec.ofNat 64 pad ≠ 0 ∧ 512 * slots ≤ padLen ∧ m.df = false

/-- **What the task accesses**: the frame, `memcpy`'s stack below it, and block `t` of each slot of the column; it
only reads `memcpy`'s GOT
slot, the closure's words `40` and `48`, `&padding`'s two words, `&column`'s three and the padding lanes. -/
structure PadIn (S : Nat) (Rd Wr : BitVec 64 → Prop) (m : MachineData) : Prop where
  stack : ∀ q, FrameAndBelow m (padStack S) q → Rd q ∧ Wr q
  got : ∀ i < 8, Rd (gotAddr "memcpy" + BitVec.ofNat 64 i)
  words : ∀ c pd pad padLen cp col n slots : Nat,
    reg m .rsi = BitVec.ofNat 64 c → WordAt m.dmem (BitVec.ofNat 64 c + 48#64) 8 pd →
    WordAt m.dmem (BitVec.ofNat 64 pd) 8 pad → WordAt m.dmem (BitVec.ofNat 64 pd + 8#64) 8 padLen →
    WordAt m.dmem (BitVec.ofNat 64 c + 40#64) 8 cp → WordAt m.dmem (BitVec.ofNat 64 cp) 8 col →
    WordAt m.dmem (BitVec.ofNat 64 cp + 8#64) 8 n → WordAt m.dmem (BitVec.ofNat 64 cp + 16#64) 8 slots →
    (∀ i < 16, Rd (BitVec.ofNat 64 c + 40#64 + BitVec.ofNat 64 i)) ∧ (∀ i < 16, Rd
        (BitVec.ofNat 64 pd + BitVec.ofNat 64 i)) ∧
      (∀ i < 24, Rd (BitVec.ofNat 64 cp + BitVec.ofNat 64 i)) ∧ (∀ q, InRange (BitVec.ofNat 64 pad) (8 * padLen) q →
          Rd q) ∧
      ∀ q, ColBlock (BitVec.ofNat 64 col) n slots (frameWord m 112) q → Rd q ∧ Wr q

/-- **After the task** (directive `34`, `.LBB213_3`): word `512·s + i` of the padding lanes is
the column's word `s·n + 512·t + i`, for every slot `s` and `i < 512`; memory changed only in
block `t` of the column, the frame and `memcpy`'s stack below it, and the frame's words the task
loop reads (`loopOffsets`) kept; RSP and RBP kept; the direction flag clear. -/
def PadPost (S : Nat) (m m' : MachineData) : Prop :=
  ∀ c pd pad padLen cp col n slots : Nat,
    let t := frameWord m 112
    reg m .rsi = BitVec.ofNat 64 c → WordAt m.dmem (BitVec.ofNat 64 c + 48#64) 8 pd →
    WordAt m.dmem (BitVec.ofNat 64 pd) 8 pad → WordAt m.dmem (BitVec.ofNat 64 pd + 8#64) 8 padLen →
    WordAt m.dmem (BitVec.ofNat 64 c + 40#64) 8 cp → WordAt m.dmem (BitVec.ofNat 64 cp) 8 col →
    WordAt m.dmem (BitVec.ofNat 64 cp + 8#64) 8 n → WordAt m.dmem (BitVec.ofNat 64 cp + 16#64) 8 slots →
    rspOf m' = rspOf m ∧ reg m' .rbp = reg m .rbp ∧ m'.df = false ∧
    (∀ s < slots, ∀ i < 512,
      WordAt m'.dmem (BitVec.ofNat 64 col + BitVec.ofNat 64 (8 * (s * n + 512 * t + i))) 8
        (wordOf m.dmem (BitVec.ofNat 64 pad + BitVec.ofNat 64 (8 * (512 * s + i))) 8)) ∧
    (∀ o ∈ loopOffsets, frameWord m' o = frameWord m o) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ ColBlock (BitVec.ofNat 64 col) n slots t p ∨ FrameAndBelow m (padStack S) p) ∧
    Kept m.dmem m'.dmem

end

/-- **A task past the inputs** (item 4), with `S` bytes of stack for `memcpy`. -/
def PadSpec [Host] (rt : Runtime) (k S : Nat) : Prop := CodeRangeIn rt k 749 34 (PadIn S) (PadPre S) (PadPost S)

/-! ## `from_committed`'s trampoline (item 5) -/

/-- **`from_committed`'s trampoline's contract** (item 5): the pool's contract for the job of
`written` tasks at `data` with the vtable `vt`, the environment's words `ws` (`fromCommittedWords
…`) and read regions `rs` (the committed column's `25·n` words and the constants), the extent at
`ext`, and a heap scratch `H`. The job's invariant is `SiteInv` with the constants `tabs` at their
labels, as `run`'s job has it: the trampoline and its callees read the constants' bytes. -/
def FcJobTarget [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (data vt : BitVec 64) (cell : BitVec 64) (ws rs : List (BitVec 64 × Nat)) (tabs : List Table)
    (ext : BitVec 64) (written : Nat) (committed : BitVec 64) (n : Nat) (H : BitVec 64 → Prop) :
    Prop :=
  JobSpec rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell
    (fun d ↦ SiteInv ws rs [extBuf ext written] d ∧ TablesIn d tabs)
    (SiteJ ws rs [extBuf ext written]) (fun _ _ ↦ True)
    (blocksEff (bufsRanges [extBuf ext written]) (decodeCommitted committed (25 * n))
      (fromCommittedVal n written ext))
    (sameOff H) (fun _ ↦ [])

end

end ProverAsm.Witness.X64.Tramp
