module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Run

/-!
# The machine at the cuts of `open::open` (x86-64)

The full state at the places where the proof of `open` is cut: every register and every word of the frame that the code after it reads, the heap blocks that the frame holds with what is in them, and the
specification's own state there.

- `SumsCut` (directive 737, block 135): `γ` is drawn, the inputs' weights and their step sums are made, all that they needed is freed;
- `RoundCut r` (directive 1224, block 208): `r` rounds over the step are done; `2^(nv - r)` rows are left, and the next message's two values are in vector registers;
- `StepsCut` (directive 1883, block 303): the rounds over the step are done, and all but the point, the inputs' weights and two tables of the instance is freed;
- `SlicesCut` (directive 2497, block 415): the slices of the `64` slots at the steps' point are reduced, in one buffer;
- `SlotCut r` (directive 2748, block 426): `r` rounds over the slot are done;
- `SlotsCut` (directive 3058, block 446): the rounds over the slot are done. No slice is sent yet.

The return is `OpenKPost`.

`Body` is what they share: RSP, the saved registers, the direction flag, and the run so far (`ORun`).

**An offset is the assembly's**: `of c o` is the address that the code writes as `o(%rsp)`. **What is dead is not stated**: a word that no field names may have any value.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState SlotState)
open ProverX64V3Clmul.KeccakGkr.Prove (drive vecBlock pairBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## The frame -/

/-- Word `o` of the body's frame: six pushes and 824 bytes below the entry's RSP. -/
def OCall.of (c : OCall) (o : Nat) : BitVec 64 := rspOf c.m0 - 872#64 + BitVec.ofNat 64 o

/-- Where the frame has the registers to restore. -/
def OCall.slots (c : OCall) : List (Reg64 × BitVec 64) :=
  [(.rbx, rspOf c.m0 - 48#64), (.r12, rspOf c.m0 - 40#64), (.r13, rspOf c.m0 - 32#64), (.r14, rspOf c.m0 - 24#64), (.r15, rspOf c.m0 - 16#64), (.rbp, rspOf c.m0 - 8#64)]

/-- The frame's word at `o(%rsp)` is `v`. -/
abbrev FW (c : OCall) (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (c.of o) 8 v

/-- The element `e` with its first two words at `lo(%rsp)` and its third at `hi(%rsp)`. -/
def SplitW (c : OCall) (m : MachineData) (lo hi : Nat) (e : E) : Prop :=
  FW c m lo e.c0.lane.toNat ∧ FW c m (lo + 8) e.c1.lane.toNat ∧ FW c m hi e.c2.lane.toNat

/-- The low two words of the vector register `r`. -/
def VLow (m : MachineData) (r : RegMm) (a b : BitVec 64) : Prop := Sym.lane64 (m.zmms.get512 r) 0 = a ∧ Sym.lane64 (m.zmms.get512 r) 1 = b

/-! ## The values -/

/-- The weights of the last layer's claim on the `64` bits of the `64` slots. -/
def OCall.inputsT (c : OCall) : Array E := ProverAsm.Model.KeccakGkr.slotWeights c.shape c.cl 0 c.shape.segments

/-- Each step's sum of the column's bits under them. -/
def OCall.inSums (c : OCall) : Array E := ProverAsm.Model.KeccakGkr.stepSums c.shape c.col [c.inputsT]

/-- The equality table of the claim's point of packs. -/
def OCall.pack (c : OCall) : Array E := eqTable (c.cl.point.take c.P)

/-- The table of slices and the table of weights where the rounds over the slot start. -/
def OCall.slot0 (c : OCall) (x : StepState) : SlotState := ⟨x, [], c.input.slotStart x⟩

/-- The next message's two values: the round polynomial's constant and quadratic coefficient. -/
def zeroOf (st : OpenState) : E := (openRound st).getD 0 0
def infOf (st : OpenState) : E := (openRound st).getD 2 0

/-! ## What the cuts share -/

/-- **What each cut has**: RSP at the frame, the saved registers in their slots, the run so far, which holds the blocks `bl` besides the proof's. -/
structure Body [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.of 0
  df : m.df = false
  saved : Saved c.slots c.m0 m.dmem
  run : ORun c lines bl sp pf pv σc m

/-- **The words that every cut has**: the transcript's and the result's address, the inputs' weights at `inP`, and the largest count of elements less one. -/
structure WordsA (c : OCall) (inP : BitVec 64) (m : MachineData) : Prop where
  ps : FW c m 360 c.ps.toNat
  out : FW c m 792 c.out.toNat
  inCap : FW c m 656 4096
  inPtr : FW c m 664 inP.toNat
  lim : FW c m 784 384307168202282325

/-- **The words up to the slots' part**: `IN_TASK`'s address, the column, the steps, the depth, `γ`, the length of the inputs' weights. -/
structure WordsB [Kraken.Labels] (c : OCall) (gamma : E) (m : MachineData) : Prop where
  inTask : FW c m 48 c.X.it.toNat
  colLen : FW c m 112 c.col.size
  colPtr : FW c m 464 c.colP.toNat
  steps : FW c m 544 c.n
  depth : FW c m 608 12
  gamma : EsAt m.dmem (c.of 736) [gamma]
  inLen : FW c m 672 4096

/-- **The blocks of the instance's two tables of weights**, which the code frees at its end. -/
structure WordsC (c : OCall) (m : MachineData) : Prop where
  cwPtr : FW c m 40 c.mv.cb.1.toNat
  cwCap : FW c m 136 c.mv.cb.2
  bwPtr : FW c m 128 c.mv.bb.1.toNat
  bwCap : FW c m 488 c.mv.bb.2

/-- **The lengths of these tables and a bound on an allocation's size**, up to the slots' part. -/
structure WordsD (c : OCall) (m : MachineData) : Prop where
  cwLen : FW c m 392 4096
  bwLen : FW c m 648 4096
  lim : FW c m 352 (2 ^ 63 - 128)

/-- **The steps' point where the slots' part begins**: its capacity, its buffer at `ptP`, its length. -/
structure StepPt (c : OCall) (ptP : BitVec 64) (rs : List E) (m : MachineData) : Prop where
  cap : FW c m 368 c.nv
  ptr : FW c m 80 ptP.toNat
  len : FW c m 120 c.nv
  vals : EsAt m.dmem ptP rs

/-- The blocks of the instance's two tables of weights. -/
def OCall.tabs (c : OCall) : List Region := [vecBlock c.mv.cb, vecBlock c.mv.bb]

/-! ## The cuts -/

/-- **The blocks `bl` hold what they held at the call**: the code reads and frees them, and writes none of their bytes. -/
def HeldAs (c : OCall) (bl : List Region) (m : MachineData) : Prop := ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → m.dmem.get? q = c.m0.dmem.get? q

/-- **`γ` is drawn and the inputs' step sums are made** (directive 737). R13, RBP and RBX have the addresses of `eq`, of the `AtInstance` and of the claim, R14 the variables of the steps. The groups of slots and
their folds are freed. -/
structure SumsCut [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP suP : BitVec 64) (gamma : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines ((inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) sp pf pv σc m
  rbx : reg m .rbx = c.ca
  rbp : reg m .rbp = c.ia
  r13 : reg m .r13 = c.ea
  r14 : reg m .r14 = BitVec.ofNat 64 c.nv
  wordsA : WordsA c inP m
  wordsB : WordsB c gamma m
  nv : FW c m 8 c.nv
  sums : FW c m 712 c.n ∧ FW c m 720 suP.toNat ∧ FW c m 728 c.n
  inputs : EsAt m.dmem inP c.inputsT.toList
  sumsAt : EsAt m.dmem suP c.inSums.toList
  held : HeldAs c c.mv.taken m
  drive : drive Script.sampleE c.sp c.pf = some (gamma, sp, pf)

/-- The heap blocks of a round over the step: the inputs' weights, their sums, the packs' table, the point, the rows. -/
structure StepPtrs where
  inP : BitVec 64
  suP : BitVec 64
  pkP : BitVec 64
  ptP : BitVec 64
  rwP : BitVec 64

def StepPtrs.blocks (P : StepPtrs) (c : OCall) (n : Nat) : List Region :=
  (P.inP, 98304) :: (P.suP, 24 * c.n) :: (P.pkP, 24 * 2 ^ c.P) :: (P.ptP, 24 * c.nv) :: (P.rwP, 96 * n) :: c.mv.taken

/-- **`r` rounds over the step are done** (directive 1224), `r` below their number. `x` is the specification's state, `n` its rows: the two weights and the two sums for each. R13 has `n`. The next message's value at
zero is in XMM1 and the high word of XMM2, its value at infinity in XMM0 and the low word of XMM2; XMM3 is zero. The other registers have addresses in the frame, and RBX the transcript's. -/
structure RoundCut [Kraken.Labels] (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  lt : r < c.nv
  body : Body c lines (P.blocks c (2 ^ (c.nv - r))) sp pf pv σc m
  rbx : reg m .rbx = c.ps
  rcx : reg m .rcx = c.of 280
  rbp : reg m .rbp = c.of 624
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ (c.nv - r))
  r14 : reg m .r14 = c.of 304
  wordsA : WordsA c P.inP m
  wordsB : WordsB c x.gamma m
  wordsC : WordsC c m
  wordsD : WordsD c m
  rows : FW c m 16 P.rwP.toNat
  lim : FW c m 120 144115188075855871
  pos : FW c m 776 (c.ps + 8#64).toNat
  point : FW c m 328 c.nv ∧ FW c m 336 P.ptP.toNat ∧ FW c m 344 r
  sumsV : FW c m 576 c.mv.sb.2 ∧ FW c m 584 c.mv.sb.1.toNat
  packV : FW c m 680 (2 ^ c.P) ∧ FW c m 688 P.pkP.toNat
  inSumsV : FW c m 712 c.n ∧ FW c m 720 P.suP.toNat
  x0 : VLow m .mm0 (infOf x.st).c0.lane.toBitVec (infOf x.st).c1.lane.toBitVec
  x1 : VLow m .mm1 (zeroOf x.st).c0.lane.toBitVec (zeroOf x.st).c1.lane.toBitVec
  x2 : VLow m .mm2 (infOf x.st).c2.lane.toBitVec (zeroOf x.st).c2.lane.toBitVec
  x3 : VLow m .mm3 0 0
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  pointAt : EsAt m.dmem P.ptP x.rs
  rowsAt : EsAt m.dmem P.rwP (x.rows (2 ^ (c.nv - r)))
  held : HeldAs c c.tabs m
  drive : drive (c.input.openSteps r) c.sp c.pf = some (x, sp, pf)

/-- **The rounds over the step are done** (directive 1883). Of the one row that is left the frame has the two weights. -/
structure StepsCut [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines ((inP, 98304) :: (ptP, 24 * c.nv) :: c.tabs) sp pf pv σc m
  wordsA : WordsA c inP m
  wordsB : WordsB c x.gamma m
  wordsC : WordsC c m
  wordsD : WordsD c m
  point : StepPt c ptP x.rs m
  onInputs : SplitW c m 64 168 ((x.rows 1).getD 0 0)
  onInstance : SplitW c m 240 568 ((x.rows 1).getD 1 0)
  inputs : EsAt m.dmem inP c.inputsT.toList
  held : HeldAs c c.tabs m
  drive : drive (c.input.openSteps c.nv) c.sp c.pf = some (x, sp, pf)

/-- **The slices are reduced** (directive 2497): the `64` slices of each of the `64` slots at the steps' point, in the buffer at `slP`. R13 has their number, R15 the length of a table of weights, RBX the
transcript's address. The workers' vectors, the folds and the tables of `eq` are freed. -/
structure SlicesCut [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP slP : BitVec 64) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines ((inP, 98304) :: (ptP, 24 * c.nv) :: (slP, 98304) :: c.tabs) sp pf pv σc m
  rbx : reg m .rbx = c.ps
  r13 : reg m .r13 = 4096
  r15 : reg m .r15 = 4096
  wordsA : WordsA c inP m
  wordsC : WordsC c m
  cwLen : FW c m 392 4096
  bwLen : FW c m 648 4096
  inLen : FW c m 672 4096
  gamma : EsAt m.dmem (c.of 736) [x.gamma]
  point : StepPt c ptP x.rs m
  onInputs : SplitW c m 64 168 ((x.rows 1).getD 0 0)
  onInstance : SplitW c m 240 568 ((x.rows 1).getD 1 0)
  slPtr : FW c m 8 slP.toNat ∧ FW c m 112 4096
  inputs : EsAt m.dmem inP c.inputsT.toList
  slices : EsAt m.dmem slP ((c.slot0 x).slotSlices 64)
  held : HeldAs c c.tabs m
  drive : drive (c.input.openSteps c.nv) c.sp c.pf = some (x, sp, pf)

/-- The heap blocks of a round over the slot, with their capacities in elements: the inputs' weights, the steps' point, the slices, the weights, the slots' point. -/
structure SlotPtrs where
  inP : BitVec 64
  ptP : BitVec 64
  slices : BitVec 64 × Nat
  weights : BitVec 64 × Nat
  point : BitVec 64 × Nat

def SlotPtrs.blocks (P : SlotPtrs) (c : OCall) : List Region :=
  (P.inP, 98304) :: (P.ptP, 24 * c.nv) :: vecBlock P.slices :: vecBlock P.weights :: ((if P.point.2 = 0 then [] else [vecBlock P.point]) ++ c.tabs)

/-- **`r` rounds over the slot are done** (directive 2748), `r < 6`. `x` is the specification's state, `n` the slots that are left, of `64` entries each. R14 has the slices and R13 their number, RAX the weights, R12
their number and RCX their capacity. -/
structure SlotCut [Kraken.Labels] (c : OCall) (r : Nat) (lines : Nat → BitVec 64 × Nat) (P : SlotPtrs) (x : SlotState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  lt : r < 6
  body : Body c lines (P.blocks c) sp pf pv σc m
  rax : reg m .rax = P.weights.1
  rcx : reg m .rcx = BitVec.ofNat 64 P.weights.2
  r12 : reg m .r12 = BitVec.ofNat 64 (64 * 2 ^ (6 - r))
  r13 : reg m .r13 = BitVec.ofNat 64 (64 * 2 ^ (6 - r))
  r14 : reg m .r14 = P.slices.1
  wordsA : WordsA c P.inP m
  wordsC : WordsC c m
  stepPt : StepPt c P.ptP x.steps.rs m
  pos : FW c m 392 (c.ps + 8#64).toNat
  slCap : FW c m 112 P.slices.2
  point : FW c m 88 P.point.2 ∧ FW c m 96 P.point.1.toNat ∧ FW c m 104 r
  pointOk : P.point.1 ≠ 0 ∧ P.point.1.toNat % 8 = 0
  pointCap : r ≤ P.point.2 ∧ P.point.2 < 2 ^ 59
  caps : 64 * 2 ^ (6 - r) ≤ P.slices.2 ∧ 64 * 2 ^ (6 - r) ≤ P.weights.2
  slices : EsAt m.dmem P.slices.1 (x.slotSlices (2 ^ (6 - r)))
  weights : EsAt m.dmem P.weights.1 (x.slotWeights (2 ^ (6 - r)))
  pointAt : EsAt m.dmem P.point.1 x.rs
  drive : drive (c.input.openSlots r) c.sp c.pf = some (x, sp, pf)

/-- **The rounds over the slot are done** (directive 3058): one slot is left. R14 has its `64` slices and R13 their number; RAX the weights, RCX their capacity; R12, RBX and RBP the slots' point, its capacity
and its length. -/
structure SlotsCut [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (P : SlotPtrs) (x : SlotState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines (P.blocks c) sp pf pv σc m
  rax : reg m .rax = P.weights.1
  rcx : reg m .rcx = BitVec.ofNat 64 P.weights.2
  rbx : reg m .rbx = BitVec.ofNat 64 P.point.2
  rbp : reg m .rbp = 6
  r12 : reg m .r12 = P.point.1
  r13 : reg m .r13 = 64
  r14 : reg m .r14 = P.slices.1
  wordsA : WordsA c P.inP m
  wordsC : WordsC c m
  stepPt : StepPt c P.ptP x.steps.rs m
  slCap : FW c m 112 P.slices.2
  pointCap : 6 ≤ P.point.2 ∧ P.point.2 < 2 ^ 59
  slAl : P.slices.1.toNat % 8 = 0
  slLen : 64 ≤ P.slices.2
  slices : EsAt m.dmem P.slices.1 x.slices
  pointAt : EsAt m.dmem P.point.1 x.rs
  drive : drive (c.input.openSlots 6) c.sp c.pf = some (x, sp, pf)

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
