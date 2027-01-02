module

public import ProverX64V3Clmul.KeccakGkr.Rows.Layer
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Run
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverAsm.Model.KeccakGkr.Callees.Equiv
public import ProverAsm.Model.KeccakGkr.Layer.Tail
public import ProverAsm.Model.KeccakGkr.Stage.Adapter

/-!
# The machine at four cuts of `prove_layer` (x86-64)

The full state at the places where the proof of `prove_layer` is cut. Each has every register and every word of the frame that the code after it reads, the heap blocks that the frame holds with what is in them,
and the specification's own state there.

- `ProductCut` (directive 1239): the product polynomial is sent;
- `SkipCut` (directive 3418, block 375): `s` is drawn and the four skip rounds are done;
- `RoundCut` (directive 6709): the return of `bind` in a round of the loop over the table;
- `RowCut` (directive 8263, block 783): all rounds are done, the table's last row is in the standard basis.

`Body` is what the four share: RSP, RBP, the saved registers, and the run so far (`LRun`).

**An offset is the assembly's**: `lf m0 o` is the address that the code writes as `o(%rsp)`.

**An element of the field** is in the frame in one of three forms: three words in a row (`ElemAt`); the two low limbs, which an `xmm` register holds, and the high limb elsewhere (`SplitAt`); or the sums of
limbs that a product by Karatsuba's rule takes (`KarAt`).

**What is dead is not stated.** A word that no field names may have any value: the code writes it before it reads it, or a callee that gets its address writes it, or it is moved and never used.
The last are the upper limbs of the values for the next round where there is none, and three words of a span that is off.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Contract.Prove.Cut (Saved VecHeld Held)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView layerSent layerAt packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF fieldOf weightPolys basisAt rowWords WRow zeroRow TailStateW TailRep RepArr)
open ProverAsm.Model.KeccakGkr.Layer (TailState TailInv RoundData)
open ProverAsm.Model.KeccakGkr.Clmul (PolyEval.new)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open ProverAsm.Contract.Bus.Rows (rbpSlots)

@[expose] public section

/-! ## The call -/

/-- The call `a` of the row, entered at `m0`. -/
def _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerArgs.call (a : LayerArgs) (rt : Runtime) (S : Nat) (m0 : MachineData) : LCall :=
  ⟨rt, S, a.σ, a.X, a.lines, a.Rd, a.witness, a.claim, a.pb, a.wb, a.table, a.pads, a.sponge, a.proof, a.openings, a.heap, m0⟩

/-- The layer's rounds of Keccak, one for each segment. -/
def roundsOf (a : LayerArgs) (d : Nat) : List Nat := (layerView a.witness).rounds d

/-! ## What memory holds -/

/-- The frame's word at `o(%rsp)` is `v`. -/
abbrev FW (m0 : MachineData) (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (lf m0 o) 8 v

/-- The element `x` at `p`: its limbs in three words. -/
def ElemAt (d : DataMem) (p : BitVec 64) (x : E) : Prop := F192At d p (toF x)

/-- The element `x` with its low limbs at `lo` and its high limb at `hi`. -/
def SplitAt (d : DataMem) (lo hi : BitVec 64) (x : E) : Prop :=
  WordAt d lo 8 (toF x).c0.toNat ∧ WordAt d (lo + 8#64) 8 (toF x).c1.toNat ∧ WordAt d hi 8 (toF x).c2.toNat

/-- The operands of a product by `x`: the limbs `0`, `1` at `lo`; the limb `2` and the sum of `0`, `1` at `mid`; the sums of `0`, `2` and of `1`, `2` at `cross`. -/
def KarAt (d : DataMem) (lo mid cross : BitVec 64) (x : E) : Prop :=
  WordAt d lo 8 (toF x).c0.toNat ∧ WordAt d (lo + 8#64) 8 (toF x).c1.toNat ∧
    WordAt d mid 8 (toF x).c2.toNat ∧ WordAt d (mid + 8#64) 8 ((toF x).c0 ^^^ (toF x).c1).toNat ∧
    WordAt d cross 8 ((toF x).c0 ^^^ (toF x).c2).toNat ∧ WordAt d (cross + 8#64) 8 ((toF x).c1 ^^^ (toF x).c2).toNat

/-- The elements `f 0`, ..., `f (n - 1)` from `p`. -/
def ElemsAt (d : DataMem) (p : BitVec 64) (n : Nat) (f : Nat → E) : Prop := ∀ i < n, ElemAt d (p + BitVec.ofNat 64 (24 * i)) (f i)

/-- `PolyEval::new(s, n)`'s tables at `p`: `n` tables of `256` elements. -/
def EvalAt (d : DataMem) (p : BitVec 64) (s : E) (n : Nat) : Prop := ElemsAt d p (256 * n) fun i ↦ PolyEval.new s n (i / 256) (i % 256)

/-- The first `n` rows of `A` from `p`, `4800` words each. -/
def RowsAt (d : DataMem) (p : BitVec 64) (A : Array WRow) (n : Nat) : Prop :=
  ∀ z < n, Layer.RoundAdd.WordsAt d (p + BitVec.ofNat 64 (38400 * z)) 4800 (A.getD z zeroRow)

/-! ## The heap blocks that the frame holds -/

/-- The blocks from `1239` on: `rounds`, `pack_weights` (on its way to the free at the end), `per_pack`. -/
structure Ptrs1 where
  rounds : BitVec 64
  packW : BitVec 64
  perPack : BitVec 64

/-- The blocks from `3418` on: the tables of `to_poly` (`PowerField`'s basis) and of `to_field`, the weights in the power basis, the last ternary sums, the next claim's point. -/
structure Ptrs2 extends Ptrs1 where
  basis : BitVec 64
  toField : BitVec 64
  polys : BitVec 64
  sums : BitVec 64
  point : BitVec 64

/-- The blocks from `6709` on: the challenges that the table does not have yet, `Round`'s tables of `PolyEval::new(s, 72)`, its split weights and its constants. -/
structure Ptrs3 extends Ptrs2 where
  bound : BitVec 64
  eval : BitVec 64
  split : BitVec 64
  consts : BitVec 64

def Ptrs1.blocks (P : Ptrs1) : List Region := [(P.rounds, 16), (P.packW, 768), (P.perPack, 36096)]

/-- `n`: the length of the claim's point, for which the code makes the next point's buffer once. -/
def Ptrs2.blocks (P : Ptrs2) (n : Nat) : List Region :=
  P.toPtrs1.blocks ++ [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400), (P.sums, 24), (P.point, 24 * n)]

def Ptrs3.blocks (P : Ptrs3) (n : Nat) : List Region :=
  P.toPtrs2.blocks n ++ [(P.bound, 48), (P.eval, 442368), (P.split, 115200), (P.consts, 38400)]

/-! ## The words -/

/-- **The words that all four cuts have**: the result's and the transcript's address, `per_pack`, the claim's weights, `rounds`. -/
structure Words0 (a : LayerArgs) (m0 : MachineData) (P : Ptrs1) (m : MachineData) : Prop where
  out : FW m0 m 1968 (reg m0 .rdi).toNat
  ps : FW m0 m 592 (reg m0 .rsi).toNat
  perPack : FW m0 m 600 P.perPack.toNat
  weights : FW m0 m 1072 a.wb.1.toNat
  nWeights : FW m0 m 320 1600
  roundsCap : FW m0 m 1088 2
  rounds : FW m0 m 1096 P.rounds.toNat

/-- **The words up to the last round over the table**: `IN_TASK`'s address, the claim's point. -/
structure Words1 [Kraken.Labels] (a : LayerArgs) (m0 m : MachineData) : Prop where
  inTask : FW m0 m 24 a.X.it.toNat
  nPoint : FW m0 m 152 a.claim.point.length
  point : FW m0 m 560 a.pb.1.toNat

/-- **The words up to the table's first pass**: the witness with its shape (of `n_log`, a byte, the seven bytes after it are any), the scratch, the claim's point after the pack's variables, and the number of
rounds with their list. -/
structure Words2 (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs1) (m : MachineData) : Prop where
  witness : FW m0 m 384 (reg m0 .rdx).toNat ∧ FW m0 m 1112 (reg m0 .rdx).toNat
  depth : FW m0 m 352 12
  nLog : WordAt m.dmem (lf m0 1392) 1 (packLog a.steps + 4)
  scratch : FW m0 m 1824 (reg m0 .rcx).toNat
  nRounds : FW m0 m 1104 2
  nRest : FW m0 m 1056 (a.claim.point.length - 5)
  restPtr : FW m0 m 1872 (a.pb.1 + 120#64).toNat
  list : (roundsOf a d).length = 2 ∧ Skip.WordsAt m.dmem P.rounds 2 fun i ↦ BitVec.ofNat 64 ((roundsOf a d).getD i 0)

/-- **The words from the skip rounds' end on**: the buffers' capacities and addresses, the point `s`, and the next claim's point `rs`. -/
structure Words3 (a : LayerArgs) (m0 : MachineData) (P : Ptrs2) (x : LayerState) (m : MachineData) : Prop where
  packW : FW m0 m 8 P.packW.toNat
  sumsCap : FW m0 m 312 1
  polys : FW m0 m 344 P.polys.toNat
  basis : FW m0 m 1552 24 ∧ FW m0 m 1560 P.basis.toNat
  toField : FW m0 m 1576 24 ∧ FW m0 m 1584 P.toField.toNat
  s : SplitAt m.dmem (lf m0 1416) (lf m0 992) x.s
  pointCap : FW m0 m 1432 a.claim.point.length
  point : FW m0 m 1440 P.point.toNat
  nRs : FW m0 m 1448 x.rs.length
  rs : ElemsAt m.dmem P.point x.rs.length fun i ↦ x.rs.getD i 0

/-- **The `PowerField` at `1552` and the tables that it and the weights in the power basis hold.** -/
structure FieldOk (a : LayerArgs) (m0 : MachineData) (P : Ptrs2) (s : E) (m : MachineData) : Prop where
  field : Layer.RoundAdd.FieldAt m.dmem (lf m0 1552) P.basis (fieldOf (basisAt s) s) (basisAt s)
  nToField : FW m0 m 1592 24
  toField : EvalAt m.dmem P.toField s 24
  polys : ∀ j < 1600, Skip.WordsAt m.dmem (P.polys + BitVec.ofNat 64 (24 * j)) 3 ((weightPolys (basisAt s) a.claim).getD j fun _ ↦ 0)

/-- **The words of `Round` that the code frees at the end**, and `bound`'s. -/
structure Words4 (m0 : MachineData) (P : Ptrs3) (m : MachineData) : Prop where
  sums : FW m0 m 832 P.sums.toNat
  bound : FW m0 m 680 2 ∧ FW m0 m 688 P.bound.toNat
  eval : FW m0 m 1136 72 ∧ FW m0 m 1144 P.eval.toNat
  split : FW m0 m 1160 14400 ∧ FW m0 m 1168 P.split.toNat
  consts : FW m0 m 1184 4800 ∧ FW m0 m 1192 P.consts.toNat

/-- The sum of the layer's instance weights at `s`, by which each round's sums are multiplied. -/
def kappaOf (s : E) : E := sumE (keccakInstanceWeights s)

/-- `Round`'s data for the claim. -/
def roundData (a : LayerArgs) (s : E) : RoundData := ⟨a.claim.weights.toArray, kappaOf s⟩

/-- **The `Round` at `1136`**: its lengths, the `PowerField`, and what its three buffers hold. -/
structure RoundOk (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (s : E) (m : MachineData) : Prop where
  lens : FW m0 m 1152 72 ∧ FW m0 m 1176 14400 ∧ FW m0 m 1200 4800
  field : FW m0 m 1208 (lf m0 1552).toNat
  eval : EvalAt m.dmem P.eval s 72
  split : Layer.RoundAdd.WordsAt m.dmem P.split 14400
    ((fieldOf (basisAt s) s).splitRow (rowWords (basisAt s) fun j ↦ (roundData a s).weights.getD j 0) keccakBits)
  consts : Layer.RoundAdd.WordsAt m.dmem P.consts 4800 (rowWords (basisAt s) (roundData a s).constant)

/-- **The quad** where the pass gave one (the low bit of the byte at `704`): the round after the next message takes its values from these elements and products. -/
structure QuadOk (m0 : MachineData) (q : Option ProverAsm.Model.KeccakGkr.Layer.Quad) (m : MachineData) : Prop where
  flag : WordAt m.dmem (lf m0 704) 1 (if q.isSome then 1 else 0)
  some : ∀ x, q = some x → SplitAt m.dmem (lf m0 608) (lf m0 1216) x.f0 ∧ SplitAt m.dmem (lf m0 896) (lf m0 416) x.q02 ∧
    KarAt m.dmem (lf m0 1472) (lf m0 432) (lf m0 464) (x.f0 + x.f1 + x.q01) ∧ KarAt m.dmem (lf m0 928) (lf m0 240) (lf m0 1824) x.q01 ∧
    KarAt m.dmem (lf m0 1392) (lf m0 1056) (lf m0 1872) (x.q02 + x.q13 + x.q0123) ∧ KarAt m.dmem (lf m0 864) (lf m0 816) (lf m0 1040) x.q0123

/-! ## The table's two halves -/

/-- The rows of the first table: two for each of the shape's blocks, for each segment. -/
def nRows (a : LayerArgs) : Nat := 2 ^ (packLog a.steps - 3)

/-- `scratch.table`'s first part, with room for all rows, and its second, with room for half of them: address and number of words. -/
def half (a : LayerArgs) : Bool → BitVec 64 × Nat
  | false => (a.table.1, 4800 * nRows a)
  | true => (a.table.1 + BitVec.ofNat 64 (38400 * nRows a), 2400 * nRows a)

/-- **The table**: the rows of `tw` in the one half (`h`), the next fold's room in the other, the padding rows `pads` in the scratch's second block; the layout's numbers in the frame. -/
structure TableOk (a : LayerArgs) (m0 : MachineData) (h : Bool) (tw : TailStateW) (pads : Array WRow) (m : MachineData) : Prop where
  src : FW m0 m 848 (half a h).1.toNat ∧ FW m0 m 656 (half a h).2
  dst : FW m0 m 584 (half a (!h)).1.toNat ∧ FW m0 m 984 (half a (!h)).2
  room : 4800 * (tw.layout.m * tw.layout.segments) ≤ (half a h).2
  live : tw.layout.live ≤ tw.layout.m
  layout : FW m0 m 800 tw.layout.m ∧ FW m0 m 288 tw.layout.live ∧ FW m0 m 456 tw.layout.segments ∧ FW m0 m 32 (tw.layout.m / 2)
  rows : RowsAt m.dmem (half a h).1 tw.src tw.layout.len
  padWords : FW m0 m 64 a.pads.1.toNat ∧ FW m0 m 160 9600 ∧ FW m0 m 1408 2
  padRows : RowsAt m.dmem a.pads.1 pads 2

/-! ## The four cuts -/

/-- **What each cut has of the call `a` entered at `m0`**: RSP at the frame, RBP at the saved RBP, the saved registers in their slots, the run so far, which holds the blocks `bl` besides the proof's. -/
structure Body [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = lf m0 0
  rbp : reg m .rbp = rspOf m0 - 8#64
  df : m.df = false
  saved : Saved (rbpSlots m0) m0 m.dmem
  run : LRun (a.call rt S m0) lines bl sp pf pv σc m

/-- **The product polynomial is sent** (directive 1239). R14 has `pack_weights`, R15 the transcript's address. The sums of products per pack are in `per_pack`, the product polynomial's 47 coefficients in the frame
from `3800(%rsp)`. The word at `640` is the number `2^63 - 128`, which a test of an allocation's size reads. -/
structure ProductCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (σc : RtState) (m : MachineData) : Prop where
  body : Body rt S a m0 lines P.blocks sp pf pv σc m
  r14 : reg m .r14 = P.packW
  r15 : reg m .r15 = reg m0 .rsi
  words0 : Words0 a m0 P m
  words1 : Words1 a m0 m
  words2 : Words2 a d m0 P m
  limit : FW m0 m 640 (2 ^ 63 - 128)
  perPack : ∀ q < 32, ElemsAt m.dmem (P.perPack + BitVec.ofNat 64 (1128 * q)) 47 fun c ↦
    ((ProverAsm.Model.KeccakGkr.Layer.packProducts (layerView a.witness) d a.claim).getD q #[]).getD c 0
  product : ElemsAt m.dmem (lf m0 3800) 47 fun c ↦ (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim
    (ProverAsm.Model.KeccakGkr.Layer.packProducts (layerView a.witness) d a.claim)).getD c 0
  drive : drive (layerSent a.word (packLog a.steps) d a.claim) a.sponge a.proof = some ((), sp, pf)

/-- **The four skip rounds are done** (directive 3418). `x` is the specification's state: `s`, the four challenges, the packs' states folded at them. R13 has the number of the weights, R14 the last ternary sums,
of which one is left. The claim's value is at `1888`, the sum of the instance weights at `1648` with its high limb at `1000`. -/
structure SkipCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (σc : RtState) (m : MachineData) : Prop where
  body : Body rt S a m0 lines (P.blocks a.claim.point.length) sp pf pv σc m
  r13 : reg m .r13 = 1600#64
  r14 : reg m .r14 = P.sums
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words2 : Words2 a d m0 P.toPtrs1 m
  words3 : Words3 a m0 P x m
  field : FieldOk a m0 P x.s m
  kappa : SplitAt m.dmem (lf m0 1648) (lf m0 1000) (kappaOf x.s)
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  drive : drive (a.at_ d 4) a.sponge a.proof = some (x, sp, pf)

/-- **A round's polynomial is sent and its challenge drawn** (directive 6709, the return of `bind` in round `r`, the first is round `4`).

`x` is the specification's state before the round, and `after x ch` the one now, with the challenge `ch` at `1680` and the next claim's point and value as `bind` left them. The table is still the one of `x`:
`tw` is the code's model of the loop's state on words, `ts` the same over the field, and `TailInv` ties it to the packs' states `x.st`: the table has the rows of `base`, which the challenges in `bound` (at most
one) fold into `x.st`, and the quad is the one for the values of `after x ch`. -/
structure RoundCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d r : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (base : PackState)
    (tw : TailStateW) (ts : TailState) (padsW : Array WRow) (pads : Array ProverAsm.Model.KeccakGkr.Layer.Row) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body rt S a m0 lines (P.blocks a.claim.point.length) sp pf pv σc m
  range : 4 ≤ r ∧ r < a.claim.point.length
  r12 : reg m .r12 = lf m0 1680
  r13 : ∀ q, tw.quad = some q → reg m .r13 = (toF q.q02).c2
  r14 : reg m .r14 = BitVec.ofNat 64 (r + 1)
  r15 : reg m .r15 = a.pb.1
  words0 : Words0 a m0 P.toPtrs1 m
  words1 : Words1 a m0 m
  words3 : Words3 a m0 P.toPtrs2 ⟨x.s, x.rs ++ [ch], packFold x.st ch⟩ m
  words4 : Words4 m0 P m
  round : FW m0 m 384 r ∧ FW m0 m 96 (3 * (r + 1))
  /-- The span that the code enters for a fold is off. -/
  span : FW m0 m 1784 2
  field : FieldOk a m0 P.toPtrs2 x.s m
  roundOk : RoundOk a m0 P x.s m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 m 1000 (toF (kappaOf x.s)).c2.toNat
  challenge : ElemAt m.dmem (lf m0 1680) ch
  value : ElemAt m.dmem (lf m0 1888) ((⟨x.s, x.rs ++ [ch], packFold x.st ch⟩ : LayerState).value a.claim)
  bound : FW m0 m 696 tw.bound.length ∧ ElemsAt m.dmem P.bound tw.bound.length fun i ↦ tw.bound.getD i 0
  table : TableOk a m0 h tw padsW m
  quad : QuadOk m0 tw.quad m
  /-- A pass over quads of rows leaves two rounds at least, so the quad's round has a coordinate. -/
  quadLt : tw.quad.isSome → r + 1 < a.claim.point.length
  before : x.rs.length = r ∧ x.st.rest = a.claim.point.drop r
  rep : TailRep x.s tw ts ∧ RepArr x.s padsW pads
  inv : TailInv (roundData a x.s) pads x.st ts base
  drive : drive (a.at_ d (r + 1)) a.sponge a.proof = some (⟨x.s, x.rs ++ [ch], packFold x.st ch⟩, sp, pf)

/-- **All rounds are done** (directive 8263). R12 has the number of a row's entries. The table's last row is in the standard basis, in a block `row` of its own. -/
structure RowCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (row : BitVec 64) (x : LayerState) (sp : Sponge) (pf : List UInt8)
    (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body rt S a m0 lines (P.blocks a.claim.point.length ++ [(row, 38400)]) sp pf pv σc m
  r12 : reg m .r12 = 1600#64
  words0 : Words0 a m0 P.toPtrs1 m
  words3 : Words3 a m0 P.toPtrs2 x m
  words4 : Words4 m0 P m
  kappa : KarAt m.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 m 1000 (toF (kappaOf x.s)).c2.toNat
  rowPtr : FW m0 m 464 row.toNat
  rowIs : ElemsAt m.dmem row 1600 fun j ↦ x.row.getD j 0
  drive : drive (a.at_ d a.claim.point.length) a.sponge a.proof = some (x, sp, pf)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
