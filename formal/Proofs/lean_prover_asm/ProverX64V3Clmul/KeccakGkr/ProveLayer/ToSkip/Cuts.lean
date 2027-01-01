module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState

/-!
# The places between the product polynomial and the skip rounds' end (x86-64)

The stretch from `ProductCut` (directive 1239) to `SkipCut` (3418), cut at the places where a callee returns or a loop ends. Each state has the words that the code after it reads.

- `PointCut` (1282, the return of `mu_at`): `t` is drawn, `s` is the layer's point, the instance weights at `s` are in the frame;
- `ValueCut` (the call of `calloc` before 1417): the claim's value at `s`, the operands of a product by `s`, the instance weights in their slots;
- `ColumnsCut` (the call of `malloc` before 1602): the columns of `PowerBasis::new(s)` after the elimination, the instance weights' sum;
- `BasisCut` (1661): the 24 tables of `to_poly`;
- `FieldCut` (2036): the `PowerField` at `1552`, with the tables of `to_field`;
- `BinaryCut` (the call of `malloc` before 2253): the packs' own sums at the binary points;
- `PolysCut` (2308): the claim's weights in the power basis;
- `GroupsCut` (2425): the groups' weights in the power basis, from which `skip_sums` starts;
- `RoundHead i` (2975): the ternary sums after `i` skip rounds.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView)
open ProverAsm.Model.KeccakGkr.Callees (toF fieldOf weightPolys groupPolys basisAt)
open ProverAsm.Model.KeccakGkr.Clmul (Column elimStep initColumns)
open ProverX64V3Clmul.KeccakGkr.Prove (drive)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open Row (LayerArgs lf)

@[expose] public section

/-- The offsets of the instance weights' low and high limbs, for the weights that are whole in the frame. -/
def muSlots : List (Nat × Nat) :=
  [(192, 288), (256, 1472), (512, 864), (736, 928), (480, 608), (704, 848), (816, 96), (1040, 656), (1664, 344), (1648, 312), (1840, 1216), (832, 896)]

/-- The low limbs' offsets of the last four; the high limbs of the first two of them are in R13 and R12. -/
def muLast : List Nat := [432, 240, 416, 800]

/-- The two low limbs of `x` at `p`. -/
def LowAt (d : DataMem) (p : BitVec 64) (x : E) : Prop := WordAt d p 8 (toF x).c0.toNat ∧ WordAt d (p + 8#64) 8 (toF x).c1.toNat

/-- Instance weight `i` at `s`. -/
def muOf (s : E) (i : Nat) : E := (keccakInstanceWeights s).getD i 0

/-- The sums of products per pack. -/
def perPackOf (a : LayerArgs) (d : Nat) : Array (Array E) := ProverAsm.Model.KeccakGkr.Layer.packProducts (layerView a.witness) d a.claim

/-- **What every place of the stretch has**: the call's frame and run, the words up to the table, and the specification's state `x` after `r` rounds. -/
structure Common [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d r : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (bl : List Region) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  run : LRun (a.call rt S m0) lines bl sp pf pv σc m
  rbp : reg m .rbp = rspOf m0 - 8#64
  df : m.df = false
  saved : ProverAsm.Contract.Prove.Cut.Saved (Row.rbpSlots m0) m0 m.dmem
  words0 : Words0 a m0 P m
  words1 : Words1 a m0 m
  words2 : Words2 a d m0 P m
  ground : sp.ground = none
  drive : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)

/-- The packs' sums in `per_pack`. -/
def PerPackAt (a : LayerArgs) (d : Nat) (P : Ptrs1) (m : DataMem) : Prop :=
  ∀ q < 32, ElemsAt m (P.perPack + BitVec.ofNat 64 (1128 * q)) 47 fun c ↦ ((perPackOf a d).getD q #[]).getD c 0

/-- **The point is drawn** (1282). -/
structure PointCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (x : LayerState) (sp : Sponge) (pf : List UInt8)
    (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P P.blocks x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r14 : reg m .r14 = P.packW
  sRegs : reg m .r15 = (toF x.s).c0 ∧ reg m .r12 = (toF x.s).c1 ∧ reg m .rbx = (toF x.s).c2
  sLow : LowAt m.dmem (lf m0 32) x.s
  limit : FW m0 m 640 (2 ^ 63 - 128)
  mu : ElemsAt m.dmem (lf m0 11456) 16 (muOf x.s)
  perPack : PerPackAt a d P m.dmem
  product : ElemsAt m.dmem (lf m0 3800) 47 fun c ↦ (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)).getD c 0

/-- The operands of a product by `s`, and `s` itself at its two places. -/
def PointWords (m0 : MachineData) (s : E) (d : DataMem) : Prop :=
  KarAt d (lf m0 32) (lf m0 64) (lf m0 160) s ∧ SplitAt d (lf m0 1416) (lf m0 992) s ∧ ElemAt d (lf m0 3008) s

/-- **The claim's value at `s`** (the call before 1417). -/
structure ValueCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (x : LayerState) (sp : Sponge) (pf : List UInt8)
    (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P P.blocks x sp pf pv σc m where
  rsp : rspOf m = lf m0 0 - 8#64
  args : reg m .rdi = 9216#64 ∧ reg m .rsi = 1#64
  r14 : reg m .r14 = P.packW
  r15 : reg m .r15 = 1#64
  point : PointWords m0 x.s m.dmem
  limit : FW m0 m 640 (2 ^ 63 - 128)
  value : ElemAt m.dmem (lf m0 1888) (x.value a.claim)
  mu : ∀ i < 12, SplitAt m.dmem (lf m0 (muSlots.getD i (0, 0)).1) (lf m0 (muSlots.getD i (0, 0)).2) (muOf x.s i)
  muLow : ∀ i < 4, LowAt m.dmem (lf m0 (muLast.getD i 0)) (muOf x.s (12 + i))
  muHigh : reg m .r13 = (toF (muOf x.s 12)).c2 ∧ reg m .r12 = (toF (muOf x.s 13)).c2 ∧ FW m0 m 464 (toF (muOf x.s 14)).c2.toNat ∧ FW m0 m 1000 (toF (muOf x.s 15)).c2.toNat
  perPack : PerPackAt a d P m.dmem

/-- The first `n` columns of the elimination from `p`: each has its element's limbs and then the powers that it combines. -/
def ColumnsAt (d : DataMem) (p : BitVec 64) (n : Nat) (cols : Nat → Column) : Prop :=
  ∀ b < n, ∀ k < 3, WordAt d (p + BitVec.ofNat 64 (48 * b + 8 * k)) 8 ((cols b).1 k).toNat ∧ WordAt d (p + BitVec.ofNat 64 (48 * b + 24 + 8 * k)) 8 ((cols b).2 k).toNat

/-- The words that the stretch has from the elimination on: `pack_weights` is put away, the value, the instance weights' sum. -/
structure WordsV (a : LayerArgs) (m0 : MachineData) (P : Ptrs1) (d : Nat) (x : LayerState) (m : DataMem) : Prop where
  packW : WordAt m (lf m0 8) 8 P.packW.toNat
  limit : WordAt m (lf m0 640) 8 (2 ^ 63 - 128)
  point : PointWords m0 x.s m
  value : ElemAt m (lf m0 1888) (x.value a.claim)
  kappa : SplitAt m (lf m0 1648) (lf m0 1000) (kappaOf x.s)
  perPack : PerPackAt a d P m

/-- **The elimination is done** (the call before 1602): `cols` are the columns of `PowerBasis::new(s)`. -/
structure ColumnsCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q : BitVec 64) (cols : Nat → Column) (x : LayerState)
    (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (P.blocks ++ [(q, 9216)]) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0 - 8#64
  rdi : reg m .rdi = 147456#64
  rbx : reg m .rbx = q
  wordsV : WordsV a m0 P d x m.dmem
  columns : ColumnsAt m.dmem q 192 cols
  elim : (List.range 192).foldl elimStep (some (initColumns (toF x.s))) = some cols

/-- The basis' tables at `p`. -/
def TablesAt (d : DataMem) (p : BitVec 64) (s : E) : Prop :=
  Layer.RoundAdd.WordsAt d p (3 * 256 * 24) fun n ↦ (basisAt s (n / 768) (n % 768 / 3) (n % 3)).toNat

/-- **The tables of `to_poly`** (1661), at `q`; the columns' block is freed. -/
structure BasisCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (P.blocks ++ [(q, 147456)]) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  wordsV : WordsV a m0 P d x m.dmem
  basisPtr : FW m0 m 96 q.toNat
  tables : TablesAt m.dmem q x.s
  basis : (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.new (toF x.s)).isSome

/-- The blocks from the `PowerField` on. -/
def fieldBlocks (P : Ptrs1) (q e : BitVec 64) : List Region := P.blocks ++ [(q, 147456), (e, 147456)]

/-- **The `PowerField` at `1552`**: the tables of `to_poly` at `q` and of `to_field` at `e`. -/
structure PowerFieldAt (m0 : MachineData) (q e : BitVec 64) (s : E) (d : DataMem) : Prop where
  field : Layer.RoundAdd.FieldAt d (lf m0 1552) q (fieldOf (basisAt s) s) (basisAt s)
  cap : WordAt d (lf m0 1552) 8 24
  toField : WordAt d (lf m0 1576) 8 24 ∧ WordAt d (lf m0 1584) 8 e.toNat ∧ WordAt d (lf m0 1592) 8 24 ∧ EvalAt d e s 24
  basis : (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.new (toF s)).isSome

/-- **The field is made** (2036). -/
structure FieldCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q e : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (fieldBlocks P q e) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r13 : reg m .r13 = 1600#64
  r15 : reg m .r15 = a.pb.1
  wordsV : WordsV a m0 P d x m.dmem
  field : PowerFieldAt m0 q e x.s m.dmem

/-- The packs' own sums at the binary points, from `4928(%rsp)`. -/
def BinaryAt (a : LayerArgs) (d : Nat) (m0 : MachineData) (s : E) (m : DataMem) : Prop :=
  ElemsAt m (lf m0 4928) 16 fun q ↦ (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) s).getD q 0

/-- **The binary points' sums** (the call before 2253). R15 is at coordinate `4` of the claim's point. -/
structure BinaryCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q e : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (fieldBlocks P q e) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0 - 8#64
  rdi : reg m .rdi = 38400#64
  r13 : reg m .r13 = 1600#64
  r15 : reg m .r15 = a.pb.1 + 96#64
  wordsV : WordsV a m0 P d x m.dmem
  field : PowerFieldAt m0 q e x.s m.dmem
  binary : BinaryAt a d m0 x.s m.dmem

/-- The claim's weights in the power basis, at `p`. -/
def PolysAt (a : LayerArgs) (p : BitVec 64) (s : E) (d : DataMem) : Prop :=
  ∀ j < 1600, Skip.WordsAt d (p + BitVec.ofNat 64 (24 * j)) 3 ((weightPolys (basisAt s) a.claim).getD j fun _ ↦ 0)

/-- The blocks from the weights in the power basis on. -/
def polyBlocks (P : Ptrs1) (q e p : BitVec 64) : List Region := fieldBlocks P q e ++ [(p, 38400)]

/-- **The weights in the power basis** (2308), at `p`. -/
structure PolysCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q e p : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (polyBlocks P q e p) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r13 : reg m .r13 = 1600#64
  r15 : reg m .r15 = a.pb.1 + 96#64
  wordsV : WordsV a m0 P d x m.dmem
  field : PowerFieldAt m0 q e x.s m.dmem
  binary : BinaryAt a d m0 x.s m.dmem
  polysPtr : FW m0 m 344 p.toNat
  polys : PolysAt a p x.s m.dmem

/-- The number of the claim's groups of packs. -/
def nGroups (a : LayerArgs) : Nat := 2 ^ (a.claim.point.length - 4)

/-- **The groups' weights in the power basis** (2425), at `g`: the state from which `skip_sums` starts. -/
structure GroupsCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs1) (q e p g : BitVec 64) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends Common rt S a d 0 m0 lines P (polyBlocks P q e p ++ [(g, 24 * nGroups a)]) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r13 : reg m .r13 = 1600#64
  r14 : reg m .r14 = lf m0 49856
  wordsV : WordsV a m0 P d x m.dmem
  field : PowerFieldAt m0 q e x.s m.dmem
  binary : BinaryAt a d m0 x.s m.dmem
  polysPtr : FW m0 m 344 p.toNat
  polys : PolysAt a p x.s m.dmem
  sAt : ElemAt m.dmem (lf m0 1984) x.s
  groupsVec : FW m0 m 2432 (nGroups a) ∧ FW m0 m 2440 g.toNat ∧ FW m0 m 2448 (nGroups a)
  groups : ∀ j < nGroups a, Skip.WordsAt m.dmem (g + BitVec.ofNat 64 (24 * j)) 3 (groupPolys (basisAt x.s) a.claim j)

/-- **The head of skip round `i`** (2975), `i ≤ 3`: the ternary sums `sums` at RBX, `3 ^ (4 - i)` of them, whose coefficients are those of the specification's round; the next claim's point has `i` coordinates. -/
structure RoundHead [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends Common rt S a d i m0 lines P.toPtrs1
      (polyBlocks P.toPtrs1 P.basis P.toField P.polys ++ [(P.sums, 24 * 3 ^ (4 - i)), (P.point, 24 * a.claim.point.length)]) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  range : i < 4
  r15 : reg m .r15 = BitVec.ofNat 64 i
  rdi : reg m .rdi = lf m0 5312
  rbx : reg m .rbx = P.sums
  wordsV : WordsV a m0 P.toPtrs1 d x m.dmem
  field : PowerFieldAt m0 P.basis P.toField x.s m.dmem
  polysPtr : FW m0 m 344 P.polys.toNat
  polys : PolysAt a P.polys x.s m.dmem
  nSums : FW m0 m 312 (3 ^ (4 - i))
  sumsAt : ElemsAt m.dmem P.sums (3 ^ (4 - i)) fun j ↦ sums.getD j 0
  sumsOf : ProverAsm.Model.KeccakGkr.Layer.SkipInv (kappaOf x.s) a.claim.weights.toArray a.claim.point (4 - i) sums x.st
  pointVec : FW m0 m 1432 a.claim.point.length ∧ FW m0 m 1440 P.point.toNat ∧ FW m0 m 1448 i
  point : ElemsAt m.dmem P.point i fun j ↦ x.rs.getD j 0

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip
