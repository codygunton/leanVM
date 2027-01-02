module

public import ProverAsm.Whir.Rec.OpenFirst.RowsPre
public import ProverAsm.Model.Merkle.Open.Cut
import ProverAsm.Heavy

/-!
# The openings of level 0: the states at the cuts

In level `0` the code from directive 3244 to block `_712` (4367) has `CutTree::open` and the two loops over the rows inline. It is proved in stretches:

| Cut | Directive | State |
|---|---|---|
| the queries are drawn | 3244 | `AtQueried` at level `0` |
| the rows of the opened groups are read | 3293 | `RowsRead` |
| the opened rows are written as scalars | 3525 | `RowsWritten` |
| block `_712` | 4367 | `AtOpened` at level `0` |

`Since`: what each cut in the middle keeps of the state `mQ` at directive 3244. The held blocks `own` of that state are all still there, with their bytes, and the call has the new blocks `P`; the frame differs
only in the words `wroteO`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Commit.X64.Rows (rowsOut)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of the frame that the opening writes: its locals, the rows and the spans below 800, the hasher's state and the tokens at 960, the moved `ProverData` at 1504, a word of the out-of-domain
value, and the scratch place at 3136. None of them is a word that a later cut asks of an earlier one, but 560, which the end of the opening sets. The words 448 and 664, the stack's `Vec` of `RecOpened.msg`, are
read at the end and are not among them. -/
def wroteO : List (Nat × Nat) :=
  [(0, 8), (16, 24), (40, 56), (80, 88), (96, 104), (120, 160), (168, 184), (192, 208), (216, 232), (248, 280), (288, 312), (336, 368), (400, 408), (432, 448), (520, 536), (560, 568),
    (792, 800), (872, 880), (960, 1368), (1504, 1672), (2552, 2568), (3136, 3360)]

/-- **What a cut in the middle keeps** of the state `mQ` at directive 3244. -/
structure Since [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own P : List (BitVec 64 × Nat)) (f : Nat)
    (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (P ++ own) m
  frame : FrSame m0 recFrame (recFrame + 8 + 8) wroteO mQ.dmem m.dmem
  same : OwnSame ((a.ps, proverStateBytes) :: own) mQ.dmem m.dmem

/-- The words of the opened groups' rows, the row of the smallest leaf first. -/
def groupWords (a : RecArgs) (qs : List Nat) : List K :=
  rowsOut (dom a) a.ρ (rowWordsOf a.nLanes) (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) (leaves a qs)

/-- **The words that the rest of the opening reads and that the cuts share**: the spans, a word of the out-of-domain value, the queries' address and number, the words of a row, and of the moved `ProverData` the
tree's nodes, its cut and its leaves. -/
structure Words (a : RecArgs) (m0 : MachineData) (qp : BitVec 64) (qs : List Nat) (v2 : Nat) (m : MachineData) : Prop where
  span : FrWord m0 400 2 m ∧ FrWord m0 432 0 m
  value2 : FrWord m0 2560 v2 m
  queries : FrWord m0 40 qp.toNat m
  nodes : FrWord m0 1640 (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length m
  cut : FrWord m0 1648 (cutOf (dom a)) m
  leaves : FrWord m0 1656 (2 ^ dom a) m

/-- **Directive 3293: `rows` returned.** The positions' `Vec` is at 336, its buffer `gp`, the rows' at 256, its buffer `rp`. RBP is the number of the queries, R14 the words of a row, R15 and R12 the positions'
address and number. -/
structure RowsRead [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qp : BitVec 64) (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp : BitVec 64) (gc rc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp tb cell sc a m0 mQ own [(rp, 8 * rc), (gp, 8 * gc)] recFrame σ' lines m
  words : Words a m0 qp qs v2 m
  word48 : FrWord m0 48 (cutOf (dom a)) m
  positions : VecUsizesAt m.dmem (fr m0 336) gp (leaves a qs) ∧ UsizeAt m.dmem (fr m0 336) gc
  rows : VecKAt m.dmem (fr m0 256) rp (groupWords a qs) ∧ UsizeAt m.dmem (fr m0 256) rc
  rbp : (reg m .rbp).toNat = qs.length
  r14 : (reg m .r14).toNat = rowWordsOf a.nLanes
  r15 : reg m .r15 = gp
  r12 : (reg m .r12).toNat = (leaves a qs).length

/-- The opened rows as scalars, in the order of the queries: of each leaf the lanes of the stack, the last one first, then zeros up to 64. -/
def zeroRows (a : RecArgs) (qs : List Nat) : List E := qs.flatMap fun q ↦ ProverAsm.Model.Whir.Recursive.rowLanes0 a.nLanes 64 (stackWordFast a.μ a.ρ a.stack.toArray q)

/-- **Directive 3525, block `_548`: the opened rows are written** in the `Vec` at 136, its buffer `vp`, of capacity `64` for each query. RBP is the number of the queries, R12 the tree's cut, R14 the `Vec`'s
length. Words 224 and 560 are the group rows' address and number of words, word 16 the words of a row, word 80 the number of the queries. -/
structure RowsWritten [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qp : BitVec 64) (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp vp : BitVec 64) (gc rc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp tb cell sc a m0 mQ own [(vp, 24 * (64 * qs.length)), (rp, 8 * rc), (gp, 8 * gc)] recFrame σ' lines m
  words : Words a m0 qp qs v2 m
  positions : VecUsizesAt m.dmem (fr m0 336) gp (leaves a qs) ∧ UsizeAt m.dmem (fr m0 336) gc
  rows : VecKAt m.dmem (fr m0 256) rp (groupWords a qs) ∧ UsizeAt m.dmem (fr m0 256) rc
  scalars : VecEAt m.dmem (fr m0 136) vp (zeroRows a qs) ∧ UsizeAt m.dmem (fr m0 136) (64 * qs.length)
  rowsPtr : FrWord m0 224 rp.toNat m
  rowsLen : FrWord m0 560 (groupWords a qs).length m
  row : FrWord m0 16 (rowWordsOf a.nLanes) m
  count : FrWord m0 80 qs.length m
  rbp : (reg m .rbp).toNat = qs.length
  r12 : (reg m .r12).toNat = cutOf (dom a)
  r14 : (reg m .r14).toNat = 64 * qs.length

end

end ProverAsm.Whir.Rec.OpenFirst
