module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Bus.LeafLayout
public import ProverAsm.Contract.Sort.Specs
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The bus's small callees, their only end but the return a refused allocation

`push_terms`, `accumulate_form`, `layout` and the blocks' `driftsort_main`, each from its contract's entry state
(`PushTermsPre`, `AccumulatePre`, `LeafLayoutPre`, `SortPre` with `OffsetsAt`) to its return, the hole left alone, or to
`AllocAbort`. Two of them need more of their entry:

- `PushTermsFit`: a `Vec` of more than `2 ^ 51` terms could ask `grow_one` for a capacity that no layout has;
- `AccumulateFit`: also each column of the coordinate is one of the form's, and it has no `Index`, no `Public` (both panic)
  and no `Sum` in a `Sum` (which the model does not have).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LeafLayout ProverAsm.Contract.Sort
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverAsm.Model.Sort (stableSort)

/-- The terms after `c`'s are at most `2 ^ 51`. -/
def PushTermsFit (c : ProverAsm.Model.Bus.Leaves.Coord) (ts : Array ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  ts.size + (c.pieces 0).length ≤ 2 ^ 51

/-- **`push_terms`**: it returns as `PushTermsPost` says, the hole left alone, or ends at a refused allocation. -/
def PushTermsAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w pub ts k tp cap inputs, SpecOrAbort (Kraken.label! pushTermsLabel)
    (fun m ↦ PushTermsPre rt S σ c w pub ts k tp cap inputs m ∧ PushTermsFit c ts)
    fun m m' ↦ PushTermsPost rt S σ c w pub ts k tp cap m m' ∧ HoleKept m m'

/-- A coordinate that is no `Sum`, of a table whose `n` columns start at `base`. -/
def AtomFit (base n : Nat) : ProverAsm.Model.Bus.Balance.Coord → Prop
  | .const _ => True
  | .col i | .scaled i _ => base ≤ i ∧ i < base + n
  | .prod i j _ => base ≤ i ∧ base ≤ j
  | _ => False

/-- A coordinate of such a table, or a `Sum` of them. -/
def CoordFit (base n : Nat) : ProverAsm.Model.Bus.Balance.Coord → Prop
  | .sum cs => ∀ c ∈ cs, AtomFit base n c
  | c => AtomFit base n c

/-- The atoms of a coordinate. -/
def atoms : ProverAsm.Model.Bus.Balance.Coord → Nat
  | .sum cs => cs.length
  | _ => 1

/-- What `accumulate_form` asks of its coordinate at `a` and of its form. -/
def AccumulateFit (a : BitVec 64) (base : Nat) (c : ProverAsm.Model.Bus.Balance.Coord)
    (f : ProverAsm.Model.Bus.Balance.BusForm) : Prop :=
  NoWrap a 32 ∧ CoordFit base f.coeffs.size c ∧ f.prods.length + atoms c ≤ 2 ^ 51

/-- **`accumulate_form`**: it returns as `AccumulatePost` says, the hole left alone, or ends at a refused allocation. -/
def AccumulateAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ c w base f pp cap inputs, SpecOrAbort (Kraken.label! accumulateFormLabel)
    (fun m ↦ AccumulatePre rt S σ c w base f pp cap inputs m ∧ AccumulateFit (reg m .rdi) base c f)
    fun m m' ↦ AccumulatePost rt S σ c w base f pp cap m m' ∧ HoleKept m m'

/-- **`layout`**: it returns as `LeafLayoutPost` says, or ends at a refused allocation. -/
def LeafLayoutAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bs, SpecOrAbort (Kraken.label! leafLayoutLabel) (LeafLayoutPre rt S σ bs) (LeafLayoutPost rt S σ bs)

/-- **The blocks' `driftsort_main`**: it returns as `SortPost` says, the hole left alone, or ends at a refused
allocation. -/
def DriftsortBlocksAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps key, SpecOrAbort (Kraken.label! driftsortBlocksLabel)
    (fun m ↦ SortPre rt S σ UsizeAt 8 21 ps m ∧ OffsetsAt σ S m (reg m .rdi) ps key)
    fun m m' ↦ SortPost rt S σ UsizeAt 8 (· = stableSort key ps) ps m m' ∧ HoleKept m m'

end ProverAsm.Bus.X64.LeafFns

end
