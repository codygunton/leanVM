module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2RowsMore
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C4.08:l0: 

`Deployment.C4.Target.SelectedRowsAtL0`. the same cut, with the producer and the body as hypotheses.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: `c408S = S0 + 3560` for the library's `S0 = libStackW2`, as `SelectedRowsAtL0`'s `le` asks
- `S0 : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sw : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sl : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `T : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `pool : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `wp : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `cell : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `sc : Scratches`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kr : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `logN : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ρ : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `b : DataBufs`: the packet's buffers, the pointers at the frame's 1584, 1608 and 1632 (`l0Bufs`)
- `w : List K`: the committed witness, a ghost: for tag 2 the message; else freed before the call, no value (`L0.lean`)
- `msg : List K`: the `rows` call's message: the stack `Vec` at the frame's 664 (pointer) and 560 (length)
- `qs : List ℕ`: the group's positions as recorded, the `Vec<usize>` at the frame's 336 (`l0Ps`): a union of whole groups, so `l0Positions logN ρ w qs = qs`
- `stackPtr : BitVec 64`: the frame word at 664, the stack's pointer (printed by the `+ RegionsRo` line)
- `groupPtr : BitVec 64`: the frame word at 344, the group's pointer
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (_root_.step1 exe) (fun entry => entry.pc = label! rowsLabel ∧ reg entry.data rdi = frameAt m 256 ∧ Eventually (_root_.step1 exe) (fun st => AtStop st ∨ st.pc = addrOf (k + 3293) ∧ rspOf st.data = rspOf m ∧ RowsPost rt  …

`RtPre rt (S + 8) σ m` at `S = c408S`. `UsizeAt`/`UsizeAt#2`: the frame words at 664 and 560 are the pointer and the length of the stack, the message; the check is that they are mapped. `L0RowsMsg`: the message is empty unless the tag is 2; `forall#2`: for tag 2 the message's
scalars are mapped and its block live.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC408L0 : Row :=
  let c_h := symOf (ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code)
  let s_h := s!"{c_h}@3283"
  { id := "C4.08:l0", thm := "Deployment.C4.Target.SelectedRowsAtL0", work := ["C4.08"]
    stops := [{ id := s_h, sym := some c_h, directive := some 3283 }]
    premises := rowsCallsPremises s_h ++ [
      .notChecked "RowsPreAtL0" "a contract over all states",
      .notChecked "SelectedRowsBody" "a contract over all states",
      placedPremise "Placed" (ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code),
      dfK s_h "L0RowsHandoff.df",
      rspK s_h "L0RowsHandoff.eq_hMod" 0,
      noWrapK s_h "L0RowsHandoff.NoWrap" (fun s ↦ s.reg .rsp) 7768,
      mappedOffK s_h "L0RowsHandoff.UsizeAt" 664 8,
      mappedOffK s_h "L0RowsHandoff.UsizeAt#2" 560 8,
      mappedOffK s_h "L0RowsHandoff.Mapped" 256 24,
      atHost s_h "L0RowsHandoff.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (c408S + 8) runLayersTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
] ++ c408StackPremises s_h ++ l0Premises s_h "L0RowsHandoff." (c408S + 8) ++ l0GroupPremises s_h "L0RowsHandoff." ++ l0MorePremises s_h "L0RowsHandoff." c408S ++ [codeAt c_h s_h] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
