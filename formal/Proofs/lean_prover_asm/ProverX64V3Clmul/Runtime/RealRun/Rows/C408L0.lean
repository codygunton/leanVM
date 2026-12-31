module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# C408L0

`ProverFV.Draft.C4.SelectedRowsAtL0`. the same cut, with the producer and the body as hypotheses.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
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
- `b : DataBufs`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `qs : List ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `stackPtr : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `groupPtr : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun entry => entry.pc = label! rowsLabel ∧ reg entry.data rdi = frameAt m 256 ∧ Eventually (step1 exe) (fun st => AtStop st ∨ st.pc = addrOf (k + 3293) ∧ rspOf st.data = rspOf m ∧ RowsPost rt  …

`RtPre rt (S + 8) σ m`: the row takes `S + 8 = libStackW2`. `UsizeAt`/`UsizeAt#2`: the frame words at 664 and 560 are the pointer and the length of the stack; the check is that they are mapped, and `KsAt` that the scalars at the pointer are mapped.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC408L0 : Row :=
  let c_h := symOf (ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code)
  let s_h := s!"{c_h}@3283"
  { id := "C408L0", thm := "ProverFV.Draft.C4.SelectedRowsAtL0", work := ["C4.08"]
    stops := [{ id := s_h, sym := some c_h, directive := some 3283 }]
    premises := [
      .notChecked "RowsPreAtL0" "a contract over all states",
      .notChecked "SelectedRowsBody" "a contract over all states",
      placedPremise "Placed" (ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code),
      .notChecked "RuntimeContracts.Contracts" "a contract over all states",
      .notChecked "RuntimeContracts.forall" "a contract over all states",
      .notChecked "RuntimeContracts.forall#2" "a contract over all states",
      .notChecked "le" "S is the row's choice: arithmetic on chosen values",
      .notChecked "RunLayersSpec" "a contract over all states",
      .notChecked "le#2" "S is the row's choice: arithmetic on chosen values",
      dfK s_h "L0RowsHandoff.df",
      rspK s_h "L0RowsHandoff.eq_hMod" 0,
      rtPreK s_h "L0RowsHandoff.RtPre" 8,
      noWrapK s_h "L0RowsHandoff.NoWrap" (fun s ↦ s.reg .rsp) 7768,
      .notChecked "L0RowsHandoff.PoolReady" "needs poolReadyB (lane B is writing it)",
      .notChecked "L0RowsHandoff.le" "logN is read from the packet (ProverDataAt): needs proverDataAtB, not written yet",
      .notChecked "L0RowsHandoff.le#2" "no check yet: 1 ≤ ρ",
      .notChecked "L0RowsHandoff.le#3" "no check yet: ρ ≤ 4",
      .notChecked "L0RowsHandoff.le#4" "no check yet: logN - 6 + ρ ≤ 63",
      .notChecked "L0RowsHandoff.lt" "no check yet: 0 < msg.length / 2 ^ (logN - 6)",
      .notChecked "L0RowsHandoff.le#5" "no check yet: msg.length / 2 ^ (logN - 6) ≤ rowWordsOf (msg.length / 2 ^ (logN - 6))",
      .notChecked "L0RowsHandoff.length" "no check yet: msg.length = msg.length / 2 ^ (logN - 6) * 2 ^ (logN - 6)",
      .notChecked "L0RowsHandoff.Ne" "no check yet: qs ≠ []",
      .notChecked "L0RowsHandoff.forall" "no check yet: ∀ q ∈ qs, q < 2 ^ (logN - 6 + ρ)",
      .notChecked "L0RowsHandoff.ProverDataAt" "no check yet: ProverDataAt m.dmem (frameAt m 1504) b logN ρ msg",
      .notChecked "L0RowsHandoff.L0RowsBacking" "no check yet: L0RowsBacking m.dmem (frameAt m 1504) T (logN - 6 + ρ) ρ (rowWordsOf (",
      mappedOffK s_h "L0RowsHandoff.UsizeAt" 664 8,
      mappedOffK s_h "L0RowsHandoff.UsizeAt#2" 560 8,
      ksFrameK s_h "L0RowsHandoff.KsAt" 664 560,
      .notChecked "L0RowsHandoff.VecUsizesAt" "no check yet: VecUsizesAt m.dmem (frameAt m 336) groupPtr (l0Positions logN ρ msg qs",
      .notChecked "L0RowsHandoff.exists" "no check yet: ∃ n, 8 * msg.length ≤ n ∧ (stackPtr, n) ∈ σ.live",
      .notChecked "L0RowsHandoff.exists#2" "no check yet: ∃ cap, UsizeAt m.dmem (frameAt m 336) cap ∧ (groupPtr, 8 * cap) ∈ σ.li",
      .notChecked "L0RowsHandoff.forall#2" "no check yet: ∀ blk ∈ dataBlocks b m.dmem (frameAt m 1504), blk ∈ σ.live",
      mappedOffK s_h "L0RowsHandoff.Mapped" 256 24,
      .notChecked "L0RowsHandoff.TablesAt" "no check yet: TablesAt m (S + 8) runLayersTables",
      .notChecked "L0RowsHandoff.VtablesAt" "no check yet: VtablesAt m.dmem rowsVtables",
      .notChecked "L0RowsHandoff.RodataSafe" "needs rodataSafeB (lane B is writing it)",
      .notChecked "L0RowsHandoff.Regions" "no check yet: Regions σ m (S + 8) ([(frameAt m 256, 24), (frameAt m 1504, codewordBy",
      .notChecked "L0RowsHandoff.ScratchPre" "needs scratchPreB (lane B is writing it)",
      .notChecked "L0RowsHandoff.PanicFree" "no check yet: PanicFree (S + 8) ([(frameAt m 256, 24), (frameAt m 1504, codewordByte",
      .notChecked "L0RowsHandoff.SharedApart" "needs sharedApartB (lane B is writing it)",
codeAt c_h s_h] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
