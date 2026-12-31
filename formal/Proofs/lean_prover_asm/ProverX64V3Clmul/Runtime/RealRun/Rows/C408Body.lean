module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# C4.08:body: 

`ProverFV.Draft.C4.SelectedRowsBody`. `rows`' body: the stop `entry` is the first arrival at `additive_ntt::rows` (`RowsPre` and the packet).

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
- `kr : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `logN : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `ρ : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `b : DataBufs`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `packet : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `positions : List ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):


`pre.reg`: `packet` is chosen as RDX, so the premise `rdx = packet` holds by the choice; the check is that RSI is RDX + 72.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC408Body : Row :=
  let c_r := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code)
  let s_r := c_r
  { id := "C4.08:body", thm := "ProverFV.Draft.C4.SelectedRowsBody", work := ["C4.08"]
    stops := [{ id := s_r, sym := some c_r }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code),
      .notChecked "RuntimeContracts.Contracts.RuntimeFits" "open: RuntimeFits rt S0",
      .notChecked "RuntimeContracts.Contracts.eq_cell" "open: cell = sc.tbs 0 + addrOf workerIdDtpoffLabel",
      .notChecked "RuntimeContracts.Contracts.MemcpySpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.MemmoveSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.MemsetSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.BcmpSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.MallocSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.CallocSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.ReallocSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.PosixMemalignSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.FreeSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.FutexWakeSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.TlsGetAddrSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.PltJmp" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.Log10Spec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.CxaThreadAtexitSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.TopologyInitSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.PoolInitSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.DrainSpec" "a contract over all states",
      .notChecked "RuntimeContracts.Contracts.OnceCallSpec" "a contract over all states",
      .notChecked "RuntimeContracts.forall" "a contract over all states",
      .notChecked "RuntimeContracts.forall#2" "a contract over all states",
      .notChecked "le" "S is the row's choice: arithmetic on chosen values",
      .notChecked "RunLayersSpec" "a contract over all states",
      .notChecked "le#2" "S is the row's choice: arithmetic on chosen values",
      .notChecked "pre.ProverDataAt.CodewordAt" "open: CodewordAt m.dmem packet (logN - 6 + ρ) ρ (rowWordsOf (msg.length / 2 ",
      .notChecked "pre.ProverDataAt.NttAt" "open: NttAt m.dmem (off packet 72) b.ev b.tb (logN - 6 + ρ)",
      .notChecked "pre.ProverDataAt.CutTreeAt" "open: CutTreeAt m.dmem (off packet 120) b.nodes (logN - 6 + ρ) (cutOf (logN ",
      .notChecked "pre.ProverDataAt.UsizeAt" "open: UsizeAt m.dmem (off packet 160) (rowWordsOf (msg.length / 2 ^ (logN - ",
      .notChecked "pre.L0RowsBacking.UsizeAt" "open: UsizeAt m.dmem (off packet 32) (planDeepStart T (logN - 6 + ρ) (rowWor",
      .notChecked "pre.L0RowsBacking.UsizeAt#2" "open: UsizeAt m.dmem (off packet 40) (planFit (2 ^ 17) (rowWordsOf (msg.leng",
      .notChecked "pre.L0RowsBacking.Or" "open: UsizeAt m.dmem packet 0 ∨ UsizeAt m.dmem packet 1 ∧ UsizeAt m.dmem (of",
      .notChecked "pre.lt" "open: 0 < msg.length / 2 ^ (logN - 6)",
      .notChecked "pre.le" "open: msg.length / 2 ^ (logN - 6) ≤ rowWordsOf (msg.length / 2 ^ (logN - 6))",
      .notChecked "pre.length" "open: msg.length = msg.length / 2 ^ (logN - 6) * 2 ^ (logN - 6)",
      atStop s_r "pre.reg" (fun _ ↦ true) fun _ ↦ "packet is chosen as rdx",
      atStop s_r "pre.reg#2" (fun s ↦ decide (s.reg .rsi = s.reg .rdx + 72#64)) fun s ↦ s!"rsi {s.reg .rsi}, rdx {s.reg .rdx}",
      dfK s_r "pre.RowsPre.df",
      rspK s_r "pre.RowsPre.eq_hMod" 8,
      rtPreK s_r "pre.RowsPre.RtPre",
      .notChecked "pre.RowsPre.PoolReady" "needs poolReadyB (lane B is writing it)",
      .notChecked "pre.RowsPre.exists" "open: ∃ ev tb, NttAt m.dmem (reg m rsi) ev tb (logN - 6 + ρ) ∧ CodewordAt m.",
codeAt c_r s_r] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
