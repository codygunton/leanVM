module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2RowsMore
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# C4.08:body: 

`ProverFV.Draft.C4.SelectedRowsBody`. `rows`' body: the stop `entry` is the first arrival at `additive_ntt::rows` (`RowsPre` and the packet).

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: `c408S = S0 + 3560` for the library's `S0 = libStackW2` (`le`); `Sw = S0 + 2192` (`le#2`)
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
- `w : List K`: the committed witness, a ghost: for tag 2 (RDX's word) the message; else freed before the call, no value (`L0.lean`)
- `msg : List K`: the message: RCX and R8; empty unless the tag is 2 (`pre.L0RowsMsg`)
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
  { id := "C4.08:body", thm := "ProverFV.Draft.C4.SelectedRowsBody", draft := true, work := ["C4.08"]
    stops := [{ id := s_r, sym := some c_r }]
    premises := rowsCallsPremises s_r ++ [
      placedPremise "Placed" (ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code),
      .notChecked "pre.ProverDataAt.CodewordAt" "free: w, the committed witness: tag 1, its stack was freed before the call; the codeword's rows are those of w's encoding, and no check evaluates the encoder",
      .notChecked "pre.ProverDataAt.CutTreeAt" "free: w, the committed witness: the tree's digests are those of w's committed word, and no check evaluates the encoder and the Merkle tree",
      atStop s_r "pre.reg" (fun _ ↦ true) fun _ ↦ "packet is chosen as rdx",
      atStop s_r "pre.reg#2" (fun s ↦ decide (s.reg .rsi = s.reg .rdx + 72#64)) fun s ↦ s!"rsi {s.reg .rsi}, rdx {s.reg .rdx}",
      dfK s_r "pre.RowsPre.df",
      rspK s_r "pre.RowsPre.eq_hMod" 8,
      .notChecked "pre.RowsPre.exists" "free: w, the committed witness: the clause is NttAt (checked in pre.ProverDataAt.NttAt) and the CodewordAt of w's lanes, which no check evaluates",
] ++ c408StackPremises s_r ++ bodyPremises s_r c408S ++ rowsMoreKeys s_r c408S ++ [codeAt c_r s_r] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
