module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Contract

/-!
# C9.07 draft on a record: `PolyEval::new` at its entry

`ProverFv.Draft.C9.PolyEvalSetup` (draft `C9Kernels.lean`, text only). `PolyEval::new`, with `powers` and the allocation contracts, meets its pre/post. The row checks `PolyEvalPre` at the first arrival at the entry:
`out` at RDI, `&s` at RSI, `n_bytes` at RDX.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: chosen, with `S` and the stack below.
- `S : ℕ`: the C library's stack, for which the text takes the four contracts: `libStack` = 2048 bytes. So `RtPre` and the GOT slots are checked for `S + frameBytes + powersFrame` bytes, and the regions for
  `S + frameBytes`, as `PolyEvalPre` has them.
- `k`, `kp : ℕ`: where `PolyEval::new` and `powers` are placed on the record's host (`placeOf`).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `s : F192`: a ghost: the three words at RSI.

What the theorem claims besides (not premises; no run decides it): the call returns with `PolyEvalPost`, or at an allocation failure.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.PolyEval ProverX64V3Clmul.Field.Powers

@[expose] public section

def rowD9_07 : Row where
  id := "C9.07d"
  thm := "ProverFv.Draft.C9.PolyEvalSetup"
  work := ["C9.07d"]
  stops := [entryStop ProverX64V3Clmul.KeccakGkr.PolyEvalNew.code]
  premises := [
    placedP "Placed" ProverX64V3Clmul.KeccakGkr.PolyEvalNew.code,
    placedP "Placed#2" ProverX64V3Clmul.Field.FieldPowers.code,
    contract "MallocSpec", contract "MemsetSpec", contract "MemmoveSpec", contract "FreeSpec",
    C9C11.rtPreN "entry" "pre.PolyEvalPre.rt" (libStack + frameBytes + powersFrame),
    C9C11.keyed (dfAt "entry" "") "pre.PolyEvalPre.df",
    C9C11.keyed (rspModAt "entry" "" 16 8) "pre.PolyEvalPre.rsp16",
    onStop "entry" "pre.PolyEvalPre.n" ["rdx"] fun s ↦ decide (regNat s "rdx" < 2 ^ 50),
    { name := "pre.PolyEvalPre.got", stops := ["entry"]
      check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf (gotAtB s (libStack + frameBytes + powersFrame) [] gotSyms) s!"rsp = {regNat s "rsp"}", s!"S = {libStack}") },
    C9C11.areaAt "entry" "pre.PolyEvalPre.out" (libStack + frameBytes) "rdi" 24,
    gotApartAt "entry" "" "rdi" 24 |> fun p ↦ C9C11.keyed p "pre.PolyEvalPre.outGot",
    C9C11.areaAt "entry" "pre.PolyEvalPre.xp" (libStack + frameBytes) "rsi" 24,
    onStop "entry" "pre.PolyEvalPre.x" ["rsi"] fun s ↦ mappedAtB s (reg64 s "rsi") 24,
    C9C11.labelAreaAt "entry" "pre.PolyEvalPre.one" (libStack + frameBytes) oneLabel 4,
    C9C11.labelBytesAt "entry" "pre.PolyEvalPre.oneBytes" oneLabel [1, 0, 0, 0],
    C9C11.labelAreaAt "entry" "pre.PolyEvalPre.spill" (libStack + frameBytes) spillLabel 16,
    C9C11.labelBytesAt "entry" "pre.PolyEvalPre.spillBytes" spillLabel spillBytes,
    C9C11.labelModAt "entry" "pre.PolyEvalPre.spill16" spillLabel 16,
    C9C11.keyed (apartAt "entry" "" "rdi" 24 "rsi" 24) "pre.PolyEvalPre.outX",
    C9C11.apartLabelAt "entry" "pre.PolyEvalPre.outOne" "rdi" 24 oneLabel 4,
    C9C11.apartLabelAt "entry" "pre.PolyEvalPre.outSpill" "rdi" 24 spillLabel 16]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
