module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import ProverX64V3Clmul.Runtime.RealRun.LayerAt
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessLayer

/-!
# C9.05 draft on a record: `Witness::layer` at its entry

`ProverFv.Drafts.C9LayerWords.LayerReturnsStates` (draft `C9.layer-words.lean`, text only). `Witness::layer(round, g)` placed anywhere, with the witness rebuilt by `from_committed` in memory, returns a pointer to the states of block `g`. The row
checks the state at the first arrival at `layer`'s entry, `m`, after the entry of `from_committed` (the stop `fc`), where the committed column is an argument.

The variables, and how each is read from the record:

- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `S : ℕ`: the model's stack: chosen, `16`.
- `shape`, `instances`, `inputs`, `col`, `R`: by `layerPremise` (`LayerAt.lean`, lemma `layerWitness_of`): the column's words at `fc`, its states as the inputs, the shape's words and the witness's own bytes at `m`. The
  rebuilt witness's words are compared with the Keccak rounds of these inputs, which `fromCommitted_layer` says they are.
- `m : MachineData`: the state at the stop.

What the theorem claims besides (not premises; no run decides it): the call returns with the block's words, and no stop is reached.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowD9_05 : Row where
  id := "C9.05d"
  thm := "ProverFv.Drafts.C9LayerWords.LayerReturnsStates"
  work := ["C9.05d"]
  stops := [{ id := "fc", sym := some (symOf ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted.code), directive := some 0 }, { entryStop ProverX64V3Clmul.KeccakGkr.WitnessLayer.code with after := some "fc" }]
  premises := [
    placedP "Placed" ProverX64V3Clmul.KeccakGkr.WitnessLayer.code,
    atStop "entry" "le" (fun _ ↦ decide (16 ≤ 16)) (fun _ ↦ "") "S = 16",
    layerPremise "Valid.nLog_ge" "fc" "entry" "nLog_ge",
    layerPremise "Valid.depth_pos" "fc" "entry" "depth_pos",
    layerPremise "Valid.depth_dvd" "fc" "entry" "depth_dvd",
    layerPremise "forall" "fc" "entry" "col",
    layerPremise "forall#2" "fc" "entry" "col",
    layerPremise "le#2" "fc" "entry" "round",
    layerPremise "lt" "fc" "entry" "block",
    layerPremise "StackOk" "fc" "entry" "StackOk",
    layerPremise "df" "fc" "entry" "df",
    layerPremise "WitnessMAt.VecAt" "fc" "entry" "extents",
    layerPremise "WitnessMAt.match_1" "fc" "entry" "padding",
    layerPremise "WitnessMAt.NatAt#3" "fc" "entry" "written",
    layerPremise "WitnessMAt.NatAt" "fc" "entry" "shape",
    layerPremise "WitnessMAt.NatAt#2" "fc" "entry" "shape",
    layerPremise "NoWrap" "fc" "entry" "NoWrap",
    layerPremise "forall#3" "fc" "entry" "object",
    layerPremise "forall#4" "fc" "entry" "R mapped",
    layerPremise "forall#5" "fc" "entry" "R off the stack"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
