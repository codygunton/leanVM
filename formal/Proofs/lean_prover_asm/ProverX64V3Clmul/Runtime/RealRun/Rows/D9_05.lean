module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessLayer

/-!
# C9.05 draft on a record: `Witness::layer` at its entry

`ProverFv.Drafts.C9LayerWords.LayerReturnsStates` (draft `C9.layer-words.lean`, text only). `Witness::layer(round, g)` placed anywhere, with the witness rebuilt by `from_committed` in memory, returns a pointer to the states of block `g`. The row
checks the state at the first arrival at `layer`'s entry, `m`: the registers `rdi` (the witness), `rsi` (`round`), `rdx` (`g`), the stack, the flag.

The variables, and how each is read from the record:

- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `S : ℕ`: the model's stack: chosen, `16`.
- `shape : Shape`, `instances : ℕ`, `inputs`, `col`: ghosts of the committed column: no value on a record.
- `R : BitVec 64 → Prop`: the witness's own bytes: chosen.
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
  stops := [entryStop ProverX64V3Clmul.KeccakGkr.WitnessLayer.code]
  premises := [
    placedP "Placed" ProverX64V3Clmul.KeccakGkr.WitnessLayer.code,
    .notChecked "le" "free: S, the model's stack (chosen as 16: `StackOk` is checked for 16)",
    C9C11.keyed (atStop "entry" "" (fun s ↦ decide (9 ≤ wordVal s (reg64 s "rdi" + 64) 8)) (fun s ↦ s!"nLog = {wordVal s (reg64 s "rdi" + 64) 8}") "shape.nLog := the word at rdi + 64") "Valid.nLog_ge",
    C9C11.keyed (atStop "entry" "" (fun s ↦ decide (0 < wordVal s (reg64 s "rdi" + 72) 8)) (fun s ↦ s!"depth = {wordVal s (reg64 s "rdi" + 72) 8}") "shape.depth := the word at rdi + 72") "Valid.depth_pos",
    C9C11.keyed (atStop "entry" "" (fun s ↦ decide (24 % wordVal s (reg64 s "rdi" + 72) 8 = 0 ∧ 0 < wordVal s (reg64 s "rdi" + 72) 8)) (fun s ↦ s!"depth = {wordVal s (reg64 s "rdi" + 72) 8}") "shape.depth := the word at rdi + 72") "Valid.depth_dvd",
    .notChecked "forall" "free: col and inputs, the committed column and its inputs have no value on a record",
    .notChecked "forall#2" "free: inputs, the committed column's inputs have no value on a record",
    onStop "entry" "le#2" ["rsi"] fun s ↦ decide (regNat s "rsi" ≤ 24),
    .notChecked "lt" "free: shape, `nBlocks` of the committed column's shape has no value on a record",
    C9C11.keyed (stackAt "entry" "" "S" 16) "StackOk",
    C9C11.keyed (dfAt "entry" "") "df",
    .notChecked "WitnessMAt.VecAt" "free: shape, instances, col: the extents of the rebuilt witness `fromCommitted …` have no value on a record",
    .notChecked "WitnessMAt.match_1" "free: shape, instances, col: the padding of the rebuilt witness `fromCommitted …` has no value on a record",
    C9C11.keyed (atStop "entry" "" (fun s ↦ mappedAtB s (reg64 s "rdi" + 80) 8) (fun s ↦ s!"rdi = {regNat s "rdi"}") "written := the word at rdi + 80") "WitnessMAt.NatAt#3",
    C9C11.keyed (atStop "entry" "" (fun s ↦ mappedAtB s (reg64 s "rdi" + 64) 8) (fun s ↦ s!"rdi = {regNat s "rdi"}") "shape.nLog := the word at rdi + 64") "WitnessMAt.NatAt",
    C9C11.keyed (atStop "entry" "" (fun s ↦ mappedAtB s (reg64 s "rdi" + 72) 8) (fun s ↦ s!"rdi = {regNat s "rdi"}") "shape.depth := the word at rdi + 72") "WitnessMAt.NatAt#2",
    C9C11.keyed (noWrapAt "entry" "" "rdi" 88) "NoWrap",
    C9C11.keyed (mappedAt "entry" "" "rdi" 88) "forall#3",
    .notChecked "forall#4" "free: R, the witness's byte set",
    .notChecked "forall#5" "free: R, the witness's byte set"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
