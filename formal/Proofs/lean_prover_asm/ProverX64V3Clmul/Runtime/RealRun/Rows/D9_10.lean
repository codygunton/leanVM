module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public import ProverX64V3Clmul.Runtime.RealRun.FoldGroupAt

/-!
# C9.10 draft on a record: `fold_group::<N>` at its entry, for `N` = 8, 16, 32, 64

`ProverFv.Draft.C9.StepGroupLayouts` (draft `C9Kernels.lean`, text only): four statements, one for each instance; each says that if the instance is placed, `frame N + Sm ≤ S` and `memset` meets `MemsetSpec Sm`, then `fold_group::<N>` meets `FoldGroupSpec`. The row has a stop at the entry
of each instance, the first arrival, and checks what `FoldGroupPre N S ws cs n slots start out m` says of the registers, the stack and the arguments.

The variables, and how each is read from the record:

- `k8`, `k16`, `k32`, `k64 : ℕ`: where the instance is placed on the record's host (`placeOf`).
- `S`, `Sm : ℕ`: the model's stacks, one pair for the four instances: `Sm = 2048` for `memset`, `S = frame 64 + Sm` (so `frame N + Sm ≤ S` for each `N`), checked to be mapped.
- `ws`, `cs`, `n`, `slots`, `start`, `out`: by `foldPremise` (lemma `foldGroupPre_of`): the weights from the `BitFold`'s nibble tables, whose bytes are then all compared with the model's `bitFoldNew ws`, the column at RSI,
  the others from the registers and stack words that `FoldArgs` names.

**`fold_group::<32>` (`c3`) is not reached on the three traces.** `step_sums` takes a table's weighted slots eight at a time and the rest in powers of two. The groups recorded are the eights, `[48, 49]` and `[49]`, as
tables of 50 and 25 weighted slots give at `KECCAK_DEPTH` 12; a group of four needs a remainder of 4 to 7. This is read from the Rust, not proved.

What the theorem claims besides (not premises; no run decides it): the call returns with `out` the fold of the slots' columns, or stops.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- The premises of the instance `N` (`c` its prefix `c1:` …) at the stop `e`; `code` its code. -/
def c910Premises (c e : String) (N : Nat) (code : List Directive) : List Premise := [
  onStop e s!"{c}:mem" [] fun _ ↦ decide (N ∈ chunkCounts),
  placedP s!"{c}:PlacedN" code,
  { name := s!"{c}:le", stops := [e], check := fun cx ↦ cx.at e fun _ ↦ (verdictOf (decide (frame N + foldSm ≤ foldS)) "", s!"S = {foldS}, Sm = {foldSm}") },
  .notChecked s!"{c}:MemsetSpec" "a contract of the C library over all states: no run decides it",
  foldPremise s!"{c}:pre.FoldGroupPre" e N]

def rowD9_10 : Row where
  id := "C9.10d"
  thm := "ProverFv.Draft.C9.StepGroupLayouts"
  work := ["C9.10d"]
  stops := [
    { id := "e8", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup8.code), directive := some 0 },
    { id := "e16", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup16.code), directive := some 0 },
    { id := "e32", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup32.code), directive := some 0 },
    { id := "e64", sym := some (symOf ProverX64V3Clmul.KeccakGkr.FoldGroup64.code), directive := some 0 }]
  premises :=
    c910Premises "c1" "e8" 8 ProverX64V3Clmul.KeccakGkr.FoldGroup8.code ++
    c910Premises "c2" "e16" 16 ProverX64V3Clmul.KeccakGkr.FoldGroup16.code ++
    c910Premises "c3" "e32" 32 ProverX64V3Clmul.KeccakGkr.FoldGroup32.code ++
    c910Premises "c4" "e64" 64 ProverX64V3Clmul.KeccakGkr.FoldGroup64.code

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
