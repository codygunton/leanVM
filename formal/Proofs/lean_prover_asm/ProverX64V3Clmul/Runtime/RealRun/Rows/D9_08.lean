module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.StageInAt
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# C9.08 draft on a record: `SkipBlock::run` at `b51`

`ProverFv.Draft.C9.SkipAccumulate` (draft `C9Kernels.lean`, text only). From `b51` (after the `memset` of the sums) at `StageIn`, the stage reaches a stop or `b127`. The row checks `StageIn` at the first arrival at `b51`.

The variables, and how each is read from the record:

- `k : ℕ`: where the closure is placed on the record's host (`placeOf`).
- `st : MachineState`: the state at the stop.
- `F`, `box`, `blk`, `wb`, `sb`, `block`: by `stagePremise` (lemma `stageIn_of`): RSP, R15, the word at `F + 528`, the words at the box's headers, and the weights' and the block's words in memory.

The plain trace does not reach `b51`: its witness has no written block, and only a written one goes through `SkipBlock::run`.

What the theorem claims besides (not premises; no run decides it): from this state the stage reaches a stop or `b127` with the box's sums those of `SkipBlock::run`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

def c908Code : List Directive := ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code

def rowD9_08 : Row where
  id := "C9.08d"
  thm := "ProverFv.Draft.C9.SkipAccumulate"
  work := ["C9.08d"]
  stops := [atD "b51" c908Code ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.b51Offset]
  premises := [
    placedP "Placed" c908Code,
    { name := "pc", stops := ["b51"]
      check := fun c ↦ c.at "b51" fun s ↦ c.onHost fun h ↦ letI : Host := h
        match placeOf c908Code with
        | none => (.fails "the function is not in the program", "")
        | some k => (verdictOf (pcB s (k + ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.b51Offset)) s!"pc {s.pc}", s!"k = {k}") },
    onStop "b51" "StageIn.rsp" ["rsp"] fun _ ↦ true,
    stagePremise "StageIn.frAl" "b51" "frAl",
    stagePremise "StageIn.frM" "b51" "frM",
    stagePremise "StageIn.frN" "b51" "frN",
    onStop "b51" "StageIn.r15" ["r15"] fun _ ↦ true,
    stagePremise "StageIn.r14" "b51" "r14",
    stagePremise "StageIn.boxAl" "b51" "boxAl",
    stagePremise "StageIn.boxM" "b51" "boxM",
    stagePremise "StageIn.boxN" "b51" "boxN",
    stagePremise "StageIn.acc0" "b51" "acc0",
    stagePremise "StageIn.hdr" "b51" "hdr",
    stagePremise "StageIn.w" "b51" "wM",
    stagePremise "StageIn.wM" "b51" "wM",
    stagePremise "StageIn.masks" "b51" "masks",
    stagePremise "StageIn.blkW" "b51" "blkW",
    stagePremise "StageIn.block" "b51" "blkM",
    stagePremise "StageIn.blkM" "b51" "blkM",
    stagePremise "StageIn.blkN" "b51" "blkN",
    stagePremise "StageIn.consts" "b51" "consts",
    stagePremise "StageIn.frBox" "b51" "frBox",
    stagePremise "StageIn.frBlk" "b51" "frBlk",
    stagePremise "StageIn.frW" "b51" "frW",
    stagePremise "StageIn.boxBlk" "b51" "boxBlk",
    stagePremise "StageIn.boxW" "b51" "boxW",
    stagePremise "StageIn.constFr" "b51" "constFr",
    stagePremise "StageIn.df" "b51" "df"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
