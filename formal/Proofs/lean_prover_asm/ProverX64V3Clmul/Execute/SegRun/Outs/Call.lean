module

public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove

/-!
# The outputs' drop (x86-64): the call and what holds between drops

A call of the outputs' drop (`Call`): `OutsDropSpec`'s arguments and the entry state. Its frame
(`Call.fr`) is a `SegRun.Fr` of `outsFrame` bytes; its outer memory (`Call.Out`) the frame's (the
runtime's, the callees' stack) and the outputs' blocks, which the drops of the outputs write.

`Inv c j σ' d`: outputs `0` to `j - 1` dropped. The runtime at `σ'`, its live blocks the caller's
but those outputs' blocks; memory as at the entry but in the runtime's memory, the stack below the
entry's RSP, those blocks and what was not data memory (`Chg`).

- `Inv.start`: at the entry, none dropped;
- `Inv.leaf`: after a leaf that writes only the frame;
- `Inv.skip`: past a `None` output;
- `Inv.drop`: after `drop_glue::<Out>` of output `j`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region Disjoint BlocksLive LiveSwap
  VecHdrAt)

open ProverAsm.Model.Execute (GPowTable)

open ProverAsm.Model.Segments (SegOut SharedGPowTable)

open ProverX64V3Clmul.Execute.SegRun

public section

theorem outsBlocks_zero (bl : Nat → List Region) : outsBlocks bl 0 = [] := rfl

theorem outsBlocks_succ (bl : Nat → List Region) (j : Nat) :
    outsBlocks bl (j + 1) = outsBlocks bl j ++ bl j := by
  simp [outsBlocks, List.range_succ, List.flatMap_append]

end

end ProverX64V3Clmul.Execute.SegRun.Outs
