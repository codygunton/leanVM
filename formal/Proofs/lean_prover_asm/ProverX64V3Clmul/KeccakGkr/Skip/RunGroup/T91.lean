module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroupExec
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CutCmd
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CutCmd

/-!
# The templates at `run_group`'s cofactor loop

`T91g<half>`: where the walk of `b90` ends, group `half`, evaluated here and checked by `chain91`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

set_option Elab.async false

@[expose] public section

cut_template T91g0 := chainEndT (T90 0) b90Offset [.at]
cut_template T91g1 := chainEndT (T90 1) b90Offset [.at]

end

end ProverX64V3Clmul.KeccakGkr.Skip
