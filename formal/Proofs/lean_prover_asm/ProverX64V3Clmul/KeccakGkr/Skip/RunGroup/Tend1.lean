module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Walk91
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CutCmd
public meta import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CutCmd

/-!
# The template at `run_group`'s end, group 1

`TendG1`: where the walks of the two passes (`plan`) end, evaluated here and checked by
`chainEnd1`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

set_option Elab.async false

@[expose] public section

cut_template TendG1 := chainEndT (T92 1) b92Offset plan

end

end ProverX64V3Clmul.KeccakGkr.Skip
