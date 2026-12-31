module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<alloc::sync::Arc<std::thread::thread::Inner, std::alloc::System>>::drop_slow`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.ThreadInnerDropSlow.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_" "ThreadInnerDropSlow" "ThreadInnerDropSlow"
