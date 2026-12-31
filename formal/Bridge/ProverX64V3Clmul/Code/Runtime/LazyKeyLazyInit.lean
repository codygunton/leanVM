module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sys::thread_local::key::racy::LazyKey>::lazy_init`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local3key4racyNtB2_7LazyKey9lazy_init" "LazyKeyLazyInit" "LazyKeyLazyInit"
