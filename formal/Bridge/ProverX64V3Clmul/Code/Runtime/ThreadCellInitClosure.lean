module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sync::once::Once>::call_once_force::<<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::initialize<<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::get_or_init<<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::try_insert::{closure#0}>::{closure#0}, !>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtNtBc_6thread6thread6ThreadE10initializeNCINvB1a_11get_or_initNCNvB1a_10try_insert0E0zE0E0CsbEINLP2WzYj_8parallel" "ThreadCellInitClosure" "ThreadCellInitClosure"
