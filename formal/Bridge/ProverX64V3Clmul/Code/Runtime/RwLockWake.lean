module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sys::sync::rwlock::futex::RwLock>::wake_writer_or_readers`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.RwLockWake.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers" "RwLockWake" "RwLockWake"
