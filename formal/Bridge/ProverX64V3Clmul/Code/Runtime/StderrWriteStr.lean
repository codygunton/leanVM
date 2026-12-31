module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<core::io::write::default_write_fmt::Adapter<std::io::stdio::StderrLock> as core::fmt::Write>::write_str`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.StderrWriteStr.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNvXNvNtNtCskADBYZwJmSU_4core2io5write17default_write_fmtINtB2_7AdapterNtNtNtCs8ZKwes1zzDd_3std2io5stdio10StderrLockENtNtB8_3fmt5Write9write_strB1d_" "StderrWriteStr" "StderrWriteStr"
