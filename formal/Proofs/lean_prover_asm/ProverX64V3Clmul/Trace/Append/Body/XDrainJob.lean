module

public import ProverX64V3Clmul.Trace.Append.Body.XCall

/-!
# The `XOR` table's job (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- The `XOR` table's job: the environment `F + 96`, the vtable `Tbl.vt .xor`, its tasks. -/
abbrev xorJob [Kraken.Labels] (C : CallG) : Job :=
  appendJob (Tbl.kind .xor) (slot C.F 96) (Tbl.vt .xor) ((C.Q .xor).idx (C.Q .xor).P 0)

end


end ProverX64V3Clmul.Trace.Append.Body
