module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Exec
import all ProverAsm.Transcript.X64Tier.SampleQueries.Exec

/-! # More checks of the walks' leaves -/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered

public section

theorem code9 : code[9]? = some tzcntDir := by decide +kernel

theorem code14 : code[14]? = some (divbDir .r12) := by decide +kernel

/-- `divb`'s dividend: `192`, moved to AL, then to EAX. -/
theorem wB_rax : wB.S1.reg .rax = some (.un (.zext .W8) .W32 (.bin .merge .W8 (.var Reg64.rax.idx) (.lit 192))) := by
  decide +kernel

/-- The failed allocation has the layout's alignment, `8`, in RDI. -/
theorem wM_rdi : wM.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- The entry cut reads no ghost for `divb`'s result. -/
theorem entry_free : stFree (some 41) entryC.S = true := by decide +kernel

end

end ProverAsm.Transcript.X64Tier.SampleQueries
