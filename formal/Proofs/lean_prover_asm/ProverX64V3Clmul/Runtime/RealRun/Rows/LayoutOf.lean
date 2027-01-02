import ProverX64V3Clmul.Runtime.RealRun.Rows.Layout
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# The layout of `Rows/Layout.lean` is the statement's `PoolLayout`, and its words are `startTlsWords`
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open ProverAsm.Threads.X64 ProverAsm.Threads.Start

/-- The layout as `PoolLayout`: the fields it has, and the apartness sets it leaves empty (`statics`). -/
def RLayout.toPool (L : RLayout) : PoolLayout where
  p := L.p
  wp := L.wp
  T := L.T
  tls := L.tls
  stack := L.stack
  record := L.record
  errnoOff := L.errnoOff
  rseqOff := L.rseqOff
  statics := fun _ ↦ False

theorem startTlsWordsR_eq : startTlsWordsR = startTlsWords := rfl

end ProverX64V3Clmul.Runtime.RealRun.Rows
