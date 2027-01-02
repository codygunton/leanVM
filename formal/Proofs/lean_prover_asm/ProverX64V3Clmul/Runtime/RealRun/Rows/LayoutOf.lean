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

/-- **The block pointer the rows check is `PoolLayout.tb`**: a change of that definition breaks this. -/
theorem toPool_tb (L : RLayout) : L.toPool.tb = L.tb := rfl

/-- **The regions the rows check apart are `PoolLayout.regions`** (`LayoutApart`): a change of that list breaks this. -/
theorem toPool_regions (L : RLayout) (i : Nat) :
    L.toPool.regions i = [L.tls i, (L.tb i + L.errnoOff, 4), (L.tb i + L.rseqOff, 32), L.stack i, (L.record i, ProverAsm.Runtime.threadBytes)] := rfl

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads in
/-- **`ThreadsAt`'s block-pointer clause is `PoolLayout.tb`**, the END of the block, which the rows check on the records: a change of that clause
(to `(L.tls i).1`, say) breaks this proof, and with it the layout gate. -/
theorem threadsAt_tb [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {L : PoolLayout}
    {S0 : Sys MachineState DataMem Ent G} (h : ThreadsAt lib Call Spawn L S0) :
    ∀ S, Reach (arch lib Call Spawn) S0 S → ∀ i t, S.thr i = some t → i < L.T ∧ t.tb = L.tb i := h.1

end ProverX64V3Clmul.Runtime.RealRun.Rows
