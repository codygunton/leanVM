module

import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Bus.X64.Table.Prove.Send.Walks
import all ProverAsm.Bus.X64.Table.Prove.Send.Walks
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# The walk that stores a value in the sponge

`storeWalk`: with fewer than four scalars waiting, the walk has two leaves, at the growth of the proof and past the test, and each byte of the sponge's state is as `stored` says.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (reserveSym)
open NativeRustcProverX64.Transcript.Observe (stored)

set_option Elab.async false

/-- The proof has no room for a value. -/
abbrev fullS : SBool := .or (.cmp .ult .W64 (.bin .sub .W64 (.var 27) (.var 29)) (.lit 23)) (.cmp .eq .W64 (.bin .sub .W64 (.var 27) (.var 29)) (.lit 23))

/-- What the two leaves of the walk with `n` scalars waiting have alike. -/
def BothOk (n : Nat) (S : SState) : Bool :=
  decide (S.reg .rbp = some (.var 18)) && writesWithin S [(0, 0, 8), (1, 0, 240)] && decide (S.reg .rsi = some (.var 29)) && decide (S.reg .r13 = some (.var 21)) && decide (S.reg .r14 = some (.var 20)) &&
    decide (S.reg .r15 = some (.var 24)) && decide (S.reg .rbx = some (.var 25)) && decide (S.reg .r12 = some (.var 26)) &&
    (List.range 240).all fun j ↦ decide (findWrite 1 j S.mem = stored (.lit (n + 1)) (.var 24) (.var 25) (.var 26) n j)

/-- The leaves of the walk: `A` at the call of the growth, `B` past the test. -/
def StoreOk (n : Nat) (A B : SState) : Bool :=
  BothOk n A && BothOk n B && decide (A.reg .rsp = some (.ptr 0 (0 : Nat))) && decide (B.reg .rsp = some (.ptr 0 (8 : Nat))) && decide (A.reg .rdi = some (.ptr 1 240)) && decide (A.reg .rdx = some (.lit 24))

/-- The walk, with `n` scalars waiting. -/
def StoreWalk (n : Nat) : Prop :=
  ∃ A B, run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [5338, 5589] 5323 (storeT n).S = some [⟨[(fullS, true)], A, .call reserveSym 5357⟩, ⟨[(fullS, false)], B, .at 5338⟩] ∧ StoreOk n A B = true

theorem storeWalk0 : StoreWalk 0 := ⟨_, _, wStore0, by heavy_decide⟩

theorem storeWalk1 : StoreWalk 1 := ⟨_, _, wStore1, by heavy_decide⟩

theorem storeWalk2 : StoreWalk 2 := ⟨_, _, wStore2, by heavy_decide⟩

theorem storeWalk3 : StoreWalk 3 := ⟨_, _, wStore3, by heavy_decide⟩

theorem storeWalk : ∀ n < 4, StoreWalk n
  | 0, _ => storeWalk0
  | 1, _ => storeWalk1
  | 2, _ => storeWalk2
  | 3, _ => storeWalk3

end ProverAsm.Bus.X64.Table.Prove.Send
