module

public import ProverX64V3Clmul.Pool.FinishCall.ExecPub
public meta import ProverX64V3Clmul.Pool.FinishCall.ExecPub
import ProverAsm.Heavy

/-!
# The fixups' job's join in `segments::run`, run by the symbolic executor (x86-64)

From `drain`'s return (`3776`), RSP `run`'s frame, RBP the pool, R13 the dispatch lock's "was
panicking" flag (`0`), the frame's word at `80` the dispatch lock's address (`ProverX64V3Clmul.Runtime.Join`
lists the sequence):

- `jA` (`3776`): `entry`'s read, to the `CLOSED` loop (`L593`, `3777`);
- `jB` (`3777`): `CLOSED` set, the spin on `exited` (`L595`, `3788`), the panic lock taken, the
  payload taken, both locks released, to `L608` (`3849`) with no payload. The slow paths
  (`lock_contended`, a panic in progress, a poisoned lock, a futex wake, `resume_unwind`) are cuts.

The walks start from `joinS`: region 0 the frame, region 1 the pool (RBP), region 2
`GLOBAL_PANIC_COUNT` (read-only); the frame's word at `80` the pool's byte `536`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverAsm.Runtime (globalPanicCountLabel)

@[expose] public section

/-- The join's cuts: the `CLOSED` loop (`3777`), the spin (`3788`), `L608` (`3849`), and the slow
paths: the panic lock contended (`L718`), a panic in progress (`L719`, `L768`, `L770`), the panic
lock poisoned (`L720`), a futex wake on either lock (`L725`, `L838`), a payload (`L839`). -/
def joinCuts : List Nat := [3777, 3788, 3849, 4477, 4484, 4512, 4522, 4757, 4763, 5132, 5154]

/-- At `drain`'s return. -/
def joinS : SState := initRo [2] [2456, 640, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.r13, .lit 0)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 88 8, 1, 536)]

/-- At the `CLOSED` loop, RAX `entry`. -/
def joinS1 : SState := initRo [2] [2456, 640, 8]
  [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.r13, .lit 0), (.rax, .load 1 256 8)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 88 8, 1, 536)]

end

set_option Elab.async false

sym_walk jA := run code jt joinCuts 3776 joinS
sym_walk jB := run code jt joinCuts 3777 joinS1

@[expose] public section

theorem jA_eq : run code jt joinCuts 3776 joinS = some [⟨[], jA.S0, .at 3777⟩] := by
  rw [jA]

theorem jA_S : jA.S0.reg .rsp = some (.ptr 0 8) ∧ jA.S0.reg .rbp = some (.ptr 1 0) ∧
    jA.S0.reg .r13 = some (.lit 0) ∧ jA.S0.reg .rax = some (.load 1 256 8) ∧ jA.S0.mem = [] ∧
    keepsAll jA.S0 [.rbx, .r12, .r14, .r15] = true := by
  heavy_decide

/-- `exited` is the joined count (`entry` without `CLOSED`). -/
def cExit : SBool := .cmp .eq .W64 (.load 1 384 8)
  (.bin .bzhi .W64 (.load 1 256 8)
    (.bin .merge .W8 (.bin .or .W64 (.load 1 256 8) (.lit 9223372036854775808)) (.lit 63)))

/-- The panic lock free. -/
def cPanicLock : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- A panic in progress. -/
def cGpcJ : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock poisoned. -/
def cPanicPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1))
    (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0)).not

/-- The dispatch lock contended (its word `2`). -/
def cLock2 : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)

/-- No payload. -/
def cNoPay : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)

theorem jB_eq : run code jt joinCuts 3777 joinS1 = some
    [⟨[(cGpcJ, true), (cPanicLock, true), (cExit, true)], jB.S0, .at 4484⟩,
     ⟨[(cPanicPoison, true), (cGpcJ, false), (cPanicLock, true), (cExit, true)], jB.S1, .at 5132⟩,
     ⟨[(cGpcJ, true), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true), (cExit, true)], jB.S2,
       .at 4757⟩,
     ⟨[(cGpcJ, true), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true),
       (cExit, true)], jB.S3, .at 4763⟩,
     ⟨[(cLock2, true), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false),
       (cPanicLock, true), (cExit, true)], jB.S4, .at 4522⟩,
     ⟨[(cNoPay, true), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false),
       (cGpcJ, false), (cPanicLock, true), (cExit, true)], jB.S5, .at 3849⟩,
     ⟨[(cNoPay, false), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false),
       (cGpcJ, false), (cPanicLock, true), (cExit, true)], jB.S6, .at 5154⟩,
     ⟨[(cPanicLock, false), (cExit, true)], jB.S7, .at 4477⟩,
     ⟨[(cExit, false)], jB.S8, .at 3788⟩] := by
  rw [jB]; rfl

/-- What the join writes: both locks' futex words and the payload's first word `0`, `entry` with
`CLOSED` set. -/
def joinMem : List Write :=
  [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩,
    ⟨1, 256, 8, .bin .or .W64 (.load 1 256 8) (.lit 9223372036854775808)⟩]

/-- At `L608`: RAX the frame's word at `64` (`IN_TASK`'s address). -/
theorem jB_S5 : jB.S5.reg .rsp = some (.ptr 0 8) ∧ jB.S5.reg .rax = some (.load 0 72 8) ∧
    jB.S5.mem = joinMem ∧ ProverX64V3Clmul.Trace.writesIn [1] jB.S5 = true := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.FinishCall
