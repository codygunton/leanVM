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
open ProverX64V3Clmul.Runtime (wroteAt)

@[expose] public section

/-- The join's cuts: the `CLOSED` loop (`3777`), the spin (`3788`), `L608` (`3849`), and the slow
paths: the panic lock contended (`L718`), a panic in progress (`L719`, `L768`, `L770`), the panic
lock poisoned (`L720`), a futex wake on either lock (`L725`, `L838`), a payload (`L839`). -/
def joinCuts : List Nat := [3777, 3788, 3849, 4477, 4484, 4512, 4522, 4757, 4763, 5132, 5154]

/-- At `drain`'s return, the dispatch lock's address the frame's word at `lo`. -/
def joinS (lo : Nat) : SState :=
  initRo [2] [2456, 640, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.r13, .lit 0)]
    [(globalPanicCountLabel, 2)] [] [(.load 0 (lo + 8) 8, 1, 536)]

/-- At the `CLOSED` loop, RAX `entry`. -/
def joinS1 (lo : Nat) : SState := initRo [2] [2456, 640, 8]
  [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.r13, .lit 0), (.rax, .load 1 256 8)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 (lo + 8) 8, 1, 536)]

end

set_option Elab.async false

sym_walk jA := run code jt joinCuts 3776 (joinS 80)
sym_walk jB := run code jt joinCuts 3777 (joinS1 80)

@[expose] public section

theorem jA_eq : run code jt joinCuts 3776 (joinS 80) = some [⟨[], jA.S0, .at 3777⟩] := by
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

theorem jB_eq : run code jt joinCuts 3777 (joinS1 80) = some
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

/-- **A dispatch's join**, from `drain`'s return (`ret`), the dispatch lock's address the frame's
word at `lo`: `entry`'s read, to the `CLOSED` loop (`loop`); `CLOSED` set, the spin on `exited`
(`spin`), both locks taken and released, no payload, to `fin`; the slow paths (`sGpc` to `sLock`)
are cuts. -/
structure JoinCode where
  jt : List (Nat × Nat)
  cuts : List Nat
  lo : Nat
  lo_lt : lo + 8 ≤ 2448
  ret : Nat
  loop : Nat
  spin : Nat
  fin : Nat
  sGpc : Nat
  sPoison : Nat
  sGpc2 : Nat
  sGpc3 : Nat
  sWake : Nat
  sPay : Nat
  sLock : Nat
  a0 : SState
  jA_eq : run code jt cuts ret (joinS lo) = some [⟨[], a0, .at loop⟩]
  jA_S : a0.reg .rsp = some (.ptr 0 8) ∧ a0.reg .rbp = some (.ptr 1 0) ∧
    a0.reg .r13 = some (.lit 0) ∧ a0.reg .rax = some (.load 1 256 8) ∧ a0.mem = []
  b0 : SState
  b1 : SState
  b2 : SState
  b3 : SState
  b4 : SState
  b5 : SState
  b6 : SState
  b7 : SState
  b8 : SState
  jB_eq : run code jt cuts loop (joinS1 lo) = some
    [⟨[(cGpcJ, true), (cPanicLock, true), (cExit, true)], b0, .at sGpc⟩,
     ⟨[(cPanicPoison, true), (cGpcJ, false), (cPanicLock, true), (cExit, true)], b1, .at sPoison⟩,
     ⟨[(cGpcJ, true), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true), (cExit, true)], b2,
       .at sGpc2⟩,
     ⟨[(cGpcJ, true), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true),
       (cExit, true)], b3, .at sGpc3⟩,
     ⟨[(cLock2, true), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false),
       (cPanicLock, true), (cExit, true)], b4, .at sWake⟩,
     ⟨[(cNoPay, true), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false),
       (cGpcJ, false), (cPanicLock, true), (cExit, true)], b5, .at fin⟩,
     ⟨[(cNoPay, false), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false),
       (cGpcJ, false), (cPanicLock, true), (cExit, true)], b6, .at sPay⟩,
     ⟨[(cPanicLock, false), (cExit, true)], b7, .at sLock⟩,
     ⟨[(cExit, false)], b8, .at spin⟩]
  /-- At `fin`: RAX the frame's word at `64` (`IN_TASK`'s address); the writes in the pool. -/
  b5_S : b5.reg .rsp = some (.ptr 0 8) ∧ b5.reg .rax = some (.load 0 72 8) ∧
    ProverX64V3Clmul.Trace.writesIn [1] b5 = true
  /-- The pool's writes: both locks' futex words, the payload's first word, `entry`. -/
  win : ∀ w ∈ b5.mem, w.r = 1 → (536 ≤ w.off ∧ w.off + w.n ≤ 540) ∨
    (544 ≤ w.off ∧ w.off + w.n ≤ 548) ∨ (552 ≤ w.off ∧ w.off + w.n ≤ 560) ∨
    (256 ≤ w.off ∧ w.off + w.n ≤ 264)
  /-- Both locks free, no payload. -/
  zero : wroteAt 1 536 4 (.lit 0) b5.mem = true ∧ wroteAt 1 544 4 (.lit 0) b5.mem = true ∧
    wroteAt 1 552 8 (.lit 0) b5.mem = true

/-- The fixups' join: the lock's address at `80`, to `L608`. -/
def fixJoin : JoinCode where
  jt := jt
  cuts := joinCuts
  lo := 80
  lo_lt := by decide
  ret := 3776
  loop := 3777
  spin := 3788
  fin := 3849
  sGpc := 4484
  sPoison := 5132
  sGpc2 := 4757
  sGpc3 := 4763
  sWake := 4522
  sPay := 5154
  sLock := 4477
  a0 := jA.S0
  jA_eq := jA_eq
  jA_S := ⟨jA_S.1, jA_S.2.1, jA_S.2.2.1, jA_S.2.2.2.1, jA_S.2.2.2.2.1⟩
  b0 := jB.S0
  b1 := jB.S1
  b2 := jB.S2
  b3 := jB.S3
  b4 := jB.S4
  b5 := jB.S5
  b6 := jB.S6
  b7 := jB.S7
  b8 := jB.S8
  jB_eq := jB_eq
  b5_S := ⟨jB_S5.1, jB_S5.2.1, jB_S5.2.2.2⟩
  win := by rw [jB_S5.2.2.1]; decide
  zero := by rw [jB_S5.2.2.1]; decide

end

end ProverX64V3Clmul.Pool.FinishCall
