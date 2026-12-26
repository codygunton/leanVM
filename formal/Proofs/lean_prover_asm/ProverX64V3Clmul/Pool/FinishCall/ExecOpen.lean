module

public import ProverX64V3Clmul.Pool.FinishCall.ExecCnt
public meta import ProverX64V3Clmul.Pool.FinishCall.ExecCnt

/-!
# The ends of a dispatch in `segments::run`, run by the symbolic executor (x86-64)

The pool's contract covers a dispatch from its opening (the store of `0` to `Pool::entry`) to the end of the wait for
the workers (`out`). Two walks per dispatch are outside it:

- from `POOL`'s test to the opening store: the dispatch lock taken, the job's words written (`oL` to `3763` for the
  fixups, `ocL` to `3994` for the count pass);
- from `out`: the panic lock and the payload taken, both locks released, no payload (`tJ` from `3793` to `L608`, `tcJ`
  from `4024` to `L731`).

`fixOpen`, `cntOpen` (`OpenCode`) and `fixOut`, `cntOut` (`OutCode`) hold what the proofs use of them.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Runtime (wroteAt untouched)

set_option Elab.async false

sym_walk oL := run code jt (3763 :: stopBlocks) 3735 lockS
sym_walk ocL := run code cjt (3994 :: cntPubCuts) 3965 lockS
sym_walk tJ := run code jt joinCuts 3793 (joinS 80)
sym_walk tcJ := run code cjt cntJoinCuts 4024 (joinS 128)

@[expose] public section

/-- **A dispatch's lock and job words**, from `POOL`'s test (`start`) to the opening store (`opn`): the lock taken, the
job's words written (the environment `R + 704`, the vtable `vt`, the task count `nS`), the counter and `exited` `0`, the
lock's address in the frame at `lo`; the stop entries (`sPool` to `sLock`) behind the slow paths. -/
structure OpenCode where
  jt : List (Nat × Nat)
  cuts : List Nat
  start : Nat
  opn : Nat
  sPool : Nat
  sGpc : Nat
  sPoison : Nat
  sLock : Nat
  lo : Nat
  vt : Label
  nS : Sym
  s0 : SState
  s1 : SState
  s2 : SState
  s3 : SState
  s4 : SState
  eq : run code jt cuts start lockS = some
    [⟨[(cPool, true)], s0, .at sPool⟩,
     ⟨[(cGpc, true), (cLock, true), (cPool, false)], s1, .at sGpc⟩,
     ⟨[(cPoison, true), (cGpc, false), (cLock, true), (cPool, false)], s2, .at sPoison⟩,
     ⟨[(cPoison, false), (cGpc, false), (cLock, true), (cPool, false)], s3, .at opn⟩,
     ⟨[(cLock, false), (cPool, false)], s4, .at sLock⟩]
  /-- RSP the frame, RBP the pool, R13 the lock's flag `0`. -/
  regs : s3.reg .rsp = some (.ptr 0 8) ∧ s3.reg .rbp = some (.load 1 0 8) ∧ s3.reg .r13 = some (.lit 0)
  /-- The writes: the frame and the pool. -/
  writes : ProverX64V3Clmul.Trace.writesIn [0, 3] s3 = true
  lo_lt : lo + 8 ≤ 2448
  /-- The frame's writes: the lock's address at `lo`. -/
  win : ∀ w ∈ s3.mem, w.r = 0 → lo + 8 ≤ w.off ∧ w.off + w.n ≤ lo + 8 + 8
  /-- The pool's writes: the counter, `exited`, the job's words and the lock's futex word. -/
  pool : ∀ w ∈ s3.mem, w.r = 3 → (128 ≤ w.off ∧ w.off + w.n ≤ 136) ∨ (384 ≤ w.off ∧ w.off + w.n ≤ 392) ∨
    (512 ≤ w.off ∧ w.off + w.n ≤ 540)
  /-- `exited`, the counter `0`, the lock taken, the job's words, the lock's address. -/
  wrote : wroteAt 3 384 8 (.lit 0) s3.mem = true ∧
    wroteAt 3 128 8 (.lit 0) s3.mem = true ∧ wroteAt 3 536 4 (.lit 1) s3.mem = true ∧
    wroteAt 3 512 8 (.ptr 0 712) s3.mem = true ∧ wroteAt 3 520 8 (.label vt) s3.mem = true ∧
    wroteAt 3 528 8 nS s3.mem = true ∧
    wroteAt 0 (lo + 8) 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) s3.mem = true

/-- **A dispatch's join after the wait** (from `out`): both locks taken and released, no payload, to `fin`; the slow
paths (`sGpc` to `sLock`) are cuts. -/
structure OutCode where
  jt : List (Nat × Nat)
  cuts : List Nat
  lo : Nat
  lo_lt : lo + 8 ≤ 2448
  out : Nat
  fin : Nat
  sGpc : Nat
  sPoison : Nat
  sGpc2 : Nat
  sGpc3 : Nat
  sWake : Nat
  sPay : Nat
  sLock : Nat
  b0 : SState
  b1 : SState
  b2 : SState
  b3 : SState
  b4 : SState
  b5 : SState
  b6 : SState
  b7 : SState
  eq : run code jt cuts out (joinS lo) = some
    [⟨[(cGpcJ, true), (cPanicLock, true)], b0, .at sGpc⟩,
     ⟨[(cPanicPoison, true), (cGpcJ, false), (cPanicLock, true)], b1, .at sPoison⟩,
     ⟨[(cGpcJ, true), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)], b2, .at sGpc2⟩,
     ⟨[(cGpcJ, true), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)], b3, .at sGpc3⟩,
     ⟨[(cLock2, true), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)],
       b4, .at sWake⟩,
     ⟨[(cNoPay, true), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false),
       (cPanicLock, true)], b5, .at fin⟩,
     ⟨[(cNoPay, false), (cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false),
       (cPanicLock, true)], b6, .at sPay⟩,
     ⟨[(cPanicLock, false)], b7, .at sLock⟩]
  /-- At `fin`: RAX the frame's word at `64` (`IN_TASK`'s address); the writes in the pool. -/
  b5_S : b5.reg .rsp = some (.ptr 0 8) ∧ b5.reg .rax = some (.load 0 72 8) ∧
    ProverX64V3Clmul.Trace.writesIn [1] b5 = true
  /-- The pool's writes: both locks' futex words and the payload's first word. -/
  win : ∀ w ∈ b5.mem, w.r = 1 → (536 ≤ w.off ∧ w.off + w.n ≤ 540) ∨
    (544 ≤ w.off ∧ w.off + w.n ≤ 548) ∨ (552 ≤ w.off ∧ w.off + w.n ≤ 560)
  /-- Both locks free, no payload. -/
  zero : wroteAt 1 536 4 (.lit 0) b5.mem = true ∧ wroteAt 1 544 4 (.lit 0) b5.mem = true ∧
    wroteAt 1 552 8 (.lit 0) b5.mem = true

/-- The fixups' lock and job words: the task count in RBX, the lock's address at `80`. -/
def fixOpen : OpenCode where
  jt := jt
  cuts := 3763 :: stopBlocks
  start := 3735
  opn := 3763
  sPool := 4456
  sGpc := 4468
  sPoison := 5099
  sLock := 4460
  lo := 80
  vt := ProverAsm.Runtime.fixVt
  nS := .reg .rbx
  s0 := oL.S0
  s1 := oL.S1
  s2 := oL.S2
  s3 := oL.S3
  s4 := oL.S4
  eq := by rw [oL]; rfl
  regs := by decide +kernel
  writes := by decide +kernel
  lo_lt := by decide
  win := by decide +kernel
  pool := by decide +kernel
  wrote := by decide +kernel

/-- The count pass's lock and job words: the task count the frame's word at `80`, the lock's address at `128`. -/
def cntOpen : OpenCode where
  jt := cjt
  cuts := 3994 :: cntPubCuts
  start := 3965
  opn := 3994
  sPool := 4491
  sGpc := 4503
  sPoison := 5142
  sLock := 4495
  lo := 128
  vt := ProverAsm.Runtime.cntVt
  nS := .load 0 88 8
  s0 := ocL.S0
  s1 := ocL.S1
  s2 := ocL.S2
  s3 := ocL.S3
  s4 := ocL.S4
  eq := by rw [ocL]; rfl
  regs := by decide +kernel
  writes := by decide +kernel
  lo_lt := by decide
  win := by decide +kernel
  pool := by decide +kernel
  wrote := by decide +kernel

/-- The fixups' join after the wait, to `L608`. -/
def fixOut : OutCode where
  jt := jt
  cuts := joinCuts
  lo := 80
  lo_lt := by decide
  out := 3793
  fin := 3849
  sGpc := 4484
  sPoison := 5132
  sGpc2 := 4757
  sGpc3 := 4763
  sWake := 4522
  sPay := 5154
  sLock := 4477
  b0 := tJ.S0
  b1 := tJ.S1
  b2 := tJ.S2
  b3 := tJ.S3
  b4 := tJ.S4
  b5 := tJ.S5
  b6 := tJ.S6
  b7 := tJ.S7
  eq := by rw [tJ]; rfl
  b5_S := by decide +kernel
  win := by decide +kernel
  zero := by decide +kernel

/-- The count pass's join after the wait, to `L731`. -/
def cntOut : OutCode where
  jt := cjt
  cuts := cntJoinCuts
  lo := 128
  lo_lt := by decide
  out := 4024
  fin := 4567
  sGpc := 4539
  sPoison := 5159
  sGpc2 := 4769
  sGpc3 := 4775
  sWake := 4556
  sPay := 5169
  sLock := 4532
  b0 := tcJ.S0
  b1 := tcJ.S1
  b2 := tcJ.S2
  b3 := tcJ.S3
  b4 := tcJ.S4
  b5 := tcJ.S5
  b6 := tcJ.S6
  b7 := tcJ.S7
  eq := by rw [tcJ]; rfl
  b5_S := by decide +kernel
  win := by decide +kernel
  zero := by decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCall
