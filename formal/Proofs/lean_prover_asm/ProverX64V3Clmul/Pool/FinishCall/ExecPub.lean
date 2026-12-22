module

public import ProverX64V3Clmul.Pool.FinishCall.States
public meta import ProverX64V3Clmul.Pool.FinishCall.States
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.FinishSite
public import ProverX64V3Clmul.Trace.Common
public meta import ProverX64V3Clmul.Trace.Common
import ProverAsm.Heavy

/-!
# The fixups' job's publication in `segments::run`, run by the symbolic executor (x86-64)

From `L583` (directive `3728`), with the task count `n` in RBX:

- `pA` (`3728`): fewer than two tasks or one thread, the inline path (`L606`, `3839`); else
  `POOL`'s initialization's test, then `L586` (`3738`);
- `pB` (`3738`): the dispatch lock's `cmpxchg` (from `0` to `1`; a lock taken goes to
  `lock_contended`), `GLOBAL_PANIC_COUNT`'s test, then `L588` (`3750`);
- `pC` (`3750`): the lock's poison byte's test (`unwrap_failed`), then `L589` (`3755`);
- `pD` (`3755`): the job's words (`data` the frame's `704`, the vtable, `n`), the counters to `0`,
  the epoch's increment, then the workers' wake (`L616`, `4191`) or, with one worker, `L591`
  (`3772`);
- `pE` (`3772`): `drain(pool)`;
- `pI` (`3839`): the inline call of the trampoline on `[0, n)`, unless the chunks are empty.

The walks start from `pubS`: region 0 the frame, region 1 `TOPOLOGY`, region 2 `POOL`, region 3
`GLOBAL_PANIC_COUNT` (all three read-only), region 4 the pool (`POOL`'s word), RBP the pool from
`3750` on.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel)

@[expose] public section

/-- The publication's cuts: `POOL`'s test (`3735`), `drain`'s call (`L591`, `3772`), the inline
path (`L606`, `3839`) and its end (`L608`, `3849`), the wake loop (`L616`, `4191`), a worker's head
(`L618`, `4200`), a parked started worker (`4207`), after the futex wake (`4219`). -/
def pubCuts : List Nat := [3735, 3772, 3839, 3849, 4191, 4200, 4207, 4219] ++ stopBlocks

/-- The job: region 0 the frame, region 1 `TOPOLOGY` (read-only). -/
def pubS : SState := initRo [1] [2456, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)]

/-- `POOL`'s test: region 0 the frame, region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`
(both read-only), region 3 the pool (`POOL`'s word). -/
def lockS : SState :=
  initRo [1, 2] [2456, 12, 8, 640] [(.rsp, .ptr 0 8)] [(poolLabel, 1), (globalPanicCountLabel, 2)]
    [] [(.load 1 0 8, 3, 0)]

/-- The frame alone. -/
def frS : SState := initRo [] [2456] [(.rsp, .ptr 0 8)]

/-- The wake loop's setup: region 0 the pool (RBP). -/
def wake0S : SState := initRo [0] [640] [(.rbp, .ptr 0 0)]

/-- A worker's head, R15 `24 (j - 1)`: region 0 worker `j` (R14 the workers' array). -/
def wakeS : SState := initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .r14) (.reg .r15), 0, -24)]

/-- A parked started worker: region 0 the frame, region 1 worker `j` (read-only), region 2 its
thread's parker word, region 3 `syscall`'s GOT slot (read-only). -/
def parkS : SState := initRo [1, 3] [2456, 24, 4, 8] [(.rsp, .ptr 0 8)] [(gotLabel "syscall", 3)] []
  [(.bin .add .W64 (.reg .r14) (.reg .r15), 1, -24), (.load 1 0 8, 2, -40)]

/-- The vtable of the fixups' job. -/
def fixVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.21"

end

set_option Elab.async false

sym_walk pA := run code jt pubCuts 3728 pubS
sym_walk pL := run code jt pubCuts 3735 lockS
sym_walk pE := run code jt pubCuts 3772 frS
sym_walk pI := run code jt pubCuts 3839 frS
sym_walk w0 := run code jt pubCuts 4191 wake0S
sym_walk wH := run code jt pubCuts 4200 wakeS
sym_walk wP := run code jt pubCuts 4207 parkS
sym_walk wO := run code jt pubCuts 4219 (init [])

@[expose] public section

/-! ## The job's head -/

/-- Fewer than two tasks. -/
def cN2 : SBool := .cmp .ult .W64 (.reg .rbx) (.lit 2)

/-- `num_threads()`. -/
def tSum : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)

/-- One thread or none. -/
def cT1 : SBool := .or (.cmp .ult .W64 tSum (.lit 1)) (.cmp .eq .W64 tSum (.lit 1))

/-- The registers the job's walks keep. -/
def pubKeep : List Reg64 :=
  [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem pA_eq : run code jt pubCuts 3728 pubS = some
    [⟨[(cN2, true)], pA.S0, .at 3839⟩, ⟨[(cT1, true), (cN2, false)], pA.S1, .at 3839⟩,
     ⟨[(cT1, false), (cN2, false)], pA.S1, .at 3735⟩] := by
  rw [pA]; rfl

theorem pA_S : pA.S0.reg .rsp = some (.ptr 0 8) ∧ pA.S0.mem = [] ∧ keepsAll pA.S0 pubKeep = true ∧
    pA.S1.reg .rsp = some (.ptr 0 8) ∧ pA.S1.mem = [] ∧ keepsAll pA.S1 pubKeep = true := by
  heavy_decide

/-! ## The lock and the job's words -/

/-- `POOL` not initialized. -/
def cPool : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not

/-- A panic in progress. -/
def cGpc : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The lock free (its word `0`). -/
def cLock : SBool := .cmp .eq .W32 (.lit 0) (.load 3 536 4)

/-- The lock poisoned. -/
def cPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
    (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not

/-- No worker. -/
def cW0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)

/-- The workers' bytes, `24` per worker. -/
def wBytes : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))

/-- More than one worker. -/
def cMany : SBool := (SBool.cmp .eq .W64 wBytes (.lit 24)).not

/-- What `pL` writes: the epoch, the counters, the job's words, the lock, the lock's address in the
frame. -/
def jobMem : List Write :=
  [⟨3, 0, 8, .bin .add .W64 (.load 3 0 8) (.lit 1)⟩, ⟨3, 256, 8, .lit 0⟩, ⟨3, 384, 8, .lit 0⟩,
    ⟨3, 128, 8, .lit 0⟩, ⟨3, 528, 8, .reg .rbx⟩, ⟨3, 520, 8, .label fixVt⟩, ⟨3, 512, 8, .ptr 0 712⟩,
    ⟨3, 536, 4, .lit 1⟩, ⟨0, 88, 8, .bin .add .W64 (.load 1 0 8) (.lit 536)⟩]

theorem pL_eq : run code jt pubCuts 3735 lockS = some
    [⟨[(cPool, true)], pL.S0, .at 4456⟩,
     ⟨[(cGpc, true), (cLock, true), (cPool, false)], pL.S1, .at 4468⟩,
     ⟨[(cPoison, true), (cGpc, false), (cLock, true), (cPool, false)], pL.S2, .at 5099⟩,
     ⟨[(cW0, true), (cPoison, false), (cGpc, false), (cLock, true), (cPool, false)], pL.S3, .at 5111⟩,
     ⟨[(cMany, true), (cW0, false), (cPoison, false), (cGpc, false), (cLock, true), (cPool, false)],
       pL.S4, .at 4191⟩,
     ⟨[(cMany, false), (cW0, false), (cPoison, false), (cGpc, false), (cLock, true), (cPool, false)],
       pL.S4, .at 3772⟩,
     ⟨[(cLock, false), (cPool, false)], pL.S5, .at 4460⟩] := by
  rw [pL]; rfl

/-- The job published; RBP the pool, RBX the workers' bytes. -/
theorem pL_S4 : pL.S4.reg .rsp = some (.ptr 0 8) ∧ pL.S4.reg .rbp = some (.load 1 0 8) ∧
    pL.S4.reg .rbx = some wBytes ∧ pL.S4.mem = jobMem ∧
    keepsAll pL.S4 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] = true := by
  heavy_decide

/-- R13 the dispatch lock's "was panicking" flag, `0`. -/
theorem pL_r13 : pL.S4.reg .r13 = some (.lit 0) := by
  heavy_decide

/-- The job's writes: the frame (its word at `80`) and the pool. -/
theorem pL_W : ProverX64V3Clmul.Trace.writesIn [0, 3] pL.S4 = true := by
  heavy_decide

/-! ## `drain`'s call and the inline path -/

theorem pE_eq : run code jt pubCuts 3772 frS = some
    [⟨[], pE.S0, .call ProverAsm.Runtime.drainLabel 3776⟩] := by
  rw [pE]; rfl

/-- At `drain`: RDI the pool (RBP), the return address pushed. -/
theorem pE_S0 : pE.S0.reg .rsp = some (.ptr 0 0) ∧ pE.S0.reg .rdi = some (.reg .rbp) ∧
    pE.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ keepsAll pE.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  heavy_decide

/-- The call's push: the frame's return slot. -/
theorem pE_W : ProverX64V3Clmul.Trace.writesIn [0] pE.S0 = true := by
  heavy_decide

/-- The chunks empty: the width above the last index. -/
def cEmpty : SBool := .and (.not (.cmp .ult .W64 (.reg .r15) (.reg .r14)))
  (.not (.cmp .eq .W64 (.reg .r15) (.reg .r14)))

theorem pI_eq : run code jt pubCuts 3839 frS = some
    [⟨[(cEmpty, true)], pI.S0, .at 3849⟩,
     ⟨[(cEmpty, false)], pI.S1, .call ProverAsm.Runtime.finishFixupsTrampoline 3847⟩] := by
  rw [pI]; rfl

theorem pI_S : pI.S0.reg .rsp = some (.ptr 0 8) ∧ pI.S0.mem = [] ∧
    keepsAll pI.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧
    pI.S1.reg .rsp = some (.ptr 0 0) ∧ pI.S1.reg .rdi = some (.ptr 0 712) ∧
    pI.S1.reg .rsi = some (.lit 0) ∧ pI.S1.reg .rdx = some (.reg .rbx) ∧
    pI.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ keepsAll pI.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  heavy_decide

/-- The inline call's push: the frame's return slot. -/
theorem pI_W : ProverX64V3Clmul.Trace.writesIn [0] pI.S1 = true := by
  heavy_decide

/-! ## The wake loop -/

theorem w0_eq : run code jt pubCuts 4191 wake0S = some [⟨[], w0.S0, .at 4200⟩] := by
  rw [w0]

/-- The workers' array in R14, RBX `24 (T - 1)`, R15 `0`. -/
theorem w0_S0 : w0.S0.reg .rbx = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rbx)) ∧
    w0.S0.reg .r14 = some (.load 0 576 8) ∧ w0.S0.reg .r15 = some (.lit 0) ∧ w0.S0.mem = [] ∧
    w0.S0.reg .rbp = some (.ptr 0 0) ∧ keepsAll w0.S0 [.rsp, .r12, .r13] = true := by
  heavy_decide

/-- Past the last worker. -/
def cEnd : SBool := .cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 24) (.reg .r15))

/-- Worker `j` not parked. -/
def cParked : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 0 16 1)) (.un (.zext .W8) .W32 (.load 0 16 1)))
    (.lit 0)

/-- Worker `j` not started. -/
def cStarted : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0)).not

theorem wH_eq : run code jt pubCuts 4200 wakeS = some
    [⟨[(cEnd, true), (cParked, true)], wH.S0, .at 3772⟩,
     ⟨[(cEnd, false), (cParked, true)], wH.S0, .at 4200⟩,
     ⟨[(cEnd, true), (cStarted, true), (cParked, false)], wH.S1, .at 3772⟩,
     ⟨[(cEnd, false), (cStarted, true), (cParked, false)], wH.S1, .at 4200⟩,
     ⟨[(cStarted, false), (cParked, false)], wH.S2, .at 4207⟩] := by
  rw [wH]; rfl

/-- The registers the wake loop keeps. -/
def wakeKeep : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14]

theorem wH_S : wH.S0.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧ wH.S0.mem = [] ∧
    keepsAll wH.S0 wakeKeep = true ∧
    wH.S1.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧ wH.S1.mem = [] ∧
    keepsAll wH.S1 wakeKeep = true ∧ wH.S2.mem = [] ∧ keepsAll wH.S2 (.r15 :: wakeKeep) = true := by
  heavy_decide

/-- The parker word was not `-1`: no futex wake. -/
def cOld : SBool := (SBool.cmp .eq .W32 (.load 2 0 4) (.lit 18446744073709551615)).not

theorem wP_eq : run code jt pubCuts 4207 parkS = some
    [⟨[(cEnd, true), (cOld, true)], wP.S0, .at 3772⟩,
     ⟨[(cEnd, false), (cOld, true)], wP.S0, .at 4200⟩,
     ⟨[(cOld, false)], wP.S1, .callAt (.load 3 0 8) 4219⟩] := by
  rw [wP]; rfl

theorem wP_S : wP.S0.reg .rsp = some (.ptr 0 8) ∧
    wP.S0.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧ wP.S0.mem = [⟨2, 0, 4, .lit 1⟩] ∧
    keepsAll wP.S0 [.rbx, .rbp, .r12, .r13, .r14] = true ∧
    wP.S1.reg .rsp = some (.ptr 0 0) ∧ wP.S1.reg .rdi = some (.lit 202) ∧
    wP.S1.reg .rdx = some (.lit 129) ∧ wP.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨2, 0, 4, .lit 1⟩] ∧
    keepsAll wP.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  heavy_decide

/-- The exchange writes the parker word; the futex wake's call, the return slot too. -/
theorem wP_W : ProverX64V3Clmul.Trace.writesIn [2] wP.S0 = true ∧
    ProverX64V3Clmul.Trace.writesIn [0, 2] wP.S1 = true := by
  heavy_decide

theorem wO_eq : run code jt pubCuts 4219 (init []) = some
    [⟨[(cEnd, true)], wO.S0, .at 3772⟩, ⟨[(cEnd, false)], wO.S0, .at 4200⟩] := by
  rw [wO]; rfl

theorem wO_S : wO.S0.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧ wO.S0.mem = [] ∧
    keepsAll wO.S0 wakeKeep = true := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.FinishCall
