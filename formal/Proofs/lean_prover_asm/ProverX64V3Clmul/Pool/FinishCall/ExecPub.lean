module

public import ProverX64V3Clmul.Pool.FinishCall.States
public meta import ProverX64V3Clmul.Pool.FinishCall.States
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.FinishSite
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

/-- The publication's cuts. -/
def pubCuts : List Nat := [3738, 3750, 3755, 3772, 3839, 4191, 4196, 4200]

/-- The frame, `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT` and the pool. -/
def pubS : SState :=
  initRo [1, 2, 3] [2456, 20, 12, 8, 640] [(.rsp, .ptr 0 8)]
    [(topologyLabel, 1), (poolLabel, 2), (globalPanicCountLabel, 3)] [] [(.load 2 0 8, 4, 0)]

/-- `pubS` with RBP the pool. -/
def pubR : SState :=
  initRo [1, 2, 3] [2456, 20, 12, 8, 640] [(.rsp, .ptr 0 8), (.rbp, .ptr 4 0)]
    [(topologyLabel, 1), (poolLabel, 2), (globalPanicCountLabel, 3)] [] [(.load 2 0 8, 4, 0)]

/-- The vtable of the fixups' job. -/
def fixVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.21"

/-- The job's words and the counters, as `pD` writes them. -/
def jobMem : List Write :=
  [⟨4, 0, 8, .bin .add .W64 (.load 4 0 8) (.lit 1)⟩, ⟨4, 256, 8, .lit 0⟩, ⟨4, 384, 8, .lit 0⟩,
    ⟨4, 128, 8, .lit 0⟩, ⟨4, 528, 8, .reg .rbx⟩, ⟨4, 520, 8, .label fixVt⟩,
    ⟨4, 512, 8, .ptr 0 712⟩]

end

set_option Elab.async false

sym_walk pA := run code jt pubCuts 3728 pubS
sym_walk pB := run code jt pubCuts 3738 pubS
sym_walk pC := run code jt pubCuts 3750 pubR
sym_walk pD := run code jt pubCuts 3755 pubR
sym_walk pE := run code jt pubCuts 3772 pubR
sym_walk pI := run code jt pubCuts 3839 pubS
sym_walk pW := run code jt pubCuts 4191 pubR
sym_walk pW1 := run code jt pubCuts 4196 pubR
sym_walk pW2 := run code jt pubCuts 4200 pubR

public section

/-- The inline test: `n < 2` or one thread. -/
def cN2 : SBool := .cmp .ult .W64 (.reg .rbx) (.lit 2)

def tSum : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)

def cT1 : SBool := .or (.cmp .ult .W64 tSum (.lit 1)) (.cmp .eq .W64 tSum (.lit 1))

/-- `POOL` not initialized. -/
def cPool : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 8 4) (.load 2 8 4)) (.lit 0)).not

theorem pA_eq : run code jt pubCuts 3728 pubS = some
    [⟨[(cN2, true)], pA.S0, .at 3839⟩, ⟨[(cT1, true), (cN2, false)], pA.S1, .at 3839⟩,
     ⟨[(cPool, true), (cT1, false), (cN2, false)], pA.S2,
       .call ProverAsm.Runtime.poolInitLabel 4459⟩,
     ⟨[(cPool, false), (cT1, false), (cN2, false)], pA.S3, .at 3738⟩] := by
  rw [pA]; rfl

theorem pA_S : pA.S0.reg .rsp = some (.ptr 0 8) ∧ pA.S0.mem = [] ∧
    keepsAll pA.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] = true ∧
    pA.S1.reg .rsp = some (.ptr 0 8) ∧ pA.S1.mem = [] ∧
    keepsAll pA.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] = true ∧
    pA.S3.reg .rsp = some (.ptr 0 8) ∧ pA.S3.mem = [] ∧
    keepsAll pA.S3 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] = true := by
  heavy_decide

/-- The lock free (its word `0`), and a panic in progress. -/
def cLock : SBool := .cmp .eq .W32 (.lit 0) (.load 4 536 4)

def cGpc : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 3 0 8) (.lit 1))
    (.bin .shl .W64 (.load 3 0 8) (.lit 1))) (.lit 0)).not

theorem pB_eq : run code jt pubCuts 3738 pubS = some
    [⟨[(cGpc, true), (cLock, true)], pB.S0,
       .call "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17is_zero_slow_path" 4471⟩,
     ⟨[(cGpc, false), (cLock, true)], pB.S1, .at 3750⟩,
     ⟨[(cLock, false)], pB.S2,
       .call "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended"
         4464⟩] := by
  rw [pB]; rfl

/-- The lock taken; RBP the pool; the frame's `80` the lock's address. -/
theorem pB_S1 : pB.S1.reg .rsp = some (.ptr 0 8) ∧ pB.S1.reg .rbp = some (.load 2 0 8) ∧
    pB.S1.mem = [⟨4, 536, 4, .lit 1⟩, ⟨0, 88, 8, .bin .add .W64 (.load 2 0 8) (.lit 536)⟩] ∧
    keepsAll pB.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] = true := by
  heavy_decide

/-- The lock poisoned. -/
def cPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 4 540 1))
    (.un (.zext .W8) .W32 (.load 4 540 1))) (.lit 0)).not

theorem pC_eq : run code jt pubCuts 3750 pubR = some
    [⟨[(cPoison, true)], pC.S0, .call "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed" 5110⟩,
     ⟨[(cPoison, false)], pC.S1, .at 3755⟩] := by
  rw [pC]; rfl

theorem pC_S1 : pC.S1.reg .rsp = some (.ptr 0 8) ∧ pC.S1.reg .rbp = some (.ptr 4 0) ∧
    pC.S1.mem = [] ∧
    keepsAll pC.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] =
      true := by
  heavy_decide

/-- No worker; more than one. -/
def cW0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 4 584 8) (.load 4 584 8)) (.lit 0)

def wBytes : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.load 4 584 8) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.load 4 584 8) (.lit 3)) (.lit 2))

def cMany : SBool := (SBool.cmp .eq .W64 wBytes (.lit 24)).not

theorem pD_eq : run code jt pubCuts 3755 pubR = some
    [⟨[(cW0, true)], pD.S0,
       .call "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail" 5118⟩,
     ⟨[(cMany, true), (cW0, false)], pD.S1, .at 4191⟩,
     ⟨[(cMany, false), (cW0, false)], pD.S1, .at 3772⟩] := by
  rw [pD]; rfl

/-- The job's words; RBX the workers' bytes. -/
theorem pD_S1 : pD.S1.reg .rsp = some (.ptr 0 8) ∧ pD.S1.reg .rbp = some (.ptr 4 0) ∧
    pD.S1.reg .rbx = some wBytes ∧ pD.S1.mem = jobMem ∧
    keepsAll pD.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] =
      true := by
  heavy_decide

theorem pE_eq : run code jt pubCuts 3772 pubR = some
    [⟨[], pE.S0, .call ProverAsm.Runtime.drainLabel 3776⟩] := by
  rw [pE]; rfl

/-- At `drain`: RDI the pool, the return address pushed. -/
theorem pE_S0 : pE.S0.reg .rsp = some (.ptr 0 0) ∧ pE.S0.reg .rdi = some (.ptr 4 0) ∧
    pE.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    keepsAll pE.S0 [.rbx, .r12, .r13, .r14, .r15] = true := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.FinishCall
