module

public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# C12.05: the frames of a worker's start, read from the placed code

The first fixed text `claimedStackBudgetAt` took every frame as a free number. Here `frameOf` reads a function's frame from its code:
the pushes and the `sub rsp` of its prologue, and the return address. The kernel reads it for the pinned functions that a
worker thread runs between the library's `thread_start` and a job: the start closure (`call_once` vtable shim), the pool's
loop (`__rust_begin_short_backtrace` of the pool's closure) and `drain`.

What the pinned program does not contain: the C library's frames below `thread_start`, `thread_start` itself (std's, not
ingested: `threadStartFrame` is a premise, `80` from the assembly), the job's trampoline (a parameter of each claim), and
what the C library takes from a thread's stack mapping: guard, thread-local storage, descriptor, alignment. Those are the
named premises of `StackHost`.
-/

namespace ProverAsm.Runtime.X64.Spawn

open Kraken.X64

@[expose] public section

/-- The frame of a function from its prologue: its pushes, its `sub rsp`, and the return address. -/
def frameOf : List Directive → Nat → Nat
  | .instr (.regular .W64 .W64 (.push _)) :: r, n => frameOf r (n + 8)
  | .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))) :: r, n => frameOf r (n + k.toNatClampNeg)
  | .label _ :: r, n => frameOf r n
  | _, n => n + 8

/-- `parallel::drain`: six pushes, `sub 24`, the return address. -/
theorem drain_frame : frameOf ProverX64V3Clmul.Pool.ParallelDrain.code 0 = 80 := by decide +kernel

/-- The start closure of a spawned thread (`call_once`'s vtable shim). -/
theorem startShim_frame : frameOf ProverX64V3Clmul.Pool.Closure0Closure1Shim.code 0 = 176 := by decide +kernel

/-- The pool's loop. -/
theorem poolLoop_frame : frameOf ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code 0 = 128 := by decide +kernel

/-- **What the host takes of a worker's stack mapping and what is not in the program.** `nominal` is the size asked of
`pthread_attr_setstacksize` (`MIN`, the default `2 MiB`, or `RUST_MIN_STACK`), `usable` the stack the worker's own frames get
inside it. -/
structure StackHost (nominal guard tls desc align usable threadStartFrame : Nat) : Prop where
  /-- The guard, the thread-local storage, the descriptor and the alignment come out of the mapping. -/
  mapping : usable + guard + tls + desc + align ≤ nominal
  /-- `thread_start`'s frame (std's; read from the assembly). -/
  threadStart : threadStartFrame = 80

/-- **The worker's frames between the library and a job**: `thread_start`, the start closure, the pool's loop and `drain`'s
modelled frame `drainFrame` (at least `drain`'s own). -/
def workerFrames (threadStartFrame : Nat) : Nat :=
  threadStartFrame + frameOf ProverX64V3Clmul.Pool.Closure0Closure1Shim.code 0 +
    frameOf ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code 0 + drainFrame

/-- The numbers: `80 + 176 + 128 + 128`. -/
theorem workerFrames_eq : workerFrames 80 = 512 := by
  unfold workerFrames; rw [startShim_frame, poolLoop_frame]; decide

/-- **The stack to ask for.** A job needing `Sw` bytes below its trampoline's frame, the trampoline's frame `tramp` and the
host's costs fit a mapping of `nominal` bytes exactly when `nominal` covers them: then the usable stack is the one that
holds `Sw`, the frames of `workerFrames` and the return address, and `StackHost` holds. With `nominal = 2 MiB` the host's costs
may be as large as `2 MiB - Sw - workerFrames - tramp - 8`. -/
theorem stackHost_of_nominal {Sw nominal guard tls desc align tramp : Nat}
    (h : Sw + workerFrames 80 + tramp + 8 + guard + tls + desc + align ≤ nominal) :
    ∃ usable, StackHost nominal guard tls desc align usable 80 ∧
      Sw + 80 + frameOf ProverX64V3Clmul.Pool.Closure0Closure1Shim.code 0 +
        frameOf ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code 0 + drainFrame + tramp + 8 ≤ usable :=
  ⟨Sw + workerFrames 80 + tramp + 8, ⟨by omega, rfl⟩, by unfold workerFrames; omega⟩

end

#guard_axioms drain_frame
#guard_axioms startShim_frame
#guard_axioms poolLoop_frame
#guard_axioms workerFrames_eq
#guard_axioms stackHost_of_nominal

end ProverAsm.Runtime.X64.Spawn
