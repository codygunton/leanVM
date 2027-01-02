module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02

/-!
# The ends of the thread pool's setup that are no return

`PoolInitSpec` (`Setup.lean`) says that the setup returns with the pool ready, or comes to an end of `PoolInitEnd`. Each end has a name. `thread`, `attr`, `ids` and `capacity` have their cause too. For a cause
in the C library that is a call that a possible run from the setup's entry makes, with the value that it returned (`Answered`). `alloc` and `dtor` name `Host.refuses`, which is a cause only at a host whose `refuses`
is a fact of the run. `start` has no cause.

A place in the pinned code is a number of a directive: the closure of `pool()` that makes the threads is `Pool.ParallelPoolClosure02`, its first directive at `k`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `alloc::handle_alloc_error`'s label. -/
def handleAllocErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

/-- `alloc::raw_vec::capacity_overflow`. -/
def X64.PoolInit.capacityOverflowLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow"

/-- `std::thread::ThreadId::new::exhausted`. -/
def X64.PoolInit.idExhaustedLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new9exhausted"

/-- std's counter of the thread ids. -/
def X64.PoolInit.threadIdCounterLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER"

/-- std's `key::unix::fail`, which reports that a pthread key could not be used and aborts. -/
def Spawn.keyFailLabel : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local3key4unix4fail"

/-- `<Stderr as Write>::write_fmt`, which prints a message. -/
def Spawn.stderrFmtLabel : Label :=
  "_RNvYNtNtNtNtCs8ZKwes1zzDd_3std3sys5stdio4unix6StderrNtNtNtCskADBYZwJmSU_4core2io5write5Write9write_fmtBa_"

/-- The message "fatal runtime error: out of TLS keys, aborting", after a failed `pthread_key_create`. -/
def Spawn.noKeysMessageLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.461"

/-- The message "fatal runtime error: assertion failed: key as usize != KEY_SENTVAL, aborting", after two keys that are both `0`. -/
def Spawn.zeroKeyMessageLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.180"

/-- **A new thread could not make or set its thread-local key**: its start is at the function that reports a failed `pthread_setspecific` or `pthread_key_delete`, or at the
one that prints a message, called with one of the two messages on keys (its address in RSI). So the same function with another message is not meant.
**Or the process is at `abort`** (`LibAbort`): the library answers so in a call that records a destructor of the thread (glibc does so when it gets no memory for the record). Neither the call nor a refused request is
part of this end: it says only that the process is at `abort`, and does not exclude that std aborted first. -/
def Spawn.StartRefused [Kraken.Labels] (st : MachineState) : Prop :=
  st.pc = Kraken.label! keyFailLabel ∨
    (st.pc = Kraken.label! stderrFmtLabel ∧ (reg st.data .rsi = addrOf noKeysMessageLabel ∨ reg st.data .rsi = addrOf zeroKeyMessageLabel)) ∨
    LibAbort st

/-- **One step can lead from `a` to `b`**: `b` is in each set that the step surely reaches. -/
def _root_.ProverX64V3Clmul.DispKit.StepTo [Host] (exe : Executable) (a b : MachineState) : Prop := ∀ Q : MachineState → Prop, Host.stepOn exe a Q → Q b

/-- **One modeled execution**: from each state that can step, the next one is one of its next states; a state that can not step stays. -/
def _root_.ProverX64V3Clmul.DispKit.Trace [Host] (t : Nat → MachineState) : Prop :=
  ∀ n, ((∃ Q, Host.step (t n) Q) ∧ ProverX64V3Clmul.DispKit.StepTo Host.exe (t n) (t (n + 1))) ∨ ((¬ ∃ Q, Host.step (t n) Q) ∧ t (n + 1) = t n)

/-- **`r` is a return of the call entered with `c`**: at its return address, with RSP 8 above. -/
def _root_.ProverX64V3Clmul.DispKit.BackFrom (c : MachineData) (r : MachineState) : Prop := r.pc = retOf c ∧ rspOf r.data = rspOf c + 8#64

/-- **A possible run from `s0` calls the C library's function `l`**, from the call that returns to `e`: at `c`. -/
def CallsAt [Host] (s0 : MachineState) (l : Label) (e : Int64) (c : MachineState) : Prop :=
  Reaches s0 c ∧ c.pc = Kraken.label! l ∧ retOf c.data = e

/-- **The C library's function `l` returned a code that meets `C` on a possible run from `s0` to `st`**: the run makes the call of `l` that returns to `e`, comes to its return with
the code in EAX, and goes on to `st`. -/
def Answered [Host] (s0 : MachineState) (l : Label) (e : Int64) (C : BitVec 32 → Prop) (st : MachineState) : Prop :=
  ∃ c r, CallsAt s0 l e c ∧ Reaches c r ∧ r.pc = e ∧ rspOf r.data = rspOf c.data + 8#64 ∧ C ((reg r.data .rax).setWidth 32) ∧ Reaches r st

/-- **The ends of `POOL`'s setup that are no return**, for the setup entered at `s0`:

- `alloc`: the code is at a handler for a failed allocation. The end names `Host.refuses`; it does not show the request;
- `thread`: no thread was made: `pthread_create` returned an error, or `pthread_attr_setstacksize` did so again for the rounded stack size;
- `attr`: std's assertion on `pthread_attr_init`, on `pthread_attr_setstacksize` (an error other than `EINVAL`, 22) or on `pthread_attr_destroy` failed;
- `ids`: std has no thread id left: its counter is `2 ^ 64 - 1`;
- `start`: a new thread could not make or set its thread-local key, or the process is at `abort` (glibc ends it there when it gets no memory to record a destructor of that thread);
- `dtor`: at a call of `__cxa_thread_atexit_impl` on the run, for a destructor of the calling thread, the library answered with `abort` in this call (glibc does so when it gets no memory for the record);
- `capacity`: `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.

In `thread`, `attr` and `ids` the state is where the code has just seen it, and nothing is said of what follows. **Not proved, by reading**: after `thread` the closure prints a message and
calls `std::process::abort` (`pool` in `crates/prover/parallel/src/lib.rs`), after `attr` and `ids` std panics, and after `start` std aborts. So the setup does not return to its caller after any of
them. If another thread of the process holds `stderr`'s lock, the message waits for it.

`alloc` and `dtor` name `Host.refuses`: it is a cause only at a host whose `refuses` is a fact of the run. `start` names no cause at all: the calls of the new thread are no steps of the run from `s0`. The state is one that the
contract of `pthread_create` allows as an end for the call at `c`. -/
inductive PoolInitEnd [Host] (s0 st : MachineState) : Prop
  | alloc (at_ : (st.pc = Kraken.label! handleAllocErrorLabel ∨ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0)) ∧ Host.refuses)
  | thread {k : Nat} (code : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k)
      (at_ : (st.pc = Host.addrOf (k + 675) ∧ Answered s0 "pthread_create" (Host.addrOf (k + 491)) (· ≠ 0#32) st) ∨
        (st.pc = Host.addrOf (k + 700) ∧ Answered s0 "pthread_attr_setstacksize" (Host.addrOf (k + 482)) (· ≠ 0#32) st))
  | attr {k : Nat} (code : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k)
      (at_ : (st.pc = Host.addrOf (k + 646) ∧ Answered s0 "pthread_attr_init" (Host.addrOf (k + 443)) (· ≠ 0#32) st) ∨
        (st.pc = Host.addrOf (k + 657) ∧ Answered s0 "pthread_attr_setstacksize" (Host.addrOf (k + 469)) (fun v ↦ v ≠ 0#32 ∧ v ≠ 22#32) st) ∨
        (st.pc = Host.addrOf (k + 694) ∧ Answered s0 "pthread_attr_destroy" (Host.addrOf (k + 496)) (· ≠ 0#32) st))
  | ids {k : Nat} (code : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k) (at_ : st.pc = Kraken.label! X64.PoolInit.idExhaustedLabel)
      (call : retOf st.data = Host.addrOf (k + 630)) (used : WordAt st.data.dmem (addrOf X64.PoolInit.threadIdCounterLabel) 8 18446744073709551615)
  | start {k : Nat} {c : MachineState} (code : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k)
      (call : CallsAt s0 "pthread_create" (Host.addrOf (k + 491)) c) (at_ : Spawn.StartRefused st)
  | dtor {c : MachineState} (call : Reaches s0 c) (entry : c.pc = Kraken.label! "__cxa_thread_atexit_impl") (handle : reg c.data .rdx = addrOf dsoHandleWordLabel)
      (at_ : DtorNoMemory c.data st)
  | capacity {T : Nat} (at_ : st.pc = Kraken.label! X64.PoolInit.capacityOverflowLabel) (many : 2 ^ 63 ≤ 24 * T) (topo : TopologyAt T st.data.dmem)

end

end ProverAsm.Runtime
