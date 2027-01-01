import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# A thread's start: the statement (threads, C12.09)

`StartSafe` is the safety form of `drain_safe` for a pool worker's start: thread `i` enters `thread_start` with the
box that the pool's setup made (`StartBox`) and its thread-locals as a new thread has them (`FreshTls`); the other
threads keep the rely `R` on its view. Then at every moment `M` the thread is still in its start and can step
(`RunsAt`), or it came, at some moment up to `M`, to one of the named ends of `StartEnd`, its steps up to there
writing no byte of `F` and meeting `Atomic`'s clauses:

- `refused`: a thread-local key could not be made or set (`Spawn.StartRefused`: `key::unix::fail` after a failed
  `pthread_setspecific` or `pthread_key_delete`, or the message on keys after a failed `pthread_key_create`);
- `alloc`: an allocation failed (`handle_alloc_error`: the thread-local destructors' list grows in `register`);
- `ready`: the first generation load of the pool's loop (`Closure0Closure1Closure12`, directive 51, asm 233803),
  with RSP `sp - 376`, R14 the pool `p`, R13 `0`, and on the thread's view `WORKER_ID` its number, `IN_TASK` `1`,
  `CURRENT` the handle `t` plus `16`, the worker's entry of the workers' array holding `t` with its `Once` word `0`,
  the handle's strong count `c + 2` for some `c ≤ x0`, and std's `DTORS` key not `0`.

Every thread-local word is read through ONE accessor, `blockOf tb o`: the thread's block of thread-local storage
`tb` (its `Thr.tb`, what `__tls_get_addr` returns) plus the variable's `@DTPOFF` `o`.

The proof is OPEN (`HANDOFF.md`, "A thread's start"). It composes the walks of `Start/*`: `thread_start`
(`ThreadStart.lean`, the call through the vtable `Call68.lean`), `LazyKey::lazy_init` (`LazyInit.lean`,
`LazyCas.lean`), the shim and the spawn hooks (`Hooks.lean`: the vector of hooks is empty, `StartBox.cap`,
`StartBox.len`), and the pool's loop head (`Walks.lean`), with the library's calls at their cuts.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **A thread-local variable's address**: the thread's block `tb` plus the variable's `@DTPOFF` `o`. -/
def blockOf (tb o : BitVec 64) : BitVec 64 := tb + o

/-- std's thread id `ID`'s `@DTPOFF` label. -/
def startIdDtpoffLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"

/-- **The box a worker starts with**, in the memory `d`: `pthread_create`'s argument `box` (std's
`Box<ThreadInit>`, made by the pool's setup) holds the handle `t` (the `Thread`'s `ArcInner`), the closure's data
`dp` and the pool's vtable for a worker's closure (`startVtableLabel`, whose `call_once` slot the image gives:
`ThreadImage`). The closure's data holds the vector of spawn hooks to run, empty (capacity and length `0`: the program
installs no spawn hook), no spawn hooks (`0`), the pool `p` and the worker's number `num`. -/
structure StartBox [Kraken.Labels] (d : DataMem) (box t dp p : BitVec 64) (num : Nat) : Prop where
  handle : WordAt d box 8 t.toNat
  data : WordAt d (box + 8#64) 8 dp.toNat
  vtable : WordAt d (box + 16#64) 8 (addrOf startVtableLabel).toNat
  cap : WordAt d dp 8 0
  len : WordAt d (dp + 16#64) 8 0
  hooks : WordAt d (dp + 24#64) 8 0
  pool : WordAt d (dp + 32#64) 8 p.toNat
  num : WordAt d (dp + 40#64) 8 num

/-- **A new thread's thread-locals**, as the loader copies `.tdata` into its block `tb`: `CURRENT` and `ID` `0`, and
`SPAWN_HOOKS` empty, its state byte `1` (its destructor not registered yet). -/
def FreshTls [Kraken.Labels] (d : DataMem) (tb : BitVec 64) : Prop :=
  WordAt d (blockOf tb (addrOf currentDtpoffLabel)) 8 0 ∧ WordAt d (blockOf tb (addrOf startIdDtpoffLabel)) 8 0 ∧
    WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel)) 8 0 ∧
    WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel) + 8#64) 1 1

/-- **How a worker's start ends**, at the state `st` (the thread's state on its view); `sp` its RSP at
`thread_start`'s entry, `tb` its block of thread-local storage, `p` the pool, `wp` the workers' array, `t` its handle,
`x0` the handle's strong count at the start, `num` its number. -/
inductive StartEnd [Host] (sp tb p wp t : BitVec 64) (x0 num : Nat) (st : MachineState) : Prop
  | refused (at_ : Spawn.StartRefused st)
  | alloc (at_ : st.pc = Kraken.label! handleAllocErrorLabel)
  | ready {k : Nat} (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k)
      (at_ : st.pc = Host.addrOf (k + 51)) (rsp : rspOf st.data = sp - 376#64) (pool : reg st.data .r14 = p)
      (r13 : reg st.data .r13 = 0#64)
      (id : WordAt st.data.dmem (blockOf tb (addrOf workerIdDtpoffLabel)) 8 num)
      (inTask : WordAt st.data.dmem (blockOf tb (addrOf inTaskDtpoffLabel)) 1 1)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (t + 16#64).toNat)
      (entry : WordAt st.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 t.toNat)
      (once : WordAt st.data.dmem (onceAddr wp num) 4 0)
      (count : ∃ c ≤ x0, WordAt st.data.dmem t 8 (c + 2))
      (dtors : ¬ WordAt st.data.dmem (addrOf dtorsKeyLabel) 8 0)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Thread `i`'s start, entered at `n`, up to `M`**: it runs at `M` (`RunsAt`), or it came to an end of
`StartEnd` at some `n'` up to `M`, its steps up to there having kept `F` and met `Atomic`'s clauses. -/
def StartSafeAt (r : Run (arch lib Call Spawn)) (i n : Nat) (F : BitVec 64 → Prop)
    (sp tb p wp t : BitVec 64) (x0 num M : Nat) : Prop :=
  DrainWalk.RunsAt r i n (F := F) M ∨ ∃ n', n ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧ Lift.AtomOn r i n n n' ∧
    ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      StartEnd sp tb p wp t x0 num (view t'.st ((r.s n').view (arch lib Call Spawn) i))

variable (lib Call Spawn) in
/-- **The start's statement** (`start_safe`'s shape), the pool's threads at `L`, the runtime's stack budget `rt`, the
library's states from which the thread's calls start `Lg`, the rely `R` of the thread's view and what it writes not `F`:
as `DrainEnds`, it holds of a library that owns none of the threads' own bytes (`OwnApart`, `ThreadsOwn L`), with `L`
tied to the real threads (`ThreadsAt`, `ErrnoCalls`). In every run, a thread `i` that stands at `thread_start`'s
entry at `n` (its block `tb`, RSP `sp`, RDI the box `box`), with the box (`StartBox`), its thread-locals
(`FreshTls`) and the image's words (`ThreadImage`) on its view, the handle's strong count `x0`, and the others keeping
`R` on its view from `n` to `M` (`KeepOn`), the library's state in `Lg` at each moment, is at `StartSafeAt` at `M`. -/
def StartSafe (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (Lg : G → Prop)
    (R : DataMem → DataMem → Prop) (F : BitVec 64 → Prop) : Prop :=
  ThreadsAt lib Call Spawn L S0 → ErrnoCalls rt Call L.errnoOff → OwnApart Call (ThreadsOwn L) →
  ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → r.Fair → (∀ k, Lg (r.s k).lib) →
  ∀ i n M (t0 : Thr MachineState) (box tp dp p wp : BitVec 64) (x0 num : Nat), n ≤ M →
    (r.s n).thr i = some t0 → t0.mode = .run →
    t0.st.pc = Kraken.label! "_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start" →
    reg t0.st.data .rdi = box →
    StartBox ((r.s n).view (arch lib Call Spawn) i) box tp dp p num →
    FreshTls ((r.s n).view (arch lib Call Spawn) i) t0.tb →
    ThreadImage ((r.s n).view (arch lib Call Spawn) i) →
    WordAt ((r.s n).view (arch lib Call Spawn) i) tp 8 x0 →
    WordAt ((r.s n).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat →
    Lift.KeepOn r i F R n n M →
    StartSafeAt r i n F (rspOf t0.st.data) t0.tb p wp tp x0 num M

end

end ProverAsm.Threads.Start
