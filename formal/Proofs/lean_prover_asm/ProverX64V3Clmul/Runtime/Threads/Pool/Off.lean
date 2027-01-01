import ProverX64V3Clmul.Runtime.Threads.Pool.Position
import ProverX64V3Clmul.Runtime.Threads.Pool.Park
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# A worker off its loop: its start and its parking (threads, step 2, POOL-SPLIT part 6)

`WorkerHyp.off` (`Pool/Position.lean`) asks, from the worker's start and from each parking (69), until it stands again
at 55, 66 or 195 and while it reaches no stop entry, that its steps keep the pool's two words and that it comes back
with the loop's RSP and the pool in R14. This file states what those paths start from:

- `ParkAt`: the worker at the parking (69) with the loop's registers and frame words: RSP `sp`, R14 the pool, RBX
  `syscall`'s address and RBP `__errno_location`'s (the GOT loads at 48, 49), R13 the generation remembered at
  `64(%rsp)` (`movq %r13, 64(%rsp)` at the spin's head, 57), `16(%rsp)` the address of `CURRENT`, `56(%rsp)` three
  times the worker's number (the index of its record in the pool's array), the direction flag clear. The pool's
  owner carries these through `WPos`; `worker_off` takes `ParkAt` at each parking;
- `ParkBackAt`: what the parking path gives back (POOL-SPLIT (c), PoolJoins' `ParkBack`): back at 66 or 195 R13 is
  the remembered generation, and at 195 R12 differs from it, R12 a generation value read on the view on the way;
  the path buffers no store to the generation;
- `StartOff`: the start's conclusion (`Start/Statement.lean`'s `StartSafeAt` with `F := WordByte p`) from the
  moment `n_s` the worker stands at `thread_start`'s entry, its loop RSP `sp0 − 376`, and no step of the worker
  before `n_s`.

The proofs (`worker_off`, `park_back_r13`, `off_foot`) are not written yet: see the handoff in the scratch directory
(`POOLOFF-HANDOFF.md`). The walks are `Pool/Park.lean`'s.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The worker at the parking** (69) of the loop at `k`, its state `st` on its view `d`: the loop's RSP `sp`, the
pool `p` in R14, RBX and RBP the addresses of `syscall` and `__errno_location`, R13 the word at `64(%rsp)`, the
address `cura` of `CURRENT` at `16(%rsp)` and `q56` (three times its number) at `56(%rsp)`, the direction flag clear. -/
def ParkAt (k : Nat) (sp p cura q56 : BitVec 64) (st : MachineState) (d : DataMem) : Prop :=
  st.pc = Host.addrOf (k + 69) ∧ rspOf st.data = sp ∧ reg st.data .r14 = p ∧
    reg st.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧
    WordAt d (sp + 64#64) 8 (reg st.data .r13).toNat ∧ WordAt d (sp + 16#64) 8 cura.toNat ∧
    WordAt d (sp + 56#64) 8 q56.toNat ∧ st.data.df = false

/-- The 8 bytes of the generation word. -/
def GenByte (p q : BitVec 64) : Prop := InRange p 8 q

/-- **What the parking path gives back**, from the parking at `n₀` (the thread `t₀` there) up to `m`, no stop
entry and no way back on the way: its steps buffer no store to the generation; back at `m + 1` R13 is as at `n₀`,
and back at 195 R12 differs from R13 and is the generation as read on the view at some `l` in `[n₀, m]`. -/
def ParkBackAt (k : Nat) (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i n₀ : Nat) (t₀ : Thr MachineState)
    (m : Nat) : Prop :=
  (Lift.IS r i m → ∀ e ∈ ((r.s (m + 1)).buf i).flatten, e ∈ ((r.s m).buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ GenByte p y.1) ∧
  (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ reg t.st.data .r13 = reg t₀.st.data .r13 ∧
    (t.st.pc = Host.addrOf (k + 195) → reg t.st.data .r12 ≠ reg t.st.data .r13 ∧
      ∃ l, n₀ ≤ l ∧ l ≤ m ∧
        reg t.st.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) p 8)))

/-- **The worker's start** (`StartSafeAt`'s conclusion for the pool's words): thread `i` takes no step before
`n_s`, stands there at `thread_start`'s entry with RSP `sp0` (its loop's RSP `sp0 − 376`), and from `n_s` its start is
safe up to every later moment, keeping the pool's two words. -/
def StartOff (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i : Nat) (sp0 tb wp t : BitVec 64) (x0 num : Nat)
    (n_s : Nat) : Prop :=
  (∀ m < n_s, ¬ Lift.IS r i m) ∧ ∀ M, n_s ≤ M → Start.StartSafeAt r i n_s (WordByte p) sp0 tb p wp t x0 num M

end

end ProverAsm.Threads.Pool
