import ProverX64V3Clmul.Shim.ExecuteJoin.ClosedText
import ProverX64V3Clmul.Shim.ProveJoin.Returns
import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_prove` as a closed text

`ProveCorrect` takes no parameter. It is the counterpart of `ExecuteCorrect` (`Shim/ExecuteJoin/ClosedText.lean`): the process, the library's contracts, what the caller does between two calls,
the ends of an execution that are no return, and the first time at the return address are that file's, word for word. What a wrong prover could hide behind each end is said there.

What is Prove's own: the outcome (`ProveOutcome`), a buffer in bytes, the rate, more stack, and one end more, for a process with `2 ^ 56` threads (`ManyThreads`).
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Segments (eventsFit)
open ProverX64V3Clmul.DispKit (BackFrom Trace)

section
variable [Host] (p : Thread)

/-- **The linker's placement for Prove**: as for Execute, and four facts more on the objects that Prove's code names: a few labels are not at the address 0 and their objects do not wrap around (`link`), and three sections of the file
are where their labels are (`sections`: the prefix `"in"`, `KECCAK_HEAD`, and the table of `String`'s `fmt::Write`). -/
structure ProvePlacement : Prop extends Placement p where
  prove : ProverAsm.Contract.Prove.EntryImage.ProveLink
  sections : ∃ szs secs sp sq sv, ProverAsm.Contract.Prove.EntryImage.LayoutSecs szs secs sp sq sv

/-- **A proper call of `leanvm_prover_prove`** from the state `m`, where the prover keeps the bytes `K`:

- `valid`, `hints`, `input`: a valid input in memory; no instruction's hints look at more than `2 ^ 30 - 8` cells;
- `rate`: the rate is a 32-bit number. Another than 1 to 4 is refused with status 16;
- `output`, `wrap`: the output's struct, which names a buffer of `cap` bytes. With the capacity `0` its address is any, as the code touches no byte there;
- `align`, `flag`: the x86-64 calling convention;
- `outside`, `handlers`: the return address is not in the prover's own code, nor is it the entry of one of the functions of Rust and C that end the process;
- `thread`, `back`: as in `Proper`. The thread pointer of the calling thread is the host's, and the return address is no entry of the C library;
- `stack`, `room`: `n` bytes of stack: 128 KiB more than twice what the C library's functions take. A worker's stack has 68736 bytes more than these take, for the largest task, of the bus's leaves;
- `apart`: the input, the struct, the buffer and the stack do not overlap;
- `own`, `heap`: none of them is the C library's or kept by the prover, and no heap block is on the stack. -/
structure ProperProve (K : BitVec 64 → Prop) (σ : RtState) (a : Args) (m : MachineData) : Prop where
  valid : ValidInput a.x
  hints : eventsFit a.x.adv = true
  rate : a.x.rho < 2 ^ 32
  input : InputAt a.R m.dmem (reg m .rdi) a.x
  output : OutputAt m.dmem (reg m .rsi) a.buf a.cap 1
  wrap : NoWrap (reg m .rsi) 32
  align : (rspOf m).toNat % 16 = 8
  flag : m.df = false
  outside : ∀ f ∈ X64.proverFunctions ++ X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, retOf m ≠ Host.addrOf (k + i)
  handlers : ∀ l ∈ stopEntries, retOf m ≠ Kraken.label! l
  thread : m.fsBase = Host.tp
  back : ¬ Host.library.entry (retOf m)
  stack : StackOk m a.n
  room : 2 * p.rt.budget + 131072 ≤ a.n ∧ p.rt.budget + 68736 ≤ p.Sw
  apart : (∀ q, a.R q → ¬ InRange (reg m .rsi) 32 q ∧ ¬ InRange a.buf a.cap q ∧ ¬ scratchRet m a.n q) ∧
    (∀ q, InRange (reg m .rsi) 32 q → ¬ InRange a.buf a.cap q ∧ ¬ scratchRet m a.n q) ∧ ∀ q, InRange a.buf a.cap q → ¬ scratchRet m a.n q
  own : ∀ q, CallByte a.n 1 a.R a.buf a.cap m q → ¬ σ.own q ∧ ¬ K q
  heap : StackOffLive σ (rspOf m - BitVec.ofNat 64 a.n) (a.n + 8)

/-- **A proper return of the call from `m`** at the place `j` of the execution `r`. The fields are those of `Returned`, for Prove's outcome and a buffer in bytes. -/
structure ReturnedProve (K : BitVec 64 → Prop) (σ : RtState) (a : Args) (m : MachineData) (K' : BitVec 64 → Prop) (σ' : RtState) (r : Nat → MachineState) (j : Nat) : Prop where
  back : BackFrom m (r j)
  outcome : ProveOutcome a.x (reg m .rsi) a.buf a.cap (r j).data.dmem (status (r j).data)
  refused : status (r j).data = 4 → NoMemory r 0 j
  saved : ∀ g, calleeSaved g = true → reg (r j).data g = reg m g
  flag : (r j).data.df = false
  memory : SameOutside m.dmem (r j).data.dmem fun q ↦ OutRegion (reg m .rsi) a.buf a.cap 1 q ∨ InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q ∨ σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  mapped : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ K q → ((r j).data.dmem.get? q).isSome
  kept : ∀ q, K' q → K q ∨ σ.own q ∨ (m.dmem.get? q).isNone
  heap : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ K q) ∨ b ∈ σ'.live
  own : ∀ q, σ'.own q → σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  blocks : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  library : RtAt p.rt σ' (r j).data.dmem
  hole : HoleUnmapped (r j).data.dmem
  apart : ∀ q, K' q → ¬ σ'.own q

end

/-- **The bytes that no process maps are the C library's, and fixed as not mapped** (`Runtime.Fixes`): those of the hole from `2 ^ 62` to `2 ^ 63`, which no x86-64 processor addresses, and those of the lowest page, which Linux gives to no process. So no state of the library's model has data there. The
library's contracts do not say it. The thread pool's rule for a task that writes its worker's slot asks it of the hole at each dispatch. The model that one takes for the library has to own these bytes. Examples of such a process: `later_call`, `firstUse_call` and `first_call` in the package `prover_end`. -/
def NoProcessBytes (p : Thread) : Prop := ∀ q, InHole q ∨ q.toNat < 4096 → p.rt.Fixes q none

/-- No state of the library's model has data in the hole. -/
theorem NoProcessBytes.holeOff {p : Thread} (h : NoProcessBytes p) : HoleOff p.rt := fun σ d hi q hq ↦ by rw [(h q (.inl hq) σ d hi).2]; rfl

/-- **Each proper call of the code at `entry` is right**, as a call of Prove in the process of the thread `p`: as `CallsCorrect`, with the same words for the invariant `Ready` and for the ends, and with one end more: std ended the process, which has `2 ^ 56` threads or more (`ManyThreads`). No contract bounds their count, and no machine has so many. -/
def ProveCallsCorrect [Host] (p : Thread) (entry : Int64) : Prop :=
  ∃ Ready : RtState → (BitVec 64 → Prop) → MachineData → Prop,
    (∀ σ m, Started p σ m → Ready σ p.file m) ∧
    (∀ σ K m σ' m', Ready σ K m → Between p K σ m σ' m' → Ready σ' K m') ∧
    ∀ σ K m a, Ready σ K m → ProperProve p K σ a m →
      ∀ (r : Nat → MachineState) (e : BitVec 64), Trace r → r 0 = ⟨m, entry⟩ → KeepsOff p (retOf m) r e →
        ∃ j, NotLeft r j ∧ (End e r j ∨ ProverX64V3Clmul.Shim.ProveJoin.ManyThreads r j ∨ ∃ K' σ', ReturnedProve p K σ a m K' σ' r j ∧ Ready σ' K' (r j).data)

/-- **Functional correctness of `leanvm_prover_prove`**: on each host with the pinned code and its data, and for each thread with a C library that does what its contracts say, each proper call of it is right. In particular a call with status 0 has the proof of the specification,
`Input.proof`, in its buffer. What is said at `ExecuteCorrect` of its assumptions holds here too; so `Library` assumes that the allocator never hands out a block of `2 ^ 56` bytes or more (`LiveMapped`). -/
def ProveCorrect : Prop := ∀ [Host] (p : Thread), CodeLoaded → ProvePlacement p → Library p → NoProcessBytes p → ProveCallsCorrect p (Kraken.label! proveLabel)

end ProverAsm.Statement.Closed
