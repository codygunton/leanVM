module

public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The environment: `DBG_PROF` is not set

`execute_once` (`crates/prover/lean_vm_core/src/cpu/execute.rs`) looks up one environment variable on every run,
`std::env::var("DBG_PROF")`, and collects and prints a profile exactly when it is set. No proof covers the profile's
code. This module states the lookup of that one literal when the variable is not set:

- **the assumption**, `GetenvDbgProfSpec`: the C library's `getenv` at the 9 bytes `DBG_PROF` and a zero byte returns
  `0`. It is a fact about the process: nothing sets the variable before or during the run. The pinned assembly names
  none of `setenv`, `putenv`, `unsetenv` and `clearenv`, so only other code of the process could;
- **the lookup's contract**, `EnvVarDbgProfSpec`: `std::env::var::inner` at the key `DBG_PROF`. It is a statement about
  pinned code (`Code/Runtime/EnvVarInner.lean`, `Code/Runtime/Getenv0.lean`), to be proved and not assumed, from:
  - `GetenvDbgProfSpec`, the one external function that only this lookup needs;
  - `memcpy`'s contract (`MemcpySpec`), which copies the key to the stack.

The code also names `strlen` and `malloc` (the variable is set) and `RwLock`'s `read_contended` and
`wake_writer_or_readers` (another holder of `ENV_LOCK`); under `EnvVarPre` the run calls none of them.

Neither definition speaks of another key, `DBG_PROF_DUMP` among them, or of `DBG_PROF` when it is set. Neither is a
conjunct of `Contracts` or a premise of an end statement.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `std::env::var::inner`, the body of `std::env::var`. -/
def envVarLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std3env3var5inner"

/-- The 8 bytes of the key `DBG_PROF`. -/
def dbgProfKey : List UInt8 := [68, 66, 71, 95, 80, 82, 79, 70]

/-- `getenv(key)`'s precondition (RDI) at the key `DBG_PROF`, with `S` bytes of stack and the runtime at `σ`: the
runtime's (`RtPre`), the direction flag clear, RSP `8` modulo `16`; at RDI the key's 8 bytes and a zero byte, which do
not wrap around and are neither the runtime's nor on the call's stack. -/
def GetenvDbgProfPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    BytesAt m.dmem (reg m .rdi) (dbgProfKey ++ [0]) ∧ NoWrap (reg m .rdi) 9 ∧
    ∀ i < 9, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)

/-- **`DBG_PROF` is not set**, trusted: the C library's `getenv` at this key returns `0`. Memory changes on the scratch
stack and in the runtime's memory only; the live blocks are the same, and the hole is left alone. -/
def GetenvDbgProfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "getenv") (GetenvDbgProfPre rt S σ)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
      m'.df = false ∧ reg m' .rax = 0)

/-- **`ENV_LOCK` at the lookup's entry `m`**, with `S` bytes of stack and the runtime at `σ`: free (its state word is
`0`), its 12 bytes data memory that does not wrap around, apart from the runtime's GOT slots, and none of them on the
call's stack, the runtime's, or one of the bytes `R` (the call's arguments). A lock held for writing would make the
lookup wait. -/
def EnvLockAt [Kraken.Labels] (S : Nat) (σ : RtState) (R : BitVec 64 → Prop) (m : MachineData) : Prop :=
  WordAt m.dmem (addrOf envLockLabel) 4 0 ∧ Mapped m.dmem (addrOf envLockLabel) 12 ∧
    NoWrap (addrOf envLockLabel) 12 ∧ GotApart (addrOf envLockLabel) 12 ∧
    ∀ i < 12, ¬ scratchRet m S (addrOf envLockLabel + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf envLockLabel + BitVec.ofNat 64 i) ∧ ¬ R (addrOf envLockLabel + BitVec.ofNat 64 i)

/-- **The GOT slots that the lookup's code names besides `runtimeSyms`**, at its entry `m`: each holds the function that
the loader binds, does not wrap around, is apart from the result and from `ENV_LOCK`, and is neither on the call's
stack nor the runtime's. The loaded image's and the loader's. -/
def EnvSlots [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ l ∈ (["getenv", "strlen"] : List Label), SlotBound m l ∧ NoWrap (gotAddr l) 8 ∧
    Apart (reg m .rdi) 32 (gotAddr l) 8 ∧ Apart (addrOf envLockLabel) 12 (gotAddr l) 8 ∧
    ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (gotAddr l + BitVec.ofNat 64 i)

/-- `var::inner(res, key, len)`'s precondition (RDI, RSI, RDX) at the key `DBG_PROF`, with `S` bytes of stack and the
runtime at `σ`: the runtime's (`RtPre`), RSP `8` modulo `16`, the direction flag clear; RDX `8` and the key's 8 bytes at
RSI, which do not wrap around and are off the call's stack; the 32 bytes of the result at RDI data memory that does not
wrap around, apart from the runtime's GOT slots, and neither the runtime's nor on the call's stack; `ENV_LOCK` free and
apart from the rest (`EnvLockAt`); and the GOT slots (`EnvSlots`). -/
def EnvVarPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let res := reg m .rdi; let key := reg m .rsi
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ (reg m .rdx).toNat = 8 ∧
    BytesAt m.dmem key dbgProfKey ∧ NoWrap key 8 ∧
    (∀ i < 8, ¬ scratchRet m S (key + BitVec.ofNat 64 i)) ∧
    Mapped m.dmem res 32 ∧ NoWrap res 32 ∧ GotApart res 32 ∧
    (∀ i < 32, ¬ σ.own (res + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (res + BitVec.ofNat 64 i)) ∧
    EnvLockAt S σ (fun p ↦ InRange res 32 p ∨ InRange key 8 p) m ∧ EnvSlots S σ m

/-- **`Err(VarError::NotPresent)`**, from `m` to `m'`: the result's first two words are `1` and `2 ^ 64 - 1`, as the
pinned code stores them. Memory changes in these 16 bytes, on the scratch stack and in the runtime's memory only
(`RtPost`), so the result's last 16 bytes and `ENV_LOCK` are as they were. The runtime takes none of the 16 bytes
(`NoGift`), the live blocks are the same, and the hole is left alone. -/
def EnvVarPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPost rt S σ σ' (InRange res 16) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
    WordAt m'.dmem res 8 1 ∧ WordAt m'.dmem (res + 8#64) 8 (2 ^ 64 - 1)

/-- **The lookup of `DBG_PROF`** by `std::env::var::inner`, at every runtime state. -/
def EnvVarDbgProfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! envVarLabel) (EnvVarPre rt S σ)
    (fun m m' ↦ EnvVarPost rt S σ m m' ∧ m'.df = false)

end

end ProverAsm.Runtime
