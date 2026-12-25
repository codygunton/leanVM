module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The environment: `DBG_PROF` unset

`execute_once` (`crates/prover/lean_vm_core/src/cpu/execute.rs`, `execute_once`) reads the
environment variable `DBG_PROF` once per run, `std::env::var("DBG_PROF").is_ok()`, and turns the
per-pc profile on exactly when the lookup returns `Ok`. The profile's code (its counts, the sort of
`(String, u64)`, `fs::write` when `DBG_PROF_DUMP` is also set, the prints to standard error) has
no proof. The end statements assume instead that `DBG_PROF` is unset throughout execution: every
lookup of that literal key returns `Err(VarError::NotPresent)`, so the profile is off.

The assumption is the contract of `std::env::var`'s body on that key, `std::env::var::inner(res,
key, len)` (RDI the 32-byte `Result<String, VarError>`, RSI and RDX the key's bytes and their
count), at every call and every runtime state (`EnvVarDbgProfSpec`):

- **progress**: the call returns (std's `ENV_LOCK` read lock taken and released, libc's `getenv`
  finds no `DBG_PROF`), if `ENV_LOCK` is free at the call: a lock held for writing makes it wait for ever. The lock is
  the program's static, so the runtime's invariant cannot say it, and the precondition does;
- **result**: `Err(VarError::NotPresent)`, the tag word `1` and the niche word `2 ^ 63` (the first
  `String` capacity above `isize::MAX`, which `NotPresent` takes);
- **frame**: memory changes in the result's 32 bytes, the scratch stack and the runtime's memory
  only (`RtPost`, the result the write set), the runtime takes no byte of the result (`NoGift`);
- **preservation**: the runtime's invariant, its GOT slots and the live blocks (`RtPost`), the live
  blocks unchanged, the hole left alone (`HoleKept`), the direction flag clear.

The environment is libc's memory (`environ` and its strings), so a runtime whose invariant states
that `DBG_PROF` is absent models it, and every write of the prover keeps it (`Runtime.inv_frame`).
It holds throughout only if no code of the process sets the environment: the pinned prover's
image calls none of `setenv`, `putenv`, `unsetenv`, `clearenv`, `std::env::set_var` or
`std::env::remove_var` (a check on the pinned image, `TCB-runtime.md`).

Nothing is stated about any other key, `DBG_PROF_DUMP` among them, or about `DBG_PROF` set.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `std::env::var::inner`, `std::env::var`'s body. -/
def envVarLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std3env3var5inner"

/-- The key `DBG_PROF`'s 8 bytes. -/
def dbgProfKey : List UInt8 := [68, 66, 71, 95, 80, 82, 79, 70]

/-- **std's `ENV_LOCK` at a lookup's entry `m`** (a fact each call site proves, from the entry's `StaticsOk` and the
frames in between), with `S` bytes of stack and the runtime at `σ`: free (its state word
`0`), its 12 bytes data memory that does not wrap around, apart from the runtime's GOT slots, off the stack and the
return address, and none of the runtime's memory or of the bytes `R` (the call's arguments). The lookup adds `1` to the
word, calls `getenv`, reads the poison byte at `8` and takes the `1` back; a lock held for writing would make it wait
for ever. -/
def EnvLockAt [Kraken.Labels] (S : Nat) (σ : RtState) (R : BitVec 64 → Prop) (m : MachineData) : Prop :=
  WordAt m.dmem (addrOf envLockLabel) 4 0 ∧ Mapped m.dmem (addrOf envLockLabel) 12 ∧
    NoWrap (addrOf envLockLabel) 12 ∧ GotApart (addrOf envLockLabel) 12 ∧
    ∀ i < 12, ¬ scratchRet m S (addrOf envLockLabel + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf envLockLabel + BitVec.ofNat 64 i) ∧ ¬ R (addrOf envLockLabel + BitVec.ofNat 64 i)

/-- `var::inner(res, key, len)`'s precondition on the key `DBG_PROF`, with the runtime at `σ` and
`S` bytes of stack: the runtime's (`RtPre`), RSP `8` modulo `16` (System V), the direction flag
clear; RDX `8` and the key's 8 bytes at RSI, not wrapping around and off the call's stack; the
result's 32 bytes at RDI data memory that does not wrap around, apart from the runtime's GOT slots,
none of them the runtime's or the call's stack; and std's `ENV_LOCK` free and off the rest
(`EnvLockAt`). The lookup restores the word it takes, so `EnvVarPost`'s frame keeps it. -/
def EnvVarPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let res := reg m .rdi; let key := reg m .rsi
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ (reg m .rdx).toNat = 8 ∧
    BytesAt m.dmem key dbgProfKey ∧ NoWrap key 8 ∧
    (∀ i < 8, ¬ scratchRet m S (key + BitVec.ofNat 64 i)) ∧
    Mapped m.dmem res 32 ∧ NoWrap res 32 ∧ GotApart res 32 ∧
    (∀ i < 32, ¬ σ.own (res + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (res + BitVec.ofNat 64 i)) ∧
    EnvLockAt S σ (fun p ↦ InRange res 32 p ∨ InRange key 8 p) m

/-- **`DBG_PROF` unset**: from `m` to `m'`, the runtime from `σ` to some `σ'` (`RtPost` with the
result as the write set: memory changed in the result, the scratch stack and the runtime's memory),
the runtime takes no byte of the result (`NoGift`), the live blocks unchanged, the hole left alone;
the result `Err(VarError::NotPresent)`: the tag word `1`, the niche word `2 ^ 63`. -/
def EnvVarPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  let res := reg m .rdi
  ∃ σ', RtPost rt S σ σ' (InRange res 32) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    HoleKept m m' ∧ WordAt m'.dmem res 8 1 ∧ WordAt m'.dmem (res + 8#64) 8 (2 ^ 63)

/-- **`DBG_PROF` unset throughout execution**: `std::env::var::inner`'s contract on the literal key
`DBG_PROF`, at every runtime state. -/
def EnvVarDbgProfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! envVarLabel) (EnvVarPre rt S σ)
    (fun m m' ↦ EnvVarPost rt S σ m m' ∧ m'.df = false)

end

end ProverAsm.Runtime
