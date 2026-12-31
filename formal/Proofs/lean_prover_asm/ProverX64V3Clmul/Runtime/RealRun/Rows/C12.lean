module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall

/-!
# C12 on a record: the library's call-through-GOT rows, and the entry rows (C12.01, .02, .03, .12, .16, .17:destructor, .17:entropy)

**A call site's row** (`Rows/Plain.lean`, C12.17:log10; `gotRow`): `site` is the caller's call through the callee's GOT slot (the row's
`caller`, `directive`), `callee` the callee's entry one step later. The premises on the inner state `a` are the checks at `callee`.
- C12.01: `memcpyGotReturn`, `memsetGotReturn`, `memmoveGotReturn`, `bcmpGotReturn` (`S k m`).
- C12.02: `mallocGotReturn`, `callocGotReturn`, `posix_memalignGotReturn` (`rt S k σ m`).
- C12.03: `freeGotReturn`, `reallocGotReturn` (`rt S k n σ m`).

**A contract's row** (C2.05): C12.12 `powersClaimsSafe` (the `g_powers` job trampoline's entry, `rdi` = the job), C12.16 `dbgProfLookup`
(`std::env::var::inner`'s entry), C12.17:entropy (`hashmap_random_keys`' entry; the theorem has no state premise).

**C12.17:destructor** (`destructorTailReturn rt S k σ m`): a tail `jmp` through the GOT slot of `__cxa_thread_atexit_impl`: `site` and
`callee` as a call's row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-! ## C12.01: memcpy, memset, memmove, bcmp -/

/-- The conjuncts shared by `MemcpyPre a` and `MemsetPre a`, `MemmovePre S a`, `BcmpPre S a`: the string `rdi`, `rdx`. -/
def memDst (pre : String) : List Premise := [
  mappedRegAt "callee" pre "rdi" "rdx",
  noWrapRegAt "callee" pre "rdi" "rdx"]

/-- **C12.01, memcpy.** `memcpyGotReturn S k m`. -/
def c1201memcpy (caller : String) (directive : Nat) : Row :=
  gotRow "C12.01" "Deployment.C12.Target.memcpyGotReturn" "memcpy" "MemcpySpec S" caller directive (
    [model "StackOk a S, df = false (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed",
     dfAt "callee" "MemcpyPre a",
     stackAt "callee" "MemcpyPre a" "0" 0] ++
    memDst "MemcpyPre a" ++ [
    mappedRegAt "callee" "MemcpyPre a" "rsi" "rdx",
    noWrapRegAt "callee" "MemcpyPre a" "rsi" "rdx",
    apartRegsAt "callee" "MemcpyPre a" "rdi" "rdx" "rsi" "rdx",
    apartRetAt "callee" "MemcpyPre a" "rdi" "rdx"])

/-- **C12.01, memset.** `memsetGotReturn S k m`. -/
def c1201memset (caller : String) (directive : Nat) : Row :=
  gotRow "C12.01" "Deployment.C12.Target.memsetGotReturn" "memset" "MemsetSpec S" caller directive (
    [model "StackOk a S, df = false (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed",
     dfAt "callee" "MemsetPre a",
     stackAt "callee" "MemsetPre a" "0" 0] ++
    memDst "MemsetPre a" ++ [
    apartRetAt "callee" "MemsetPre a" "rdi" "rdx"])

/-- **C12.01, memmove.** `memmoveGotReturn S k m`. -/
def c1201memmove (caller : String) (directive : Nat) : Row :=
  gotRow "C12.01" "Deployment.C12.Target.memmoveGotReturn" "memmove" "MemmoveSpec S" caller directive (
    [dfAt "callee" "MemmovePre S a",
     model "MemmovePre S a: StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed"] ++
    memDst "MemmovePre S a" ++ [
    mappedRegAt "callee" "MemmovePre S a" "rsi" "rdx",
    noWrapRegAt "callee" "MemmovePre S a" "rsi" "rdx",
    apartRetAt "callee" "MemmovePre S a" "rdi" "rdx"])

/-- **C12.01, bcmp.** `bcmpGotReturn S k m`. -/
def c1201bcmp (caller : String) (directive : Nat) : Row :=
  gotRow "C12.01" "Deployment.C12.Target.bcmpGotReturn" "bcmp" "BcmpSpec S" caller directive (
    [model "BcmpPre S a: StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed",
     mappedRegAt "callee" "BcmpPre S a" "rdi" "rdx",
     mappedRegAt "callee" "BcmpPre S a" "rsi" "rdx",
     noWrapRegAt "callee" "BcmpPre S a" "rdi" "rdx",
     noWrapRegAt "callee" "BcmpPre S a" "rsi" "rdx"])

/-! ## C12.02: malloc, calloc, posix_memalign -/

/-- **C12.02, malloc.** `mallocGotReturn rt S k σ m`. -/
def c1202malloc (caller : String) (directive : Nat) : Row :=
  gotRow "C12.02" "Deployment.C12.Target.mallocGotReturn" "malloc" "MallocSpec rt S" caller directive [
    needs "RtPre rt S σ a (at callee)" "rtPreB (σ from stop.live)",
    onStop "callee" "0 < rdi (at callee)" ["rdi"] fun s ↦ decide (0 < regNat s "rdi"),
    dfAt "callee" "malloc"]

/-- **C12.02, calloc.** `callocGotReturn rt S k σ m`. -/
def c1202calloc (caller : String) (directive : Nat) : Row :=
  gotRow "C12.02" "Deployment.C12.Target.callocGotReturn" "calloc" "CallocSpec rt S" caller directive [
    needs "RtPre rt S σ a (at callee)" "rtPreB (σ from stop.live)",
    onStop "callee" "0 < rdi * rsi (at callee)" ["rdi", "rsi"] fun s ↦ decide (0 < regNat s "rdi" * regNat s "rsi"),
    dfAt "callee" "calloc"]

/-- **C12.02, posix_memalign.** `posix_memalignGotReturn rt S k σ m`: `out` = RDI, `align` = RSI, `n` = RDX. -/
def c1202posixMemalign (caller : String) (directive : Nat) : Row :=
  gotRow "C12.02" "Deployment.C12.Target.posix_memalignGotReturn" "posix_memalign" "PosixMemalignSpec rt S" caller directive [
    needs "PosixMemalignPre: RtPre rt S σ a (at callee)" "rtPreB (σ from stop.live)",
    onStop "callee" "PosixMemalignPre: align = 2^k, 3 ≤ k (align = rsi)" ["rsi"] fun s ↦
      isPow2 (regNat s "rsi") && decide (8 ≤ regNat s "rsi"),
    mappedAt "callee" "PosixMemalignPre" "rdi" 8,
    noWrapAt "callee" "PosixMemalignPre" "rdi" 8,
    needs "PosixMemalignPre: ∀ i < 8, ¬ σ.own (out + i) ∧ ¬ scratchRet a S (out + i)" "notOwnedB, offStackB (σ from stop.live)",
    needs "PosixMemalignPre: GotApart out 8" "gotApartB (Kinds.lean)",
    onStop "callee" "PosixMemalignPre: 0 < n (rdx)" ["rdx"] fun s ↦ decide (0 < regNat s "rdx"),
    dfAt "callee" "posix_memalign"]

/-! ## C12.03: free, realloc -/

/-- **C12.03, free.** `freeGotReturn rt S k n σ m`: `p` = RDI; `n` is the live block's size (ghost). -/
def c1203free (caller : String) (directive : Nat) : Row :=
  gotRow "C12.03" "Deployment.C12.Target.freeGotReturn" "free" "FreeSpec rt S" caller directive [
    needs "FreePre rt S σ n a: RtPre rt S σ a (at callee)" "rtPreB (σ from stop.live)",
    needs "FreePre rt S σ n a: p = 0 ∨ ((p, n) ∈ σ.live ∧ Mapped p n ∧ NoWrap p n ∧ off the stack)" "liveBlocksB (stop.live), offStackB",
    dfAt "callee" "free"]

/-- **C12.03, realloc.** `reallocGotReturn rt S k n σ m`: `p` = RDI, `bytes` = RSI; `n` is the live block's size (ghost). -/
def c1203realloc (caller : String) (directive : Nat) : Row :=
  gotRow "C12.03" "Deployment.C12.Target.reallocGotReturn" "realloc" "ReallocSpec rt S" caller directive [
    needs "RtPre rt S σ a (at callee)" "rtPreB (σ from stop.live)",
    needs "(rdi, n) ∈ σ.live, Mapped a.dmem rdi n, NoWrap rdi n, ∀ i < n, ¬ scratchRet a S (rdi + i)" "liveBlocksB (stop.live), offStackB",
    onStop "callee" "0 < rsi (at callee)" ["rsi"] fun s ↦ decide (0 < regNat s "rsi"),
    dfAt "callee" "realloc"]

/-! ## C12.12, C12.16, C12.17 -/

/-- **C12.12.** `powersClaimsSafe k rt S T off n cap σ lines tbs m cell data vt e v base slot priv`: the entry of the job trampoline, `rdi` = the job. -/
def c1212 : Row where
  id := "C12.12"
  thm := "Deployment.C12.Target.powersClaimsSafe"
  stops := [entryStop ProverX64V3Clmul.Pool.Closure0Closure0.code]
  premises := [
    placedP "Placed Pool.Closure0Closure0.code k" ProverX64V3Clmul.Pool.Closure0Closure0.code,
    model "40 ≤ S, 0 < T, 0 < n, 8 * n ≤ cap" "the stacks, the pool's size and the buffer: chosen; n, cap from GPowersInv",
    needs "(base, cap) ∈ σ.live" "liveBlocksB (stop.live)",
    needs "JobAt m.dmem rdi job, GPowersInv m.dmem e v base n, WorkerIdsOk" "jobAtB (the job's words at rdi), wordAtB",
    needs "cell apart from the buffer base and from GPowersR" "apartB on the pool's words (the cell from fs_base)",
    needs "runtime: Placed S T stk σ m mem" "the model's runtime ghost: σ from stop.live",
    needs "EntryAt D, BarFix D (drain's entry, the pool's bytes and the job's bytes)" "drainPreB, wordAtB",
    contract "JobOk D (GPowersJ…)"]

/-- **C12.16.** `dbgProfLookup rt S0 S k k'`: `std::env::var::inner(res = RDI, key = RSI, len = RDX)`. -/
def c1216 : Row where
  id := "C12.16"
  thm := "Deployment.C12.Target.dbgProfLookup"
  stops := [entryStop ProverX64V3Clmul.Runtime.EnvVarInner.code]
  premises := [
    placedP "Placed Runtime.EnvVarInner.code k" ProverX64V3Clmul.Runtime.EnvVarInner.code,
    placedP "Placed Runtime.Getenv0.code k'" ProverX64V3Clmul.Runtime.Getenv0.code,
    contract "dbgProfAbsentGetenv S0 (approved external premise: getenv(DBG_PROF) = NULL)",
    contract "MemcpySpec S0",
    model "S0 + 512 ≤ S" "the stacks of the model: chosen",
    needs "EnvVarPre: RtPre rt S σ m" "rtPreB (σ from stop.live)",
    rspModAt "entry" "EnvVarPre" 16 8,
    dfAt "entry" "EnvVarPre",
    onStop "entry" "EnvVarPre: rdx = 8" ["rdx"] fun s ↦ decide (regNat s "rdx" = 8),
    onStop "entry" "EnvVarPre: BytesAt m.dmem key dbgProfKey (key = rsi)" ["rsi"] fun s ↦
      bytesB s (reg64 s "rsi") ProverAsm.Runtime.dbgProfKey,
    noWrapAt "entry" "EnvVarPre" "rsi" 8,
    needs "EnvVarPre: ∀ i < 8, ¬ scratchRet m S (key + i)" "offStackB (S the model's)",
    mappedAt "entry" "EnvVarPre" "rdi" 32,
    noWrapAt "entry" "EnvVarPre" "rdi" 32,
    needs "EnvVarPre: GotApart res 32" "gotApartB (Kinds.lean)",
    needs "EnvVarPre: ∀ i < 32, ¬ σ.own (res + i) ∧ ¬ scratchRet m S (res + i)" "notOwnedB, offStackB (σ from stop.live)",
    needs "EnvVarPre: EnvLockAt S σ _ m (ENV_LOCK word 0, Mapped 12, NoWrap, GotApart)" "envLockAtB (the lock's word)",
    needs "EnvVarPre: EnvSlots S σ m (the GOT slots of getenv's callees)" "slotBoundB (Kinds.lean)"]

/-- **C12.17:entropy.** `entropyReturnFrame R S S0 e V k kn kd ko ki kc`: no state premise; the six placements. -/
def c1217entropy : Row where
  id := "C12.17:entropy"
  thm := "Deployment.C12.Target.entropyReturnFrame"
  stops := [entryStop ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code]
  premises := [
    placedP "Placed Isa.LinuxHashmapRandomKeys.code k" ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code,
    placedP "Placed Isa.ErrorError.code kn" ProverX64V3Clmul.Isa.ErrorError.code,
    placedP "Placed Runtime.DeviceInit.code kd" ProverX64V3Clmul.Runtime.DeviceInit.code,
    placedP "Placed Runtime.FileOpenC.code ko" ProverX64V3Clmul.Runtime.FileOpenC.code,
    placedP "Placed Runtime.IsInterrupted.code ki" ProverX64V3Clmul.Runtime.IsInterrupted.code,
    placedP "Placed Isa.OnceCall.code kc" ProverX64V3Clmul.Isa.OnceCall.code,
    model "832 + S0 ≤ S" "the stacks of the model: chosen",
    contract "HrkLibc R S0 e V (getrandom, open64, read, libc and kernel contracts)"]

/-- **C12.17:destructor**, at one tail `jmp` through the GOT slot of `__cxa_thread_atexit_impl` (its caller and directive are the
row's: `site`). `destructorTailReturn rt S k σ m`. -/
def c1217destructor (caller : String) (directive : Nat) : Row where
  id := "C12.17:destructor"
  thm := "Deployment.C12.Target.destructorTailReturn"
  stops := [
    { id := "site", sym := some caller, directive := some directive },
    { id := "callee", sym := some "__cxa_thread_atexit_impl", directive := some 0, after := some "site", sameThread := true }]
  premises := [
    contract "CxaThreadAtexitSpec rt S",
    model "CxaThreadAtexitLinked" "a fact of the linked ELF (the weak symbol is linked), not of a state",
    needs "Host.prog[k]? = jmp through __cxa_thread_atexit_impl's GOT slot (k: site's directive on the host)"
      "jmpGotB on the host (C1210Producer: labels)",
    needs "SlotBound m \"__cxa_thread_atexit_impl\" (at site)" "slotBoundB (Kinds.lean)",
    needs "RtPre rt S σ m (at site)" "rtPreB (σ from stop.live)",
    dfAt "site" "destructorTailReturn"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
