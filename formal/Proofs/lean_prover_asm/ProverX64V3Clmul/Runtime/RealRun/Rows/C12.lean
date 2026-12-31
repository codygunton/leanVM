module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Alloc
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
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register

/-!
# C12 on a record: the library's call-through-GOT rows, and the entry rows (C12.01, .02, .03, .12, .16, .17:destructor, .17:entropy)

**A call site's row** (`gotRowAt`): `site` is a call through the callee's GOT slot in the caller's code (the row's `code`; its first
one, or the row's directive), `callee` the callee's entry one step later. The premises on the inner state `a` are the checks at
`callee`. Each row takes a call that every recorded guest reaches; `GotMem.lean` has memcpy's and memset's.
- C12.01: `memmoveGotReturn`, `bcmpGotReturn` (`S k m`).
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

/-! ## C12.01: memmove, bcmp -/

/-- The destination conjuncts of `MemmovePre S a`: the string `rdi`, `rdx`. -/
def memDst (pre : String) : List Premise := [
  mappedRegAt "callee" pre "rdi" "rdx",
  noWrapRegAt "callee" pre "rdi" "rdx"]

/-- **C12.01, memmove.** `memmoveGotReturn S k m`. -/
def c1201memmove (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.01:memmove" "Deployment.C12.Target.memmoveGotReturn" "memmove" "MemmoveSpec S" code site (
    [dfAt "callee" "MemmovePre S a",
     model "MemmovePre S a: StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed"] ++
    memDst "MemmovePre S a" ++ [
    mappedRegAt "callee" "MemmovePre S a" "rsi" "rdx",
    noWrapRegAt "callee" "MemmovePre S a" "rsi" "rdx",
    apartRetAt "callee" "MemmovePre S a" "rdi" "rdx"])

/-- **C12.01, bcmp.** `bcmpGotReturn S k m`. -/
def c1201bcmp (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.01:bcmp" "Deployment.C12.Target.bcmpGotReturn" "bcmp" "BcmpSpec S" code site (
    [model "BcmpPre S a: StackOk a S (at callee): S the scratch stack" "S is chosen; checked as stackB at callee once S is fixed",
     mappedRegAt "callee" "BcmpPre S a" "rdi" "rdx",
     mappedRegAt "callee" "BcmpPre S a" "rsi" "rdx",
     noWrapRegAt "callee" "BcmpPre S a" "rdi" "rdx",
     noWrapRegAt "callee" "BcmpPre S a" "rsi" "rdx"])

/-! ## C12.02: malloc, calloc, posix_memalign -/

/-- **C12.02, malloc.** `mallocGotReturn rt S k σ m`. -/
def c1202malloc (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.02:malloc" "Deployment.C12.Target.mallocGotReturn" "malloc" "MallocSpec rt S" code site [
    rtPreAt "callee" "(at callee)",
    onStop "callee" "0 < rdi (at callee)" ["rdi"] fun s ↦ decide (0 < regNat s "rdi"),
    dfAt "callee" "malloc"]

/-- **C12.02, calloc.** `callocGotReturn rt S k σ m`. -/
def c1202calloc (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.02:calloc" "Deployment.C12.Target.callocGotReturn" "calloc" "CallocSpec rt S" code site [
    rtPreAt "callee" "(at callee)",
    onStop "callee" "0 < rdi * rsi (at callee)" ["rdi", "rsi"] fun s ↦ decide (0 < regNat s "rdi" * regNat s "rsi"),
    dfAt "callee" "calloc"]

/-- **C12.02, posix_memalign.** `posix_memalignGotReturn rt S k σ m`: `out` = RDI, `align` = RSI, `n` = RDX. -/
def c1202posixMemalign (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.02:posix_memalign" "Deployment.C12.Target.posix_memalignGotReturn" "posix_memalign" "PosixMemalignSpec rt S" code site [
    rtPreAt "callee" "PosixMemalignPre",
    onStop "callee" "PosixMemalignPre: align = 2^k, 3 ≤ k (align = rsi)" ["rsi"] fun s ↦
      isPow2 (regNat s "rsi") && decide (8 ≤ regNat s "rsi"),
    mappedAt "callee" "PosixMemalignPre" "rdi" 8,
    noWrapAt "callee" "PosixMemalignPre" "rdi" 8,
    notOwnedOffStackAt "callee" "PosixMemalignPre" "rdi" 8,
    gotApartAt "callee" "PosixMemalignPre" "rdi" 8,
    onStop "callee" "PosixMemalignPre: 0 < n (rdx)" ["rdx"] fun s ↦ decide (0 < regNat s "rdx"),
    dfAt "callee" "posix_memalign"]

/-! ## C12.03: free, realloc -/

/-- **C12.03, free.** `freeGotReturn rt S k n σ m`: `p` = RDI; `n` is the live block's size (ghost). -/
def c1203free (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.03:free" "Deployment.C12.Target.freeGotReturn" "free" "FreeSpec rt S" code site [
    rtPreAt "callee" "FreePre rt S σ n a",
    { name := "FreePre rt S σ n a: p = 0 ∨ ((p, n) ∈ σ.live ∧ Mapped p n ∧ NoWrap p n ∧ off the stack) (p = rdi)"
      stops := ["callee"]
      check := fun c ↦ c.at "callee" fun s ↦
        (verdictOf (freeArgB c.rcd s libStack (reg64 s "rdi")) (showRegs s ["rdi", "rsp"]),
          s!"n = {(liveSizeOf s (reg64 s "rdi")).getD 0} (the traced block's size), S = {libStack}") },
    dfAt "callee" "free"]

/-- **C12.03, realloc.** `reallocGotReturn rt S k n σ m`: `p` = RDI, `bytes` = RSI; `n` is the live block's size (ghost). -/
def c1203realloc (code : List Directive) (site : Option Nat := none) : Row :=
  gotRowAt "C12.03:realloc" "Deployment.C12.Target.reallocGotReturn" "realloc" "ReallocSpec rt S" code site [
    rtPreAt "callee" "(at callee)",
    { name := "(rdi, n) ∈ σ.live, Mapped a.dmem rdi n, NoWrap rdi n, ∀ i < n, ¬ scratchRet a S (rdi + i)"
      stops := ["callee"]
      check := fun c ↦ c.at "callee" fun s ↦
        let p := reg64 s "rdi"
        (verdictOf (match liveSizeOf s p with | some n => liveBlockB c.rcd s libStack p n | none => false)
          (showRegs s ["rdi", "rsp"]), s!"n = {(liveSizeOf s p).getD 0} (the traced block's size), S = {libStack}") },
    onStop "callee" "0 < rsi (at callee)" ["rsi"] fun s ↦ decide (0 < regNat s "rsi"),
    dfAt "callee" "realloc"]

/-- **C12.01–.03 on a record**: each callee at a call that every recorded guest reaches. -/
def c12Calls : List Row := [
  c1201memmove ProverX64V3Clmul.Isa.ProgramNew.code,
  c1201bcmp ProverX64V3Clmul.Pool.TopologyPerfCores.code (some 828),
  c1202malloc ProverX64V3Clmul.Isa.ProgramNew.code,
  c1202calloc ProverX64V3Clmul.Isa.ProgramNew.code,
  c1202posixMemalign ProverX64V3Clmul.Bus.GkrProveProductsWith.code (some 2806),
  c1203free ProverX64V3Clmul.Isa.ProgramNew.code (some 830),
  c1203realloc ProverX64V3Clmul.Runtime.FinishGrowIsa.code]

/-! ## C12.12, C12.16, C12.17 -/

/-- The `lea` of the `g_powers` job's vtable in `prove_execution` (byte 1315), where `g_powers` is inlined. -/
def gPowersSite : StopReq :=
  { id := "c1212_site", sym := some "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution", off := some 1315 }

/-- `drain`'s entry after that site on its thread: `m` of `EntryAt`, `rdi` = the pool, its job `g_powers`'. -/
def gPowersDrain : StopReq :=
  { id := "c1212_drain", sym := some "_RNvCsbEINLP2WzYj_8parallel5drain", directive := some 0, after := some "c1212_site",
    sameThread := true }

/-- **C12.12.** `powersClaimsSafe k rt S T off n cap σ lines tbs m cell data vt e v base slot priv`: `m` is `drain`'s entry
(`EntryAt`, `JobAt (reg m .rdi)`: `rdi` the pool) for the `g_powers` job, not the trampoline's, where `rdi` is the closure. -/
def c1212 : Row where
  id := "C12.12"
  thm := "Deployment.C12.Target.powersClaimsSafe"
  stops := [gPowersSite, gPowersDrain]
  premises := [
    placedP "Placed Pool.Closure0Closure0.code k" ProverX64V3Clmul.Pool.Closure0Closure0.code,
    model "40 ≤ S, 0 < T, 0 < n, 8 * n ≤ cap" "the stacks, the pool's size and the buffer: chosen; n, cap from GPowersInv",
    { name := "(base, cap) ∈ σ.live (base: v's word, v at e + 8, e at data, data at the job's word rdi + poolJob; " ++
        "cap: base's traced size)"
      stops := ["c1212_drain"]
      check := fun c ↦ c.at "c1212_drain" fun s ↦
        let w := fun (a : BitVec 64) ↦ BitVec.ofNat 64 (wordVal s a 8)
        let data := w (s.reg .rdi + BitVec.ofNat 64 ProverAsm.Runtime.poolJob)
        let e := w data
        let v := w (e + 8#64)
        let base := w v
        let n := wordVal s (v + 16#64) 8
        match liveSizeOf s base with
        | some cap => (verdictOf (decide ((base, cap) ∈ (s.σ c.rcd).live)) s!"base = {base.toNat}, cap = {cap}",
            s!"base = {base.toNat}, cap = {cap} (traced), n = {n}")
        | none => (.fails (s!"base = {base.toNat} (n = {n}) is not a traced live block; rdi = {(s.reg .rdi).toNat}, " ++
            s!"data = {data.toNat}, e = {e.toNat}, v = {v.toNat}, pc = {s.pc}"), "") },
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
    contract "dbgProfAbsentGetenv rt S0 (approved external premise: getenv(DBG_PROF) = NULL)",
    contract "MemcpySpec S0",
    model "S0 + 512 ≤ S" "the stacks of the model: chosen",
    rtPreAt "entry" "EnvVarPre",
    rspModAt "entry" "EnvVarPre" 16 8,
    dfAt "entry" "EnvVarPre",
    onStop "entry" "EnvVarPre: rdx = 8" ["rdx"] fun s ↦ decide (regNat s "rdx" = 8),
    onStop "entry" "EnvVarPre: BytesAt m.dmem key dbgProfKey (key = rsi)" ["rsi"] fun s ↦
      bytesB s (reg64 s "rsi") ProverAsm.Runtime.dbgProfKey,
    noWrapAt "entry" "EnvVarPre" "rsi" 8,
    needs "EnvVarPre: ∀ i < 8, ¬ scratchRet m S (key + i)" "offStackB (S the model's)",
    mappedAt "entry" "EnvVarPre" "rdi" 32,
    noWrapAt "entry" "EnvVarPre" "rdi" 32,
    gotApartAt "entry" "EnvVarPre" "rdi" 32,
    notOwnedOffStackAt "entry" "EnvVarPre" "rdi" 32,
    needs "EnvVarPre: EnvLockAt S σ _ m (ENV_LOCK word 0, Mapped 12, NoWrap, GotApart)" "envLockAtB (the lock's word)",
    needs "EnvVarPre: EnvSlots S σ m (the GOT slots of getenv's callees)" "slotBoundB (Kinds.lean)"]

/-- **C12.17:entropy.** `entropyReturnFrame rt S S0 e V k kn kd ko ki kc`: the six placements; the premises on the state at the entry are not decided. -/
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
    contract "HrkCallsOn r rt S0 e V (getrandom, open64, read, libc and kernel contracts)",
    model "Trace r, LeafPre rt S σ m, PathMaskAt m.dmem" "the execution and its state at the entry: not decided here"]

/-- `jmpq *l@GOTPCREL(%rip)`: `gotCall`'s tail form. -/
def gotJmp (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction⟩)))

/-- RDX is the address of `l`. -/
@[nospecialize, noinline] def rdxIsL (L : Kraken.Labels) (s : Stop) (l : Label) : Bool := reg64 s "rdx" == @ProverAsm.Runtime.addrOf L l

/-- **C12.17:destructor**, at the one tail `jmp` through the GOT slot of `__cxa_thread_atexit_impl`, in
`std::sys::thread_local::destructors::linux_like::register` (`site`). `destructorTailReturn rt S k σ m`, `m` the state at
`site`; the theorem's conclusion is at the return, so the row has no stop in the callee. -/
def c1217destructor : Row :=
  let l := "__cxa_thread_atexit_impl"
  let code := ProverX64V3Clmul.Runtime.Register.code
  let sym := symOf code
  let d := (code.findIdx? (· == gotJmp l)).getD code.length
  let site := s!"{sym}@{d}"
  { id := "C12.17:destructor"
    thm := "Deployment.C12.Target.destructorTailReturn"
    stops := [{ id := site, sym := some sym, directive := some d }]
    premises := [
      contract "CxaThreadAtexitSpec rt S",
      model "CxaThreadAtexitLinked" "a fact of the linked ELF (the weak symbol is linked), not of a state",
      { name := s!"Host.prog[k]? = jmpq *{l}@GOTPCREL(%rip)", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (instrAtB (k + d) (gotJmp l) && pcB s (k + d)) s!"pc {s.pc}", s!"k = {k + d}") },
      codeAt sym site,
      { name := s!"SlotBound m \"{l}\"", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦
          (verdictOf (slotBoundL (labelsOnce h) s l) "the slot does not hold the function's address", "") },
      rtPreAt site "destructorTailReturn",
      dfAt site "destructorTailReturn",
      { name := "reg m .rdx = addrOf dsoHandleWordLabel", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦
          (verdictOf (rdxIsL (labelsOnce h) s ProverAsm.Runtime.dsoHandleWordLabel) (showRegs s ["rdx"]), "") }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
