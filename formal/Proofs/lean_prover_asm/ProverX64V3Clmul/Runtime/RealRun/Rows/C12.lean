module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.Alloc
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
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
public import ProverAsm.Runtime.X64.CallRule

/-!
# C12 on a record: the library's call-through-GOT rows, and the entry rows (C12.01, .02, .03, .12, .16, .17:destructor, .17:entropy)

**A call site's row** (`gotRowAt`): `site` is a call through the callee's GOT slot in the caller's code (the row's `code`; its first
one, or the row's directive), `callee` the callee's entry one step later. The premises on the inner state `a` are the checks at
`callee`. Each row takes a call that every recorded guest reaches; `GotMem.lean` has memcpy's and memset's.
- C12.01: `memmoveGotReturn`, `bcmpGotReturn` (`S k m`).
- C12.02: `mallocGotReturn`, `callocGotReturn`, `posix_memalignGotReturn` (`rt S k σ m`).
- C12.03: `freeGotReturn`, `reallocGotReturn` (`rt S k n σ m`).

**A contract's row** (C2.05): C12.12 `powersClaimsSafe` (the `g_powers` job trampoline's entry, `rdi` = the job), C12.16 `dbgProfLookup`
(`std::env::var::inner`'s entry), C12.17:entropy (`hashmap_random_keys`' entry, in `C12_17_entropy.lean`).

**C12.17:destructor** (`destructorTailReturn rt S k σ m`): a tail `jmp` through the GOT slot of `__cxa_thread_atexit_impl`: `site` and
`callee` as a call's row.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-! ## C12.01–.03, C12.17:log10: a call through a GOT slot -/

/-- **The row of the call of `l` through its GOT slot** at directive `site` of `code` (default: its first one there). -/
def callRow (id thm l spec : String) (code : List Directive) (site : Option Nat) (pre : String → List Premise) : Row :=
  gotRow id thm l (symOf code) code (site.getD (gotSite code l)) spec pre

/-- The size of the live block at `p`. -/
def liveSize (s : Stop) (p : BitVec 64) : Option Nat := ((s.liveBV.getD []).find? (·.1 == p)).map (·.2)

/-- `RtPre rt S σ a` at `e`, the parts under `pre`, at `S` = 2048; `rt.Inv` is free. -/
def rtPreJ (e pre : String) : List Premise := [
  { name := s!"{pre}.StackOk & {pre}.LiveApart & {pre}.forall & {pre}.GotSlots & {pre}.GotOffStack", stops := [e]
    check := fun c ↦ c.at e fun a ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rtPreB c.rcd a libStackW2) (argsText a), s!"S = 2048; {a.σText c.rcd}") },
  .notChecked s!"{pre}.Inv" "free: rt.Inv, the runtime's invariant (rt is free)"]

/-- `RtPre rt S σ a` as one key (the theorem has no parts for it); `rt.Inv` is not decided, `rt` being free. -/
def rtPreOne (e k : String) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun a ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (rtPreB c.rcd a libStackW2) (argsText a), s!"S = 2048; rt.Inv is free; {a.σText c.rcd}") }

/-- The string of `a`: `rdi`, `n` bytes: not owned, and off the stack. -/
def rdiOff (e k : String) (n : Stop → Nat) : Premise :=
  { name := k, stops := [e]
    check := fun c ↦ c.at e fun s ↦ (verdictOf (notOwnedB c.rcd s (s.reg .rdi) (n s) && offStackRangeB s libStackW2 (s.reg .rdi) (n s)) (argsText s), "S = 2048") }

def c1201memmove : Row :=
  callRow "C12.01:memmove" "Deployment.C12.Target.memmoveGotReturn_holds" "memmove" "MemmoveSpec" ProverX64V3Clmul.Isa.ProgramNew.code none fun e ↦ [
    atStop e "c2:MemmovePre.StackOk" (stackB · libStackW2) argsText "S = 2048",
    atStop e "c2:MemmovePre.Mapped" (fun a ↦ mappedAtB a (a.reg .rdi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:MemmovePre.Mapped#2" (fun a ↦ mappedAtB a (a.reg .rsi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:MemmovePre.NoWrap" (fun a ↦ noWrapB (a.reg .rdi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:MemmovePre.NoWrap#2" (fun a ↦ noWrapB (a.reg .rsi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:MemmovePre.Apart" (fun a ↦ apartB (a.reg .rdi) (a.reg .rdx).toNat (a.reg .rsp) 8) argsText,
    atStop e "c2:DataRule.CallRule" callRuleB argsText,
    .notChecked "c2:DataRule.DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)"]

def c1201bcmp : Row :=
  callRow "C12.01:bcmp" "Deployment.C12.Target.bcmpGotReturn_holds" "bcmp" "BcmpSpec" ProverX64V3Clmul.Pool.TopologyPerfCores.code (some 828) fun e ↦ [
    atStop e "c2:BcmpPre.StackOk" (stackB · libStackW2) argsText "S = 2048",
    atStop e "c2:BcmpPre.Mapped" (fun a ↦ mappedAtB a (a.reg .rdi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:BcmpPre.Mapped#2" (fun a ↦ mappedAtB a (a.reg .rsi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:BcmpPre.NoWrap" (fun a ↦ noWrapB (a.reg .rdi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:BcmpPre.NoWrap#2" (fun a ↦ noWrapB (a.reg .rsi) (a.reg .rdx).toNat) argsText,
    atStop e "c2:CallRule" callRuleB argsText]

def c1202calloc : Row :=
  callRow "C12.02:calloc" "Deployment.C12.Target.callocGotReturn_holds" "calloc" "CallocSpec" ProverX64V3Clmul.Isa.ProgramNew.code none fun e ↦
    rtPreJ e "c2:RtPre" ++ [
    atStop e "c2:lt" (fun a ↦ decide (0 < (a.reg .rdi).toNat * (a.reg .rsi).toNat)) argsText,
    atStop e "c2:CallRule" callRuleB argsText]

def c1202posixMemalign : Row :=
  callRow "C12.02:posix_memalign" "Deployment.C12.Target.posix_memalignGotReturn_holds" "posix_memalign" "PosixMemalignSpec"
      ProverX64V3Clmul.Bus.GkrProveProductsWith.code (some 2806) fun e ↦
    [rtPreOne e "c2:PosixMemalignPre.RtPre",
    atStop e "c2:PosixMemalignPre.exists" (fun a ↦ decide (8 ≤ (a.reg .rsi).toNat) && isPow2 (a.reg .rsi).toNat) argsText,
    atStop e "c2:PosixMemalignPre.Mapped" (fun a ↦ mappedAtB a (a.reg .rdi) 8) argsText,
    atStop e "c2:PosixMemalignPre.NoWrap" (fun a ↦ noWrapB (a.reg .rdi) 8) argsText,
    rdiOff e "c2:PosixMemalignPre.forall" fun _ ↦ 8,
    gotApartK e "c2:PosixMemalignPre.GotApart" (·.reg .rdi) 8,
    atStop e "c2:PosixMemalignPre.lt" (fun a ↦ decide (0 < (a.reg .rdx).toNat)) argsText,
    atStop e "c2:CallRule" callRuleB argsText]

def c1203free : Row :=
  callRow "C12.03:free" "Deployment.C12.Target.freeGotReturn_holds" "free" "FreeSpec" ProverX64V3Clmul.Isa.ProgramNew.code (some 830) fun e ↦
    [rtPreOne e "c2:FreePre.RtPre",
    atStop e "c2:FreePre.Or" (fun a ↦ let p := a.reg .rdi
        p == 0 || match liveSize a p with
          | some n => mappedAtB a p n && noWrapB p n && offStackRangeB a libStackW2 p n
          | none => false) argsText "n: the size of the live block at RDI",
    atStop e "c2:CallRule" callRuleB argsText]

def c1203realloc : Row :=
  callRow "C12.03:realloc" "Deployment.C12.Target.reallocGotReturn_holds" "realloc" "ReallocSpec" ProverX64V3Clmul.Runtime.FinishGrowIsa.code none fun e ↦
    rtPreJ e "c2:RtPre" ++ [
    atStop e "c2:mem" (fun a ↦ (liveSize a (a.reg .rdi)).isSome) argsText "n: the size of the live block at RDI",
    atStop e "c2:Mapped" (fun a ↦ (liveSize a (a.reg .rdi)).any (mappedAtB a (a.reg .rdi) ·)) argsText "n: the size of the live block at RDI",
    atStop e "c2:NoWrap" (fun a ↦ (liveSize a (a.reg .rdi)).any (noWrapB (a.reg .rdi) ·)) argsText "n: the size of the live block at RDI",
    atStop e "c2:forall" (fun a ↦ (liveSize a (a.reg .rdi)).any (offStackRangeB a libStackW2 (a.reg .rdi) ·)) argsText "n: the size of the live block at RDI; S = 2048",
    atStop e "c2:lt" (fun a ↦ decide (0 < (a.reg .rsi).toNat)) argsText,
    atStop e "c2:CallRule" callRuleB argsText]

/-- `log10`'s argument: the low 64 bits of XMM0. -/
def logArg (s : Stop) : Nat := s.thread.zmm.getD 0 0 % 2 ^ 64

/-- **C12.17:log10**, at its one call site, in `execute_once`. -/
def c1217log10 : Row :=
  callRow "C12.17:log10" "Deployment.C12.Target.log10GotReturn_holds" "log10" "Log10Spec" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code none fun e ↦ [
    atStop e "c2:StackOk" (stackB · libStackW2) argsText "S = 2048",
    atStop e "c2:CallRule" callRuleB argsText,
    atStop e "c2:lt" (fun a ↦ decide (0 < logArg a)) (fun a ↦ s!"XMM0's low 64 bits = {logArg a}"),
    atStop e "c2:lt#2" (fun a ↦ decide (logArg a < 2 ^ 63)) (fun a ↦ s!"XMM0's low 64 bits = {logArg a}"),
    .notChecked "c2:DataOk" "free: rt.DataOk, the fixed bytes of libm that the runtime's invariant names (rt is free)"]

/-! ## C12.12, C12.16, C12.17 -/

def gotJmp (l : Label) : Directive :=
  .instr (.regular .W64 .W64 (.jmp (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))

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
    thm := "Deployment.C12.Target.destructorTailReturn_holds"
    stops := [{ id := site, sym := some sym, directive := some d }]
    premises := [
      .notChecked "CxaThreadAtexitSpec" "a contract of the C library over all states",
      .notChecked "CxaThreadAtexitLinked" "open: a fact of the linked ELF (the weak symbol is linked): SlotBound below shows its slot holds the function's address",
      { name := "getElem?", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (instrAtB (k + d) (gotJmp l) && pcB s (k + d)) s!"pc {s.pc}", s!"k = {k + d}") },
      codeAt sym site,
      { name := "SlotBound", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (slotBoundB s l) s!"the slot holds {wordVal s (gotAddr l) 8}", "") }] ++
      rtPreJ site "RtPre" ++ [
      callRuleK site "CallRule",
      { name := "reg", stops := [site]
        check := fun c ↦ c.at site fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (s.reg .rdx == ProverAsm.Runtime.addrOf ProverAsm.Runtime.dsoHandleWordLabel) s!"rdx = {(s.reg .rdx).toNat}", "the image's word for the handle") }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
