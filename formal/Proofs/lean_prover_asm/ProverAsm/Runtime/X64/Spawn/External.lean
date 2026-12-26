module

public import ProverAsm.Runtime.X64.Topology.External
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# What the pool's spawn loop takes of the C library

`POOL`'s setup and the standard library's functions it calls are code of the pinned prover. What no proof about that
code can give is stated here, one definition per external function, but for `pthread_create`, which has its own text
(`PthreadCreateSpec`), and `__cxa_thread_atexit_impl` (`CxaThreadAtexitSpec`). None is an axiom, a conjunct of
`Contracts` or a premise of an end theorem: each is an open hypothesis of the setup's proof. Producer: none; a trust
request (the trust packet).

- `getenv` and `strlen`, called by `std::sys::env::unix::getenv`'s closure.
- `pthread_attr_init`, `pthread_attr_setstacksize`, `pthread_attr_destroy`, `pthread_detach`, `sysconf(30)`, `dlsym` and
  `__pthread_get_minstack`, called by the setup's closure itself.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo

@[expose] public section

/-- **A string of `n` bytes at `a`**: none of them zero, then a zero byte. -/
def StrAt (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped d a (n + 1) ∧ NoWrap a (n + 1) ∧ (∀ i < n, d.get? (a + BitVec.ofNat 64 i) ≠ some 0) ∧
    d.get? (a + BitVec.ofNat 64 n) = some 0

/-- **`getenv(key)`** (RDI): RAX is `0`, or a string of the process's environment, of fewer than `2 ^ 63` bytes (C's
bound on an object), none of them the runtime's or on the call's stack. The call writes the runtime's memory only. -/
def GetenvSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "getenv") (fun m ↦ CallPre rt S σ m ∧ CStrAt σ S m (reg m .rdi))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
      (reg m' .rax = 0 ∨ ∃ n < 2 ^ 63, StrAt m'.dmem (reg m' .rax) n ∧
        ∀ i < n + 1, ¬ σ'.own (reg m' .rax + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m' .rax + BitVec.ofNat 64 i))) ∧
      m'.df = false)

/-- **`strlen(s)`** (RDI) of a string of `n` bytes off the call's stack: RAX is `n`. No effect but on its stack. -/
def StrlenSpec [Host] (S : Nat) : Prop :=
  ∀ n, Spec (Kraken.label! "strlen")
    (fun m ↦ StackOk m S ∧ m.df = false ∧ StrAt m.dmem (reg m .rdi) n ∧
      ∀ i < n + 1, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (fun m m' ↦ NoEffectPost S m m' ∧ (reg m' .rax).toNat = n ∧ m'.df = false)

/-! ## The thread attributes -/

/-- Bytes of a `pthread_attr_t` (x86-64 glibc). -/
def attrBytes : Nat := 56

/-- **What thread attributes hold**, in the library's own layout: `Init d a`, they are initialized; `Size d a n`, they
also ask for a stack of `n` bytes. Both read the attributes' bytes only. -/
structure Attrs where
  Init : DataMem → BitVec 64 → Prop
  Size : DataMem → BitVec 64 → Nat → Prop
  init_of_size : ∀ d a n, Size d a n → Init d a
  init_frame : ∀ d d' a, Init d a →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    Init d' a
  size_frame : ∀ d d' a n, Size d a n →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → Size d' a n

/-- A call on the attributes at RDI: they are the caller's bytes. -/
def AttrPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdi) attrBytes ∧ GotApart (reg m .rdi) attrBytes

/-- **`pthread_attr_init(a)`**: EAX is `0` and the attributes are initialized, or EAX is an error number. -/
def AttrInitSpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_init") (AttrPre rt S σ)
    (fun m m' ↦ Topo.OncePost rt S σ (InRange (reg m .rdi) attrBytes) m m' ∧
      ((reg m' .rax).setWidth 32 = 0#32 → A.Init m'.dmem (reg m .rdi)))

/-- **`pthread_attr_setstacksize(a, n)`** (RDI, RSI): EAX is `0` and the attributes ask for `n` bytes, or EAX is an
error number and they are as they were. -/
def AttrSetStackSizeSpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_setstacksize") (fun m ↦ AttrPre rt S σ m ∧ A.Init m.dmem (reg m .rdi))
    (fun m m' ↦ Topo.OncePost rt S σ (InRange (reg m .rdi) attrBytes) m m' ∧
      (((reg m' .rax).setWidth 32 = 0#32 ∧ A.Size m'.dmem (reg m .rdi) (reg m .rsi).toNat) ∨
        ((reg m' .rax).setWidth 32 ≠ 0#32 ∧ A.Init m'.dmem (reg m .rdi))))

/-- **`pthread_attr_destroy(a)`**: any result. -/
def AttrDestroySpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_destroy") (fun m ↦ AttrPre rt S σ m ∧ A.Init m.dmem (reg m .rdi))
    (fun m m' ↦ Topo.OncePost rt S σ (InRange (reg m .rdi) attrBytes) m m')

/-! ## The other calls -/

/-- **`pthread_detach(h)`**: any result, which the code does not read. -/
def DetachSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_detach") (CallPre rt S σ) (Topo.OncePost rt S σ fun _ ↦ False)

/-- **`sysconf(_SC_PAGESIZE)`** (EDI `30`): any result. One that is no page size gives a stack size that the library
may refuse, and a refusal ends the setup. -/
def SysconfPageSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "sysconf") (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 30)
    (Topo.OncePost rt S σ fun _ ↦ False)

/-- **`dlsym(RTLD_DEFAULT, name)`** (RDI `0`, RSI) for `__pthread_get_minstack`: RAX is `0`, or the function's
address. -/
def DlsymMinStackSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "dlsym") (fun m ↦ CallPre rt S σ m ∧ reg m .rdi = 0 ∧ CStrAt σ S m (reg m .rsi))
    (fun m m' ↦ Topo.OncePost rt S σ (fun _ ↦ False) m m' ∧
      (reg m' .rax = 0 ∨ reg m' .rax = (Kraken.label! minStackFnLabel).toBitVec))

/-- **`__pthread_get_minstack(attr)`**, if the C library has it: any result. An earlier run may have found it, so the
contract does not depend on a call of `dlsym`. -/
def MinStackSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  (Kraken.label! minStackFnLabel).toBitVec ≠ 0 → ∀ σ, Spec (Kraken.label! minStackFnLabel) (CallPre rt S σ)
    (Topo.OncePost rt S σ fun _ ↦ False)

/-- What the spawn loop takes of the C library, besides `pthread_create`, `__cxa_thread_atexit_impl` and the
allocator. -/
structure SpawnLibc [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop where
  getenv : GetenvSpec rt S
  strlen : StrlenSpec S
  attrInit : AttrInitSpec rt A S
  attrStack : AttrSetStackSizeSpec rt A S
  attrDestroy : AttrDestroySpec rt A S
  detach : DetachSpec rt S
  sysconf : SysconfPageSpec rt S
  dlsym : DlsymMinStackSpec rt S
  minStack : MinStackSpec rt S

end

end ProverAsm.Runtime.Spawn
