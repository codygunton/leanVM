module

public import ProverAsm.Runtime.X64.Confined
public import ProverAsm.Runtime.X64.Fmt.Kit
public import ProverAsm.Runtime.X64.Topology.Effect
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register

/-!
# The contracts of the functions that a turn of the pool's spawn loop calls

One definition per function, in the form of `Topology/Effect.lean`: the entry `CallOk`, the effect `Eff`. Each names pinned
code, and is proved in this directory. A run ends in the return or at `AllocStop`, a failed allocation, and at no other stop:
what else could stop (a capacity overflow, a zero byte in the thread's name) is excluded by the entry. `SpecOr.weaken` gives
the contract with any larger set of stops.

The contracts of `SpawnHooks::drop`, `CString::_from_vec_unchecked`, `finish_grow` and `Thread::new` are stated for any step
relation (`tr`). `format!`'s is in `NameFormat.lean`.

The statics and constants that a function reads are premises of its contract: facts of the image and of the loader.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64.Sym.Cfg (SpecR)
open ProverAsm.Runtime.X64.Fmt (SpecOr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo

@[expose] public section

/-- **A contract with more stops.** The contracts here end at `AllocStop` only; `AtStop`, or a list of named stops with a
failed allocation in it, follows. -/
theorem _root_.ProverAsm.Runtime.X64.Fmt.SpecOr.weaken [Host] {tr : Steps} {Stp Stp' : MachineState → Prop} {entry : Int64}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOr tr Stp entry P Q)
    (hs : ∀ st, Stp st → Stp' st) : SpecOr tr Stp' entry P Q := fun m hm ↦ (h m hm).monoR fun st ↦ Or.imp_right (hs st)

/-- No byte of the `n` at `a` is in one of the blocks. -/
def OffBlks (bs : List Blk) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, ¬ InBlks bs (a + BitVec.ofNat 64 i)

/-- **The GOT slot of `l`**, a function that is not one of `runtimeSyms`: it holds the function's address, is the
caller's memory, and is apart from what the call writes (`ws`). -/
def SlotOk [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (l : Label) (ws : List Blk) : Prop :=
  WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ CallerBytes σ S m (gotAddr l) 8 ∧
    ∀ w ∈ ws, Apart w.1 w.2 (gotAddr l) 8

/-! ## `SpawnHooks::drop` -/

/-- `<std::thread::spawnhook::SpawnHooks as Drop>::drop`. -/
def hooksDropLabel : Label :=
  "_RNvXNtNtCs8ZKwes1zzDd_3std6thread9spawnhookNtB2_10SpawnHooksNtNtNtCskADBYZwJmSU_4core3ops4drop4Drop4drop"

/-- What `HooksDropSpec` asks of the entry. -/
abbrev HooksDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 8 ∧ WordAt m.dmem (reg m .rdi) 8 0

/-- What `HooksDropSpec` says of the return. -/
abbrev HooksDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  Eff rt S σ σ (InRange (reg m .rdi) 8) [] [] m m' ∧ WordAt m'.dmem (reg m .rdi) 8 0

/-- **`SpawnHooks::drop(h)`** (RDI) of a list with no hook: no effect. -/
def HooksDropSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecR tr (Kraken.label! hooksDropLabel) (HooksDropPre rt S σ) (HooksDropPost rt S σ)

/-- `HooksDropSpecR` at one machine step. -/
def HooksDropSpec [Host] (rt : Runtime) (S : Nat) : Prop := HooksDropSpecR (step1 Host.exe) rt S

/-! ## `register` -/

/-- **`thread_local::destructors::linux_like::register(obj, dtor)`** (RDI, RSI), with `__cxa_thread_atexit_impl` linked:
no effect but on the runtime, or the run ends in each set `E` that has the ends of `__cxa_thread_atexit_impl`'s calls. -/
def RegisterDtorSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ E, DtorsIn rt E → ∀ σ m, CallOk rt S σ [] m ∧ CxaThreadAtexitLinked →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ', Eff rt S σ σ' NoG [] [] m st.data ∧ σ'.live = σ.live) ∨ E st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel⟩

/-! ## `getenv`'s closure -/

/-- `std::sys::env::unix::getenv::{closure#0}`. -/
def getenv0Label : Label := "_RNCNvNtNtNtCs8ZKwes1zzDd_3std3sys3env4unix6getenv0B9_"

/-- `ENV_LOCK`'s address. -/
def envLock [Kraken.Labels] : BitVec 64 := addrOf envLockLabel

/-- **`getenv`'s closure `(out, key)`** (RDI, RSI) at a variable that is not set, whose name and a zero byte are `ks`, with
`ENV_LOCK` free: the word at `out` is the tag "no value", `2 ^ 64 - 1`, and the lock is free again. It takes no block and does
not stop. -/
def Getenv0UnsetSpec [Host] (rt : Runtime) (S : Nat) (ks : List UInt8) : Prop :=
  ∀ σ, SpecR (step1 Host.exe) (Kraken.label! getenv0Label)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧ OutOk σ S m envLock 12 ∧ Apart (reg m .rdi) 24 envLock 12 ∧
      WordAt m.dmem envLock 4 0 ∧ SlotOk σ S m "getenv" [(reg m .rdi, 24), (envLock, 12)] ∧
      BytesAt m.dmem (reg m .rsi) ks ∧ CallerBytes σ S m (reg m .rsi) ks.length ∧
      ∀ i < ks.length, ¬ InRange envLock 12 (reg m .rsi + BitVec.ofNat 64 i))
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' (InRange (reg m .rdi) 8) [] [] m m' ∧ WordAt m'.dmem envLock 4 0 ∧
      WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1))

/-! ## `CString::_from_vec_unchecked` -/

/-- `alloc::ffi::c_str::CString::_from_vec_unchecked`. -/
def cstrFromVecLabel : Label := "_RNvMs_NtNtCsgFX3jaOk65H_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked"

/-- **`CString::_from_vec_unchecked(v)`** (RDI) of a `Vec` of `n` bytes at `p`, of capacity `cap`: RAX is a block of
`n + 1` bytes that holds them and a zero byte, RDX is `n + 1`. With `n + 1 < 2 ^ 63` there is no capacity overflow. -/
def CStrFromVecSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p cap n, SpecOr tr AllocStop (Kraken.label! cstrFromVecLabel)
    (fun m ↦ CallOk rt S σ (bufBlk p cap) m ∧ CallerBytes σ S m (reg m .rdi) 24 ∧
      OffBlks (bufBlk p cap) (reg m .rdi) 24 ∧ VecAt m.dmem (reg m .rdi) p cap n ∧ n + 1 < 2 ^ 63)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' NoG (bufBlk p cap) [(reg m' .rax, n + 1)] m m' ∧ (reg m' .rdx).toNat = n + 1 ∧
      m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 n) = some 0 ∧
      ∀ i < n, m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i))

/-- `CStrFromVecSpecR` at one machine step. -/
def CStrFromVecSpec [Host] (rt : Runtime) (S : Nat) : Prop := CStrFromVecSpecR (step1 Host.exe) rt S

/-! ## `RawVecInner::finish_grow` of `alloc` -/

/-- `alloc::raw_vec::RawVecInner::finish_grow`, `alloc`'s own copy, for bytes. -/
def growBytesLabel : Label := "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"

/-- **`finish_grow(out, cap, p, new)`** (RDI, RSI, RDX, RCX) for `0 < new < 2 ^ 63` bytes: the words at `out` are `1` and
the alignment `1`, a failed allocation, after which its callers stop; or the word at `out` is `0`, and then the word at
`out + 8` is a block of `new` bytes that holds the first bytes of the old one. It never stops. -/
def GrowBytesSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecR tr (Kraken.label! growBytesLabel)
    (fun m ↦ CallOk rt S σ (bufBlk (reg m .rdx) (reg m .rsi).toNat) m ∧ OutOk σ S m (reg m .rdi) 24 ∧
      OffBlks (bufBlk (reg m .rdx) (reg m .rsi).toNat) (reg m .rdi) 24 ∧
      (reg m .rsi).toNat ≤ (reg m .rcx).toNat ∧ 0 < (reg m .rcx).toNat ∧ (reg m .rcx).toNat < 2 ^ 63)
    (fun m m' ↦ (WordAt m'.dmem (reg m .rdi) 8 1 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 1 ∧
        ∃ σ', Eff rt S σ σ' (InRange (reg m .rdi) 24) (bufBlk (reg m .rdx) (reg m .rsi).toNat)
          (bufBlk (reg m .rdx) (reg m .rsi).toNat) m m') ∨
      (WordAt m'.dmem (reg m .rdi) 8 0 ∧ ∃ σ' q, WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat ∧
        Eff rt S σ σ' (InRange (reg m .rdi) 24) (bufBlk (reg m .rdx) (reg m .rsi).toNat) [(q, (reg m .rcx).toNat)]
          m m' ∧
        ∀ i < (reg m .rsi).toNat,
          m'.dmem.get? (q + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i)))

/-- `GrowBytesSpecR` at one machine step. -/
def GrowBytesSpec [Host] (rt : Runtime) (S : Nat) : Prop := GrowBytesSpecR (step1 Host.exe) rt S

/-! ## `Thread::new` -/

/-- `std::thread::Thread::new`. -/
def threadNewLabel : Label := "_RNvMs_NtNtCs8ZKwes1zzDd_3std6thread6threadNtB4_6Thread3new"

/-- The constant `Thread::new` loads with `vmovdqa`. -/
def tnConst [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI1071_0").toBitVec

/-- What `ThreadNewSpec` asks of the entry. The name has no zero byte, or the function would panic. -/
abbrev ThreadNewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (cap n : Nat)
    (m : MachineData) : Prop :=
  CallOk rt S σ [(p, cap)] m ∧ CallerBytes σ S m (reg m .rsi) 24 ∧ OffBlks [(p, cap)] (reg m .rsi) 24 ∧
    VecAt m.dmem (reg m .rsi) p cap n ∧ Mapped m.dmem tnConst 16 ∧ NoWrap tnConst 16 ∧ tnConst.toNat % 16 = 0 ∧
    n + 1 < 2 ^ 63 ∧ ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) ≠ some 0

/-- The new `Thread` at RAX, its name of `n` bytes at `q`. -/
abbrev ThreadNewRes (n : Nat) (q : BitVec 64) (m' : MachineData) : Prop :=
  (reg m' .rax).toNat % 8 = 0 ∧ WordAt m'.dmem (reg m' .rax) 8 1 ∧ WordAt m'.dmem (reg m' .rax + 8#64) 8 1 ∧
    WordAt m'.dmem (reg m' .rax + 24#64) 8 q.toNat ∧ WordAt m'.dmem (reg m' .rax + 32#64) 8 (n + 1) ∧ q ≠ 0 ∧
    WordAt m'.dmem (reg m' .rax + 40#64) 4 0

/-- What `ThreadNewSpec` says of the return. -/
abbrev ThreadNewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : BitVec 64) (cap n : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ' q, Eff rt S σ σ' NoG [(p, cap)] [(reg m' .rax, 48), (q, n + 1)] m m' ∧ ThreadNewRes n q m'

/-- **`Thread::new(id, name)`** (RDI, RSI) for a name of `n` bytes at `p`, a `String` of capacity `cap`: RAX is a new
`Thread`, a block of 48 bytes at a multiple of 8, its two counts `1` and its parker's word `0`. Its words at `24` and
`32` are the name as a C string, a new block of `n + 1` bytes at `q`. -/
def ThreadNewSpecR [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p cap n, SpecOr tr AllocStop (Kraken.label! threadNewLabel) (ThreadNewPre rt S σ p cap n)
    (ThreadNewPost rt S σ p cap n)

/-- `ThreadNewSpecR` at one machine step. -/
def ThreadNewSpec [Host] (rt : Runtime) (S : Nat) : Prop := ThreadNewSpecR (step1 Host.exe) rt S

end

end ProverAsm.Runtime.Spawn
