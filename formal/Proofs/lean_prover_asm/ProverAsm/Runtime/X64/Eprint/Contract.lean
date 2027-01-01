module

public import ProverAsm.Runtime.X64.Hrk.Calls
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.CallThen
public import Bridge.ProverX64V3Clmul.Code.Runtime.StdioEprint

/-!
# The contract of `std::io::stdio::__eprint`

`__eprint` is what `eprintln!` calls: it locks `stderr`, gives the message to `core::fmt::write` with a writer for `stderr`, and
unlocks. If the message can not be written it panics.

- `EprintPre`, `EprintPost`: the entry and the return. `stderr` is free at both. The return keeps the caller's registers, its
  stack and all memory but the runtime's, the stack below, and `EprintWrites`.
- `AtStderrFailure`: the one stop, `panic_fmt` called by directive 137 of `__eprint`.
- **`EprintReturnsOrFails`**: the function returns so or it is at this stop. It has no other end.
- `FailedWrite e K`: a call of `write` for the descriptor `2`, with `K`, gave `-1` with an `errno` other than `EINTR` and `EBADF`, or
  it gave `0` for a buffer that is not empty. std takes a write of nothing as an error too.
- `AtStderrCause e s0`: the stop with such a call on a run from `s0` to it. `StderrAt`: with its places in one given execution.

**A premise, for `core::fmt::write`** with this writer: `FmtWriteSpec`, and `FmtWriteOn` for one given execution, where the call may
never return. `Message` is the message with the bytes that its formatting reads. The writer's code
(`Adapter<StderrLock>::write_str` and `Stderr::write_all`) is not in the ingested code. So the calls of `write` are inside this
premise, and with them the retry of a call that `EINTR` ends.

**Not said**: what is written; that the failed call is the last one before the stop. The code makes no allocation of its own.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (Runs BackFrom)

@[expose] public section

/-! ## The memory -/

/-- `stderr`: at `0` the id of the thread that holds the lock (8 bytes), at `8` the futex, at `12` how often it holds the lock
(4 bytes each), at `16` the borrow flag of the `RefCell` (8 bytes). -/
def stderrLabel : Label := "_RNvNvNtNtCs8ZKwes1zzDd_3std2io5stdio6stderr8INSTANCE"

/-- `std`'s counter of thread ids. -/
def counterLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER"

/-- The offset of the thread-local `ID` in its module's block, and the `tls_index` of the access to it. -/
def idOffsetLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"
def idIndexLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@TLSLD"

/-- `core::fmt::write`. -/
def fmtWriteLabel : Label := "_RNvNtCskADBYZwJmSU_4core3fmt5write"

/-- The vtable of `Adapter<StderrLock>`, the writer that `__eprint` gives to `core::fmt::write`, and its three functions. -/
def adapterVtable : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.67"
def adapterWriteStr : Label :=
  "_RNvXNvNtNtCskADBYZwJmSU_4core2io5write17default_write_fmtINtB2_7AdapterNtNtNtCs8ZKwes1zzDd_3std2io5stdio10StderrLockENtNtB8_3fmt5Write9write_strB1d_"
def adapterWriteChar : Label :=
  "_RNvYINtNvNtNtCskADBYZwJmSU_4core2io5write17default_write_fmt7AdapterNtNtNtCs8ZKwes1zzDd_3std2io5stdio10StderrLockENtNtBb_3fmt5Write10write_charB1a_"
def adapterWriteFmt : Label :=
  "_RNvYINtNvNtNtCskADBYZwJmSU_4core2io5write17default_write_fmt7AdapterNtNtNtCs8ZKwes1zzDd_3std2io5stdio10StderrLockENtNtBb_3fmt5Write9write_fmtB1a_"

/-- The `ID` of the thread whose block of thread-local storage is at `tb`. -/
def idCell [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf idOffsetLabel

/-- **The statics of `__eprint`**: `stderr`, the thread's `ID`, the counter of the ids, and `OS_FUNCTIONS`, which the writer sets. -/
def eprintStatics [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf stderrLabel, 24), (idCell tb, 8), (addrOf counterLabel, 8), (addrOf hrkOsFunctions, 8)]

/-- **Words of the image that the writer reads**, each with its value: its vtable, the GOT slots of `write` and `__errno_location`,
and `is_interrupted` in std's table. -/
def writerWords [Kraken.Labels] : List (BitVec 64 × BitVec 64) :=
  [(addrOf adapterVtable + 24#64, addrOf adapterWriteStr), (addrOf adapterVtable + 32#64, addrOf adapterWriteChar),
    (addrOf adapterVtable + 40#64, addrOf adapterWriteFmt), (gotAddr "write", addrOf "write"),
    (gotAddr "__errno_location", addrOf "__errno_location"), (addrOf hrkOsTable + 16#64, addrOf hrkIsInterrupted)]

/-- **`stderr` is free**: no thread holds the lock, and the `RefCell` is not borrowed. -/
structure StderrFree [Kraken.Labels] (d : DataMem) : Prop where
  owner : WordAt d (addrOf stderrLabel) 8 0
  futex : WordAt d (addrOf stderrLabel + 8#64) 4 0
  count : WordAt d (addrOf stderrLabel + 12#64) 4 0
  borrow : WordAt d (addrOf stderrLabel + 16#64) 8 0

/-- The byte `p` is data memory that a call with `S` bytes of stack leaves as it is, if it writes the regions `W`. -/
def Unwritten (σ : RtState) (S : Nat) (W : List (BitVec 64 × Nat)) (m : MachineData) (p : BitVec 64) : Prop :=
  (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions W p

/-- **A message**, `format_args!`: the template at `tpl`, the arguments at `args`. `Is d` says that the memory `d` has it, with all that
its formatting reads, and `foot` are the bytes that `Is` depends on. -/
structure Message where
  tpl : BitVec 64
  args : BitVec 64
  foot : BitVec 64 → Prop
  Is : DataMem → Prop
  frame : ∀ d d', Is d → (∀ p, foot p → d'.get? p = d.get? p) → Is d'

/-- The image's words for the writer and the message are there, and no write to `W` changes them. -/
structure MessageAt [Kraken.Labels] (σ : RtState) (S : Nat) (W : List (BitVec 64 × Nat)) (M : Message) (m : MachineData) : Prop where
  words : ∀ w ∈ writerWords, WordAt m.dmem w.1 8 w.2.toNat ∧ ∀ i < 8, Unwritten σ S W m (w.1 + BitVec.ofNat 64 i)
  is : M.Is m.dmem
  foot : ∀ p, M.foot p → Unwritten σ S W m p

/-- **The regions `W` are the call's to write**: the caller's data memory, pairwise apart, and off the runtime's GOT slots. -/
structure Writable [Kraken.Labels] (σ : RtState) (S : Nat) (W : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  bytes : ∀ r ∈ W, CallerBytes σ S m r.1 r.2
  apart : W.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  got : ∀ r ∈ W, GotApart r.1 r.2

/-! ## The function -/

/-- **The entry of `__eprint`** for the message `M` (RDI, RSI), on the thread with the block `tb`. If the thread has no id, `0`, then
the ids are not used up. -/
structure EprintPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (M : Message) (m : MachineData) : Prop where
  call : CallPre rt S σ m
  rdi : reg m .rdi = M.tpl
  rsi : reg m .rsi = M.args
  free : StderrFree m.dmem
  ids : wordOf m.dmem (idCell tb) 8 = 0 → wordOf m.dmem (addrOf counterLabel) 8 + 1 < 2 ^ 64
  statics : Writable σ S (eprintStatics tb) m
  index : CallerBytes σ S m (addrOf idIndexLabel) 16 ∧ WordAt m.dmem (addrOf idIndexLabel + 8#64) 8 0
  msg : MessageAt σ S (eprintStatics tb) M m

/-- **What `__eprint` leaves changed** besides the runtime's memory and the stack: `OS_FUNCTIONS`, and for a thread that had no id its
`ID` and the counter. -/
def EprintWrites [Kraken.Labels] (tb : BitVec 64) (d : DataMem) (p : BitVec 64) : Prop :=
  InRange (addrOf hrkOsFunctions) 8 p ∨
    wordOf d (idCell tb) 8 = 0 ∧ (InRange (idCell tb) 8 p ∨ InRange (addrOf counterLabel) 8 p)

/-- **The thread's id after the call**: as it was, with the counter; or the next id, if it had none. -/
def IdStep [Kraken.Labels] (tb : BitVec 64) (d d' : DataMem) : Prop :=
  let i := wordOf d (idCell tb) 8
  let c := wordOf d (addrOf counterLabel) 8
  WordAt d' (idCell tb) 8 (if i = 0 then c + 1 else i) ∧ WordAt d' (addrOf counterLabel) 8 (if i = 0 then c + 1 else c)

/-- **The return of `__eprint`**: the callee-saved registers kept, memory changed only in the runtime's memory, on the stack below and
in `EprintWrites`; the runtime given nothing, its live blocks and the hole as before; `stderr` free again. -/
def EprintPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (EprintWrites tb m.dmem) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false ∧
    OsStep m.dmem m'.dmem ∧ StderrFree m'.dmem ∧ IdStep tb m.dmem m'.dmem

/-- **The stop when the message can not be written**: the entry of `panic_fmt`, called by directive 137 of `__eprint`. It says nothing
of a failed call. -/
def AtStderrFailure [Host] (st : MachineState) : Prop :=
  ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code k ∧ st.pc = Kraken.label! panicFmtLabel ∧
    retOf st.data = Host.addrOf (k + 138)

/-- **`__eprint` returns or fails**: from its entry it returns as `EprintPost` says, or it is at `AtStderrFailure`. -/
def EprintReturnsOrFails [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (M : Message) : Prop :=
  ∀ σ, SpecOrStopIn AtStderrFailure (Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel) (EprintPre rt S σ tb M)
    (EprintPost rt S σ tb)

/-! ## The cause of the stop -/

/-- **A call of `write` for the descriptor `2`, from `c` with the return `r`, failed**, and `K c r`. `e` is the address of the thread's
`errno`. `4` is `EINTR`, for which std writes again, and `9` is `EBADF`, which std takes as a success for `stderr`. -/
def FailedWrite (e : BitVec 64) (K : MachineData → MachineData → Prop) : Prop :=
  ∃ c r, K c r ∧ reg c .rdi = 2#64 ∧
    (reg r .rax = -1#64 ∧ wordOf r.dmem e 4 ≠ 4 ∧ wordOf r.dmem e 4 ≠ 9 ∨ reg r .rax = 0#64 ∧ reg c .rdx ≠ 0#64)

/-- **A run from `a` to `b` makes the call of `write` from `c` with the return `r`.** -/
def WriteOn [Host] (a b : MachineState) (c r : MachineData) : Prop :=
  Runs Host.exe a ⟨c, Kraken.label! "write"⟩ ∧ Runs Host.exe ⟨c, Kraken.label! "write"⟩ ⟨r, retOf c⟩ ∧ Runs Host.exe ⟨r, retOf c⟩ b

/-- **The execution `t` makes this call between its places `p` and `k`.** -/
def WriteAt [Host] (t : Nat → MachineState) (p k : Nat) (c r : MachineData) : Prop :=
  ∃ i j, p ≤ i ∧ i < j ∧ j < k ∧ t i = ⟨c, Kraken.label! "write"⟩ ∧ t j = ⟨r, retOf c⟩

/-- **The stop, with a failed `write` on a run from `s0` to it.** -/
def AtStderrCause [Host] (e : BitVec 64) (s0 st : MachineState) : Prop :=
  AtStderrFailure st ∧ FailedWrite e (WriteOn s0 st)

/-- **At the place `k` of `t` the stop of the call of `__eprint` that `t` enters at `p`**, with a `write` that failed between the two. -/
def StderrAt [Host] (t : Nat → MachineState) (p : Nat) (e : BitVec 64) (k : Nat) : Prop :=
  p < k ∧ AtStderrFailure (t k) ∧ FailedWrite e (WriteAt t p k)

/-! ## `core::fmt::write` with the writer for `stderr` -/

/-- What `core::fmt::write` writes for the writer at `a`: the writer's error, the borrow flag of `stderr`, and `OS_FUNCTIONS`. -/
def writerRegions [Kraken.Labels] (a : BitVec 64) : List (BitVec 64 × Nat) :=
  [(a + 8#64, 8), (addrOf stderrLabel + 16#64, 8), (addrOf hrkOsFunctions, 8)]

/-- **The entry of `core::fmt::write`** for the writer at RDI, its vtable at RSI, and the message `M` (RDX, RCX). The writer is the
address of a word that holds `stderr`'s address, and an error, `0` for none. -/
structure WritePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (M : Message) (m : MachineData) : Prop where
  call : CallPre rt S σ m
  rsi : reg m .rsi = addrOf adapterVtable
  rdx : reg m .rdx = M.tpl
  rcx : reg m .rcx = M.args
  lock : ∃ x : BitVec 64, WordAt m.dmem (reg m .rdi) 8 x.toNat ∧ WordAt m.dmem x 8 (addrOf stderrLabel).toNat ∧
    (NoWrap (reg m .rdi) 8 ∧ NoWrap x 8) ∧ ∀ i < 8, Unwritten σ S (writerRegions (reg m .rdi)) m (reg m .rdi + BitVec.ofNat 64 i) ∧
      Unwritten σ S (writerRegions (reg m .rdi)) m (x + BitVec.ofNat 64 i)
  error : WordAt m.dmem (reg m .rdi + 8#64) 8 0
  borrow : WordAt m.dmem (addrOf stderrLabel + 16#64) 8 0
  regions : Writable σ S (writerRegions (reg m .rdi)) m
  msg : MessageAt σ S (writerRegions (reg m .rdi)) M m

/-- **The return of `core::fmt::write`**: AL is `0` and the writer has no error, or AL is not `0` and the writer has one, after a
failed `write` with `K`. -/
def WritePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e : BitVec 64) (K : MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (InRegions (writerRegions (reg m .rdi))) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
    m'.df = false ∧ OsStep m.dmem m'.dmem ∧ WordAt m'.dmem (addrOf stderrLabel + 16#64) 8 0 ∧
    ((reg m' .rax).setWidth 8 = 0#8 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 0 ∨
      (reg m' .rax).setWidth 8 ≠ 0#8 ∧ (∃ w : BitVec 64, w ≠ 0#64 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 w.toNat) ∧ FailedWrite e K)

/-- **The premise for `core::fmt::write`** with the writer for `stderr` and the message `M`: it returns, and an error has a failed
`write` on the run through it. It says that the formatting of `M` neither stops nor gives an error of its own. -/
def FmtWriteSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) (M : Message) : Prop :=
  ∀ σ m, WritePre rt S σ M m → Eventually (step1 Host.exe)
    (fun st ↦ BackFrom m st ∧ WritePost rt S σ e (WriteOn ⟨m, Kraken.label! fmtWriteLabel⟩ st) m st.data) ⟨m, Kraken.label! fmtWriteLabel⟩

/-- **The same in the execution `t`**, where the call may have no return: a `write` can block. -/
def FmtWriteOn [Host] (t : Nat → MachineState) (rt : Runtime) (S : Nat) (e : BitVec 64) (M : Message) : Prop :=
  ∀ σ m i, WritePre rt S σ M m → t i = ⟨m, Kraken.label! fmtWriteLabel⟩ →
    (∃ j, i < j ∧ BackFrom m (t j) ∧ WritePost rt S σ e (WriteAt t i j) m (t j).data) ∨ ∀ j, i < j → ¬ BackFrom m (t j)

/-- **At the place `k` the execution `t` enters `core::fmt::write` from `__eprint`, and it never returns from there.** -/
def EprintBlocked [Host] (t : Nat → MachineState) (k : Nat) : Prop :=
  ∃ kc c, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.StdioEprint.code kc ∧ retOf c = Host.addrOf (kc + 59) ∧
    t k = ⟨c, Kraken.label! fmtWriteLabel⟩ ∧ ∀ j, k < j → ¬ BackFrom c (t j)

end

end ProverAsm.Runtime.Eprint
