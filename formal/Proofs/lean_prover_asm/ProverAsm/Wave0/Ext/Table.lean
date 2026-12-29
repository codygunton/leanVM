import ProverAsm.Wave0.Ext.Step
import ProverAsm.Runtime.LibcWitness.Together

/-!
# The promises of the C library's functions (a held proposal, untrusted)

Each promise is the present contract with the guard that the real function needs, a stack budget of at least `S0`, and
the bytes it may access. `syscall` has a promise for each covered mode and none for the others.
-/

namespace Wave0.External

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement

/-! ## The guards -/

/-- The `i`th 64-bit lane of a vector register. -/
def laneOf (z : RegZmms) (r : RegMm) (i : Nat) : BitVec 64 := BitVec.extractLsb' (64 * i) 64 (z.get512 r)

/-- `x` is above zero, an infinity or a NaN with a clear sign bit: the arguments for which the C library's `log10` does
not write `errno`. -/
def Log10Arg (m : MachineData) : Prop :=
  let x := laneOf m.zmms .mm0 0
  x.toNat < 2 ^ 63 ∧ x ≠ 0

/-- The C library's `syscall` loads a seventh argument from the 8 bytes above the return address, in every mode. -/
def SeventhArg (m : MachineData) : Prop := Mapped m.dmem (rspOf m + 8#64) 8

/-- `errno`, the 4 bytes at `e`, is the runtime's memory. -/
def ErrnoOwned (σ : RtState) (d : DataMem) (e : BitVec 64) : Prop :=
  Mapped d e 4 ∧ ∀ i < 4, σ.own (e + BitVec.ofNat 64 i)

/-- **The runtime's precondition for a function that may write `errno`**: the allocators do when they fail. Then the write
is one in the runtime's memory, which the postconditions allow. -/
def AllocPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e : BitVec 64) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ ErrnoOwned σ m.dmem e

/-- Each state of the runtime owns `errno`: how a caller gives `AllocPre`. -/
def ErrnoIn (rt : Runtime) (e : BitVec 64) : Prop := ∀ σ d, rt.Inv σ d → ErrnoOwned σ d e

/-- **A wake that the kernel accepts**: the futex word is 4 bytes of data memory, aligned. Else the kernel gives an error
and the C library writes `errno`. -/
def WakeArgs (S : Nat) (m : MachineData) : Prop :=
  FutexWakePre S m ∧ m.df = false ∧ (reg m .rsi).toNat % 4 = 0 ∧ Mapped m.dmem (reg m .rsi) 4 ∧ SeventhArg m

/-- **`syscall(SYS_getrandom, buf, n, flags)`** as `std` makes it: 1 to 16 bytes, `GRND_NONBLOCK` or `GRND_INSECURE`, the
buffer the caller's, and `errno` (4 bytes at `e`) the runtime's. -/
def EntropyArgs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e : BitVec 64) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (reg m .rdi).toNat = 318 ∧ 0 < (reg m .rdx).toNat ∧ (reg m .rdx).toNat ≤ 16 ∧
    (reg m .rcx = 1#64 ∨ reg m .rcx = 4#64) ∧ Mapped m.dmem (reg m .rsi) (reg m .rdx).toNat ∧
    NoWrap (reg m .rsi) (reg m .rdx).toNat ∧ GotApart (reg m .rsi) (reg m .rdx).toNat ∧
    (∀ i < (reg m .rdx).toNat, ¬ σ.own (reg m .rsi + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i)) ∧
    ErrnoOwned σ m.dmem e ∧ SeventhArg m

/-- Its return: RAX is -1, with the cause in `errno`, or a count of at most `n`. Memory changes in the buffer, the
runtime's memory and the scratch stack. Nothing is said of the bytes. -/
def EntropyPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (InRange (reg m .rsi) (reg m .rdx).toNat) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live) ∧
    HoleKept m m' ∧ (reg m' .rax = -1#64 ∨ (reg m' .rax).toNat ≤ (reg m .rdx).toNat) ∧ m'.df = false

/-! ## The bytes -/

/-- What a function of the allocator or the loader may access: the runtime's memory, unmapped memory, its stack and the
return address, and the blocks `B`. -/
def rtAcc (σ : RtState) (S : Nat) (B : BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ scratchRet m S q ∨ B q

/-- No permitted end but the return. -/
def noHalt (_ : MachineData) (_ : Halt) : Prop := False

/-- **The one end of `__cxa_thread_atexit_impl` that is no return**: its own allocation failed, in the call entered at
`m`. The process must show this cause at the function's bound target and for this invocation (`System.Shows`). No other end
of the process is allowed. The promise does not say that memory suffices. -/
def registerFails (m : MachineData) (h : Halt) : Prop := h = .registerOom m

/-! ## The table -/

/-- **The table**, for the runtime `rt`, the largest stack use `S0` of a deployed function, and `errno` at `e`. Not in it:
`__tls_get_addr` (the linked process does not call it), the other modes of `syscall`, and every function of the image. -/
inductive RuntimeTable [Kraken.Labels] (rt : Runtime) (S0 : Nat) (e : BitVec 64) : Table
  | memcpy (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "memcpy"
      { pre := fun m => MemcpyPre m ∧ StackOk m S ∧ m.df = false
        post := fun m m' => UpToScratch S MemcpyPost m m' ∧ m'.df = false
        halts := noHalt
        rd := fun m q => InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q
        wr := fun m q => InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q }
  | memmove (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "memmove"
      { pre := fun m => MemmovePre S m ∧ m.df = false
        post := fun m m' => UpToScratch S MemmovePost m m' ∧ m'.df = false
        halts := noHalt
        rd := fun m q => InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q
        wr := fun m q => InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q }
  | memset (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "memset"
      { pre := fun m => MemsetPre m ∧ StackOk m S ∧ m.df = false
        post := fun m m' => UpToScratch S MemsetPost m m' ∧ m'.df = false
        halts := noHalt
        rd := fun m => scratchRet m S
        wr := fun m q => InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q }
  | bcmp (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "bcmp"
      { pre := fun m => BcmpPre S m ∧ m.df = false
        post := BcmpPost S
        halts := noHalt
        rd := fun m q => InRange (reg m .rdi) (reg m .rdx).toNat q ∨ InRange (reg m .rsi) (reg m .rdx).toNat q ∨
          scratchRet m S q
        wr := fun m => scratch m S }
  | malloc (S) (h : S0 ≤ S) (σ) : RuntimeTable rt S0 e "malloc"
      { pre := fun m => AllocPre rt S σ e m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false
        post := fun m m' => (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
          (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false
        halts := noHalt
        rd := rtAcc σ S fun _ => False
        wr := rtAcc σ S fun _ => False }
  | calloc (S) (h : S0 ≤ S) (σ) : RuntimeTable rt S0 e "calloc"
      { pre := fun m => AllocPre rt S σ e m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ m.df = false
        post := fun m m' => CallocPost rt S σ m m' ∧ m'.df = false
        halts := noHalt
        rd := rtAcc σ S fun _ => False
        wr := rtAcc σ S fun _ => False }
  | realloc (S) (h : S0 ≤ S) (σ n0) : RuntimeTable rt S0 e "realloc"
      { pre := fun m => AllocPre rt S σ e m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
          NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
          0 < (reg m .rsi).toNat ∧ m.df = false
        post := fun m m' => let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
          (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
            (q ≠ 0 ∧ RtPost rt S σ σ' (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
              MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
              σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false
        halts := noHalt
        rd := fun m => rtAcc σ S (InRange (reg m .rdi) n0) m
        wr := fun m => rtAcc σ S (InRange (reg m .rdi) n0) m }
  | posixMemalign (S) (h : S0 ≤ S) (σ) : RuntimeTable rt S0 e "posix_memalign"
      { pre := fun m => let out := reg m .rdi; let a := (reg m .rsi).toNat
          AllocPre rt S σ e m ∧ (∃ k, 3 ≤ k ∧ a = 2 ^ k) ∧ Mapped m.dmem out 8 ∧ NoWrap out 8 ∧
            (∀ i < 8, ¬ σ.own (out + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (out + BitVec.ofNat 64 i)) ∧
            GotApart out 8 ∧ 0 < (reg m .rdx).toNat ∧ m.df = false
        post := fun m m' => let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
          (∃ σ', (((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
              RtPost rt S σ σ' (InRange out 8) m m' ∧ NoGift σ σ' m ∧ WordAt m'.dmem out 8 q.toNat ∧
              Handed S σ σ' (fun _ ↦ False) m m' q n ∧ q.toNat % a = 0 ∧ σ'.live = (q, n) :: σ.live) ∨
            ((reg m' .rax).setWidth 32 ≠ 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧
              σ'.live = σ.live)) ∧ HoleKept m m') ∧ m'.df = false
        halts := noHalt
        rd := fun m => rtAcc σ S (InRange (reg m .rdi) 8) m
        wr := fun m => rtAcc σ S (InRange (reg m .rdi) 8) m }
  | free (S) (h : S0 ≤ S) (σ n) : RuntimeTable rt S0 e "free"
      { pre := fun m => FreePre rt S σ n m ∧ m.df = false
        post := fun m m' => FreePost rt S σ n m m' ∧ m'.df = false
        halts := noHalt
        rd := fun m => rtAcc σ S (InRange (reg m .rdi) n) m
        wr := fun m => rtAcc σ S (InRange (reg m .rdi) n) m }
  | wake (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "syscall"
      { pre := WakeArgs S
        post := fun m m' => NoEffectPost S m m' ∧ m'.df = false
        halts := noHalt
        rd := fun m q => scratchRet m S q ∨ InRange (rspOf m + 8#64) 8 q
        wr := fun m => scratch m S }
  | entropy (S) (h : S0 ≤ S) (σ) : RuntimeTable rt S0 e "syscall"
      { pre := EntropyArgs rt S σ e
        post := EntropyPost rt S σ
        halts := noHalt
        rd := fun m q => scratchRet m S q ∨ InRange (rspOf m + 8#64) 8 q ∨ σ.own q
        wr := fun m => rtAcc σ S (InRange (reg m .rsi) (reg m .rdx).toNat) m }
  | log10 (S) (h : S0 ≤ S) : RuntimeTable rt S0 e "log10"
      { pre := fun m => StackOk m S ∧ m.df = false ∧ Log10Arg m
        post := NoEffectPost S
        halts := noHalt
        rd := fun m => scratchRet m S
        wr := fun m => scratch m S }
  | cxaThreadAtexit (S) (h : S0 ≤ S) (σ) : RuntimeTable rt S0 e "__cxa_thread_atexit_impl"
      { pre := fun m => AllocPre rt S σ e m ∧ m.df = false
        post := fun m m' => (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
          m'.df = false
        halts := registerFails
        rd := rtAcc σ S fun _ => False
        wr := rtAcc σ S fun _ => False }

/-! ## The end statement's one new permitted end (a proposal for the trusted text) -/

/-- **The registration of a thread-local's destructor ran out of memory**: `__cxa_thread_atexit_impl`'s own allocation
failed, and the C library ended the process. No other end is in it: no `abort` of another cause, no other exit of the
library. The end is of the one invocation `m` in which the run is at that moment (`stepX` takes it from the call's own
promise, `System.Shows` compares `m`); a failure in a call that the run is not in is not permitted. -/
def AtRegisterFailure (h : Halt) : Prop := ∃ m, h = .registerOom m

/-- **A run of an entry over the new step**: it comes to `Q`, today's condition at the end (the return, or
`AtAllocFailure`), or the process ends by `AtRegisterFailure`. -/
def RunsTo [_root_.Host] (E : Table) (tb : BitVec 64) (Q : MachineState → Prop) (s : MachineState) : Prop :=
  Eventually (stepX E tb AtRegisterFailure) Q s

/-- The table's own ends are only that one. -/
theorem halts_only [Kraken.Labels] {rt : Runtime} {S0 : Nat} {e : BitVec 64} {l : Label} {c : Promise}
    (hc : RuntimeTable rt S0 e l c) {m : MachineData} {h : Halt} (hh : c.halts m h) :
    l = "__cxa_thread_atexit_impl" ∧ AtRegisterFailure h := by
  cases hc <;> first | exact ⟨rfl, m, hh⟩ | exact (hh : False).elim

/-! ## No promise is a miracle -/

/-- A return that writes RAX and nothing else. -/
def back (m : MachineData) (v : BitVec 64) : MachineState :=
  ⟨{ m with regs := (m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v }, retOf m⟩

theorem back_rsp (m : MachineData) (v : BitVec 64) : rspOf (back m v).data = rspOf m + 8#64 := by
  show ((m.regs.set64 .rsp _).set64 .rax v).get64 .rsp = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

theorem back_rax (m : MachineData) (v : BitVec 64) : reg (back m v).data .rax = v :=
  (get64_set64_self _ .rax v : ((m.regs.set64 .rsp (rspOf m + 8#64)).set64 .rax v).get64 .rax = v)

theorem back_saved (m : MachineData) (v : BitVec 64) : Saved m (back m v).data := by
  refine ⟨fun r hr => ?_, fun _ h => h⟩
  show ((m.regs.set64 .rsp _).set64 .rax v).get64 r = _
  rw [get64_set64_ne _ _ (fun h => by subst h; exact absurd hr (by decide)),
    get64_set64_ne _ _ (fun h => by subst h; exact absurd hr (by decide))]

theorem back_rt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} (v : BitVec 64)
    (G : BitVec 64 → Prop) (h : RtPre rt S σ m) : RtPost rt S σ σ G m (back m v).data :=
  ⟨back_saved m v, h.2.1, h.2.2.1, fun _ _ => rfl, fun _ h => .inl h, h.2.2.2.2.1⟩

theorem all_exists {e : Effects} {P : MachineState → Prop} (h : e.All P) : ∃ st, P st := by
  induction e with
  | done a => exact ⟨a, h⟩
  | @undefined _ _ cont ih => exact ih _ (h (Kraken.NondetSupportingType.from_hash 0))
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- **A run of the machine is never a miracle**: it reaches some state. -/
theorem run_exists {exe : Executable} {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 exe) P s) :
    ∃ st, P st := by
  induction h with
  | done s h => exact ⟨s, h⟩
  | step _ _ h _ ih =>
    obtain ⟨st, hst⟩ := all_exists h
    exact ih st hst

/-- What `free` needs of the runtime for its promise to be possible: some state of it after it took the block back. -/
def CanFree [Kraken.Labels] (rt : Runtime) (S0 : Nat) : Prop :=
  ∀ S, S0 ≤ S → ∀ σ n m, FreePre rt S σ n m ∧ m.df = false → ∃ m', rspOf m' = rspOf m + 8#64 ∧
    FreePost rt S σ n m m' ∧ m'.df = false

/-- **Every promise of the table allows an end of every admitted call**, for any labels, runtime and budget. For `free`
it needs a runtime that can take a block back (`CanFree`). -/
theorem table_noMiracle [Kraken.Labels] {rt : Runtime} {S0 : Nat} {e : BitVec 64} (hf : CanFree rt S0) :
    NoMiracle (RuntimeTable rt S0 e) := by
  have hw : ∀ S, letI : _root_.Host := LibcWitness.host
      MemcpySpec S ∧ MemmoveSpec S ∧ MemsetSpec S ∧ BcmpSpec S := fun S => by
    obtain ⟨h1, h2, h3, h4, -⟩ := LibcWitness.contracts_hold S 0 0
    exact ⟨h1, h2, h3, h4⟩
  intro l c m hc hm
  cases hc with
  | memcpy S h => obtain ⟨st, h⟩ := run_exists ((hw S).1 m hm); exact .inl ⟨st, h⟩
  | memmove S h => obtain ⟨st, h⟩ := run_exists ((hw S).2.1 m hm); exact .inl ⟨st, h⟩
  | memset S h => obtain ⟨st, h⟩ := run_exists ((hw S).2.2.1 m hm); exact .inl ⟨st, h⟩
  | bcmp S h => obtain ⟨st, h⟩ := run_exists ((hw S).2.2.2 m hm.1); exact .inl ⟨st, h⟩
  | malloc S h σ =>
    exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, ⟨σ, back_rt 0 _ hm.1.1, .inl ⟨back_rax m 0, rfl⟩, fun _ _ h => h⟩, hm.2.2⟩⟩
  | calloc S h σ =>
    exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, ⟨σ, ⟨back_rt 0 _ hm.1.1, .inl ⟨back_rax m 0, rfl⟩, fun _ _ h => h⟩,
      fun h => absurd (back_rax m 0) h⟩, hm.2.2⟩⟩
  | realloc S h σ n0 =>
    exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, ⟨σ, .inl ⟨back_rax m 0, back_rt 0 _ hm.1.1, rfl⟩, fun _ _ h => h⟩,
      hm.2.2.2.2.2.2⟩⟩
  | posixMemalign S h σ =>
    refine .inl ⟨back m 12, ⟨rfl, back_rsp m 12, ⟨σ, .inr ⟨?_, back_rt 12 _ hm.1.1, rfl⟩, fun _ _ h => h⟩,
      hm.2.2.2.2.2.2.2⟩⟩
    show (reg (back m 12).data .rax).setWidth 32 ≠ 0
    rw [back_rax]
    decide
  | free S h σ n =>
    obtain ⟨m', h1, h2⟩ := hf S h σ n m hm
    exact .inl ⟨⟨m', retOf m⟩, ⟨rfl, h1, h2⟩⟩
  | wake S h => exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, ⟨fun _ _ => rfl, back_saved m 0⟩, hm.2.1⟩⟩
  | entropy S h σ =>
    exact .inl ⟨back m (-1#64), ⟨rfl, back_rsp m _, ⟨σ, back_rt _ _ hm.1, fun _ h => .inl h, rfl⟩, fun _ _ h => h,
      .inl (back_rax m _), hm.2.1⟩⟩
  | log10 S h => exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, fun _ _ => rfl, back_saved m 0⟩⟩
  | cxaThreadAtexit S h σ =>
    exact .inl ⟨back m 0, ⟨rfl, back_rsp m 0, ⟨σ, back_rt 0 _ hm.1.1, rfl, fun _ _ h => h⟩, hm.2⟩⟩

/-! ## The witness (option (c), as that only) -/

/-- **A joint witness on the witness's own host**: small routines there keep every promise but `entropy`'s, at every
budget, one state meets `AllocPre` at 16 bytes, and that runtime can free. It is no evidence for the
deployed library. -/
theorem jointWitness :
    letI : _root_.Host := LibcWitness.host
    (∀ e S0 l c, RuntimeTable LibcWitness.wrt S0 e l c → (∀ S σ, c.pre ≠ EntropyArgs LibcWitness.wrt S σ e) → ∀ m, c.pre m →
      Eventually (step1 _root_.Host.exe) (c.Returns m) ⟨m, Kraken.label! l⟩) ∧
    CanFree LibcWitness.wrt 0 ∧ AllocPre LibcWitness.wrt 16 LibcWitness.σ0 0x10000000#64 LibcWitness.m0 := by
  let _ : _root_.Host := LibcWitness.host
  refine ⟨fun e S0 l c hc hne m hm => ?_, fun S _ σ n m hm => ?_, LibcWitness.rtPre_inhabited, ?_, ?_⟩
  · cases hc with
    | memcpy S h => exact (LibcWitness.contracts_hold S 0 0).1 m hm
    | memmove S h => exact (LibcWitness.contracts_hold S 0 0).2.1 m hm
    | memset S h => exact (LibcWitness.contracts_hold S 0 0).2.2.1 m hm
    | bcmp S h => exact (LibcWitness.contracts_hold S 0 0).2.2.2.1 m hm.1
    | malloc S h σ => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.1 σ m ⟨hm.1.1, hm.2⟩
    | calloc S h σ => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.1 σ m ⟨hm.1.1, hm.2⟩
    | realloc S h σ n => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.1 σ n m ⟨hm.1.1, hm.2⟩
    | posixMemalign S h σ => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.1 σ m ⟨hm.1.1, hm.2⟩
    | free S h σ n => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.2.1 σ n m hm
    | wake S h => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.2.2.1 m ⟨hm.1, hm.2.1⟩
    | entropy S h σ => exact absurd rfl (hne S σ)
    | log10 S h => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 m hm.1
    | cxaThreadAtexit S h σ => exact (LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 σ m ⟨hm.1.1, hm.2⟩
  · obtain ⟨st, h⟩ := run_exists ((LibcWitness.contracts_hold S 0 0).2.2.2.2.2.2.2.2.1 σ n m hm)
    exact ⟨st.data, h.2.1, h.2.2⟩
  · obtain ⟨h, hi⟩ := LibcWitness.rtPre_inhabited.2.1
    exact fun i hi' => hi.1.1 i (by omega)
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

end Wave0.External
