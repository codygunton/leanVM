import Bridge.ProverAsm.Statement.Runtime.Machine
import ProverX64V3Clmul.Runtime.Threads.Design.Run

/-!
# The run relation on x86-64 (DESIGN DRAFT)

Not trusted, not used (`Run.lean`). The machine of a thread (`arch`): at a place of the C library (`lib`) its
step is the call, taken as one step of its contract at the thread's OWN thread pointer (`Call tb`); elsewhere it
is Kraken's `step1` on the thread's registers and the shared memory. A futex wait is `syscall` with RDI `202`,
RDX `FUTEX_WAIT_PRIVATE` or `FUTEX_WAIT_BITSET_PRIVATE` and no time limit (R8 `0`); a wake is RDX
`FUTEX_WAKE(_PRIVATE)` of at least one.

**The defect that this fixes.** Kraken's `MachineData` has no FS base, and `TlsGetAddrSpec` gives one block `tb`
for every state: a run of `step1` has no thread. The pinned file has no `%fs` operand: our code reaches
thread-local storage only through `__tls_get_addr` (and the C library through its own calls). So the thread's
`tb` enters only there, and `tls_own` checks that a thread's call returns ITS block. If Kraken gets an FS base,
`Thr.tb` becomes that register.
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

/-- A thread's state `l` with the shared memory `m`. The memory field of `l` is never read. -/
def view (l : MachineState) (m : DataMem) : MachineState := ⟨{ l.data with dmem := m }, l.pc⟩

/-- The low 32 bits of a register, as a number. -/
def low32 (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- **A thread of the prover's process on x86-64**, with the C library's places `lib`, its calls `Call` (at the
caller's thread pointer) and `pthread_create`'s contract `Spawn`. -/
def arch [Host] (lib : Int64 → Prop) (Call : BitVec 64 → MachineState → (MachineState → Prop) → Prop)
    (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop) :
    Arch MachineState DataMem where
  step tb s P := (lib s.1.pc ∧ Call tb (view s.1 s.2) fun st ↦ P (st, st.data.dmem)) ∨
    (¬ lib s.1.pc ∧ step1 Host.exe (view s.1 s.2) fun st ↦ P (st, st.data.dmem))
  wait l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧
      (reg l.data .rdx = 128#64 ∨ reg l.data .rdx = 137#64) ∧ reg l.data .r8 = 0#64
    then some (reg l.data .rsi, low32 (reg l.data .rcx)) else none
  wake l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧
      (reg l.data .rdx = 1#64 ∨ reg l.data .rdx = 129#64) ∧ 1 ≤ low32 (reg l.data .rcx)
    then some (reg l.data .rsi) else none
  word m a := wordOf m a 4
  spawn tb s s' o := Spawn tb (view s.1 s.2) s'.1 o ∧ s'.2 = s'.1.data.dmem

/-- `__tls_get_addr` as one step of a thread whose block is at `tb`: its contract (`TlsGetAddrSpec`), cut to the
result. -/
def TlsCall [Kraken.Labels] (tb : BitVec 64) (st : MachineState) (P : MachineState → Prop) : Prop :=
  st.pc = Kraken.label! "__tls_get_addr@PLT" ∧
    ∀ st', RetOf (fun m m' ↦ reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)) st.data st' →
      P st'

/-- **A thread's `__tls_get_addr` returns its own block**: `tb` plus the offset in the `tls_index`. -/
theorem tls_own [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb : BitVec 64} {s s' : MachineState × DataMem} (hl : lib s.1.pc) (h : Moves (arch lib TlsCall Sp) tb s s') :
    reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8) := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with ⟨-, hpc, -⟩ | ⟨hn, -⟩
  · exact h2 (fun s' ↦ reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8))
      (.inl ⟨hl, hpc, fun _ hr ↦ hr.2.2⟩)
  · exact absurd hl hn

/-- **Two threads with two blocks get two addresses** from the same call: the run has thread identity. -/
theorem tls_two [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb tb' : BitVec 64} {s s' s'' : MachineState × DataMem} (hl : lib s.1.pc) (ht : tb ≠ tb')
    (h : Moves (arch lib TlsCall Sp) tb s s') (h' : Moves (arch lib TlsCall Sp) tb' s s'') :
    reg s'.1.data .rax ≠ reg s''.1.data .rax := by
  rw [tls_own hl h, tls_own hl h']
  intro e
  exact ht (by simpa using congrArg (· - BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8)) e)

/-- **The shape of the theorem that replaces `DrainSpec`**: from `S0` (thread 0 at the site's opening, the
workers in their loop or not started yet), the pinned code keeps every running thread able to step or at a stop,
and in each fair run thread 0 reaches `out` with `Post` of the memory, never at an address of `A` on the way
(P.08's cuts). -/
def DrainEnds [Host] (lib : Int64 → Prop) (Call : BitVec 64 → MachineState → (MachineState → Prop) → Prop)
    (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop)
    (S0 : Sys MachineState DataMem) (out : Int64) (Post : DataMem → Prop) (A : List Int64) : Prop :=
  Ends (arch lib Call Spawn) AtStop S0 (fun S ↦ ∃ t, S.thr 0 = some t ∧ t.st.pc = out ∧ Post S.mem)
    (fun l ↦ l.pc ∈ A)

/-! ## The discipline: which instruction may touch which byte

ONE definition serves two purposes. Its first half (`Access`) is what makes `Step`'s "one instruction, one step"
true of the machine: an instruction that touches a byte another thread may touch at that moment does so by ONE
access that x86-64 performs whole (Intel SDM vol. 3A, 9.1.1 and 9.1.2: a locked read-modify-write, an `xchg` with
memory, or one naturally aligned load or store of 1, 2, 4 or 8 bytes); every other instruction touches only bytes
its thread owns or bytes nobody writes. An unlocked `inc` of the counter, a vector load of a shared word, `rep movs`
or `memcpy` on one would be one step in `Step` and several on the machine: the discipline refuses them
(`Check.lean`, `inc_refused`). Its second half (`flushed`) is Cohen and Schirmer's condition for `TsoToSc`. -/

/-- The instruction `i`, spanning `p`, accesses the `w` bytes at `a` by a LOCKED access: a `lock`-prefixed
read-modify-write or an `xchg` with memory (atomic without a prefix). These also drain the store buffer. -/
def Locked [Kraken.Labels] (i : Instr) (regs : Reg64s) (p : Std.Rco Int64) (a : BitVec 64) (w : Nat) : Prop :=
  match i with
  | .regular as ow (.lock _ e) => ow.bytes = w ∧ operandAddr as e regs p = a
  | .regular as ow (.xchg (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs p = a
  | _ => False

/-- `i` reads the `w` bytes at `a` by ONE plain load: `mov` or `movzx` into a register, `cmp` or `test`. -/
def PlainLoad [Kraken.Labels] (i : Instr) (regs : Reg64s) (p : Std.Rco Int64) (a : BitVec 64) (w : Nat) : Prop :=
  match i with
  | .regular as ow (.mov (.reg _) (.regOrMem (.mem e))) => ow.bytes = w ∧ operandAddr as e regs p = a
  | .regular as _ (@Kraken.X64.Operation.movzx _ w' (.reg _) (.mem e)) => w'.bytes = w ∧ operandAddr as e regs p = a
  | .regular as ow (.cmp (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs p = a
  | .regular as ow (.test (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs p = a
  | _ => False

/-- `i` writes the `w` bytes at `a` by ONE plain store: `mov` to memory. -/
def PlainStore [Kraken.Labels] (i : Instr) (regs : Reg64s) (p : Std.Rco Int64) (a : BitVec 64) (w : Nat) : Prop :=
  match i with
  | .regular as ow (.mov (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs p = a
  | _ => False

/-- An `mfence`. -/
def MFence (i : Instr) : Prop :=
  match i with
  | .regular _ _ (.fence .m) => True
  | _ => False

/-- The directive at `st.pc` is the instruction `i`, spanning `p`, and `P i p` holds. -/
def InstrAt (exe : Executable) (st : MachineState) (P : Instr → Std.Rco Int64 → Prop) : Prop :=
  ∃ k i sz, exe.program[k]? = some { directive := .instr i, size := sz } ∧ 0 < sz ∧ exe.addrOf k = st.pc ∧
    P i ⟨exe.addrOf k, exe.addrOf (k + 1)⟩

/-- The instruction at `st` drains the store buffer: a locked access or an `mfence`. -/
def FlushAt [Kraken.Labels] (exe : Executable) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ (∃ a w, Locked i st.data.regs p a w) ∨ MFence i

/-- **The step at `st` touches memory as the discipline allows**, its thread owning `Own`, nobody writing `Ro`,
the other threads owning `Oth`: it reads `Own` and `Ro` and writes `Own` only; or it accesses ONE naturally aligned
word `a` of 1, 2, 4 or 8 bytes, which no other thread owns, by a locked access, one plain load or one plain store,
and otherwise only `Own` and `Ro`, writing `a` only if nobody else may assume it unchanged (`¬ Ro`). -/
def Access [Host] (Own Ro Oth : BitVec 64 → Prop) (st : MachineState) : Prop :=
  step1In Host.exe (fun q ↦ Own q ∨ Ro q) Own st (fun _ ↦ True) ∨
  ∃ a : BitVec 64 × Nat, AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → ¬ Oth q) ∧
    InstrAt Host.exe st (fun i p ↦ Locked i st.data.regs p a.1 a.2 ∨ PlainLoad i st.data.regs p a.1 a.2 ∨
      PlainStore i st.data.regs p a.1 a.2) ∧
    step1In Host.exe (fun q ↦ Own q ∨ Ro q ∨ InRange a.1 a.2 q) (fun q ↦ Own q ∨ InRange a.1 a.2 q ∧ ¬ Ro q) st
      (fun _ ↦ True)

/-- The step at `st` is a plain store to a word of which some byte is not `Own`. -/
def StoreOut [Kraken.Labels] (exe : Executable) (Own : BitVec 64 → Prop) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ ∃ a w, PlainStore i st.data.regs p a w ∧ ∃ q, InRange a w q ∧ ¬ Own q

/-- The step at `st` is a plain load of a word of which some byte is neither `Own` nor `Ro`. -/
def LoadOut [Kraken.Labels] (exe : Executable) (Own Ro : BitVec 64 → Prop) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ ∃ a w, PlainLoad i st.data.regs p a w ∧ ∃ q, InRange a w q ∧ ¬ Own q ∧ ¬ Ro q

/-- **Ownership**, a ghost that the proof chooses: `own S i` the bytes thread `i` owns at `S`, `ro` the bytes
nobody writes, `lib` the C library's own memory (its calls are linearizable, `TCB-runtime.md`). -/
structure Owners where
  own : Sys MachineState DataMem → Nat → BitVec 64 → Prop
  ro : BitVec 64 → Prop
  lib : BitVec 64 → Prop

section
variable [Host] (lib : Int64 → Prop) (Call : BitVec 64 → MachineState → (MachineState → Prop) → Prop)
  (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop)

/-- **The SC runs, with each thread's "dirty" flag**: set by a plain store to a word that it does not own, cleared
by a locked instruction or an `mfence` (Cohen and Schirmer's "has written an address it does not own since its last
flush"). -/
inductive DReach (S0 : Sys MachineState DataMem) (O : Owners) : Sys MachineState DataMem → (Nat → Prop) → Prop
  | init : DReach S0 O S0 fun _ ↦ False
  | step {S S' D} (i : Nat) : DReach S0 O S D → Step (arch lib Call Spawn) i S S' →
      DReach S0 O S' fun j ↦ (j ≠ i ∧ D j) ∨ (j = i ∧ ∃ t, S.thr i = some t ∧ ¬ FlushAt Host.exe t.st ∧
        (D i ∨ StoreOut Host.exe (O.own S i) t.st))

/-- **The discipline**, over every SC run from `S0` (the proof obligation; `CallIn tb Rd Wr st` says that the call
at `st` touches only `Rd` and `Wr`):

- `apart`: no byte has two owners, and no owned byte is `ro`;
- `others`: a thread's step changes only its own ownership; `release`: it gives a byte up only at a step that
  drains its store buffer;
- `access`: each instruction touches memory as `Access` allows (ATOMICITY);
- `call`: a library call (a futex step included) touches only its thread's bytes, `ro` and the library's memory,
  and its thread is not dirty there; the call's own atomicity is the library's and the kernel's, trusted;
- `flushed`: no plain load of a byte that its thread neither owns nor finds `ro`, while it is dirty (Cohen and
  Schirmer's condition). -/
structure Disciplined (CallIn : BitVec 64 → (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineState → Prop)
    (S0 : Sys MachineState DataMem) (O : Owners) : Prop where
  apart : ∀ S D, DReach lib Call Spawn S0 O S D → ∀ i j q, O.own S i q → (j ≠ i → ¬ O.own S j q) ∧ ¬ O.ro q
  others : ∀ S D S' i j, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' → j ≠ i →
    O.own S' j = O.own S j
  release : ∀ S D S' i t q, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' →
    S.thr i = some t → O.own S i q → ¬ O.own S' i q → FlushAt Host.exe t.st
  access : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → t.mode = .run → ¬ lib t.st.pc →
    Access (O.own S i) O.ro (fun q ↦ ∃ j, j ≠ i ∧ O.own S j q) (view t.st S.mem)
  call : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → lib t.st.pc → ¬ D i ∧
    CallIn t.tb (fun q ↦ O.own S i q ∨ O.ro q ∨ O.lib q) (fun q ↦ O.own S i q ∨ O.lib q) (view t.st S.mem)
  flushed : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → D i →
    ¬ LoadOut Host.exe (O.own S i) O.ro (view t.st S.mem)

/-! ## x86-TSO, and the premise `TsoToSc` -/

/-- A thread's store buffer: the writes of its steps, oldest first, not yet in memory. -/
abbrev Buf := List DataMem

/-- The memory as thread `i` reads it: memory, then its own buffered writes over it (store forwarding). -/
def overlay (d : DataMem) (b : Buf) : DataMem := b.foldl (fun m w ↦ m.union w) d

/-- **The bytes that the step at `st` writes**: those that no run of it avoids writing (Kraken's write requests,
`step1In`), whether their value changes or not. A store of the value already there is a write: it is buffered,
and its flush can land over another thread's later write. -/
def Written (exe : Executable) (st : MachineState) (q : BitVec 64) : Prop :=
  ¬ step1In exe (fun _ ↦ True) (fun r ↦ r ≠ q) st (fun _ ↦ True)

open Classical in
/-- **A step's buffer entry**: the bytes it wrote (`Written`), with their values in the memory `d'` after it. -/
noncomputable def entry (exe : Executable) (st : MachineState) (d' : DataMem) : DataMem :=
  d'.filter fun q _ ↦ decide (Written exe st q)

omit [Host] in
/-- A written byte is in the entry, with its new value, changed or not. -/
theorem entry_get {exe : Executable} {st : MachineState} {d' : DataMem} {q : BitVec 64} (h : Written exe st q) :
    (entry exe st d').get? q = d'.get? q := by
  unfold entry
  simp [Std.ExtHashMap.get?_eq_getElem?, h]
  cases d'[q]? <;> rfl

/-- A state of the x86-TSO machine: the SC state and each thread's store buffer. -/
structure TSys where
  sys : Sys MachineState DataMem
  buf : Nat → Buf

/-- **One step of the x86-TSO machine** (Owens, Sarkar and Sewell's abstract machine, on our threads):

- `sc`: a thread whose buffer is empty steps as in `Step` (a locked instruction or an `mfence` waits for this);
- `buffered`: another instruction of a running thread reads memory through its own buffer and puts the bytes it
  wrote (`entry`, changed or not) at the buffer's end; it unmaps nothing;
- `flush`: the oldest buffer entry of a thread reaches memory.

Two simplifications, TRUSTED with the machine. (1) A whole instruction's writes are one entry; on the machine a
vector store or `rep movs` reaches memory in pieces. Under `Disciplined` such an instruction writes only bytes its
thread owns, which no other thread reads, so the pieces are not seen. (2) A library call and a futex step run only
on an empty buffer (`sc`); on the machine `memcpy`, `malloc` or `__tls_get_addr` start with the caller's writes
still buffered. Under `Disciplined` the caller is not dirty there, so its buffer holds only writes to bytes it owns,
which no other thread reads; and the library's own shared memory is reached by its locked instructions, which drain
the buffer. So draining first changes no value that another thread reads. -/
inductive TStep : TSys → TSys → Prop
  | sc {T : TSys} {S'} (i : Nat) : T.buf i = [] → Step (arch lib Call Spawn) i T.sys S' → TStep T ⟨S', T.buf⟩
  | buffered {T : TSys} {t l d'} (i : Nat) : T.sys.thr i = some t → t.mode = .run → ¬ lib t.st.pc →
      ¬ FlushAt Host.exe (view t.st T.sys.mem) →
      Moves (arch lib Call Spawn) t.tb (t.st, overlay T.sys.mem (T.buf i)) (l, d') →
      (∀ q, ((overlay T.sys.mem (T.buf i)).get? q).isSome → (d'.get? q).isSome) →
      TStep T ⟨T.sys.set i { t with st := l } T.sys.mem,
        fun j ↦ if j = i then T.buf i ++ [entry Host.exe (view t.st (overlay T.sys.mem (T.buf i))) d'] else T.buf j⟩
  | flush {T : TSys} {w b} (i : Nat) : T.buf i = w :: b →
      TStep T ⟨{ T.sys with mem := T.sys.mem.union w }, fun j ↦ if j = i then b else T.buf j⟩

inductive TReach (T0 : TSys) : TSys → Prop
  | refl : TReach T0 T0
  | tail {T T'} : TReach T0 T → TStep lib Call Spawn T T' → TReach T0 T'

/-- **The premise `TsoToSc`** (trusted; Cohen and Schirmer, AFP `Store_Buffer_Reduction`, theorem
`store_buffer_reduction`): if every SC run from `S0` keeps the discipline for some ownership, then each state of the
x86-TSO machine from `S0` whose buffers are empty is a state of an SC run. What they proved is this for their own
abstract machine of threads, memory, store buffers and ghost ownership; what WE carry over, and trust, is that
`TStep` is x86-64 (on Kraken's instructions, with a whole instruction's writes as one buffer entry) and that
`Disciplined` is their `safe` condition for those instructions. -/
def TsoToSc (CallIn : BitVec 64 → (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineState → Prop)
    (S0 : Sys MachineState DataMem) : Prop :=
  ∀ O, Disciplined lib Call Spawn CallIn S0 O → ∀ T, TReach lib Call Spawn ⟨S0, fun _ ↦ []⟩ T →
    (∀ i, T.buf i = []) → Reach (arch lib Call Spawn) S0 T.sys


/-- **An infinite run of the x86-TSO machine**; it may stand still. -/
structure TRun where
  s : Nat → TSys
  next : ∀ n, TStep lib Call Spawn (s n) (s (n + 1)) ∨ s (n + 1) = s n

/-- **A fair run of the x86-TSO machine**: each thread that can move for ever moves again (as `Run.Fair`), and each
thread's buffer, while not empty, flushes again: a buffered write reaches memory in finite time (FairFlush, a fact of
the processor). -/
def TRun.Fair (r : TRun lib Call Spawn) : Prop :=
  (∀ i n, ∃ k, n ≤ k ∧ ((r.s (k + 1)).sys.thr i ≠ (r.s k).sys.thr i ∨ ¬ Enabled (arch lib Call Spawn) i (r.s k).sys)) ∧
  ∀ i n, (r.s n).buf i ≠ [] → ∃ k, n ≤ k ∧ (r.s k).buf i ≠ [] ∧ (r.s (k + 1)).buf i = ((r.s k).buf i).tail

/-- **The premise that carries an END from SC runs to the machine** (`TsoToScEnd`; OPEN, proved by nobody we cite):
if every SC run keeps the discipline and every fair SC run from `S0` reaches `Q`, then every fair run of the x86-TSO
machine reaches `Q` with its buffers empty. Cohen and Schirmer's theorem is about reachable states only (`TsoToSc`);
this one needs `TRun.Fair`'s flushes. Until it is proved or accepted, `Ends` is proved of SC runs only. -/
def TsoToScEnd (CallIn : BitVec 64 → (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineState → Prop)
    (S0 : Sys MachineState DataMem) (Q : Sys MachineState DataMem → Prop) : Prop :=
  ∀ O, Disciplined lib Call Spawn CallIn S0 O → (∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → r.Fair → ∃ n, Q (r.s n)) →
    ∀ r : TRun lib Call Spawn, r.s 0 = ⟨S0, fun _ ↦ []⟩ → r.Fair → ∃ n, (∀ i, (r.s n).buf i = []) ∧ Q (r.s n).sys

end

end ProverAsm.Threads.X64
