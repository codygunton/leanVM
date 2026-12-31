import Bridge.ProverAsm.Statement.Runtime.Machine
import ProverX64V3Clmul.Runtime.Threads.Design.Run

/-!
# The run relation on x86-64 (DESIGN DRAFT)

Not trusted, not used (`Run.lean`). The machine of a thread (`arch`): at a place of the C library (`lib`) its
step is the call, taken as one step of its contract at the thread's OWN thread pointer (`Call tb`, with the call's
footprint, which `Disciplined` reads too); elsewhere it is Kraken's `step1` on the thread's registers and the shared
memory. A futex wait is `syscall` with RDI `202`, RDX `FUTEX_WAIT_PRIVATE` (128) or `FUTEX_WAIT_BITSET_PRIVATE`
(137) and no time limit (R8 `0`); a wake is RDX `FUTEX_WAKE_PRIVATE` (129) of at least one. Shared (non-private)
futex operations are not modeled: Linux keys them apart from private ones, and the pinned code uses none.

**The defect that this fixes.** Kraken's `MachineData` has no FS base, and `TlsGetAddrSpec` gives one block `tb`
for every state: a run of `step1` has no thread. The pinned file has no `%fs` operand, and every one of its 75 calls
of `__tls_get_addr` passes a `@TLSLD` index, which names the program's own module. So `Thr.tb` is the address of the
THREAD'S BLOCK OF THAT MODULE (the `dtv` entry that `__tls_get_addr` adds the offset to), not the FS base, and the
module id in the index is not read (`tls_own`). A thread's blocks being apart is `Spawn`'s to give.
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

/-- A thread's state `l` with the shared memory `m`. The memory field of `l` is never read. -/
def view (l : MachineState) (m : DataMem) : MachineState := ⟨{ l.data with dmem := m }, l.pc⟩

/-- The low 32 bits of a register, as a number. -/
def low32 (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-- **The C library, as the thread model takes it** (trusted): `call tb st P`, a call at `st` by the thread whose
block is at `tb` returns, as one step, only to states of `P`; `rd tb st` and `wr tb st`, the bytes it reads and
writes; `mem`, the library's own memory (malloc's arenas, the threads' `dtv`s and descriptors). A contract whose
footprint is too small is caught: its effect outside `wr` is none (`frame`), and from a memory that agrees on its
footprint it does the same (`agree`). -/
structure LibCalls where
  call : BitVec 64 → MachineState → (MachineState → Prop) → Prop
  rd : BitVec 64 → MachineState → BitVec 64 → Prop
  wr : BitVec 64 → MachineState → BitVec 64 → Prop
  mem : BitVec 64 → Prop
  frame : ∀ tb st P, call tb st P → call tb st fun st' ↦ P st' ∧ SameOutside st.data.dmem st'.data.dmem (wr tb st)
  agree : ∀ tb st P d, call tb st P → (∀ q, rd tb st q ∨ wr tb st q → st.data.dmem.get? q = d.get? q) →
    call tb ⟨{ st.data with dmem := d }, st.pc⟩ fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, rd tb st q ∨ wr tb st q → s₁.data.dmem.get? q = st'.data.dmem.get? q

/-- **A thread of the prover's process on x86-64**, with the C library's places `lib`, its calls `Call` (at the
caller's thread pointer) and `pthread_create`'s contract `Spawn`. -/
def arch [Host] (lib : Int64 → Prop) (Call : LibCalls)
    (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop) :
    Arch MachineState DataMem where
  step tb s P := (lib s.1.pc ∧ Call.call tb (view s.1 s.2) fun st ↦ P (st, st.data.dmem)) ∨
    (¬ lib s.1.pc ∧ step1 Host.exe (view s.1 s.2) fun st ↦ P (st, st.data.dmem))
  wait l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧
      (reg l.data .rdx = 128#64 ∨ reg l.data .rdx = 137#64) ∧ reg l.data .r8 = 0#64
    then some (reg l.data .rsi, low32 (reg l.data .rcx)) else none
  wake l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧ reg l.data .rdx = 129#64 ∧
      1 ≤ low32 (reg l.data .rcx)
    then some (reg l.data .rsi) else none
  word m a := wordOf m a 4
  spawn tb s s' o := Spawn tb (view s.1 s.2) s'.1 o ∧ s'.2 = s'.1.data.dmem

/-- `__tls_get_addr` as one step of a thread whose block is at `tb`: its contract (`TlsGetAddrSpec`), cut to the
result. -/
def TlsCall [Kraken.Labels] (tb : BitVec 64) (st : MachineState) (P : MachineState → Prop) : Prop :=
  st.pc = Kraken.label! "__tls_get_addr@PLT" ∧
    ∀ st', RetOf (fun m m' ↦ reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ m'.dmem = m.dmem)
      st.data st' →
      P st'

/-- **A thread's `__tls_get_addr` returns its own block**: `tb` plus the offset in the `tls_index`. -/
theorem tls_own [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb : BitVec 64} {C : LibCalls} (hC : C.call = TlsCall) {s s' : MachineState × DataMem} (hl : lib s.1.pc) (h : Moves (arch lib C Sp) tb s s') :
    reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8) := by
  obtain ⟨h1, h2⟩ := h
  simp only [arch, hC] at h1 h2
  rcases h1 with ⟨-, hpc, -⟩ | ⟨hn, -⟩
  · exact h2 (fun s' ↦ reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8))
      (.inl ⟨hl, hpc, fun _ hr ↦ hr.2.2.1⟩)
  · exact absurd hl hn

/-- **Two threads with two blocks get two addresses** from the same call. -/
theorem tls_two [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb tb' : BitVec 64} {s s' s'' : MachineState × DataMem} (hl : lib s.1.pc) (ht : tb ≠ tb')
    {C : LibCalls} (hC : C.call = TlsCall) (h : Moves (arch lib C Sp) tb s s') (h' : Moves (arch lib C Sp) tb' s s'') :
    reg s'.1.data .rax ≠ reg s''.1.data .rax := by
  rw [tls_own hC hl h, tls_own hC hl h']
  intro e
  exact ht (by simpa using congrArg (· - BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8)) e)

/-! ## The discipline: which instruction may touch which byte

`Step` runs each instruction, and each call, as ONE step on shared memory. The machine does that only for a locked
access, an `xchg` with memory, and one naturally aligned plain load or store of 1, 2, 4 or 8 bytes (Intel SDM vol.
3A, 9.1.1 and 9.1.2). So `Disciplined` is a PROOF OBLIGATION on the program, over its runs in `Step`: an instruction
touches its thread's own bytes and bytes that nobody writes at that time, plus at most ONE of the shared words, by
one of those accesses; a call touches its thread's bytes, read-only bytes and the C library's own memory. An
unlocked `inc` of the counter, a vector load of a shared word, `rep movs` or `memcpy` on one would be one step in
`Step` and several on the machine: the discipline refuses them (`Check.lean`, `inc_only_owned`). It is also Cohen and
Schirmer's condition (`flushed`), on which `TCB-runtime.md` rests the claim that the interleaving covers x86-TSO. -/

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

/-- **Ownership at a state**, a ghost that the proof chooses: `own S i` the bytes thread `i` owns at `S`; `ro S`
the bytes that nobody writes at `S` (the inputs of an open dispatch, which thread 0 gives to "read by all" and takes
back at the end); `sh S` the shared words: naturally aligned words of 1, 2, 4 or 8 bytes, pairwise apart, so that a
word is reached at one size at a time. -/
structure Owners where
  own : Sys MachineState DataMem → Nat → BitVec 64 → Prop
  ro : Sys MachineState DataMem → BitVec 64 → Prop
  sh : Sys MachineState DataMem → BitVec 64 × Nat → Prop

/-- **The step at `st` touches memory as the discipline allows**, its thread owning `Own`, nobody writing `Ro`, the
shared words `Sh`, the C library's memory `Lib`: it reads `Own` and `Ro` and writes `Own` only; or it accesses ONE
shared word `a` by a locked access, one plain load or one plain store, and otherwise only `Own` and `Ro`. -/
def Access [Host] (Own Ro : BitVec 64 → Prop) (Sh : BitVec 64 × Nat → Prop) (st : MachineState) : Prop :=
  step1In Host.exe (fun q ↦ Own q ∨ Ro q) Own st (fun _ ↦ True) ∨
  ∃ a : BitVec 64 × Nat, Sh a ∧
    InstrAt Host.exe st (fun i p ↦ Locked i st.data.regs p a.1 a.2 ∨ PlainLoad i st.data.regs p a.1 a.2 ∨
      PlainStore i st.data.regs p a.1 a.2) ∧
    step1In Host.exe (fun q ↦ Own q ∨ Ro q ∨ InRange a.1 a.2 q) (fun q ↦ Own q ∨ InRange a.1 a.2 q) st (fun _ ↦ True)

/-- The step at `st` is a plain store to a word of which some byte is not `Own`. -/
def StoreOut [Kraken.Labels] (exe : Executable) (Own : BitVec 64 → Prop) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ ∃ a w, PlainStore i st.data.regs p a w ∧ ∃ q, InRange a w q ∧ ¬ Own q

/-- The step at `st` is a plain load of a word of which some byte is neither `Own` nor `Ro`. -/
def LoadOut [Kraken.Labels] (exe : Executable) (Own Ro : BitVec 64 → Prop) (st : MachineState) : Prop :=
  InstrAt exe st fun i p ↦ ∃ a w, PlainLoad i st.data.regs p a w ∧ ∃ q, InRange a w q ∧ ¬ Own q ∧ ¬ Ro q

section
variable [Host] (lib : Int64 → Prop) (Call : LibCalls)
  (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop)

/-- **The runs, with each thread's "dirty" flag**: set by a plain store to a word that it does not own, cleared by a
locked instruction or an `mfence` (Cohen and Schirmer's "has written an address it does not own since its last
flush"). -/
inductive DReach (S0 : Sys MachineState DataMem) (O : Owners) : Sys MachineState DataMem → (Nat → Prop) → Prop
  | init : DReach S0 O S0 fun _ ↦ False
  | step {S S' D} (i : Nat) : DReach S0 O S D → Step (arch lib Call Spawn) i S S' →
      DReach S0 O S' fun j ↦ (j ≠ i ∧ D j) ∨ (j = i ∧ ∃ t, S.thr i = some t ∧ ¬ FlushAt Host.exe t.st ∧
        (D i ∨ StoreOut Host.exe (O.own S i) t.st))

/-- **The discipline**, over every run from `S0`, with the C library's own memory `Call.mem` (part of the trusted
library, not chosen by the proof; no instruction of ours reaches it):

- `apart`: no byte has two owners; no owned byte is read-only, shared or the library's; no read-only byte is shared or
  the library's; shared words are apart from each other and from the library's memory;
- `others`: a thread's step changes only its own ownership; `release`: it gives a byte up only at a step that drains
  its store buffer; `roIn`: a byte becomes read-only only from the stepping thread's own bytes, at such a step;
  `shOut`, `shIn`: a byte changes its shared word only while it is owned (a word leaves the shared ones into the
  stepper's bytes, and enters them from the stepper's bytes at a draining step), so no buffered store is cut in two;
- `access`: each instruction touches memory as `Access` allows (ATOMICITY);
- `call`: a library call (a futex step included) reads its thread's bytes, read-only bytes and the library's memory,
  and writes its thread's bytes and the library's memory, by the call's own footprint (`Call.rd`, `Call.wr`, which
  `Call.frame` and `Call.agree` make honest), and its thread is not dirty there; so two calls on two threads never
  share a written byte outside the library's memory, whose atomicity is the library's;
- `flushed`: no plain load of a byte that its thread neither owns nor finds read-only while it is dirty (Cohen and
  Schirmer's condition). -/
structure Disciplined (S0 : Sys MachineState DataMem) (O : Owners) : Prop where
  apart : ∀ S D, DReach lib Call Spawn S0 O S D →
    (∀ i j q, O.own S i q → (j ≠ i → ¬ O.own S j q) ∧ ¬ O.ro S q ∧ ¬ Call.mem q ∧ ∀ a, O.sh S a → ¬ InRange a.1 a.2 q) ∧
    (∀ q, O.ro S q → ¬ Call.mem q ∧ ∀ a, O.sh S a → ¬ InRange a.1 a.2 q) ∧
    (∀ a, O.sh S a → AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → ¬ Call.mem q) ∧
      ∀ b, O.sh S b → b ≠ a → Apart a.1 a.2 b.1 b.2)
  others : ∀ S D S' i j, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' → j ≠ i →
    O.own S' j = O.own S j
  release : ∀ S D S' i t q, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' →
    S.thr i = some t → O.own S i q → ¬ O.own S' i q → FlushAt Host.exe t.st
  roIn : ∀ S D S' i t q, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' →
    S.thr i = some t → ¬ O.ro S q → O.ro S' q → O.own S i q ∧ FlushAt Host.exe t.st
  access : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → t.mode = .run → ¬ lib t.st.pc →
    Access (O.own S i) (O.ro S) (O.sh S) (view t.st S.mem)
  shOut : ∀ S D S' i a q, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' → O.sh S a →
    ¬ O.sh S' a → InRange a.1 a.2 q → O.own S' i q
  shIn : ∀ S D S' i t a q, DReach lib Call Spawn S0 O S D → Step (arch lib Call Spawn) i S S' → S.thr i = some t →
    ¬ O.sh S a → O.sh S' a → InRange a.1 a.2 q → O.own S i q ∧ FlushAt Host.exe t.st
  call : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → lib t.st.pc → ¬ D i ∧
    (∀ q, Call.rd t.tb (view t.st S.mem) q → O.own S i q ∨ O.ro S q ∨ Call.mem q) ∧
    ∀ q, Call.wr t.tb (view t.st S.mem) q → O.own S i q ∨ Call.mem q
  flushed : ∀ S D i t, DReach lib Call Spawn S0 O S D → S.thr i = some t → D i →
    ¬ LoadOut Host.exe (O.own S i) (O.ro S) (view t.st S.mem)

/-- **Where the pool is**: the `Pool` at `p` (its words: generation 0, counter 128, entry 256, exited 384, the job
512 to 535), the workers' array at `wp` of `T` records, and each worker's thread-local block and stack. -/
structure PoolLayout where
  p : BitVec 64
  wp : BitVec 64
  T : Nat
  tls : Nat → BitVec 64 × Nat
  stack : Nat → BitVec 64 × Nat
  /-- The statics and GOT slots that the pool's threads read or write while idle or starting: `syscall`'s and
  `__errno_location`'s GOT slots (233800, 233801), `pthread_setspecific`'s (233890), `ThreadId::new::COUNTER`
  (233875), std's `DTORS` (233886): `TCB-runtime.md`'s `threadSyms` and `startStatics`. -/
  statics : BitVec 64 → Prop

/-- **The bytes an idle pool still touches** after a dispatch's end: the generation and `Pool::entry` (a late worker
reads both, `movq (%r14)` and `movq 256(%r14)`, 233803 and 233952), the workers' records (parked, handle, `Once`),
their parker words, and each worker's own thread-locals and stack. Not the counter, `exited`, the job's words or the
panic slots: only a worker that joined touches those. -/
def PoolIdle (L : PoolLayout) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange L.p 8 q ∨ InRange (L.p + BitVec.ofNat 64 poolEntry) 8 q ∨ InRange L.wp (workerBytes * L.T) q ∨
    (∃ i < L.T, InRange (parkerOf d L.wp i) 4 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
      InRange (L.stack i).1 (L.stack i).2 q)

/-- **The next opening**: `Pool::entry` holds an open count again (`movq $0`, 41518 at site 205). -/
def Opens (L : PoolLayout) (S : Sys MachineState DataMem) : Prop :=
  ∃ v < entryClosed, WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 v

/-- **The theorem that replaces `DrainSpec`, its shape**: from `S0` (thread 0 at the site's opening, each worker not
started, in its loop or asleep), with the pool at `L`, the run keeps the discipline for some ownership `O`, and `Ends`
holds: each running thread can step or has ended the process in a named abort (`AbortStop`): a panic's stop entry is
NO end, for any thread, so a job whose claims can panic does not meet it; thread 0 reaches `out` for the FIRST time
with `Post` of the memory, `Post` being the job's own (what its claims' runs prove); never at an address of `A` on the
way (P.08's cuts); and from then on, up to the next opening (`Opens`: entry open again), thread 0 owns every byte that
an idle pool does not touch (`PoolIdle`, `L.statics`), that is not the library's (`Call.mem`) and not read-only: the job's memory, this
dispatch's counter words, the caller's frame. So by `Disciplined` no other thread touches them. That last clause is
what `TCB-runtime.md`'s "Outside a dispatch" trusted. -/
def DrainEnds (L : PoolLayout) (S0 : Sys MachineState DataMem) (out : Int64) (Post : DataMem → Prop)
    (A : List Int64) : Prop :=
  ∃ O, Disciplined lib Call Spawn S0 O ∧
    Ends (arch lib Call Spawn) AbortStop AbortStop S0 (fun l ↦ l.pc = out) (fun S ↦ Post S.mem)
      (fun S ↦ ∀ q, ¬ PoolIdle L S.mem q → ¬ L.statics q → ¬ Call.mem q → ¬ O.ro S q → O.own S 0 q) (Opens L)
      (fun l ↦ l.pc ∈ A)

omit [Host] in
/-- `Opens` is no trivial choice: with `Pool::entry` closed, a state is not at an opening, so `Keep` must hold there. -/
theorem not_opens {L : PoolLayout} {S : Sys MachineState DataMem}
    (h : WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 entryClosed) : ¬ Opens L S := by
  rintro ⟨v, hv, hw⟩
  have := hw.2.symm.trans h.2
  omega

end

end ProverAsm.Threads.X64
