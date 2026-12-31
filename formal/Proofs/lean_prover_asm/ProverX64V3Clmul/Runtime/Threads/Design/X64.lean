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

end ProverAsm.Threads.X64
