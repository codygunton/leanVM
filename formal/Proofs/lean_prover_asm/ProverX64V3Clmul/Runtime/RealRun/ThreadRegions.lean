module

public import ProverX64V3Clmul.Runtime.RealRun.Record

/-!
# The threads' own blocks on a real process

The one list of the thread model's own bytes that the record has, kept in one place so that the library's own at the record (`Rows/Layout.lean`'s `OwnApart` checks leave them out of it) and the layout checks (the same regions) cannot drift:

- a thread's program block of thread-local storage, `[tp - prog, tp)`: the thread pointer is `fs_base`, x86-64's thread-locals lie BELOW it;
- a thread's `errno` word, 4 bytes at `tp - errnoBelow` (the C library's block of thread-locals).

`recordedShape` has the numbers of the recorded instance (glibc 2.41, `wave0.elf` linked dynamically): the program's `PT_TLS` memsz `0xa0`, the static thread-local storage below the thread pointer `0x130` (the program's, `libgcc_s`' and `libc`'s
blocks), `errno` at `tp - 0x108`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- **The recorded instance's library and program numbers**, measured (`REALRUN-LAYOUT.md`). -/
structure TlsShape where
  /-- The program's `PT_TLS` memsz (its `@DTPOFF` offsets lie in `[-prog, 0)`). -/
  prog : Nat
  /-- The static thread-local storage below the thread pointer: the program's block, `libgcc_s`' and `libc`'s. -/
  statics : Nat
  /-- The distance from the thread pointer down to `errno`. -/
  errnoBelow : Nat
  /-- The lowest byte of the libraries' static TLS below the thread pointer (`libc`'s block starts there). -/
  libs : Nat
  /-- The distance from the thread pointer down to the `rseq` area (`__rseq_offset`, 32 bytes): the end of the static TLS, the top of the usable stack is there. -/
  rseqBelow : Nat

/-- `wave0.elf` with glibc 2.41: `0xa0`, `0xa0 + 8 + 0x88`, `0xa0 + 8 + 0x88 - 0x28`. -/
def recordedShape : TlsShape := ⟨0xa0, 0x160, 0x108, 0x130, 0x160⟩

/-- The threads of a stop by thread id: the first is the process's first thread. -/
def ths (s : Stop) : List Thread := (s.threads.toArray.qsort fun a b ↦ decide (a.tid < b.tid)).toList

/-- The thread pointer (`fs_base`). -/
def thrPtr (t : Thread) : BitVec 64 := BitVec.ofNat 64 t.fsBase

/-- **A thread's program block of thread-local storage.** -/
def tlsOf (P : TlsShape) (t : Thread) : BitVec 64 × Nat := (thrPtr t - BitVec.ofNat 64 P.prog, P.prog)

/-- **A thread's `errno` word.** -/
def errnoOf (P : TlsShape) (t : Thread) : BitVec 64 × Nat := (thrPtr t - BitVec.ofNat 64 P.errnoBelow, 4)

/-- **The library's own bytes that lie in a thread's mapping**: the libraries' static TLS below the program's block, `[tp - statics, tp - prog)` (`libgcc_s`'s and `libc`'s),
less the thread's `errno` word (which is `libc`'s thread-local but the thread's in the model: `ErrnoCalls`), and, for a worker (its thread pointer is in its stack mapping), its `struct pthread`, `[tp, stackHi)`. Above the usable stack `[lo, tp - statics)`; the model's `Call.own` holds them
(`SpawnOk`: the new thread's descriptor); `Stop.σ.own` leaves the workers' out with their stack mappings. -/
def Stop.tcbRegions (P : TlsShape) (s : Stop) : List (BitVec 64 × Nat) :=
  s.threads.flatMap fun t ↦
    (thrPtr t - BitVec.ofNat 64 P.libs, P.libs - P.errnoBelow) ::
    (thrPtr t - BitVec.ofNat 64 P.errnoBelow + 4#64, P.errnoBelow - 4 - P.prog) ::
      (if t.stackLo ≤ t.fsBase ∧ t.fsBase < t.stackHi then [(thrPtr t, t.stackHi - t.fsBase)] else [])

/-- **The threads' own blocks at the stop**: each thread's program block of thread-locals and `errno` word. -/
def Stop.threadBlocks (P : TlsShape) (s : Stop) : List (BitVec 64 × Nat) :=
  s.threads.flatMap fun t ↦ [tlsOf P t, errnoOf P t]

end

end ProverX64V3Clmul.Runtime.RealRun
