module

public import ProverAsm.Contract.Prove.Env

/-!
# What `cpu::prove`'s dispatches write (`PoolEnv`)

`cpu::prove` dispatches jobs to the thread pool, through `execute_once` and `prove_execution`. A dispatch
writes memory that is neither the call's objects, nor its stack, nor the runtime's: the pool's memory and
the workers' scratches (`DispatchMem`, `Statement/Commit/X64.lean`), the dispatcher's `IN_TASK` byte, which
a dispatch inlined in its caller sets and clears, and `TOPOLOGY`'s 24 bytes and `POOL`'s 16, which their setups
write (`TopologyInitSpec`'s and `PoolInitSpec`'s write sets, on the run that sets them up). The contracts of `execute_once`,
`execute_with`, `prove_execution` and `cpu::prove` let a call write these bytes (`PoolEnv.Writes`) and no other
static; the entry's proof (`Shim/Prove.lean`) finds them in the end statement's frame (`Shim/Absorb.lean`).

* `SourceOf`, `OwnedFrom`: what a call that may free blocks can make the runtime's memory and new blocks of.
* `PoolEnv`: the names of a call's pool: the threads, the workers there are, the pool's and its workers' addresses, the
  dispatcher's `WORKER_ID` and block of thread-local storage, the workers' scratches.
* `PoolEnv.Writes`, `writes_of_dispatchMem`: the dispatch's writes; with what `RtPost`'s frame holds already
  (the stack, the runtime's memory, what was unmapped) they are `DispatchMem`, `TOPOLOGY`, `POOL` and `IN_TASK`.
* `PoolEnv.Bytes`: the bytes a dispatch reads (`EnvReads`) or writes.
* `PoolEnv.State`: the pool ready (`ProveState`) or not yet set up (`ProveStateUninit`).
* `PoolEnv.Held`: that state in a memory, `TOPOLOGY` initialized.
* `PoolEnv.Off`: those bytes none of the runtime's, off the call's stack and objects.
* `PoolEnv.Next`: the pool a call leaves, from the one it was given.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **A byte the runtime may come to own or hand out in a call** from `m`, the runtime at `σ`: its own, not data
memory, or in a block the call may free (`Fd`). -/
def SourceOf (σ : RtState) (m : MachineData) (Fd : (BitVec 64 × Nat) → Prop) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b, Fd b ∧ InRange b.1 b.2 p

/-- `Owned`, the blocks also from those the call may have freed (`Fd`): each once, none empty, live at `σ'`. -/
def OwnedFrom (σ : RtState) (m : MachineData) (Fd : (BitVec 64 × Nat) → Prop) (σ' : RtState)
    (bl : List (BitVec 64 × Nat)) : Prop :=
  bl.Nodup ∧ ∀ b ∈ bl, 0 < b.2 ∧ b ∈ σ'.live ∧ ∀ i < b.2, SourceOf σ m Fd (b.1 + BitVec.ofNat 64 i)

/-- **The names of a call's thread pool**: `threads` threads (`num_threads()`), of which `T` workers exist (all
where the pool is ready, only the dispatcher before its setup), the `Pool` at `pool`, its workers' array at `wp`, the
dispatcher's `WORKER_ID` at `cell` and its block of thread-local storage at `tb`, the workers' scratches. Before
the pool's setup (`ProveStateUninit`) `T` is `1`, so `PoolMem` is empty and `pool`, `wp` and the other workers'
scratches are read by no clause. -/
structure PoolEnv where
  threads : Nat
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tb : BitVec 64
  sc : Scratches

namespace PoolEnv

variable [Kraken.Labels]

/-- **The bytes a dispatch writes** in `d`, besides its stack, the runtime's memory and what was unmapped:
`TOPOLOGY`'s 24 bytes and `POOL`'s 16, the pool's memory, the workers' scratches (cells and lines), the dispatcher's
`IN_TASK`. -/
def Writes (E : PoolEnv) (d : DataMem) (p : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf poolLabel) 16 p ∨ PoolMem E.pool E.wp E.T d p ∨
    InRegions (E.sc.regions E.T) p ∨ InRange (E.tb + addrOf inTaskDtpoffLabel) 1 p

/-- **The bytes a dispatch reads or writes** in `d`: the environment's (`EnvReads`) and `Writes`. -/
def Bytes (E : PoolEnv) (d : DataMem) (p : BitVec 64) : Prop :=
  EnvReads E.T E.pool E.wp E.cell E.tb E.sc d p ∨ E.Writes d p

/-- **The pool's state at a call** `m`, the runtime at `σ`: ready with all its workers (`ProveState`), or not yet set
up, with the dispatcher alone (`ProveStateUninit`). It reads a state's memory only. -/
def State (E : PoolEnv) (σ : RtState) (m : MachineData) : Prop :=
  (E.T = E.threads ∧ ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m) ∨
    (E.T = 1 ∧ ProveStateUninit σ E.threads E.cell E.tb E.sc m)

/-- **The pool held in the memory `d`** after the first dispatch, the runtime at `σ`: `TOPOLOGY` initialized with
`E`'s threads, the pool ready or not yet set up. -/
def Held (E : PoolEnv) (σ : RtState) (d : DataMem) : Prop :=
  TopologyAt E.threads d ∧ ∀ m : MachineData, m.dmem = d → E.State σ m

/-- **The dispatch's bytes in `d` off a call's memory**: none of the runtime's at `σ`, off the `S` bytes of stack
below `m`'s RSP and the return address, off the call's objects `rs`; those it writes off the GOT slots. -/
def Off (E : PoolEnv) (S : Nat) (rs : List (BitVec 64 × Nat)) (σ : RtState) (m : MachineData) (d : DataMem) :
    Prop :=
  (∀ p, E.Bytes d p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions rs p) ∧ ∀ p, E.Writes d p → GotApart p 1

/-- The dispatcher's thread-local words at `cell` and `tb`, `SCRATCH` at its `@DTPOFF` `off`. -/
def On (E : PoolEnv) (cell tb : BitVec 64) (off : Nat) : Prop := E.cell = cell ∧ E.tb = tb ∧ E.sc.off = off

/-- **The pool `E'` a call leaves**, given `E`, from `m` (the runtime `σ`) to `m'` (at `σ'`), the call handing out the
blocks `bl` and freeing memory `Fd` that was no pool's (a buffer it reallocates): held (`Held`: ready, or still not set
up), on the same dispatcher and on `m`'s threads if `TOPOLOGY` was initialized there; the bytes its dispatches will read
or write none of the runtime's nor of `bl`'s, and each one of `E`'s, the runtime's, unmapped at `m` or in `Fd`, and the
written ones from the written ones. A setup during the call takes the pool and the workers' blocks from the runtime's,
unmapped or freed memory, so `E'` may name another pool than `E`. The scratch lines a dispatch frees are among `E`'s
bytes. The workers that existed keep their blocks of thread-local storage: a setup adds workers, and a pool that is
set up stays. -/
def Next (E E' : PoolEnv) (Fd : BitVec 64 → Prop) (σ σ' : RtState) (m m' : MachineData)
    (bl : List (BitVec 64 × Nat)) : Prop :=
  (∀ T, TopologyAt T m.dmem → E'.threads = T) ∧ E'.On E.cell E.tb E.sc.off ∧ E'.Held σ' m'.dmem ∧
    (∀ p, E'.Bytes m'.dmem p → ¬ σ'.own p ∧ ¬ InRegions bl p ∧
      (E.Bytes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ Fd p)) ∧
    (∀ p, E'.Writes m'.dmem p → E.Writes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ Fd p) ∧
    E.T ≤ E'.T ∧ ∀ i < E.T, E'.sc.tbs i = E.sc.tbs i

/-- **`DispatchMem` is `Writes` with the frame of any call into the runtime** (`RtPost`'s: the stack, the runtime's
memory, what was unmapped), and what a waiting worker writes when it starts late (`LateMem`), which `Writes` does not
have. -/
theorem writes_of_dispatchMem {E : PoolEnv} {S : Nat} {σ : RtState} {m : MachineData} {p : BitVec 64}
    (h : DispatchMem S σ E.pool E.wp E.T E.sc m p) :
    scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ E.Writes m.dmem p ∨ (2 ≤ E.T ∧ LateMem σ E.T E.sc.tbs p) := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact h.elim (fun h ↦ .inr (.inr (.inr (.inl (.inr (.inr (.inl h))))))) fun h ↦ .inr (.inr (.inr (.inr h)))
  · rcases h with ⟨i, hi, h⟩ | h | h
    · refine .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl ?_)))))))
      rcases h with h | h
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

end PoolEnv

end

end ProverAsm.Contract.Prove
