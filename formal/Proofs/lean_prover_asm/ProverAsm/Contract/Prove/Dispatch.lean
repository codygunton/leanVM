module

public import ProverAsm.Contract.Prove.Env

/-!
# What `cpu::prove`'s dispatches write (`PoolEnv`)

`cpu::prove` dispatches jobs to the thread pool, through `execute_once` and `prove_execution`. A dispatch
writes memory that is neither the call's objects, nor its stack, nor the runtime's: the pool's memory and
the workers' scratches (`DispatchMem`, `Statement/Commit/X64.lean`), the dispatcher's `IN_TASK` byte, which
a dispatch inlined in its caller sets and clears, and `POOL`'s 16 bytes, which the pool's setup writes
(`PoolInitSpec`'s write set, on the run that sets the pool up). The contracts of `execute_once`,
`execute_with`, `prove_execution` and `cpu::prove` let a call write these bytes (`PoolEnv.Writes`) and no other
static; the entry's proof (`Shim/Prove.lean`) finds them in the end statement's frame (`Shim/Absorb.lean`).

* `PoolEnv`: the names of a call's pool: the thread count, the pool's and its workers' addresses, the
  dispatcher's `WORKER_ID` and block of thread-local storage, the workers' scratches.
* `PoolEnv.Writes`, `writes_of_dispatchMem`: the dispatch's writes; with what `RtPost`'s frame holds already
  (the stack, the runtime's memory, what was unmapped) they are `DispatchMem`, `POOL` and `IN_TASK`.
* `PoolEnv.Bytes`: the bytes a dispatch reads (`EnvReads`) or writes.
* `PoolEnv.State`: the pool ready (`ProveState`) or not yet set up (`ProveStateUninit`).
* `PoolEnv.Off`: those bytes none of the runtime's, off the call's stack and objects.
* `PoolEnv.Next`: the pool a call leaves, from the one it was given.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **The names of a call's thread pool**: `T` threads, the `Pool` at `pool`, its workers' array at `wp`, the
dispatcher's `WORKER_ID` at `cell` and its block of thread-local storage at `tb`, the workers' scratches. Before
the pool's setup (`ProveStateUninit`) `pool`, `wp` and the other workers' scratches name nothing yet. -/
structure PoolEnv where
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tb : BitVec 64
  sc : Scratches

namespace PoolEnv

variable [Kraken.Labels]

/-- **The bytes a dispatch writes** in `d`, besides its stack, the runtime's memory and what was unmapped:
`POOL`'s 16 bytes, the pool's memory, the workers' scratches (cells and lines), the dispatcher's `IN_TASK`. -/
def Writes (E : PoolEnv) (d : DataMem) (p : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 p ∨ PoolMem E.pool E.wp E.T d p ∨ InRegions (E.sc.regions E.T) p ∨
    InRange (E.tb + addrOf inTaskDtpoffLabel) 1 p

/-- **The bytes a dispatch reads or writes** in `d`: the environment's (`EnvReads`) and `Writes`. -/
def Bytes (E : PoolEnv) (d : DataMem) (p : BitVec 64) : Prop :=
  EnvReads E.T E.pool E.wp E.cell E.tb E.sc d p ∨ E.Writes d p

/-- **The pool's state at a call** `m` with `S` bytes of stack, the runtime at `σ`: ready (`ProveState`) or not yet
set up (`ProveStateUninit`). -/
def State (E : PoolEnv) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m ∨ ProveStateUninit S σ E.T E.pool E.wp E.tb E.sc m

/-- **The pool ready in the memory `d`**, the runtime at `σ`. `ProveState` reads a state's memory only. -/
def Ready (E : PoolEnv) (σ : RtState) (d : DataMem) : Prop :=
  ∀ m : MachineData, m.dmem = d → ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m

/-- **The dispatch's bytes in `d` off a call's memory**: none of the runtime's at `σ`, off the `S` bytes of stack
below `m`'s RSP and the return address, off the call's objects `rs`; those it writes off the GOT slots. -/
def Off (E : PoolEnv) (S : Nat) (rs : List (BitVec 64 × Nat)) (σ : RtState) (m : MachineData) (d : DataMem) :
    Prop :=
  (∀ p, E.Bytes d p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions rs p) ∧ ∀ p, E.Writes d p → GotApart p 1

/-- The dispatcher's thread-local words at `cell` and `tb`, `SCRATCH` at its `@DTPOFF` `off`. -/
def On (E : PoolEnv) (cell tb : BitVec 64) (off : Nat) : Prop := E.cell = cell ∧ E.tb = tb ∧ E.sc.off = off

/-- **The pool `E'` a call leaves**, given `E`, from `m` (the runtime at `σ`) to `m'` (at `σ'`), the call handing out the
blocks `bl`: ready, on the same dispatcher and as many threads; the bytes its dispatches will read or write none of the
runtime's nor of `bl`'s, and each one of `E`'s, the runtime's or unmapped at `m`, and the written ones from the written
ones. A setup during the call takes the pool and the workers' blocks from the runtime's or unmapped memory, so `E'`
may name another pool than `E`. -/
def Next (E E' : PoolEnv) (σ σ' : RtState) (m m' : MachineData) (bl : List (BitVec 64 × Nat)) : Prop :=
  E'.T = E.T ∧ E'.On E.cell E.tb E.sc.off ∧ E'.Ready σ' m'.dmem ∧
    (∀ p, E'.Bytes m'.dmem p → ¬ σ'.own p ∧ ¬ InRegions bl p ∧
      (E.Bytes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone)) ∧
    ∀ p, E'.Writes m'.dmem p → E.Writes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone

/-- **`DispatchMem` is `Writes` with the frame of any call into the runtime** (`RtPost`'s: the stack, the runtime's
memory, what was unmapped). -/
theorem writes_of_dispatchMem {E : PoolEnv} {S : Nat} {σ : RtState} {m : MachineData} {p : BitVec 64}
    (h : DispatchMem S σ E.pool E.wp E.T E.sc m p) :
    scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ E.Writes m.dmem p := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · rcases h with ⟨i, hi, h⟩ | h | h
    · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      rcases h with h | h
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))

end PoolEnv

end

end ProverAsm.Contract.Prove
