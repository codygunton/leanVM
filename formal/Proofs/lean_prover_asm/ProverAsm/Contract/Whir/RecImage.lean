module

public import ProverAsm.Contract.Whir.RecEntry
public import ProverAsm.Contract.Prove.RegOk

/-!
# What the recursive prover's callees ask of the loaded image

`RecEntry` says what the opening's entry gives. The callees that read tables or dispatch ask some facts more, on the addresses of the linked image, the thread's memory, the memory of the
pool's threads and the caller's frame. `RecImage` has them.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64
open ProverAsm.Contract.Prove.EntryImage (ImageOk)
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.TranscriptTier (grindVtables)

section
variable [Kraken.Labels]

/-- The vtable of `grind`'s closure. -/
abbrev grindVtableRegions : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables grindVtables)

/-- The read-only data of the recursive prover and its callees: the tables, what the jobs read (`recRo`), and the vtable of `grind`'s closure. -/
def readOnly : List (BitVec 64 × Nat) :=
  tableRegions (recTables ++ calleeTables) ++ recRo ++ grindVtableRegions

/-- The address of the thread's `IN_TASK`, its block of thread-local storage at `tb`. -/
abbrev inTaskAt (tb : BitVec 64) : BitVec 64 := tb + addrOf inTaskDtpoffLabel

/-- **What the callees ask of the loaded image and the threads, and `RecEntry` does not say**, at the call's entry `m0`.

- `ro`: the read-only data is off all that the runtime, a dispatch and the pool's threads use, and off the thread's `IN_TASK`. Each callee that reads a table, a vtable or a `tls_index` after a
  dispatch asks it.
- `high`: it is above address 8, where an empty `Vec` of words points. `transform` with rows and `LigeroWitness::open` ask the empty message `(8, 0)` apart from each table.
- `tables`: `first_nonce`'s tables are pairwise apart. `grind` asks it.
- `vtable`: the vtable of `grind`'s closure is off the `ProverState` and the blocks that the call takes. `grind` asks it, and the vtable must stay until the last `grind`.
- `inTaskGot`, `inTaskOff`, `inTaskRo`: the thread's `IN_TASK` is no byte of a GOT slot, none that the pool's readiness reads, and none of the words that only the threads' code reads. `grind`
  asks them, and `transform` with rows and `LigeroWitness::open` the last one.
- `arg`: the stack argument, in the caller's frame, is off all that the runtime, a dispatch, the pool's threads and the call itself write. Each call on the `ProverState` loads its address from there. -/
structure RecImage (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) : Prop where
  ro : ImageOk readOnly S σ T pool wp tb cell sc m0
  high : ∀ r ∈ readOnly, 8 ≤ r.1.toNat
  tables : (tableRegions firstNonceTables).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  vtable : RegionsApart grindVtableRegions ((a.ps, 288) :: (a.owned ++ a.psBufs.blocks))
  inTaskGot : GotApart (inTaskAt tb) 1
  inTaskOff : ¬ PoolReads pool wp T cell sc.tbs sc.off m0.dmem (inTaskAt tb)
  inTaskRo : ¬ ThreadRo (inTaskAt tb)
  arg : (rspOf m0).toNat + 16 ≤ 2 ^ 64 ∧ ∀ q, InRange (off (rspOf m0) 8) 8 q → ¬ σ.own q ∧ ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) ∧
    ¬ InRegions (sc.regions T ++ (a.ps, 288) :: (a.owned ++ a.psBufs.blocks)) q ∧ q ≠ inTaskAt tb

section
variable {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {m0 : MachineData}

/-- What a dispatch reads, what the pool's threads use and `IN_TASK` are off the read-only data. -/
theorem RecImage.reads (h : RecImage S σ T pool wp tb cell sc a m0) (q : BitVec 64)
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q ∨ q = inTaskAt tb) : ¬ InRegions readOnly q := fun ⟨r, hr, hin⟩ ↦ by
  rcases hq with hq | hq | rfl
  · exact (h.ro.1 r hr).shared q hin (.inl hq)
  · exact (h.ro.1 r hr).shared q hin (.inr hq)
  · exact h.ro.2 r hr hin

/-- The tables and the vtable of `grind`'s closure are off the runtime's GOT slots. -/
theorem RecImage.got (h : RecImage S σ T pool wp tb cell sc a m0) (r : BitVec 64 × Nat) (hr : r ∈ tableRegions (recTables ++ calleeTables) ++ grindVtableRegions) : GotApart r.1 r.2 :=
  (h.ro.1 r ((List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)) (List.mem_append_right _))).got

end

end

end ProverAsm.Contract.Whir

end
