module

public import ProverAsm.Contract.Whir.PcsEntry
public import ProverAsm.Contract.Whir.RecImage

/-!
# What the opening's callees ask of the loaded image

`OpenPre` says what the opening's entry gives. Its stretches and its callees ask some facts more, on the addresses of the linked image, the thread's memory, the memory of the pool's threads and the
caller's frame. `OpenImage` has them, as `RecImage` has those of the recursive prover.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64
open ProverAsm.Contract.Prove.EntryImage (ImageOk)
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.Keccak (firstNonceTables)

section
variable [Kraken.Labels]

/-- The read-only data of the opening and its callees: the tables, what the jobs read (`openRo`), and the vtable of `grind`'s closure. -/
def openReadOnly : List (BitVec 64 × Nat) := tableRegions (openTables ++ calleeTables) ++ openRo ++ grindVtableRegions

/-- **What the callees ask of the loaded image and the threads, and `OpenPre` does not say**, at the call's entry `m0`. The conditions are not shown together: no state that has them all is given. The fields are those of `RecImage`, with the opening's data and regions.

- `live`: the call's stack is off every live heap block.
- `arg`: the two stack arguments, in the caller's frame, are off all that the runtime, a dispatch, the pool's threads and the call itself write, off the GOT slots, and off the call's other arguments. The code loads them
  through its whole body. -/
structure OpenImage (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) : Prop where
  ro : ImageOk openReadOnly S σ T pool wp tb cell sc m0
  high : ∀ r ∈ openReadOnly, 8 ≤ r.1.toNat
  tables : (tableRegions firstNonceTables).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  vtable : RegionsApart grindVtableRegions ((a.ps, proverStateBytes) :: (a.owned ++ a.psBufs.blocks))
  inTaskGot : GotApart (inTaskAt tb) 1
  inTaskOff : ¬ PoolReads pool wp T cell sc.tbs sc.off m0.dmem (inTaskAt tb)
  inTaskRo : ¬ ThreadRo (inTaskAt tb)
  live : StackOffLive σ (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  arg : (rspOf m0).toNat + 24 ≤ 2 ^ 64 ∧ ∀ q, InRange (off (rspOf m0) 8) 16 q → ¬ σ.own q ∧ ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q) ∧
    ¬ InRegions (sc.regions T ++ (a.regions ++ a.owned ++ a.psBufs.blocks)) q ∧ q ≠ inTaskAt tb ∧ GotApart q 1

end

end ProverAsm.Contract.Whir

end
