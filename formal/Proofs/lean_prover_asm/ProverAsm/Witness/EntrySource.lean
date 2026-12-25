module

public import ProverAsm.Commit.X64.Keep.EntrySource
public import ProverAsm.Witness.CommitStart

/-!
# What `commit_keeping`'s caller has of the jump table is not contradictory

`tableSource_prove`: `TableSource` holds at the state `sP` of `Witness/CommitStart.lean`, `cpu::prove_execution`'s site,
where `CommitPre` holds too (`commit_pre_prove`). The message is in no live block there (`σ`), so this does not witness
`commitEntry_of_sources`' live block of the message.
-/

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep

public section

/-- **`TableSource` holds of the jump table at `prove_execution`'s site.** -/
theorem tableSource_prove : TableSource jtT 0x6000 0 σ 1 0x4000 0x5000 scr sP where
  data := (tablesAt_jtP _ (List.mem_singleton_self _)).1
  noWrap := noWrap_of (by decide +kernel)
  offLive := by unfold InRange; decide +kernel
  got := ((commit_entry_prove.table.regions).2.1 _ (List.mem_singleton_self _)).2.2
  stack := by unfold Apart; decide +kernel
  rodata := commit_entry_prove.table.rodata
  scratch := commit_entry_prove.table.scratch
  statics := regionsApart_of _ _ (by decide +kernel)
  image := fun r hr ↦ (commit_entry_prove.table.regions).2.2 _ (List.mem_singleton_self _) r (by
    unfold ProverAsm.Contract.Commit.commitRw
    simp only [imageRw, List.append_assoc] at hr ⊢
    exact List.mem_append_right _ hr)

end

#guard_axioms tableSource_prove

end ProverAsm.Witness.Commit
