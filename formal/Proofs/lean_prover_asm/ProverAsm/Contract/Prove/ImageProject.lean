module

public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Commit.X64.Keep.ImageSource
public import ProverAsm.Contract.Prove.ImageProjectDef
import ProverAsm.Heavy

/-!
# Objects that Prove's image lists

`absorb_mem`, `statics_in`: the tables of `absorb` and the statics are among the objects of `proveImageAll`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem absorb_mem {t : Label × List UInt8} (ht : t ∈ absorbTables) : t ∈ proveImageAll.tables := by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or]

/-- **The statics that a dispatch reads or a worker's start writes are among Prove's writable statics**, each inside
one of them. -/
theorem statics_in {s : BitVec 64 × Nat} (hs : s ∈ dispatchStatics ++ threadStatics) :
    ∃ w ∈ proveImageAll.writable, w.1 = s.1 ∧ s.2 ≤ w.2 := by
  have hw : ∀ l ∈ proveImageAll.statics, (addrOf l.1, l.2) ∈ proveImageAll.writable :=
    fun l hl => List.mem_map.mpr ⟨l, hl, rfl⟩
  rcases List.mem_append.mp hs with hs | hs
  · simp only [dispatchStatics, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨_, hw (topologyLabel, 24) (by decide +kernel), rfl, show topoBytes ≤ 24 by decide⟩
    · exact ⟨_, hw (poolLabel, 16) (by decide +kernel), rfl, show poolStaticBytes ≤ 16 by decide⟩
    · exact ⟨_, hw (globalPanicCountLabel, 8) (by decide +kernel), rfl, Nat.le_refl _⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
    have hall : ∀ l ∈ startStatics, l ∈ proveImageAll.statics := by decide +kernel
    exact ⟨_, hw l (hall l hl), rfl, Nat.le_refl _⟩

end

end

end ProverAsm.Contract.Prove.EntryImage
