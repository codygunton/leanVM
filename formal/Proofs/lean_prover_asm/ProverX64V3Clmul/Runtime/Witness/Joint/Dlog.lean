import ProverX64V3Clmul.Runtime.Witness.Joint.Got
import ProverX64V3Clmul.Shim.C12.DlogRetainedTarget
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Contract.Prove.FirstCall

/-!
# C12.06's premises hold together on the joint host

At Prove's entry `mJ` on `hostS`, with one thread: `TABLE` is loaded and not built (`dlogTable_first`); its bytes are
in its window, so neither the runtime's nor a static a worker's start writes, and with one thread nothing else is
`LateFree`; and the empty late activity (`Late.refl`) relates the state to itself. So the row's conclusion holds there.
With `σ' = σ` the conclusion is the first premise: this shows only that the premises do not contradict each other.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.Hints (DlogTableAt TableMem tableLabel tableBytes)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- `TABLE`'s bytes are neither `LateFree` with one thread nor the runtime's. -/
theorem table_off {wp : BitVec 64} {q : BitVec 64} (hq : TableMem none q) :
    ¬ LateFree σ0 wp 1 σ0.tls q ∧ ¬ σ0.own q := by
  have ht : ((tableLabel, tableBytes) : Label × Nat) ∈ proveImageAll.statics := ready_listed.2.2.2.2.1
  have hq : InRange (addrOf tableLabel) tableBytes q := by
    rcases hq with h | ⟨_, h, -⟩
    · exact h
    · exact absurd h (by simp)
  refine ⟨?_, fun ho => ?_⟩
  · rintro (((⟨i, hi, hi1, -⟩ | ⟨l, hl, h⟩) | ⟨i, hi, hi1, -⟩) | ⟨i, hi, hi1, -⟩)
    · omega
    · have e := WarmProve.static_one factsS ht (WarmProve.start_statics l hl) hq h
      subst e
      exact absurd hl (by decide +kernel)
    · omega
    · omega
  · obtain ⟨-, -, h2, h3⟩ := WarmProve.static_at factsS ht
    have h1 := (WarmProve.static_rg factsS ht hq).2
    dsimp only at h1 h2 h3
    generalize ImageWindows.idxAddr ImageWindows.proveLabels tableLabel = A at h1 h2
    exact EntryLoaded.not_own (.inl (by omega)) ho

/-- **C12.06 on the joint host**: its three premises hold at Prove's entry with one thread, so the table is kept. -/
example : DlogTableAt σ0 mJ.dmem none ∧ (∀ q, TableMem none q → ¬ LateFree σ0 0 1 σ0.tls q ∧ ¬ σ0.own q) ∧
    Late (wrt 64) 1 0 σ0.tls σ0 mJ.dmem σ0 mJ.dmem ∧ DlogTableAt σ0 mJ.dmem none := by
  have ht : DlogTableAt σ0 mJ.dmem none := dlogTable_first (EntryProve.loaded factsS)
  have hl : Late (wrt 64) 1 0 σ0.tls σ0 mJ.dmem σ0 mJ.dmem := Late.refl ⟨rtJ.2.1, rtJ.2.2.1, rtJ.2.2.2.2.1⟩
  exact ⟨ht, fun _ => table_off, hl,
    Deployment.C12.Target.retainedDlogTableAcrossLate_holds (wrt 64) 1 0 σ0 σ0 mJ mJ none ht (fun _ => table_off) hl⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
