module

public import ProverAsm.Contract.Prove.LateStart
import ProverAsm.Heavy

/-!
# What only the jobs of `prove_products_with` read, from the image

`ProductsPre` has clauses on its `jobs`: the `tls_index` of `WORKER_ID` and the vtables of the jobs. They are read-only
objects of the linked file (`productsJobs_fixed`). So where the image is as the call found it (`HeldTo`), they have these
clauses (`productsJobs_ok`), the last one among them: no thread of the pool writes them.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (RodataSafe TlsIndexAt tlsIndexRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus.X64 (gkrVtables)
open ProverAsm.Contract.Layout (PoolAtStart)

@[expose] public section

/-- `ProductsPre`'s `jobs`. -/
abbrev productsJobs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))

theorem productsVtables_mem : ∀ v ∈ gkrVtables ++ fillEqVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads := by
  decide +kernel

section
variable [Kraken.Labels]

/-- **The jobs' objects are among those that the program only reads.** -/
theorem productsJobs_fixed {r : BitVec 64 × Nat} (hr : r ∈ productsJobs) : r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨tls_fixed oodIndex_mem.2, show 0 < 16 by decide⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ⟨read_fixed (l := (v.1, vtableCall + 8)) (productsVtables_mem v hv), Nat.succ_pos _⟩

variable {cold : Option Nat} {S T : Nat} {σ σe : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {me m : MachineData} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}

/-- **`ProductsPre`'s clauses on `jobs`**, but for the apartness from the call's own arguments. -/
theorem productsJobs_ok (h : CallImage proveImageAll σe tb off n unit R buf cap me) (hR : HeldTo me S σ T sc m)
    (hP : PoolAtStart cold σ T pool wp cell sc m.dmem) (hstk : StackOk m S) (h8 : 8 ≤ (rspOf m).toNat)
    (hnw : NoWrap (rspOf m) 2888) :
    RodataSafe σ pool wp T m.dmem productsJobs ∧
      (∀ r ∈ productsJobs, OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (ProverAsm.Statement.Commit.off r.1 i)) ∧ GotApart r.1 r.2) ∧
      ScratchPre T sc productsJobs ∧ ∀ q, WorkerMem σ wp T sc.tbs m.dmem q → ¬ InRegions productsJobs q := by
  have ok : ∀ r ∈ productsJobs, RegOk S σ T pool wp cell sc m r := fun r hr ↦
    fixed_ok h hR hP hstk h8 hnw (productsJobs_fixed hr).1 (productsJobs_fixed hr).2
  exact ⟨fun r hr ↦ ⟨fun i hi ↦ (ok r hr).some _ (inRange_offset hi), fun i hi ↦
      ⟨(ok r hr).own _ (inRange_offset hi), fun hp ↦ (ok r hr).shared _ (inRange_offset hi) (.inl (.inl hp))⟩⟩,
    fun r hr ↦ ⟨(ok r hr).offStack hstk, fun i hi ↦ (ok r hr).own _ (inRange_offset hi), (ok r hr).got⟩,
    fun q hq ⟨r, hr, hx⟩ ↦ (ok r hr).scratch q hx hq, fun q hq ⟨r, hr, hx⟩ ↦ (ok r hr).shared q hx (.inr hq)⟩

end

end

#guard_axioms productsJobs_ok

end ProverAsm.Contract.Prove.EntryImage
