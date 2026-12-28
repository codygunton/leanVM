module

public import ProverX64V3Clmul.Execute.Links.Call
public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.LinksSpec
public import ProverX64V3Clmul.Runtime.AllocAbortOf
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import ProverAsm.Heavy

/-!
# The links' `reserve_rehash` in the program's own run (x86-64)

`linksRehash_of_run`: `LinksRehashKept`, from the copy's contract under any run (`Hash.linksRehash_for`) and `fallible_with_capacity`'s
(`HashCap.fallible_alloc`), with 184 bytes of stack above the runtime's budget. A table has at most
`2 ^ 32` cells (`items_le_u32`), so no size overflows and a failed allocation is the only stop.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **A table with `u32` keys has at most `2 ^ 32` entries.** -/
theorem items_le_u32 {V : Type} {t : HashTable.RawTable UInt32 V} {hash : UInt32 → Nat} {m : UInt32 → Option V}
    (h : t.Rep hash m) : t.items ≤ 2 ^ 32 := by
  have h1 := HashTable.RawTable.fullList_keys_nodup h
  have h2 : ((t.fullList.map t.key).map UInt32.toNat).Nodup := h1.map fun _ _ ↦ UInt32.toNat_inj.mp
  have h3 : ((t.fullList.map t.key).map UInt32.toNat).toFinset ⊆ Finset.range (2 ^ 32) := fun k hk ↦ by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_range.mpr a.toNat_lt
  have h4 := Finset.card_le_card h3
  rw [List.toFinset_card_of_nodup h2, List.length_map, List.length_map, Finset.card_range] at h4
  rw [h.items]
  exact h4

variable [Host] {rt : Runtime} {S k kc : Nat}

/-- **The links' `reserve_rehash`** in the program's own run. -/
theorem linksRehash_of_run (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hpc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc) (hE : (seqCfg rt).Ok) (hS : rt.budget + 184 ≤ S) :
    LinksRehashKept rt S := by
  obtain ⟨Sr, rfl⟩ : ∃ Sr, S = Sr + 112 := ⟨S - 112, by omega⟩
  have h : Hash.RehashFor (seqCfg rt) Runtime.AllocAbort (2 ^ 33 - 1) Hash.links HashTable.linksRehashLabel rt (Sr + 112) :=
    Hash.linksRehash_for hp hE
      ((HashCap.fallible_alloc hpc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ) (hE.memsetFn (Nat.le_refl _))
        (show rt.budget + 72 ≤ Sr by omega)).weaken fun _ ↦ .of_stop)
      (fun σ n ↦ hE.freeFn (show rt.budget ≤ Sr by omega) σ n) (hE.memmoveFn (show rt.budget ≤ Sr by omega))
  exact fun σ ctrl t mp m hm ↦ h σ ctrl t mp ((items_le_u32 hm.2.2.2.1).trans (by decide)) m
    ⟨⟨hm, ⟨fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩⟩, fun _ _ ↦ trivial⟩

end

#guard_axioms linksRehash_of_run

end ProverX64V3Clmul.Execute.Links
