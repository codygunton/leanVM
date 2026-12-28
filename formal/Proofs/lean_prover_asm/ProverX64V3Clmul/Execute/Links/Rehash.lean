module

public import ProverX64V3Clmul.Execute.Links.Call
public import ProverX64V3Clmul.Hash.Cap
public import ProverX64V3Clmul.Hash.LinksSpec
import ProverAsm.Heavy

/-!
# The links' `reserve_rehash` in the program's own run (x86-64)

`linksRehash_of_run`: `LinksRehashKept`, from the copy's contract under any run (`Hash.linksRehash_for`) and `fallible_with_capacity`'s
(`HashCap.fallible_stop`), with 184 bytes of stack above the runtime's budget.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S k kc : Nat}

/-- **The links' `reserve_rehash`** in the program's own run. -/
theorem linksRehash_of_run (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldClosure02.code k)
    (hpc : Placed ProverX64V3Clmul.Std.AllocGlobal.code kc) (hE : (seqCfg rt).Ok) (hS : rt.budget + 184 ≤ S) :
    LinksRehashKept rt S := by
  obtain ⟨Sr, rfl⟩ : ∃ Sr, S = Sr + 112 := ⟨S - 112, by omega⟩
  have h : Hash.RehashFor (seqCfg rt) AtStop (2 ^ 64) Hash.links HashTable.linksRehashLabel rt (Sr + 112) :=
    Hash.linksRehash_for hp hE
      (HashCap.fallible_stop hpc hE (fun σ ↦ hE.mallocFn (Nat.le_refl _) σ) (hE.memsetFn (Nat.le_refl _))
        (show rt.budget + 72 ≤ Sr by omega) _)
      (fun σ n ↦ hE.freeFn (show rt.budget ≤ Sr by omega) σ n) (hE.memmoveFn (show rt.budget ≤ Sr by omega))
  exact fun σ ctrl t mp m hm ↦ h σ ctrl t mp (Hash.items_word hm) m
    ⟨⟨hm, ⟨fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩⟩, fun _ _ ↦ trivial⟩

end

#guard_axioms linksRehash_of_run

end ProverX64V3Clmul.Execute.Links
