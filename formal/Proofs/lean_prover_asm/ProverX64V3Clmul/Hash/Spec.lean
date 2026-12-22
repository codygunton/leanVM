module

public import ProverX64V3Clmul.Hash.Head

/-!
# The links' `reserve_rehash` on x86v3clmul meets its contract

`linksRehash_spec`: placed anywhere, with the runtime's `fallible_with_capacity`, `free` and
`memmove` meeting their contracts, `RawTable<(u32, Vec<u32>)>::reserve_rehash` meets
`LinksRehashSpec`. The proof walks the table of cuts (`node`, `fact`, `heap`) by `Cfg.spec2`, each
step lowering the measure `μ`.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Ctx} (he : Entry c) (hfc : FallibleCapSpec c.rt c.S)
    (hfree : FreeSpec c.rt c.S) (hmm : MemmoveSpec c.S) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact c j) g st) :
    Goal k c j g st := by
  sorry

/-- **The links' `reserve_rehash` meets its contract**, the runtime's `fallible_with_capacity`,
`free` and `memmove` meeting theirs. -/
theorem linksRehash_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hfc : FallibleCapSpec rt S)
    (hfree : FreeSpec rt S) (hmm : MemmoveSpec S) : LinksRehashSpec rt (S + 112) := by
  intro σ ctrl t mp m0 hpre
  let c : Ctx := ⟨rt, S, σ, ctrl, t, mp, m0⟩
  have he : Entry c := Entry.of hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node (heap c) (fact c) (μ c) (step hp he hfc hfree hmm) (j := 0) (entry_at he)

end

end ProverX64V3Clmul.Hash
