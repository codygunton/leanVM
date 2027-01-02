module

public import ProverX64V3Clmul.DropGlue.Contract
public import ProverX64V3Clmul.DropGlue.Fields.Fns

/-!
# Two contracts that callers name

`Fn.spec` gives `OutputClaimDropSpec` and `Vec2DropSpec`: the addresses that the parts free are those of the two contracts.
-/

namespace ProverX64V3Clmul.DropGlue.Fields

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Shim.Drop

public section

theorem outputClaim_free (d : DataMem) (a : BitVec 64) : outputClaim.free d a = outputClaimFree d a := rfl

theorem vec2_free (d : DataMem) (a : BitVec 64) : vec2.free d a = vec2Free d a := rfl

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **The drop of `OutputClaim` meets its contract.** -/
theorem outputClaimDrop_spec (hp : Placed KeccakGkr.KeccakGkrOutputClaimOutputClaim.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : OutputClaimDropSpec rt S := by
  intro σ bl m ⟨-, hm⟩
  refine (outputClaim_spec hp hfree hS).glue σ bl m ⟨fun p h ↦ ?_, ?_⟩
  · simp only [outputClaim, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> trivial
  · rw [outputClaim_free]; exact hm

/-- **The drop of `[Vec<F192>; 2]` meets its contract.** -/
theorem vec2Drop_spec (hp : Placed Field.Gf264x3F192Vec2.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : Vec2DropSpec rt S := by
  intro σ bl m ⟨-, hm⟩
  refine (vec2_spec hp hfree hS).glue σ bl m ⟨fun p h ↦ ?_, ?_⟩
  · simp only [vec2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial
  · rw [vec2_free]; exact hm

end

#guard_axioms outputClaimDrop_spec
#guard_axioms vec2Drop_spec

end ProverX64V3Clmul.DropGlue.Fields
