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

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **The drop of `OutputClaim` meets its contract.** -/
theorem outputClaimDrop_spec (hp : Placed KeccakGkr.KeccakGkrOutputClaimOutputClaim.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : OutputClaimDropSpec rt S := by
  have h : GlueSpec outputClaim.entry outputClaim.N outputClaim.okAt outputClaim.free outputClaim.reads rt S := (outputClaim_spec hp hfree hS).glue
  have e1 : outputClaim.entry = KeccakGkr.KeccakGkrOutputClaimOutputClaim.entryLabel := by simp only [outputClaim]
  have e2 : outputClaim.N = 64 := by simp only [outputClaim]
  have e3 : outputClaim.free = outputClaimFree := by
    funext d a
    simp [Fn.free, outputClaim, Part.free, Fld.free, outputClaimFree, fieldsFree, arrayFree, List.range_succ]
  have e4 : outputClaim.reads = fun _ _ ↦ [] := by
    funext d a
    simp [Fn.reads, outputClaim, Part.reads]
  have e5 : outputClaim.okAt = fun _ _ ↦ True := by
    funext d a
    simp [Fn.okAt, outputClaim, Part.ok]
  rw [e1, e2, e3, e4, e5] at h
  unfold OutputClaimDropSpec
  exact h

/-- **The drop of `[Vec<F192>; 2]` meets its contract.** -/
theorem vec2Drop_spec (hp : Placed Field.Gf264x3F192Vec2.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : Vec2DropSpec rt S := by
  have h : GlueSpec vec2.entry vec2.N vec2.okAt vec2.free vec2.reads rt S := (vec2_spec hp hfree hS).glue
  have e1 : vec2.entry = Field.Gf264x3F192Vec2.entryLabel := by simp only [vec2]
  have e2 : vec2.N = 40 := by simp only [vec2]
  have e3 : vec2.free = vec2Free := by
    funext d a
    simp [Fn.free, vec2, Part.free, Fld.free, vec2Free, fieldsFree, arrayFree, List.range_succ]
  have e4 : vec2.reads = fun _ _ ↦ [] := by
    funext d a
    simp [Fn.reads, vec2, Part.reads]
  have e5 : vec2.okAt = fun _ _ ↦ True := by
    funext d a
    simp [Fn.okAt, vec2, Part.ok]
  rw [e1, e2, e3, e4, e5] at h
  unfold Vec2DropSpec
  exact h

end

#guard_axioms outputClaimDrop_spec
#guard_axioms vec2Drop_spec

end ProverX64V3Clmul.DropGlue.Fields
