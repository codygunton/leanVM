import ProverX64V3Clmul.KeccakGkr.PolyEval.Spec
import ProverAsm.Heavy

/-!
# C9.07: the tables of `PolyEval`

The premises on the state are checked on real runs; `Runtime.Witness.Joint` shows those on the host together. No example of a state inside the call is proved here.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr

/-- **C9.07: `PolyEval::new`.** With `powers` and the library's contracts, the constructor returns the tables of the point `s` (`PolyEvalPost`), or
stops with a named cause (`ClaimNull`): one of its two calls of `malloc` (`nullCalls`: `powers`' buffer, or the tables') answered null at its
return, the host refuses memory, and the run is at `raw_vec::handle_error` with a layout. So a run whose `malloc`s succeed and that then jumps to
`handle_alloc_error`, or to `handle_error` with RDI zero (a capacity overflow), does not meet the end. That `s` is the sampled challenge, and the
later use of the tables, are C9.13. -/
def PolyEvalSetup [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k kp σ s, Placed PolyEvalNew.code k → Placed ProverX64V3Clmul.Field.FieldPowers.code kp →
    MallocSpec rt S → MemsetSpec rt S → MemmoveSpec rt S → FreeSpec rt S →
    ∀ m0, PolyEval.PolyEvalPre rt S σ s m0 →
      Eventually (step1 Host.exe) (fun e ↦
        (e.pc = retOf m0 ∧ rspOf e.data = rspOf m0 + 8#64 ∧ PolyEval.PolyEvalPost rt S σ s m0 e.data) ∨
        ClaimNull (PolyEval.nullCalls k kp) e) ⟨m0, Kraken.label! PolyEvalNew.entryLabel⟩

theorem PolyEvalSetup_holds [Host] {rt S} : PolyEvalSetup rt S :=
  fun _ _ σ s h1 h2 h3 h4 h5 h6 m0 hm ↦ PolyEval.polyEval_named h1 h2 h3 h4 h5 h6 σ s m0 hm

#guard_axioms PolyEvalSetup_holds

end Deployment.C9.Target
