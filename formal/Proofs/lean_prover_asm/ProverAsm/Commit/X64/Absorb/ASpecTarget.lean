import ProverAsm.Commit.X64.Absorb.ASpec
import ProverAsm.Heavy

/-!
# C5.03's target against `absorb_spec`

`Deployment.C5.Target.C503` is the statement of `ProverAsm.Commit.X64.Absorb.absorb_spec`, under its file's opens, so
that theorem proves it (`c503`). No text was fixed in advance for this row.
-/

namespace Deployment.C5.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Statement.Keccak (HashManySpec hashManyStack LeafHashSpec leafHashStack)
open LeanVM.Parameters LeanVM.Semantics

/-- C5.03 — `MerkleBuilder::absorb`. The text was not fixed in advance: it repeats the landed statement.
Scope: "Absorb with its leaf, Once and completion contracts. The real concurrent caller is separate."
Covered: the statement is `absorb`'s contract (`AbsorbSpecTo`) from the contracts of `LeafHasher::hash`, `Once::call` (with
`OnceLock::initialize`'s placed code), `complete`, `hash_many_from_state_uninit`, `calloc` and `memcpy`.

1 January 2027: the contract names its stops. A run stops at the null answer of the `calloc` of the flags' closure
(`ClaimNull (boxCalls kc)`), or on a block that `absorb` does not take (not `Whole`, or absorbed before, `Claimed`).
Before, the text was `AbsorbSpec`, which allows any stop; it follows (`AbsorbSpecTo.spec`). `complete`'s contract, a
premise, is now the one with no stop (`CompleteRuns`). -/
def C503 [Host] : Prop :=
  ∀ {k : Nat} {rt : Runtime} {S lanes : Nat}, Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k →
    0 < lanes → lanes ≤ 512 → ∀ {ki kc So Sl Sh Sm Sc : Nat},
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki →
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc →
    OnceCallSpec rt (So + ProverAsm.Commit.X64.Once.closureFrame) → CallocSpec rt So →
    ProverAsm.Commit.X64.OnceInit.initStack So + ProverAsm.Commit.X64.Absorb.fsz ≤ S → LeafHashSpec rt Sl →
    leafHashStack Sl + ProverAsm.Commit.X64.Absorb.fsz ≤ S → HashManySpec rt Sh →
    hashManyStack Sh + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
    MemcpySpec rt Sm → Sm + ProverAsm.Commit.X64.Absorb.fsz ≤ S → ProverAsm.Commit.X64.Complete.CompleteRuns rt Sc lanes →
    Sc + ProverAsm.Commit.X64.Absorb.fsz ≤ S →
    ProverAsm.Commit.X64.Absorb.AbsorbSpecTo rt S lanes (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc))

/-- **`absorb`'s contract**, in the row's target. -/
theorem c503 [Host] : Deployment.C5.Target.C503 := ProverAsm.Commit.X64.Absorb.absorb_spec

#guard_axioms C503
#guard_axioms c503

end Deployment.C5.Target
