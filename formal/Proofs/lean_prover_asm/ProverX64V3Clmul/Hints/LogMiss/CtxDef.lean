module

public import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
public import ProverX64V3Clmul.Hints.AddrDef
public import ProverX64V3Clmul.Hints.Dlog.EndsDef

/-!
# Part of `Ctx` (x86-64)

Declarations of `ProverX64V3Clmul.Hints.LogMiss.Ctx`:
`inRange_elim`, `not_in_of_apart`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints

public section

/-- A byte of a range apart from another is not the other's. -/
theorem not_in_of_apart {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange b m p) : ¬ InRange a n p := fun h ↦
  FindProof.not_both hap ha hb h hp

/-- A byte of a non-wrapping range is its start plus an offset below its size. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨_, (IndexNewProof.eq_add_of_inRange hq).2, (IndexNewProof.eq_add_of_inRange hq).1⟩

end

end ProverX64V3Clmul.Hints.LogMissProof
