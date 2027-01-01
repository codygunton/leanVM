module

public import ProverX64V3Clmul.Runtime.RealRun.Regions

/-!
# `Pairwise Apart` of a list of regions

`allApartB` (`allApart_of`): the regions are pairwise apart, as in `Regions`' last clause, without its other clauses.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def allApartB (rs : List (BitVec 64 × Nat)) : Bool :=
  decide (rs.Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true)

theorem allApart_of {rs : List (BitVec 64 × Nat)} (h : allApartB rs = true) :
    rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  (of_decide_eq_true h).imp fun hab ↦ apart_of hab

end

end ProverX64V3Clmul.Runtime.RealRun
