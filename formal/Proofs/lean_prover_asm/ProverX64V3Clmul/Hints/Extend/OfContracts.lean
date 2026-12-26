module

public import ProverAsm.Runtime.X64.FinishGrowPcsSmall
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Hints.Extend
public import ProverX64V3Clmul.Hints.Insert.GrowEnd
import ProverAsm.Heavy

/-!
# `GPow::extend` from the runtime's contracts

`f64GrowOne_of_contracts`: `RawVec<F64>::grow_one` (`pcs`'s copy) from the runtime's contracts.
`insert_spec_of_contracts`: `Index::insert`. `extend_spec_of_contracts`: `extend_spec` with both.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec

public section

variable [Host] {kg kf : Nat} {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`RawVec<F64>::grow_one`** from the runtime's contracts, with 128 bytes of stack above
`S0`. -/
theorem f64GrowOne_of_contracts {S : Nat}
    (hp : Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 128 ≤ S) :
    GrowOneSpecFor growOneLabel 8 8 rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hc
  exact ProverAsm.Runtime.X64.FinishGrowPcsSmall.growOne_spec hp hpf hmal hre hS

/-- **`Index::insert` meets its contract**, from the runtime's contracts at `S0 ≤ S`. -/
theorem insert_spec_of_contracts {k S : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.IndexInsert.code k) (hc : Contracts rt S0 tb cell off)
    (hS : S0 ≤ S) : InsertSpec rt S := by
  obtain ⟨-, -, -, -, -, -, hmal, hcal, -, -, hfree, -⟩ := hc
  exact Insert.insert_spec hp (hmal.up hS) (hcal.up hS) (hfree.up hS)

/-- **`GPow::extend` meets its contract**, from the runtime's contracts at `S0` and the placed code:
`Si` bytes of stack hold `insert`'s frame and, with it, `grow_one`'s 128 above `S0`. -/
theorem extend_spec_of_contracts {k ki Si : Nat}
    (hp : Placed ProverX64V3Clmul.Execute.GPowExtend.code k)
    (hpi : Placed ProverX64V3Clmul.Execute.IndexInsert.code ki)
    (hpg : Placed ProverX64V3Clmul.Field.Gf264F64GrowOne.code kg)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hdk : DfKept)
    (hc : Contracts rt S0 tb cell off) (hSi : insertFrame ≤ Si) (hS : S0 + 48 ≤ Si) :
    ExtendSpec rt (Si + insertFrame) := by
  have hgrow : GrowOneSpecFor growOneLabel 8 8 rt (Si + insertFrame) :=
    f64GrowOne_of_contracts hpg hpf hc (by
      show S0 + 128 ≤ Si + 80
      omega)
  exact extend_spec hp hdk hSi (insert_spec_of_contracts hpi hc (by omega)) hgrow

end

#guard_axioms f64GrowOne_of_contracts
#guard_axioms insert_spec_of_contracts
#guard_axioms extend_spec_of_contracts

end ProverX64V3Clmul.Hints
